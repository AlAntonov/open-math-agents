// Index a dense RUP-only LRAT and record the forced literal at each hint.
// These files are inputs to the Lean proof generator, never proof axioms.
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
using U = uint32_t;
using W = uint64_t;

static void require(bool ok, const char* msg) { if (!ok) throw runtime_error(msg); }
static int integer(istream& in) {
    W word = 0;
    for (int shift = 0; shift <= 28; shift += 7) {
        int b = in.get();
        require(b != EOF, "truncated varint");
        word |= W(b & 127) << shift;
        if (b < 128) {
            require((word >> 1) <= INT32_MAX && word != 1, "invalid signed varint");
            int n = int(word >> 1);
            return (word & 1) ? -n : n;
        }
    }
    throw runtime_error("oversize varint");
}
static void put(ostream& out, W n, unsigned bytes) {
    for (unsigned j = 0; j < bytes; ++j) { out.put(char(n & 255)); n >>= 8; }
    require(n == 0 && bool(out), "output overflow or write error");
}

int main(int argc, char** argv) try {
    require(argc == 4, "usage: annotate formula.cnf dense.lrat directory");
    filesystem::path dir = argv[3];
    filesystem::create_directories(dir);
    ifstream cnf(argv[1]), trace(argv[2], ios::binary);
    ofstream idx(dir/"clauses.idx", ios::binary), data(dir/"clauses.bin", ios::binary);
    ofstream steps(dir/"steps.idx", ios::binary), hints(dir/"hints.bin", ios::binary);
    string p, f; U nv, base;
    require(bool(cnf >> p >> f >> nv >> base) && p == "p" && f == "cnf" && nv < 16384, "bad CNF");
    vector<vector<int16_t>> clauses(1);
    vector<bool> live(1, false);
    W pos = 0, hp = 0, adds = 0, dels = 0;
    auto literal = [&](int l) { require(l >= -int(nv) && l <= int(nv) && l != 0, "literal range"); };
    auto store = [&](vector<int16_t> c) {
        put(idx, pos, 8);
        for (int l : c) { put(data, 2 * abs(l) + (l < 0), 2); ++pos; }
        clauses.push_back(move(c)); live.push_back(true);
    };
    for (U i = 0; i < base; ++i) {
        vector<int16_t> c;
        int l;
        while (cnf >> l && l) { literal(l); c.push_back(l); }
        require(bool(cnf), "truncated CNF"); store(move(c));
    }
    vector<int> stamp(2*nv+2);
    auto key = [](int l) { return 2 * abs(l) + (l < 0); };
    for (int tag; (tag = trace.get()) != EOF;) {
        if (tag == 'd') {
            for (int h; (h = integer(trace));) {
                require(h > 0 && U(h) < live.size() && live[h], "deleting missing clause");
                live[h] = false;
            }
            ++dels; continue;
        }
        require(tag == 'a', "bad LRAT tag");
        int id = integer(trace);
        require(id > 0 && U(id) == clauses.size(), "non-dense clause");
        vector<int16_t> c;
        for (int l; (l = integer(trace));) {
            literal(l); c.push_back(l); stamp[key(-l)] = id;
        }
        put(steps, hp, 8);
        bool conflict = false;
        for (int h; (h = integer(trace));) {
            require(h > 0 && U(h) < live.size() && live[h] && !conflict, "invalid antecedent");
            int unit = 0;
            for (int l : clauses[h]) if (stamp[key(-l)] != id) {
                require(!unit || unit == l, "antecedent is not unit");
                unit = l;
            }
            unsigned annot = 0;
            if (unit) {
                require(stamp[key(unit)] != id, "already satisfied hint");
                stamp[key(unit)] = id;
                annot = 2 * abs(unit) + (unit > 0 ? 1 : 2);
            } else conflict = true;
            require(annot < 32768, "annotation overflow");
            put(hints, (W(h) << 15) + annot, 5); ++hp;
        }
        require(conflict, "no contradiction"); store(move(c)); ++adds;
    }
    require(trace.eof() && !trace.bad() && clauses.back().empty(), "missing terminal empty clause");
    put(idx, pos, 8); put(steps, hp, 8);
    for (auto s : {&idx,&data,&steps,&hints}) { s->flush(); require(bool(*s), "output failure"); }
    cout << base << " base; " << adds << " additions; " << dels << " deletions; "
         << hp << " annotated hints; final clause " << clauses.size()-1 << " is empty\n";
} catch (const exception& e) { cerr << e.what() << '\n'; return 1; }
