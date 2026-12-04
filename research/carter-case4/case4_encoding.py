"""Reconstruct and compare every non-global-lex clause with the archived CNF."""

import sys
from pathlib import Path
from itertools import combinations
from collections import Counter


def reconstruct(rows, cnf, requested_sources=None):
    rows = [list(r) for r in rows[:80]]
    R, C = range(80), range(65)
    get = lambda r, c: 111*r+c+1
    output = []
    families = Counter()

    def add(family, clause, source=None):
        output.append(tuple(clause))
        families[family] += 1
        if requested_sources is not None and len(output) in requested_sources:
            requested_sources[len(output)] = source

    ones = [{c for c in C if rows[r][c] == '1'} for r in R]
    base = lambda r, c: r < 8 or c < 16 or (r == 17 and c >= 60)
    assert all(base(r, c) for r in R for c in ones[r])
    # A fourth one in a rectangle with three known ones is impossible.
    forced = [set() for _ in R]
    for r, s in combinations(R, 2):
        shared = ones[r] & ones[s]
        assert len(shared) <= 1
        if shared:
            forced[r].update(ones[s] - shared)
            forced[s].update(ones[r] - shared)
    for r in R:
        for c in C:
            v = rows[r][c]
            if v != ' ':
                assert base(r, c) or c in forced[r], (r, c)
                add('template units', [get(r,c) * (1 if v == '1' else -1)], ('unit', r, c))
            if c in forced[r]:
                rows[r][c] = '0'
    by_col = [{r for r in R if c in ones[r]} for c in C]
    for r, s in combinations(R, 2):
        cols = [c for c in C if rows[r][c] != '0' and rows[s][c] != '0']
        for i, j in combinations(cols, 2):
            unknown = sorted(get(a,b) for a,b in [(r,i),(s,i),(r,j),(s,j)] if rows[a][b]==' ')
            add('rectangles', (-x for x in unknown), ('rect', r, s, i, j))
    for j in range(16):
        for c in range(16,65):
            if by_col[c].isdisjoint(by_col[j]) and len(by_col[j]) == 11:
                add('point joins', sorted(get(r,c) for r in by_col[j] if rows[r][c]==' '),
                    ('join', j, c))
    for i in range(9):
        for r in range(8,80):
            if ones[i].isdisjoint(ones[r]) and len(ones[i])==11:
                add('line meets', sorted(get(r,c) for c in ones[i] if rows[r][c]==' '),
                    ('meet', i, r))
    blocks = []
    start = 0
    while start < len(C):
        stop = start + 1
        while stop < len(C) and by_col[start] == by_col[stop]:
            stop += 1
        if stop > start + 1:
            def choice(j):
                return [r for r in sorted(by_col[j]) if rows[r][start] == ' ']
            pivots = [j for j in range(16) if by_col[start].isdisjoint(by_col[j])]
            def first_units(j):
                return [(-get(r,start),) for r in choice(j)[-(stop-start-1):]]
            pivot = next((j for j in pivots if
                          first_units(j)==cnf[len(output):len(output)+len(first_units(j))]),None)
            assert pivot is not None, (start,cnf[len(output):len(output)+3],
                                       [(j,choice(j)) for j in pivots])
            marks = choice(pivot)
            assert pivot < 16 and len(by_col[pivot]) == 11
            assert all([r for r in sorted(by_col[pivot]) if rows[r][c]==' ']==marks
                       for c in range(start,stop))
            blocks.append((start,stop,pivot,marks))
            for i in range(start+1,stop):
                for c, targets in [(i-1,marks[-(stop-i):]),(i-1,marks[:i-1-start]),
                                   (i,marks[:i-start] if i+1==stop else [])]:
                    for r in targets:
                        rows[r][c]='0'
                        add('column corners', [-get(r,c)])
                for k,l in combinations(marks,2):
                    if rows[l][i-1]==' ' and rows[k][i]==' ':
                        add('column inversions', [-get(k,i),-get(l,i-1)])
        start = stop
    for n,(c,d) in enumerate(zip(output,cnf),1):
        assert c==d,(n,c,d,dict(families),blocks)
    assert len(output) == 186308
    return families, blocks


if __name__=='__main__':
    mat, cnf = map(Path,sys.argv[1:3])
    clauses = [tuple(map(int,r.split()[:-1])) for r in cnf.read_bytes().splitlines()[1:]]
    counts, blocks = reconstruct(mat.read_text().splitlines(),clauses)
    print(dict(counts))
    for block in blocks:
        print(block)
    if len(sys.argv) > 3:
        def arr(values):
            return '#[' + ','.join(map(str, values)) + ']'
        Path(sys.argv[3]).write_text(
            'import CaseFourData\n\nnamespace CaseFour\n' +
            'def pivots : Array Nat := ' + arr(b[2] for b in blocks) + '\n' +
            'def markTable : Array (Array Nat) := ' + arr(arr(b[3]) for b in blocks) +
            '\nend CaseFour\n')
    if len(sys.argv) > 4:
        rows = mat.read_text().splitlines()[:80]
        ones = [{c for c in range(65) if row[c]=='1'} for row in rows]
        neg = [{c for c in range(65) if row[c]=='0'} for row in rows]
        closed = [z.copy() for z in neg]
        witness = [[0]*65 for _ in rows]
        for r, s in combinations(range(80), 2):
            common = ones[r] & ones[s]
            if not common:
                continue
            d, = common
            for u,v in ((r,s),(s,r)):
                for c in ones[v]-common:
                    closed[u].add(c)
                    witness[u][c]=65*v+d
        def masks(sets):
            return arr(sum(1<<i for i in s) for s in sets)
        Path(sys.argv[4]).write_text('import CaseFourData\n\nnamespace CaseFour\n'
            +'def positiveMask : Array Nat := '+masks(ones)+'\n'
            +'def inputNegative : Array Nat := '+masks(neg)+'\n'
            +'def closedNegative : Array Nat := '+masks(closed)+'\n'
            +'def rectangleWitness : Array (Array Nat) := '+arr(arr(row) for row in witness)+'\n'
            +'end CaseFour\n')
    if len(sys.argv) > 5:
        def locate(lit):
            assert lit<0
            r,c=divmod(-lit-1,111)
            b,= (i for i,(start,end,_,_) in enumerate(blocks) if start<=c<end)
            start,end,_,marks=blocks[b]
            return b,c-start,marks.index(r)
        rules=[]
        for clause in clauses[sum(counts[k] for k in ('template units','rectangles','point joins','line meets')):186308]:
            if len(clause)==1:
                b,j,k=locate(clause[0])
                rules.append(f'.corner {b} ⟨{j}, by decide⟩ ⟨{k}, by decide⟩')
            else:
                b,j,k=locate(clause[0])
                b2,i,t=locate(clause[1])
                assert b==b2 and i+1==j and k<t
                rules.append(f'.inversion {b} ⟨{i}, by decide⟩ ⟨{j}, by decide⟩ ⟨{t}, by decide⟩ ⟨{k}, by decide⟩')
        Path(sys.argv[5]).write_text('import CaseFourLocal\nnamespace CaseFour.CNF\n'
            +'def localRules : List ColRule := [\n  '+',\n  '.join(rules)+']\nend CaseFour.CNF\n')
