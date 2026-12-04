"""Generate the checks that tie each base clause in the packed table to a geometric rule."""
import argparse
from pathlib import Path
from case4_encoding import reconstruct


def generate(initial, cnf, out, width, partial=False):
    clauses = [tuple(map(int,line.split()[:-1])) for line in cnf.read_bytes().splitlines()[1:]]
    if len(clauses) != 193298:
        raise ValueError("unexpected case-4 formula")
    sources = dict.fromkeys(range(1,186142))
    reconstruct(initial.read_text().splitlines(),clauses,sources)
    local_file = Path(__file__).with_name("CaseFourLocalRules.lean")
    local = [s.strip().rstrip(",]") for s in local_file.read_text(encoding="utf8").splitlines()
             if s.strip().startswith(".")]
    if len(local)!=167 or any(x is None for x in sources.values()):
        raise ValueError("missing originating rule")
    def source(i):
        if i <= 186141:
            rule,*args=sources[i]
            return f".geom (.{rule} {' '.join(map(str,args))})"
        if i <= 186308:
            return f".column ({local[i-186142]})"
        g,k = divmod(i-186309,466)
        return f".comparison {g+1} {k}"
    def compose(names):
        if len(names)==1:
            return names[0]
        h=len(names)//2
        return f"(RootRange.append {compose(names[:h])} {compose(names[h:])})"
    geometry = "FrameGeometry" if partial else "Plane"
    prefix = "Partial" if partial else ""
    check = "roots_of_check_frame" if partial else "roots_of_check"
    ns = "CaseFour.Packed.Partial" if partial else "CaseFour.Packed"
    def cert(lo,hi,name,proof):
        return (f"theorem {name} {{A}} (N : NormalForm A) (H : {geometry} A) : "
                f"RootRange (numericVal N) {lo} {hi} :=\n  {proof}\n")
    pre = f"namespace {ns}\nopen CNF\nset_option maxRecDepth 20000\nset_option maxHeartbeats 0\n"
    imports=[]
    all_ranges=[]
    for lo in range(1,len(clauses)+1,width):
        hi = min(lo+width,len(clauses)+1)
        mod = f"CaseFour{prefix}Roots{lo:06}"
        imports.append("import "+mod+"\n")
        entries=["import CaseFourRootRanges\n",pre]
        ranges=[]
        for i in range(lo,hi,16):
            end=min(hi,i+16)
            entries.append(f"private def rules{i} : List Source := ["+
                           ",".join(map(source,range(i,end)))+"]\n")
            entries.append("private "+cert(i,end,f"r{i}",
                f"{check} N H {i} rules{i} (by decide +kernel)"))
            ranges.append(f"(r{i} N H)")
        entries.append(cert(lo,hi,f"roots{lo}",compose(ranges)))
        entries.append(f"end {ns}\n")
        (out/(mod+".lean")).write_text("".join(entries),encoding="utf8")
        all_ranges.append(f"(roots{lo} N H)")
    main=imports+[pre,cert(1,len(clauses)+1,"initialRange",compose(all_ranges)),
                  f"#print axioms initialRange\nend {ns}\n"]
    (out/f"CaseFour{prefix}InitialRange.lean").write_text("".join(main),encoding="utf8")
    print(f"{len(imports)} modules for {len(clauses)} initial clauses")


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for k in ("initial","cnf","out"):
        p.add_argument(k,type=Path)
    p.add_argument("--width",type=int,default=1024)
    p.add_argument("--partial",action="store_true")
    a=p.parse_args()
    generate(a.initial,a.cnf,a.out,a.width,a.partial)
