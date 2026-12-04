"""Compose the checked ranges at their exact global IDs and emit the plane exclusion."""
import csv
import sys
from pathlib import Path
from case4_kernel_shard import compose, write
from case4_kernel_parts import BASE, MODULE


def assemble(manifest, dst):
    with manifest.open() as f:
        rows = list(csv.DictReader(f,delimiter="\t"))
    start = int(rows[0]["first_id"])
    stop = int(rows[-1]["end_exclusive"])
    if (start,stop)!=(BASE+1,2819312):
        raise ValueError("unexpected bounds")
    spans=[]
    for p,row in enumerate(rows):
        a,b=int(row["first_id"]),int(row["end_exclusive"])
        if a!=(spans[-1][1] if spans else start) or b<=a:
            raise ValueError("invalid LRAT boundary")
        spans.append((a,b))
    groups=[]
    for p in range(0,len(rows),24):
        q=min(len(rows),p+24)
        mod=f"CaseFourChain{p:03}"
        imports=["module\npublic import CaseFourChainLift\n"]
        refs=[]
        for s in range(p,q):
            imports.append(f"public import CaseFourShard{s:03}\n")
            ref=f"shard{s}"
            if spans[s][1]<=16*MODULE:
                ref=f"(liftEarly (by decide) (by decide) {ref})"
            refs.append(ref)
        proof=(f"namespace CaseFour.Packed\npublic theorem chainGroup{p} : "
               f"BVS.ChainL look {spans[p][0]} {spans[q-1][1]} :=\n  {compose(refs)}\nend CaseFour.Packed\n")
        write(dst/(mod+".lean"),"".join(imports)+proof)
        groups.append((mod,f"chainGroup{p}"))
    src=("module\n"+"".join(f"public import {m}\n" for m,_ in groups)+"namespace CaseFour.Packed\n"+
         f"public theorem fullChain : BVS.ChainL look {start} {stop} :=\n  {compose([v for _,v in groups])}\n"+
         f"public theorem refuted (a) (h : BVS.SatBelowL a look {start}) : False :=\n  "+
         f"finish fullChain (last := {stop-1}) (by decide) (by decide +kernel) a h\n"+
         "#print axioms refuted\nend CaseFour.Packed\n")
    write(dst/"CaseFourFullChain.lean",src)


if __name__=="__main__":
    assemble(Path(sys.argv[1]),Path(sys.argv[2]))
