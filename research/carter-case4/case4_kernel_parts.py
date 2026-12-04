"""Emit Lean lookup tables and composable proof obligations from the annotated LRAT."""
import argparse
from contextlib import ExitStack
from pathlib import Path
import mmap
import struct

BASE = 193298
GROUP = 64
MODULE = 16384
HEADER = "module\n\npublic import {}\n\n@[expose] public section\nnamespace CaseFour.Packed\n"


def word(data, slot):
    return struct.unpack_from("<Q", data, 8 * slot)[0]


def pack(numbers, bits):
    total = 0
    for n in reversed(numbers):
        total = (total << bits) | n
    return total


def select(leaves, step):
    if len(leaves) == 1:
        return leaves[0][1]
    half = len(leaves) // 2
    lo = leaves[half][0] * step
    return f"(bif Nat.blt i {lo} then {select(leaves[:half],step)} else {select(leaves[half:],step)})"


def tables(dest, index, literals):
    last = len(index)//8 - 1
    tables = []
    for start in range(0, last+1, MODULE):
        m = start//MODULE
        name = f"CaseFourTable{m:03}"
        lines = [HEADER.format("CaseFourPacked")]
        groups = []
        for first in range(start, min(start+MODULE,last+1),GROUP):
            # Slot zero is a dummy. Real clause IDs start at one.
            bounds = [word(index, max(0,min(k-1,last))) for k in range(first,first+GROUP+1)]
            a,b = bounds[0],bounds[-1]
            vals = [x[0] for x in struct.iter_unpack("<H", literals[2*a:2*b])]
            offsets = [x-a for x in bounds]
            if offsets[-1] >= 65536 or any(v >= 32768 for v in vals):
                raise ValueError("clause block exceeds field width")
            fn = f"group{first//GROUP}"
            lines.append(f"def {fn} (i : Nat) := lookupGroup {pack(offsets,16):#x} {pack(vals,15):#x} (Nat.mod i {GROUP})\n")
            groups.append((first//GROUP, fn+" i"))
        lines.append(f"def table{m} (i : Nat) : Option BVS.Clause :=\n  {select(groups,GROUP)}\nend CaseFour.Packed\n")
        (dest/(name+".lean")).write_text("".join(lines))
        tables.append((m, f"table{m} i"))
    dispatch(dest, len(tables))
    print(f"{len(tables)} modules, {last} clause IDs")


def dispatch(dest, n):
    early = 16
    def module(name, imports, body):
        (dest/(name+".lean")).write_text("module\n"+"".join("public import "+s+"\n" for s in imports)+
            "\n@[expose] public section\nnamespace CaseFour.Packed\n"+body+"end CaseFour.Packed\n")
    def group(lo,hi):
        return [(m,f"table{m} i") for m in range(lo,hi)]
    module("CaseFourEarlyTable",[f"CaseFourTable{m:03}" for m in range(early)],
           f"def earlyLook (i : Nat) : Option BVS.Clause := {select(group(0,early),MODULE)}\n")
    module("CaseFourTable",["CaseFourEarlyTable"]+[f"CaseFourTable{m:03}" for m in range(early,n)],
           f"def look (i : Nat) : Option BVS.Clause := bif Nat.blt i {early*MODULE} then earlyLook i else {select(group(early,n),MODULE)}\n")


def fragment(dest, index, data, start, count, batch, early):
    last = BASE + len(index)//8 - 1
    if not BASE < start <= start+count-1 <= last or batch < 1:
        raise ValueError("invalid window")
    if early and start+count > 16*MODULE:
        raise ValueError("window exceeds early table")
    name = f"CaseFour{'Early' if early else ''}Part{start}_{start+count}"
    look = "earlyLook" if early else "look"
    dep = "CaseFourEarlyTable" if early else "CaseFourTable"
    lines = [f"module\npublic import {dep}\nnamespace CaseFour.Packed.Range{start}_{start+count}\n",
             "set_option maxRecDepth 200000\nset_option maxHeartbeats 0\n"]
    group = []
    for lo in range(start,start+count,batch):
        hi = min(lo+batch,start+count)
        blocks = []
        for i in range(lo,hi):
            a,b = (word(index,i-BASE-1),word(index,i-BASE))
            h = int.from_bytes(data[5*a:5*b],"little")
            blocks.append(f"hints {b-a} {h:#x}")
        lines.append(f"private noncomputable def trace{lo} := ["+",".join(blocks)+"]\n")
        lines.append(f"private theorem chain{lo} : BVS.ChainL {look} {lo} {hi} :=\n  BVS.chkUR_sound {look} trace{lo} {lo} (by decide +kernel)\n")
        group.append(f"chain{lo}")
    def compose(gs):
        if len(gs)==1:
            return gs[0]
        h = len(gs)//2
        return f"(BVS.ChainL.trans {compose(gs[:h])} {compose(gs[h:])})"
    lines.append(f"public theorem checked : BVS.ChainL {look} {start} {start+count} :=\n  {compose(group)}\n")
    if start+count == last+1:
        lines.append(f"public theorem terminal (a) (h : BVS.SatBelowL a look {start}) : False :=\n  finish checked (last := {last}) (by decide) (by decide +kernel) a h\n#print axioms terminal\n")
    lines.append(f"#print axioms checked\nend CaseFour.Packed.Range{start}_{start+count}\n")
    path=dest/(name+".lean")
    source="".join(lines)
    if not path.exists() or path.read_text()!=source:
        path.write_text(source)
    return name


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("index",type=Path)
    p.add_argument("dest",type=Path)
    sub = p.add_subparsers(dest="cmd",required=True)
    sub.add_parser("tables")
    sub.add_parser("dispatch")
    frag = sub.add_parser("part")
    frag.add_argument("start",type=int)
    frag.add_argument("count",type=int)
    frag.add_argument("--batch",type=int,default=16)
    frag.add_argument("--early",action="store_true")
    args=p.parse_args()
    args.dest.mkdir(exist_ok=True,parents=True)
    with ExitStack() as resources:
        def opened(name):
            f=resources.enter_context((args.index/name).open("rb"))
            return resources.enter_context(mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ))
        if args.cmd=="tables":
            tables(args.dest,opened("clauses.idx"),opened("clauses.bin"))
        elif args.cmd=="dispatch":
            dispatch(args.dest,(len(opened("clauses.idx"))//8-1)//MODULE+1)
        else:
            print(fragment(args.dest,opened("steps.idx"),opened("hints.bin"),args.start,args.count,args.batch,args.early))
