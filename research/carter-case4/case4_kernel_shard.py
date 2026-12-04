"""Build the kernel lemmas for a physical LRAT shard and compose their boundaries."""
import argparse
import csv
import fcntl
import hashlib
import mmap
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from case4_kernel_parts import BASE, MODULE, fragment, word


def compose(refs):
    if len(refs)==1:
        return refs[0]
    mid=len(refs)//2
    return f"(BVS.ChainL.trans {compose(refs[:mid])} {compose(refs[mid:])})"


def compile_module(dst, name):
    lean = os.environ["CASE4_LEAN"]
    source = dst/(name+".lean")
    olean = dst/(name+".olean")
    stamp = dst/(name+".checked")
    if stamp.exists() and olean.exists() and stamp.stat().st_mtime_ns >= source.stat().st_mtime_ns:
        return
    subprocess.run([lean,"-j","1","-M"+os.environ.get("CASE4_PART_MB","3200"),"-s","262144",
                    "-o",olean.name,source.name],cwd=dst,check=True)
    stamp.touch()


def compile_leaf(dst, scratch, name):
    source = scratch/(name+".lean")
    obj = dst/(name+".olean")
    stamp = dst/(name+".checked")
    digest_path = dst/(name+".source-sha256")
    raw = source.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    if obj.is_file() and stamp.is_file():
        if digest_path.is_file() and digest_path.read_text().strip() == digest:
            return
        previous = dst/source.name
        if previous.is_file() and previous.read_bytes() == raw and stamp.stat().st_mtime_ns >= previous.stat().st_mtime_ns:
            digest_path.write_text(digest+"\n")
            return
    lean = os.environ["CASE4_LEAN"]
    subprocess.run([lean,"-j","1","-M"+os.environ.get("CASE4_PART_MB","3200"),"-s","262144",
                    "-o",str(obj),source.name],cwd=scratch,check=True)
    digest_path.write_text(digest+"\n")
    stamp.touch()


def write(path, content):
    if not path.exists() or path.read_text()!=content:
        path.write_text(content)


def build(args):
    dst=args.dest.resolve()
    with args.manifest.open() as mf:
        rows=list(csv.DictReader(mf,delimiter="\t"))
    first,last=int(rows[args.shard]["first_id"]),int(rows[args.shard]["end_exclusive"])
    if any(int(r["end_exclusive"])!=int(s["first_id"]) for r,s in zip(rows,rows[1:])):
        raise ValueError("noncontiguous shard manifest")
    early=last<=16*MODULE
    look="earlyLook" if early else "look"
    refs=[]
    imports=[]
    with (args.index/"steps.idx").open("rb") as ix, (args.index/"hints.bin").open("rb") as hx, \
         mmap.mmap(ix.fileno(),0,access=mmap.ACCESS_READ) as spans, \
         mmap.mmap(hx.fileno(),0,access=mmap.ACCESS_READ) as hs:
        lo=first
        while lo<last:
            hi=min(lo+args.steps,last)
            while hi>lo+1 and word(spans,hi-1-BASE)-word(spans,lo-1-BASE)>args.hints:
                hi=lo+(hi-lo)//2
            with TemporaryDirectory(prefix=".case4-leaf-",dir=dst) as temporary:
                scratch = Path(temporary)
                name=fragment(scratch,spans,hs,lo,hi-lo,args.batch,early)
                compile_leaf(dst,scratch,name)
            imports.append("public import "+name+"\n")
            refs.append(f"Range{lo}_{hi}.checked")
            lo=hi
    mod=f"CaseFourShard{args.shard:03}"
    source=("module\n"+"".join(imports)+"namespace CaseFour.Packed\n"+
            f"public theorem shard{args.shard} : BVS.ChainL {look} {first} {last} :=\n  {compose(refs)}\n"+
            f"#print axioms shard{args.shard}\nend CaseFour.Packed\n")
    write(dst/(mod+".lean"),source)
    compile_module(dst,mod)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for a in ("index","manifest","dest"):
        p.add_argument(a,type=Path)
    p.add_argument("shard",type=int)
    p.add_argument("--steps",type=int,default=256)
    p.add_argument("--hints",type=int,default=18000)
    p.add_argument("--batch",type=int,default=12)
    args=p.parse_args()
    if min(args.steps,args.hints,args.batch)<1:
        p.error("budgets must be positive")
    with (args.dest/f"shard-{args.shard:03}.lock").open("a") as lock:
        fcntl.flock(lock,fcntl.LOCK_EX)
        build(args)
