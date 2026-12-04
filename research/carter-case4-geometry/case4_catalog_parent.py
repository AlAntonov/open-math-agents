"""Build the merged Left to Solve reductions defining the Scales H1 target."""
import argparse
import os
from pathlib import Path
import re
import subprocess

PARENT="Erdos723.erdos_723.variants.leq_11.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1"
BLOB="51829ba2df11baead955d789f783c6f1e2c977c8"


def prepare(repo, dst, lean):
    memory="-M"+os.environ.get("CASE4_CATALOG_MB","12000")
    def git(*args):
        return subprocess.check_output(["git","-C",str(repo),*args])
    if git("rev-parse","HEAD:reductions/"+PARENT+".lean").decode().strip()!=BLOB:
        raise ValueError("the registered parent differs from the verified upstream blob")
    names=git("ls-files","reductions/*.lean").decode().splitlines()
    paths={"R_"+re.sub(r"[^a-zA-Z0-9_]","_",Path(p).stem):p for p in names}
    folder=dst/"OMAReductions"
    folder.mkdir(exist_ok=True,parents=True)
    fc=Path(os.environ.get("CASE4_FC","/tmp/lts-h1-lean/fc"))
    rel=Path("FormalConjectures/ErdosProblems/723.lean")
    local=dst/rel
    if not local.with_suffix(".olean").exists():
        local.parent.mkdir(exist_ok=True,parents=True)
        local.write_bytes((fc/rel).read_bytes())
        subprocess.run([lean,"-j","1",memory,"-o",str(rel.with_suffix(".olean")),str(rel)],
                       cwd=dst,check=True)
    built=set()
    def visit(name):
        if name in built:
            return
        data=git("show","HEAD:"+paths[name])
        for child in re.findall(rb"^import OMAReductions\.(\w+)",data,re.M):
            visit(child.decode())
        path=folder/(name+".lean")
        if not path.exists() or path.read_bytes()!=data:
            path.write_bytes(data)
        o=path.with_suffix(".olean")
        if not o.exists() or o.stat().st_mtime_ns<path.stat().st_mtime_ns:
            rel=path.relative_to(dst)
            subprocess.run([lean,"-j","1",memory,"-o",str(rel.with_suffix(".olean")),str(rel)],
                           cwd=dst,check=True)
        built.add(name)
    visit("R_"+PARENT.replace(".","_"))
    print(f"Built {len(built)} catalog reductions ending at {PARENT}")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("repo",type=Path)
    p.add_argument("dest",type=Path)
    p.add_argument("lean")
    a=p.parse_args()
    prepare(a.repo,a.dest,a.lean)
