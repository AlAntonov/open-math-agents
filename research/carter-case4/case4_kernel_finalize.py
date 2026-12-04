"""Assemble completed root and LRAT modules, then audit the case-4 theorem."""
import argparse
from pathlib import Path
import os
import re
import subprocess
import time
from case4_kernel_assemble import assemble


def checked(dst, module):
    if re.fullmatch(r"CaseFourShard\d+",module):
        suffix=".checked"
    elif re.fullmatch(r"CaseFourRoots\d+",module):
        suffix=".batch-ok"
    else:
        suffix=".assembled"
    return (dst/(module+".olean")).is_file() and (dst/(module+suffix)).is_file()


def build(dst, runner, module):
    result=subprocess.run(["bash","-c",runner.read_text(),str(runner),"geometry",module],
                          stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    (dst/(module+".audit.log")).write_text(result.stdout)
    if result.returncode:
        raise RuntimeError(f"{module}: {result.stdout[-3000:]}")
    (dst/(module+".assembled")).touch()
    print(f"{module} checked",flush=True)
    return result.stdout


def finish(dst, manifest, watch):
    runner=Path(__file__).with_name("case4_kernel_build.sh").resolve()
    assemble(manifest,dst)
    groups=sorted(f.stem for f in dst.glob("CaseFourChain[0-9]*.lean"))
    roots=sorted(f.stem for f in dst.glob("CaseFourRoots[0-9]*.lean"))
    if len(roots)!=189:
        raise ValueError("expected the 189 generated root modules")
    while True:
        if not checked(dst,"CaseFourInitialRange") and all(checked(dst,m) for m in roots):
            build(dst,runner,"CaseFourInitialRange")
        for m in groups:
            if checked(dst,m):
                continue
            children=re.findall(r"^public import (CaseFourShard\d+)$",
                                (dst/(m+".lean")).read_text(),re.M)
            if children and all(checked(dst,c) for c in children):
                build(dst,runner,m)
        if all(checked(dst,m) for m in groups) and not checked(dst,"CaseFourFullChain"):
            build(dst,runner,"CaseFourFullChain")
        if checked(dst,"CaseFourFullChain") and checked(dst,"CaseFourInitialRange"):
            log=build(dst,runner,"CaseFourPattern21")
            audit=re.search(r"'CaseFour\.pattern21_excluded' depends on axioms: \[([^\]]*)\]",log)
            if not audit or not set(audit[1].split(", ")) <= {"propext","Classical.choice","Quot.sound"}:
                raise RuntimeError("final axiom audit missing or outside the allowed set")
            print(audit[0],flush=True)
            return
        if not watch:
            raise RuntimeError("kernel-checked root or LRAT modules are still outstanding")
        time.sleep(30)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--watch",action="store_true")
    a=p.parse_args()
    finish(Path(os.environ.get("CASE4_BUILD","/tmp/lts723-case4/kernelparts")),
           Path(os.environ.get("CASE4_MANIFEST","/tmp/lts723-case4/shards/parts.tsv")),a.watch)
