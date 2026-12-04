"""Run bounded independent Lean builds, retaining logs and completed artifacts."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import sys
import time


def run(task):
    tag,*argv=task
    src=Path(__file__).resolve().parent
    log=build/(tag+".log")
    stamp=build/(tag+".batch-ok")
    if stamp.exists() and (build/(tag+".olean")).exists():
        return
    t=time.monotonic()
    runner=src/"case4_kernel_build.sh"
    with log.open("w") as f:
        # A build can outlive edits to the checkout. Give Bash a stable copy
        # of the script body while preserving its original source directory.
        result=subprocess.run(["bash","-c",runner.read_text(),str(runner),*argv],stdout=f,stderr=subprocess.STDOUT)
    if result.returncode:
        print(f"{tag} failed: {log.read_text()[-1200:]}",flush=True)
        raise RuntimeError(tag)
    stamp.touch()
    print(f"{tag} checked in {time.monotonic()-t:.1f}s",flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("kind",choices=["roots","partial-roots","shards"])
    p.add_argument("first",type=int)
    p.add_argument("stop",type=int)
    p.add_argument("--jobs",type=int,default=2)
    args=p.parse_args()
    build=Path(os.environ.get("CASE4_BUILD","/tmp/lts723-case4/kernelparts"))
    if args.kind in ("roots","partial-roots"):
        name="CaseFourPartialRoots" if args.kind=="partial-roots" else "CaseFourRoots"
        files=sorted(build.glob(name+"[0-9]*.lean"))
        tasks=[(f.stem,"geometry",f.stem) for f in files[args.first:args.stop]]
    else:
        tasks=[(f"CaseFourShard{i:03}","shard",str(i)) for i in range(args.first,args.stop)]
    # Keep only 'jobs' processes in flight, so an error cannot enqueue the rest of a build.
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        it=iter(tasks)
        active={pool.submit(run,t) for _,t in zip(range(args.jobs),it)}
        from concurrent.futures import wait, FIRST_COMPLETED
        while active:
            done,active=wait(active,return_when=FIRST_COMPLETED)
            for f in done:
                f.result()
            for _,task in zip(done,it):
                active.add(pool.submit(run,task))
