"""Rebuild the Carter case-4 geometric reduction and kernel refutation on Linux."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

from case4_bundle import run as bundle
from case4_certificate import CNF_SHA256
from case4_kernel_finalize import finish
from case4_kernel_roots import generate
from case4_scales_finalize import finish as finish_scales


SOURCE = Path(__file__).resolve().parent
CATALOG_PARENT = "CaseFourScalesTarget"
RESEARCH = ("CaseFourExport", "CaseFourPatternBridge")


def dependencies(top):
    order = []
    seen = set()

    def visit(module):
        if module in seen:
            return
        seen.add(module)
        target = SOURCE / (module + ".lean")
        if not target.is_file():
            return
        for name in re.findall(r"^(?:public )?import (\w+)$", target.read_text(encoding="utf8"), re.M):
            visit(name)
        order.append(module)

    for module in top:
        visit(module)
    return order


def rebuild(args):
    dst = args.work.resolve()
    dst.mkdir(parents=True, exist_ok=True)
    index, proofs = (dst / name for name in ("index", "modules"))
    proofs.mkdir(exist_ok=True)
    manifest = SOURCE / "case4-parts.tsv"
    lean = shutil.which("lean")
    if not lean:
        raise RuntimeError("run inside lake env with Lean 4.33.1 on PATH")
    if "version 4.33.1," not in subprocess.check_output([lean, "--version"], text=True):
        raise RuntimeError("Lean 4.33.1 is required")
    os.environ.update(CASE4_LEAN=lean, CASE4_BUILD=str(proofs), CASE4_INDEX=str(index),
                      CASE4_MANIFEST=str(manifest), CASE4_BVS=str(proofs), CASE4_GEOMETRY_PATH=str(proofs))
    # The lake environment provides Mathlib and BVS. Resolve its relative paths before changing cwd.
    inherited = os.environ.get("LEAN_PATH", "").split(os.pathsep)
    os.environ["LEAN_PATH"] = os.pathsep.join([str(proofs), *(str(Path(p).resolve()) for p in inherited if p)])
    os.environ["CASE4_FC"] = str(args.fc.resolve() if args.fc else SOURCE)
    runner = SOURCE / "case4_kernel_build.sh"

    def build(*arguments):
        subprocess.run(["bash", str(runner), *arguments], check=True)

    def batch(kind, count):
        subprocess.run([sys.executable, str(SOURCE / "case4_kernel_batch.py"), kind,
                        "0", str(count), "--jobs", str(args.jobs)], check=True)

    if args.stage in ("all", "prepare"):
        build("geometry", *dependencies(["CaseFourExport"]))
        cnf = dst / "case4.cnf"
        subprocess.run([lean, "--run", "CaseFourExport.lean", str(cnf)], cwd=proofs, check=True)
        if hashlib.sha256(cnf.read_bytes()).hexdigest() != CNF_SHA256:
            raise ValueError("the Lean export differs from published Carter case 4")
        subprocess.run(["c++", "-O3", "-std=c++17", str(SOURCE / "case4_annotate.cpp"),
                        "-o", str(dst / "annotate")], check=True)
        with subprocess.Popen([str(dst / "annotate"), str(cnf), "/dev/stdin", str(index)],
                              stdin=subprocess.PIPE) as process:
            with process.stdin:
                bundle("stream", manifest, dst, SOURCE / "certificate", process.stdin)
            if process.wait():
                raise RuntimeError("case-4 annotation failed")
        build("tables")
        build("geometry", *dependencies(["CaseFourPatternBridge"]))
        generate(SOURCE / "initial/case4", cnf, proofs, 1024)
    if args.stage in ("all", "proof"):
        batch("roots", 189)
        batch("shards", 473)
        finish(proofs, manifest, False)
    if args.stage == "scales" or args.stage == "all" and args.catalog:
        if not (args.catalog and args.fc):
            raise ValueError("Scales needs both --catalog and --fc")
        build("parent", str(args.catalog.resolve()))
        build("geometry", *dependencies([CATALOG_PARENT]))
        generate(SOURCE / "initial/case4", dst / "case4.cnf", proofs, 1024, partial=True)
        batch("partial-roots", 189)
        finish_scales(proofs, proofs, False)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("--stage", choices=["prepare", "proof", "scales", "all"], default="all")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--catalog", type=Path)
    parser.add_argument("--fc", type=Path)
    options = parser.parse_args()
    if options.jobs < 1:
        parser.error("--jobs must be positive")
    rebuild(options)
