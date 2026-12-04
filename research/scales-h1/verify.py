#!/usr/bin/env python3
"""Build the Scales H1 proof with Lean and audit the exact catalogue target."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys

FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
CATALOG = "c39483cf38c9c3f0aec840c77459a097ca32cb3e"
ROOT = Path(__file__).resolve().parent

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("formal_conjectures", type=Path)
    parser.add_argument("catalog", type=Path)
    parser.add_argument("build_dir", type=Path)
    args = parser.parse_args()
    formal, catalog, build = (p.resolve() for p in (args.formal_conjectures, args.catalog, args.build_dir))
    for repo, expected in ((formal, FORMAL), (catalog, CATALOG)):
        actual = subprocess.check_output(["git", "-C", repo, "rev-parse", "HEAD"], text=True).strip()
        if actual != expected:
            parser.error(f"{repo} must be at {expected}")
    if build.exists() and any(build.iterdir()):
        parser.error("Choose an empty output directory for a fresh build")
    build.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(ROOT / "lean-toolchain", build / "lean-toolchain")
    lean = shutil.which("lean")
    if not lean or "version 4.33.1," not in subprocess.check_output([lean, "--version"], cwd=ROOT, text=True):
        parser.error("Lean 4.33.1 is required")
    libraries = sorted(formal.glob(".lake/packages/*/.lake/build/lib/lean"))
    libraries.append(formal / ".lake/build/lib/lean")
    env = dict(os.environ, CASE4_FC=str(formal), LEAN_PATH=os.pathsep.join(map(str, [build, *libraries])))
    subprocess.run([sys.executable, ROOT / "case4_catalog_parent.py", catalog, build, lean], env=env, cwd=ROOT, check=True)
    for name in (ROOT / "modules.txt").read_text().splitlines():
        print(f"Checking {name}", flush=True)
        subprocess.run([lean, "-j", "1", "-M11500", "-o", build / (name + ".olean"), name + ".lean"], cwd=ROOT, env=env, check=True)
    audit = subprocess.check_output([lean, "-j", "1", "-M11500", "-o", build / "ScalesH1.olean", "ScalesH1.lean"], cwd=ROOT, env=env, text=True)
    print(audit, end="")
    expected = "'ScalesH1.excluded' depends on axioms: [propext, Classical.choice, Quot.sound]"
    if expected not in audit.splitlines():
        raise SystemExit("Unexpected axiom report for ScalesH1.excluded")

if __name__ == "__main__":
    main()
