"""Build the Kourovka 20.51 upper-half theorem using the pinned Lean environment."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess


HERE = Path(__file__).resolve().parent
RECEIPT = json.loads((HERE / "UpperHalfAnalytic.check.json").read_text(encoding="utf-8"))
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
IMPORT = re.compile(r"(?:(?:public|private|meta)\s+)*import\s+([\w.]+)")
COMPAT_MODULE = "MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiEinEulerTailAsymptotic"


def imports(source):
    """Read Lean's import header, skipping nested block comments and line comments."""
    pos = 0
    while pos < len(source):
        if source.startswith("/-", pos):
            depth = 1
            for mark in re.finditer(r"/-|-/", source[pos + 2:]):
                depth += 1 if mark.group() == "/-" else -1
                if not depth:
                    pos += 2 + mark.end()
                    break
            else:
                raise ValueError("unterminated Lean comment")
        elif source.startswith("--", pos):
            pos = source.find("\n", pos) + 1 or len(source)
        elif source[pos].isspace():
            pos += 1
        else:
            end = source.find("\n", pos)
            line = source[pos:end if end != -1 else len(source)]
            match = IMPORT.match(line)
            if match:
                yield match.group(1)
            elif line.strip() not in {"module", "prelude"}:
                break
            pos = end + 1 if end != -1 else len(source)


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("goldbach", type=Path)
    args.add_argument("architect", type=Path)
    args.add_argument("build", type=Path)
    cfg = args.parse_args()
    roots = [HERE, cfg.goldbach.resolve(), cfg.architect.resolve()]
    build = cfg.build.resolve()
    build.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(build), env.get("LEAN_PATH", "")])
    version = subprocess.check_output(["lean", "--version"], text=True, env=env)
    if f"version {RECEIPT['lean']}," not in version:
        raise SystemExit(f"Unexpected compiler: {version.strip()}")
    projects = {row["file"]: row for row in RECEIPT["files"]}
    for filename, row in projects.items():
        if hashlib.sha256((HERE / filename).read_bytes()).hexdigest() != row["sha256"]:
            raise SystemExit(f"Source hash mismatch: {filename}")
    checked = set()

    def compile_module(name):
        if name in checked:
            return
        rel = Path(*name.split(".")).with_suffix(".lean")
        root = next((root for root in roots if (root / rel).is_file()), None)
        if root is None:
            return  # Imported from Lean itself or the enclosing mathlib environment.
        source = (root / rel).read_text(encoding="utf-8")
        for dep in imports(source):
            compile_module(dep)
        target = build / rel.with_suffix(".olean")
        if root != HERE and target.is_file():
            checked.add(name)
            return
        if name == COMPAT_MODULE:
            old = "(by norm_num) le_rfl hpos)"
            if source.count(old) != 1:
                raise SystemExit("Unexpected upstream revision for compatibility patch")
            root = build / "compat-source"
            (root / rel).parent.mkdir(parents=True, exist_ok=True)
            (root / rel).write_text(source.replace(old, "(by norm_num) (by norm_num) hpos)"), encoding="utf-8")
        target.parent.mkdir(parents=True, exist_ok=True)
        job = subprocess.run(
            ["lean", f"--root={root}", "-o", str(target), str(root / rel)],
            env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, encoding="utf-8",
        )
        if job.returncode:
            raise SystemExit(job.stdout)
        if root == HERE:
            audits = dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]+)\]", job.stdout))
            for theorem in projects[rel.name]["theorems"]:
                if theorem not in audits or set(map(str.strip, audits[theorem].split(","))) - ALLOWED:
                    raise SystemExit(f"Axiom audit failed: {theorem}\n{job.stdout}")
        print(f"checked {name}", flush=True)
        checked.add(name)

    compile_module("UpperHalfAlmostAll")
    print("Verified Kourovka2051.almost_all_prime_eight")


if __name__ == "__main__":
    main()
