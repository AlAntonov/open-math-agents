"""Link the partial-matrix proof to the common checked refutation and audit its axioms."""
import argparse
import os
from pathlib import Path
import re
import time

from case4_kernel_finalize import build


def finish(directory, chain_dir, watch):
    runner = Path(__file__).with_name("case4_kernel_build.sh").resolve()
    roots = sorted(directory.glob("CaseFourPartialRoots[0-9]*.lean"))
    if len(roots) != 189:
        raise ValueError("expected 189 partial-matrix root modules")
    while True:
        if all(p.with_suffix(".batch-ok").exists() and p.with_suffix(".olean").exists() for p in roots):
            if not (directory / "CaseFourPartialInitialRange.assembled").exists():
                build(directory, runner, "CaseFourPartialInitialRange")
            if (chain_dir / "CaseFourFullChain.assembled").exists():
                log = build(directory, runner, "CaseFourScalesExact")
                audit = re.search(r"'CaseFour\.Scales\.catalog_excluded' depends on axioms: \[([^\]]*)\]", log)
                if not audit or not set(audit[1].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}:
                    raise RuntimeError("missing or invalid final axiom audit")
                print(audit[0], flush=True)
                return
        if not watch:
            raise RuntimeError("the partial initial range or LRAT chain is outstanding")
        time.sleep(30)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("chain_dir", type=Path)
    parser.add_argument("--watch", action="store_true")
    args = parser.parse_args()
    finish(Path(os.environ["CASE4_BUILD"]), args.chain_dir, args.watch)
