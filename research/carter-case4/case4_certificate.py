"""Generate and verify a fresh proof for the published MathCheck case-4 CNF.

Supply the five executables by path. The CnC Lingeling binary must have
DRUPLIG proof logging enabled. Use a new output directory. The two final
checks start from the original formula.
"""

import argparse
import hashlib
from pathlib import Path
import shutil
import subprocess


CNF_SHA256 = '302bff9dc96c68be29a2ad10bff3518274cc9376e56c33bd3adc6a9e7f389d7c'


def run(args, directory, log, allowed=(0,)):
    with (directory / log).open('wb') as stream:
        result = subprocess.run(args, cwd=directory, stdout=stream, stderr=subprocess.STDOUT)
    if result.returncode not in allowed:
        raise RuntimeError(f'{args[0]} exited with {result.returncode}; see {directory / log}')


def verified(path):
    messages = path.read_bytes().replace(b'\r', b'\n').splitlines()
    return any(line.strip() in (b's VERIFIED', b's VERIFIED UNSATISFIABLE') for line in messages)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('cnf', 'out', 'lingeling', 'march', 'maplesat', 'drat_trim', 'lrat_trim'):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    cnf = args.cnf.resolve(strict=True)
    if hashlib.sha256(cnf.read_bytes()).hexdigest() != CNF_SHA256:
        parser.error('the input differs from the archived case-4 formula')
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    lg, march, maple, drat, lrat = [p.resolve(strict=True) for p in
        (args.lingeling, args.march, args.maplesat, args.drat_trim, args.lrat_trim)]
    run([lg, '-q', '-s', '-O5', cnf, '-o', 'simplified.cnf', '-t', 'pre.drat'],
        out, 'pre.log')
    run([march, 'simplified.cnf', '-n', '1925', '-o', 'search.cubes'], out, 'cube.log')
    run([maple, '-assumptions=search.cubes', 'simplified.cnf', '-verb=0', '-reduce-frac=10',
         '-print-bound=25', 'search.drat'], out, 'search.log', allowed=(20,))
    with (out / 'full.drat').open('wb') as full:
        for part in ('pre.drat', 'search.drat'):
            with (out / part).open('rb') as f:
                shutil.copyfileobj(f, full)
    run([drat, cnf, 'full.drat', '-L', 'case4.lrat'], out, 'drat.log')
    if not verified(out / 'drat.log'):
        raise RuntimeError('Missing DRAT verification verdict')
    run([lrat, cnf, 'case4.lrat'], out, 'lrat.log', allowed=(0, 20))
    if not verified(out / 'lrat.log'):
        raise RuntimeError('Missing LRAT verification verdict')
    print('Verified case-4 unsatisfiability from the archived CNF:', out / 'case4.lrat')


if __name__ == '__main__':
    main()
