# Carter case 4 and pattern 2.1

`CaseFourPattern21.lean` states the exclusion of Carter pattern 2.1 from a Mathlib projective plane of order ten with even support. The proof labels the eight four-secants and the remaining two-secants, orders interchangeable columns by their pivot, and chooses a representative among sixteen permutations. This produces one valuation for the geometric clauses and all symmetry-breaking clauses.

`CaseFourScalesExact.lean` states the stronger exclusion of the partial 80-line Scales incidence structure defined by the Left to Solve catalogue. Its proof counts the points covered by a pencil through each support point, then constructs the same labelled frame. Both theorems use the same LRAT refutation.

Lean 4.33.1 checked all 473 certificate parts and both final theorems. The two final modules were imported together in a fresh Lean invocation on 4 December 2026. Each axiom report lists only `propext`, `Classical.choice`, and `Quot.sound`.

[Full-plane theorem](CaseFourPattern21.lean) · [Scales H1 theorem](CaseFourScalesExact.lean) · [Kernel audit](kernel-audit.txt) · [Part manifest](case4-parts.tsv)

## Kernel check

Start in this directory on Linux with elan, Git, Python 3 and a C++17 compiler. The build generates the Lean sources in the work directory. The number of workers controls memory use. A worker checks one leaf at a time. The final modules were built sequentially with a 12,500 MB Lean memory limit. The verification used saved checkpoints across several sessions.

```sh
lake update
lake exe cache get
lake build BVS.Lrat.Chain
CASE4_GEOM_MB=12500 lake env python3 case4_rebuild.py /tmp/carter-check --jobs 2
```

To resume the certificate phase after preparation, pass `--stage proof` and the same work directory. Resume with the same sources, inputs and dependencies. Use a fresh work directory after changing any of them. Each leaf keeps its compiled proof and the digest of its generated source. The source can be regenerated from the indexed certificate with `case4_kernel_parts.py`.

The final command compiles `CaseFour.pattern21_excluded` and checks its axiom report. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Each leaf proves that its interval of learned clauses follows from earlier clauses. The file-level theorems compose at the exact clause IDs, and the last clause is empty. All external programs supply data or Lean source for checking.

For the catalogue theorem, start with the checked work directory, the Left to Solve repository at commit `c39483cf38c9c3f0aec840c77459a097ca32cb3e` and a built checkout of Google DeepMind formal-conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Set `LEAN_PATH` to include the latter checkout's built `FormalConjecturesForMathlib` and utility modules if using a separate Lake environment. The build script also adds the checkout's package and project library paths.

```sh
CASE4_GEOM_MB=12500 lake env python3 case4_rebuild.py /tmp/carter-check --stage scales \
  --catalog /path/to/open-math-agents --fc /path/to/formal-conjectures --jobs 2
```

The resulting axiom report is for `CaseFour.Scales.catalog_excluded` at the exact type of the merged reduction's `H1`.

## Certificate and provenance

The Lean DIMACS export has 11,159 variables and 193,298 clauses. The SHA-256 of the export is `302bff9dc96c68be29a2ad10bff3518274cc9376e56c33bd3adc6a9e7f389d7c`. The template and original formula come from the University of Waterloo MathCheck weight-16 project. [Starting cases](https://uwaterloo.ca/mathcheck/w16) and [published experiment](https://zenodo.org/records/3767062).

The directory `certificate/` contains 473 independently compressed pieces of a fresh refutation. `case4-parts.tsv` gives their uncompressed digests, byte offsets and half-open clause-ID intervals. Concatenation gives 809,297,874 bytes with SHA-256 `4200c93c233945d164d2bef766a6d6c7892396a20af61cc56bad2e6368779eff`. The refutation adds 2,626,013 clauses using 202,352,456 hints. The empty clause has ID 2,819,311. Deletions release storage in the binary certificate. Earlier logical consequences remain available in the Lean proof.

The kernel checks each reverse unit propagation step with `BVS.chkUR_sound`. The dependency is pinned in `lakefile.toml`. [Checker source](https://github.com/tejasvi/native-trust/blob/903d989f4b1057ab97c7ed5b7cd7bd78e4c3bc28/addons/bvs/BVS/Lrat/Chain.lean).
