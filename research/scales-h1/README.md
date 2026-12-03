# A Lean proof of Scales H1 for the order-10 plane problem

`ScalesH1.excluded` proves the registered Scales H1 statement for the 80-line partial incidence structure associated with Carter pattern 2.1 (mask `0x3da1087`). Its type is the catalogue proposition itself. The proof uses a finite search checked by the Lean kernel.

[Exact theorem](ScalesH1.lean) · [Composition of the rank proofs](ScalesRankConclusion.lean) · [Kernel audit](kernel-audit.txt)

## Argument

A hypothetical realization supplies coordinates for a clique in the graph of compatible partial configurations. The 470 rank certificates eliminate ranks from the 474 candidates, leaving 80, 215, 242 and 348. The checked endgame covers these four ranks and reduces them to sixteen matrices. Each matrix has a geometric contradiction. The proof includes all generated tables, search traces as Lean terms, and the geometric lemmas used to interpret them.

[Geometry and catalogue goal](ScalesCatalogueGeometry.lean) · [Endgame](ScalesFinalRanks.lean) · [Endpoint contradictions](ScalesEndpointExcluded.lean)

## Reproduce the proof

Use Linux with Git, Python 3 and Lean 4.33.1 on PATH. The verification compiles the modules sequentially. Individual rank checks can take minutes and the complete build can take many hours. The rank checker uses a Lean memory limit of 11,500 MB. The catalogue reduction builder uses 12,000 MB. Allow additional memory for the operating system.

Start from this directory. The commands below fetch the two upstream inputs at the revisions used for verification. The catalogue checkout supplies the definitions of the eight registered reductions leading to H1. The proof directory supplies all 917 local dependency modules plus the exact theorem wrapper.

```sh
git clone https://github.com/google-deepmind/formal-conjectures.git ../scales-formal-conjectures
git -C ../scales-formal-conjectures checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53
(cd ../scales-formal-conjectures && lake exe cache get && lake build FormalConjecturesUtil)
git clone --filter=blob:none --no-checkout https://github.com/lefttosolve2/open-math-agents.git ../scales-catalog
git -C ../scales-catalog sparse-checkout set reductions
git -C ../scales-catalog checkout c39483cf38c9c3f0aec840c77459a097ca32cb3e
python3 verify.py ../scales-formal-conjectures ../scales-catalog ../scales-output
```

The expected final axiom report lists `propext`, `Classical.choice`, and `Quot.sound`. The output directory must be empty at the start. The verifier derives the catalogue reductions from their Git blobs, then compiles the sources in dependency order.

This research package is independent of the Carter case-4 LRAT replay. The ordinary Left to Solve submission format requires a single file. Our single-file prototype measured 1,909,222 bytes against a 524,288-byte limit.

[Left to Solve catalogue target](https://lefttosolve.com/p/Erdos723.erdos_723.variants.leq_11.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1)
