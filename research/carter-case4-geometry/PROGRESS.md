# Carter pattern 2.1 and Scales H1

## 3 December 2026 — complete Scales H1 proof

Lean 4.33.1 checked a proof of the catalogue's Scales H1 statement, which excludes the 80-line partial incidence structure for Carter pattern 2.1 (mask `0x3da1087`). The theorem `ScalesH1.excluded` has the exact catalogue type and takes no certificate hypothesis.

A hypothetical realization yields a clique. The kernel checked the 470 rank eliminations. Four of the original 474 ranks survive that step (80, 215, 242 and 348). The endgame covers sixteen endpoint matrices, and the geometric part of the proof excludes each one. The final axiom reports for `ScalesSearch.Orbit.catalog_from_search` and `ScalesH1.excluded` both list only `propext`, `Classical.choice`, and `Quot.sound`.

[Full proof, sources and rebuild instructions](https://github.com/AlAntonov/open-math-agents/tree/5c906eff04283895b9b745a9c6c47bd7b13054dd/research/scales-h1) · [Kernel audit](https://github.com/AlAntonov/open-math-agents/blob/5c906eff04283895b9b745a9c6c47bd7b13054dd/research/scales-h1/kernel-audit.txt)

This is the Scales subcase of the order-10 problem. The research package contains the full multi-file proof. The current single-file prototype exceeds the catalogue validator's 512 KiB limit.

## 2 December 2026 — geometric reduction to Carter's case-4 formula

A realization in an order-10 projective plane with even support gives a model of the case-4 formula. The 80-line partial incidence structure in Scales H1 also suffices. The construction orders interchangeable columns and chooses a representative under the 16 symmetry permutations. Lean checked all 193,298 input clauses for both constructions.

The Lean DIMACS export matches the published case-4 CNF byte for byte (SHA-256 `302bff9dc96c68be29a2ad10bff3518274cc9376e56c33bd3adc6a9e7f389d7c`). The declarations `CaseFour.pattern21_of_case4_refutation` and `CaseFour.Scales.h1_of_case4_refutation` assume that no valuation satisfies the initial case-4 clauses.

An independent DRAT-trim run verified the refutation. Kernel replay of the 473-part LRAT certificate continues as a separate computation.

[Geometric reduction and reproduction instructions](./README.md) · [Geometry audit](./kernel-audit.txt)
