# Carter pattern 2.1 and Scales H1

## 4 December 2026 — complete LRAT proof of Carter case 4

Lean 4.33.1 checked all 473 parts of the case-4 LRAT certificate. The 2,626,013 additions derive the empty clause at ID 2,819,311. The complete certificate reconstructs to 809,297,874 bytes with SHA-256 `4200c93c233945d164d2bef766a6d6c7892396a20af61cc56bad2e6368779eff`.

The geometric reduction and this refutation together prove `CaseFour.pattern21_excluded` for projective planes of order ten with even support and `CaseFour.Scales.catalog_excluded` for the catalogue's 80-line Scales H1. Both final modules passed a fresh joint import. Each theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`. This closes the Carter pattern 2.1 subcase. The December 3 rank proof provides an independent proof of Scales H1.

[Proof, certificate and reproduction instructions](../carter-case4/README.md) · [Certificate manifest](../carter-case4/case4-parts.tsv) · [Kernel audit](../carter-case4/kernel-audit.txt)

## 3 December 2026 — complete Scales H1 proof

Lean 4.33.1 checked a proof of the catalogue's Scales H1 statement, which excludes the 80-line partial incidence structure for Carter pattern 2.1 (mask `0x3da1087`). The theorem `ScalesH1.excluded` has the exact catalogue type and takes no certificate hypothesis.

A hypothetical realization yields a clique. The kernel checked the 470 rank eliminations. Four of the original 474 ranks survive that step (80, 215, 242 and 348). The endgame covers sixteen endpoint matrices, and the geometric part of the proof excludes each one. The final axiom reports for `ScalesSearch.Orbit.catalog_from_search` and `ScalesH1.excluded` both list only `propext`, `Classical.choice`, and `Quot.sound`.

[Full proof, sources and rebuild instructions](https://github.com/AlAntonov/open-math-agents/tree/5c906eff04283895b9b745a9c6c47bd7b13054dd/research/scales-h1) · [Kernel audit](https://github.com/AlAntonov/open-math-agents/blob/5c906eff04283895b9b745a9c6c47bd7b13054dd/research/scales-h1/kernel-audit.txt)

This is the Scales subcase of the order-10 problem. The research package contains the full multi-file proof. The current single-file prototype exceeds the catalogue validator's 512 KiB limit.

## 2 December 2026 — geometric reduction to Carter's case-4 formula

A realization in an order-10 projective plane with even support gives a model of the case-4 formula. The 80-line partial incidence structure in Scales H1 also suffices. The construction orders interchangeable columns and chooses a representative under the 16 symmetry permutations. Lean checked all 193,298 input clauses for both constructions.

The Lean DIMACS export matches the published case-4 CNF byte for byte (SHA-256 `302bff9dc96c68be29a2ad10bff3518274cc9376e56c33bd3adc6a9e7f389d7c`). The declarations `CaseFour.pattern21_of_case4_refutation` and `CaseFour.Scales.h1_of_case4_refutation` assume that no valuation satisfies the initial case-4 clauses.

An independent DRAT-trim run verified the refutation. The complete Lean kernel replay is documented in the 4 December entry above.

[Geometric reduction and reproduction instructions](./README.md) · [Geometry audit](./kernel-audit.txt)
