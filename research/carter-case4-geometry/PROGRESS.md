# Carter pattern 2.1 — research note

DONE: We have formalized the geometric reduction for Carter pattern 2.1 (Scales, mask 0x3da1087). A realization in an order-10 projective plane with even support gives a model of the case-4 formula. The 80-line partial incidence structure in the catalogue's Scales H1 also suffices. The construction orders interchangeable columns and chooses a representative under the 16 symmetry permutations. Lean checked all 193,298 input clauses for both constructions.

The Lean DIMACS export matches the published case-4 CNF byte for byte (SHA-256 302bff9dc96c68be29a2ad10bff3518274cc9376e56c33bd3adc6a9e7f389d7c). The local declarations CaseFour.pattern21_of_case4_refutation and CaseFour.Scales.h1_of_case4_refutation take one certificate hypothesis: no valuation satisfies the initial case-4 clauses. Their axiom reports list only propext, Classical.choice and Quot.sound.

An independent DRAT-trim run verified the refutation. The full LRAT certificate has 473 parts. Kernel replay of the whole certificate remains outstanding. The unconditional exclusion is still open in our development.

[Lean source and reproduction instructions](./README.md) · [Lean kernel audit](./kernel-audit.txt)
