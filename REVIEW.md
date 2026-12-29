# Final review record

**v1.1.0 · 29 December 2026**

The [main manuscript](paper/main.pdf) replaces the terminal estimates and their proof together. Section 5 incorporates the reviewed [least-weight insert](paper/depth-two.tex) after equation (7). Section 6 treats simultaneous multiplicities of Eulerian roots. The software also includes a formalization of interpolation on the finite logarithm.

## Scope of the proof export

All 13 selected theorems appear with their exact hypotheses in the [signature log](verification/statements.txt). [The independent log](verification/independent.log) records the checks of the combined export.

| Reading location | Exported content | Lean source |
|---|---|---|
| Main, Theorem 1 and §2 | Basic and corrected Bernoulli bounds, least offset | [GridFactors](lean/GridFactors.lean) and [Strengthened](lean/Strengthened.lean) |
| Main, Theorem 1 and §2 | Euler bound, least offset and generating function convention | [EulerGrid](lean/EulerGrid.lean) and [MomentIdentity](lean/MomentIdentity.lean) |
| Main, §5 after (7) | Least odd weight with nonzero sum and full correction | [DepthTwoGrid](lean/DepthTwoGrid.lean) |
| Main, Theorem 6 | Simultaneous and uniform multiplicity inequalities for the classical $A_{w+1}$ | [Simultaneous](lean/Simultaneous.lean) |
| Supplemental Lean results | Unique line, exact vertical degree, normalization, boundary coefficients, two symmetries, horizontal degree and ranks over the base field and extensions | [TerminalTheorem](lean/TerminalTheorem.lean) and [Appell](lean/Appell.lean) |

The total-degree conclusion follows from the total-degree bound and the horizontal coefficient of degree $p-5$. Rank after extending the coefficient field uses the original nodes in the prime field. The [proof guide](PROOF.md) explains the change of coordinates.

**Also checked locally.** The [native replay](verification/native.log) covers the entire integrated development. It includes the original general-run inequalities in Theorem 2, Corollary 3, the alternating sum and periodic Euler bounds, and the depth-two congruence from [MainBounds](lean/MainBounds.lean). The congruence also enters the new export as a dependency. These earlier statements do not occupy separate slots in the list of 13.

**Deductions on paper.** The paper uses Adams and Kummer to treat arbitrary intervals and gives a separate observation on generalized Bernoulli numbers. Stronger nonterminal bounds and further endpoint refinements from the exploratory draft have been left out of this edition.

## Integrity and repeatability

The four v1.0.0 modules and the 35 Appell modules share two files. With the extra depth-two theorem the union has $4+35-2+1=38$ proof modules. The [unified audit](lean/AxiomAudit.lean) is an additional file. It checks the three permitted axioms, rejects unsafe or partial declarations and requires 32 named theorems. It verifies the counts of all local declarations and theorem-kind constants, which include compiler-generated entries.

The [comparison log](verification/comparison.log) records byte comparisons against both source packages and the independent review. The first line identifies the original repository commit. The [three hashes](verification/exports.sha256) refer to uncompressed JSONL. They identify the reviewed 12 statements, the single depth-two result, and the combined 13 statements. Only the combined export is bundled in the ZIP. The [comparison script](scripts/compare.sh) recreates the two smaller exports during the independent build. Separate integrated builds produced identical combined proof bytes.

Local checks used the existing prebuilt Mathlib dependencies. The scripts verified the Mathlib commit. The counts reported by Lean4Lean and Nanoda reflect the dependencies counted by each implementation. Neither count is the number of new mathematical results. The archived logs refer to local runs. The local verification is independent of hosted CI.

## Publication status

[Version 1.1.0](https://doi.org/10.5281/zenodo.25763045) retains the exponent $1/2$. This release makes no priority claim for the supplementary interpolation results.
