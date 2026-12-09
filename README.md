# Harmonic balls in Liouville quantum gravity

[![CI](https://github.com/nitromannitol/Harmonic-Balls-LQG/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Harmonic-Balls-LQG/actions/workflows/build.yml)
[![Comparator audit](https://github.com/nitromannitol/Harmonic-Balls-LQG/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Harmonic-Balls-LQG/actions/workflows/comparator.yml)

A Lean 4 formalization of the paper

> Ahmed Bou-Rabee and Ewain Gwynne, [*Harmonic balls in Liouville quantum gravity*](https://arxiv.org/abs/2208.11795),
> Proceedings of the London Mathematical Society (2025), [doi:10.1112/plms.70018](https://doi.org/10.1112/plms.70018).

The quantum-area average on a harmonic ball of a function harmonic near its closure equals the value at its centre.
The paper proves [existence and uniqueness](HarmonicBalls/FirstPass/Phase2/DerivedInputs43.lean) at every centre and shows that the [complementary boundaries](HarmonicBalls/FirstPass/Phase2/WeylExponentOfDG20.lean) are Jordan curves.
It also proves that [containment in an open set](HarmonicBalls/FirstPass/Phase2/DerivedInputs43.lean) is determined by the field there.
Lean proves all three results under the hypotheses of the paper.

## The paper

A whole-plane Gaussian free field is a random generalized function on the plane.
The quantum area measure is the limit of renormalized exponentials of its circle averages with parameter $0<γ<2$.
The same field also defines a distance, the Liouville quantum gravity metric.

A harmonic ball of mass $t$ centred at $z$ is a domain $Λ$ of quantum area $t$.
For every harmonic function $f$ on a neighbourhood of its closure, it satisfies
$\int_Λ f\,dμ_h=t f(z)$. The paper also tests this identity against Green potentials of charges outside the ball.

- **Theorem 1.1.** Almost surely, at every centre there is a unique growing family of bounded, connected harmonic balls.
  Each equals the interior of its closure and has boundary of zero quantum area. The balls vary continuously in Hausdorff distance and shrink to the centre.
- **Theorem 1.2.** For Lebesgue-almost every mass, the ball centred at zero is neither a Lipschitz domain nor a ball for the random metric.
  A Lipschitz domain has boundary locally given by the graph of a Lipschitz function. For every positive mass, each complementary component of the closed ball has a simple closed curve as boundary.
- **Proposition 1.3.** Fix the centre, mass and a deterministic open set. The restriction of the field to that set determines, up to an event of probability zero, whether it contains the closed ball.

## The main theorems in Lean

| Paper | Lean declaration | Source |
| --- | --- | --- |
| 1.1 | `HarmonicBalls.firstPass_1_1_derivedInputs43` | [DerivedInputs43.lean](HarmonicBalls/FirstPass/Phase2/DerivedInputs43.lean) |
| 1.2 | `HarmonicBalls.firstPass_1_2_forallXi_derived` | [WeylExponentOfDG20.lean](HarmonicBalls/FirstPass/Phase2/WeylExponentOfDG20.lean) |
| 1.3 | `HarmonicBalls.Closure.closure_1_3_derivedInputs43` | [DerivedInputs43.lean](HarmonicBalls/FirstPass/Phase2/DerivedInputs43.lean) |

The [statements](HarmonicBalls/Draft/Section1.lean) quantify over the field and its quantum area measure.
Theorem 1.2 compares the harmonic ball with metric balls for every Liouville quantum gravity metric of the field.

## All numbered results

The *cluster* is the region where the least supersolution of the paper’s obstacle problem lies above the obstacle.
Their difference is the *odometer*. The regularized cluster is the interior of the cluster’s closure.
The names below are relative to the `HarmonicBalls` namespace. Each link opens the module containing the declaration.

| Paper | Lean declaration | Content |
| --- | --- | --- |
| 1.1 | [`firstPass_1_1_derivedInputs43`](HarmonicBalls/FirstPass/Phase2/DerivedInputs43.lean) | Existence and uniqueness of the growing family at every centre. |
| 1.2 | [`firstPass_1_2_forallXi_derived`](HarmonicBalls/FirstPass/Phase2/WeylExponentOfDG20.lean) | For almost every mass the ball at zero is neither Lipschitz nor a metric ball. Complementary boundaries are Jordan curves. |
| 1.3 | [`Closure.closure_1_3_derivedInputs43`](HarmonicBalls/FirstPass/Phase2/DerivedInputs43.lean) | Containment of a closed ball in an open set is determined by the field there. |
| 2.1 | [`lqgMeasureFact_holds`](HarmonicBalls/Proofs/GFF/Section2Facts.lean) | Existence and locality of the nonatomic area measure, Weyl scaling along all radii and affine covariance. |
| 2.2 | [`lqgMetricFact_holds`](HarmonicBalls/Proofs/GFF/Section2Facts.lean) | Metric existence, uniqueness up to scale, the four field axioms and the Weyl exponent. |
| 2.3 | [`Closure.closure_2_3`](HarmonicBalls/FirstPass/Closure.lean) | The Green function of a disk, its Laplacian, boundary values and regularity. |
| 2.4 | [`liouvilleVolumeGrowthStmt_of_ballMass_derivedInputs44`](HarmonicBalls/FirstPass/Phase2/DerivedInputs44.lean) | Uniform power bounds on the quantum mass of small disks and annuli. |
| 2.5 | [`greenPotentialLiouvilleHolderStmt_holds_and_clock_exists`](HarmonicBalls/Proofs/Potential/LQGClockInsertedEveryStart.lean) | Hölder continuity of Green potentials and expected exit times, with clocks from every start. |
| 2.6 | [`reflectedLBMHeatKernelStmt_holds`](HarmonicBalls/Proofs/Potential/ReflectedLBMHeatKernelProved.lean) | Reflected Liouville Brownian motion in a square has a continuous, strictly positive heat kernel. |
| 3.1 | [`Closure.closure_3_1_derivedInputs43`](HarmonicBalls/FirstPass/Phase2/DerivedInputs43.lean) | The least supersolution is finite, continuous and belongs to the obstacle class. |
| 3.2 | [`Closure.closure_3_2_derivedInputs43`](HarmonicBalls/FirstPass/Phase2/DerivedInputs43.lean) | The cluster is open and connected. Its boundary carries the residual Laplacian. |
| 3.3 | [`Closure.closure_3_3_derivedInputs43`](HarmonicBalls/FirstPass/Phase2/DerivedInputs43.lean) | Clusters increase with mass. |
| 3.4 | [`Closure.closure_3_4_derivedInputs43`](HarmonicBalls/FirstPass/Phase2/DerivedInputs43.lean) | Mass is conserved when the cluster stays inside the disk and its boundary has zero mass. |
| 3.5 | [`Closure.closure_3_5_derivedInputs43`](HarmonicBalls/FirstPass/Phase2/DerivedInputs43.lean) | Clusters agree across enclosing disks. |
| 4.1 | [`Closure.closure_4_1_derivedInputs43`](HarmonicBalls/FirstPass/Phase2/DerivedInputs43.lean) | The cluster contains a neighbourhood of its centre and eventually reaches prescribed interior disks. |
| 4.2 | [`Closure.closure_4_2_derivedInputs43`](HarmonicBalls/FirstPass/Phase2/DerivedInputs43.lean) | Uniform spatial Hölder continuity of the least supersolution. |
| 4.3 | [`Closure.closure_4_3_derivedInputs43`](HarmonicBalls/FirstPass/Phase2/DerivedInputs43.lean) | An interior cluster with zero boundary mass satisfies the subharmonic mean-value inequality. |
| 5.1 | [`Closure.closure_5_1_derivedInputs43`](HarmonicBalls/FirstPass/Phase2/DerivedInputs43.lean) | At small times clusters centred in the half disk stay inside the unit disk. |
| 5.2 | [`Closure.closure_5_2_derivedInputs43`](HarmonicBalls/FirstPass/Phase2/DerivedInputs43.lean) | Clusters shrink to their centre at time zero and grow continuously from the right. |
| 5.3 | [`Closure.closure_5_3_derivedInputs43`](HarmonicBalls/FirstPass/Phase2/DerivedInputs43.lean) | Interior clusters have zero boundary mass. |
| 5.4 | [`Closure.closure_5_4_derivedInputs43`](HarmonicBalls/FirstPass/Phase2/DerivedInputs43.lean) | Regularizing small clusters gives harmonic balls. |
| 5.5 | [`Closure.closure_5_5_derivedInputs43`](HarmonicBalls/FirstPass/Phase2/DerivedInputs43.lean) | Existence of a global family of subharmonic balls. |
| 5.6 | [`Closure.closure_5_6_derivedInputs43`](HarmonicBalls/FirstPass/Phase2/DerivedInputs43.lean) | Uniqueness of the family of harmonic balls. |
| 5.7 | [`Closure.closure_5_7_derivedInputs43`](HarmonicBalls/FirstPass/Phase2/DerivedInputs43.lean) | The cluster family obeys the scaling law of quantum area. |
| 5.8 | [`Closure.closure_5_8_derivedInputs43`](HarmonicBalls/FirstPass/Phase2/DerivedInputs43.lean) | Global and local constructions agree inside a bounded open set. |
| 6.1 | [`Closure.closure_6_1_derivedInputs43`](HarmonicBalls/FirstPass/Phase2/DerivedInputs43.lean) | A crossing of a suitable annulus costs a positive fraction of its quantum mass. |
| 6.2 | [`Closure.closure_6_2_derivedInputs43`](HarmonicBalls/FirstPass/Phase2/DerivedInputs43.lean) | The annular crossing estimate holds for individual cluster components. |
| 6.3 | [`Closure.closure_6_3_derivedInputs43`](HarmonicBalls/FirstPass/Phase2/DerivedInputs43.lean) | Suitable annuli occur at many scales. |
| 6.4 | [`Closure.closure_6_4_derivedInputs43`](HarmonicBalls/FirstPass/Phase2/DerivedInputs43.lean) | Away from the insertion, a single annulus satisfies the hitting estimate with high probability. |
| 6.5 | [`Section6.annulusIterationStmt_proved`](HarmonicBalls/Proofs/Sec6/AnnulusLawTransfer.lean) | Iteration of events on separated annuli gives a lower bound on their frequency. |
| 6.6 | [`Closure.closure_6_6_derivedInputs43`](HarmonicBalls/FirstPass/Phase2/DerivedInputs43.lean) | Many scales satisfy the stronger mass and hitting estimates. |
| 6.7 | [`Closure.closure_6_7_derivedInputs43`](HarmonicBalls/FirstPass/Phase2/DerivedInputs43.lean) | A single annulus satisfies the stronger estimates with high probability. |
| 6.8 | [`Closure.closure_6_8_derivedInputs43`](HarmonicBalls/FirstPass/Phase2/DerivedInputs43.lean) | The odometer bounds cluster mass in the middle of an annulus. |
| 6.9 | [`Closure.closure_6_9_derivedInputs43`](HarmonicBalls/FirstPass/Phase2/DerivedInputs43.lean) | Brownian exit probabilities control the odometer inside the cluster. |
| 6.10 | [`Closure.closure_6_10_derivedInputs43`](HarmonicBalls/FirstPass/Phase2/DerivedInputs43.lean) | A Green potential bounds the odometer away from its pole. |
| 6.11 | [`Closure.closure_6_11_derivedInputs43`](HarmonicBalls/FirstPass/Phase2/DerivedInputs43.lean) | The stronger annular estimates imply the component crossing bound. |
| 6.12 | [`Closure.closure_6_12_derivedInputs38`](HarmonicBalls/FirstPass/Phase2/DerivedInputs38.lean) | Disjoint thin shells can be placed between two concentric circles. |
| 6.13 | [`Closure.closure_6_13_derivedInputs43`](HarmonicBalls/FirstPass/Phase2/DerivedInputs43.lean) | Small cluster mass forces the odometer to be small. |
| 7.1 | [`Closure.closure_7_1_derivedInputs43`](HarmonicBalls/FirstPass/Phase2/DerivedInputs43.lean) | At small times clusters stay near their centres with polynomially high probability. |
| 7.2 | [`Closure.closure_7_2_derivedInputs43`](HarmonicBalls/FirstPass/Phase2/DerivedInputs43.lean) | A power of the mass increment bounds outward growth. |
| 8.1 | [`Closure.closure_8_1_derivedInputs43`](HarmonicBalls/FirstPass/Phase2/DerivedInputs43.lean) | The cluster boundary has zero quantum mass. |
| 8.2 | [`firstPass_8_2_S8d_noWeyl_derivedInputs43`](HarmonicBalls/FirstPass/Phase2/DerivedInputs43.lean) | At a quantum-typical point, many scales satisfy mass and crossing bounds. |
| 8.3 | [`Closure.closure_8_3_derivedInputs44`](HarmonicBalls/FirstPass/Phase2/DerivedInputs44.lean) | The corresponding bounds hold at the origin. |
| 9.1 | [`obstacleComparison`](HarmonicBalls/Proofs/Sec9/ObstacleComparison.lean) | Comparison of a harmonic or subharmonic ball with the obstacle potential. |
| 9.2 | [`Closure.closure_9_2_derivedInputs45`](HarmonicBalls/FirstPass/Phase2/DerivedInputs45.lean) | A subharmonic ball lies between the cluster and its regularization, with equality for regular open balls. |
| 9.3 | [`firstPass_9_3_derivedInputs43`](HarmonicBalls/FirstPass/Phase2/DerivedInputs43.lean) | The boundary of a harmonic ball lies in the closure of the constructed ball. |
| 9.4 | [`firstPass_9_4_derivedInputs43`](HarmonicBalls/FirstPass/Phase2/DerivedInputs43.lean) | Two regular open sets with the same mass almost everywhere agree under full support. |
| 10.1 | [`firstPass_10_1_derivedInputs43`](HarmonicBalls/FirstPass/Phase2/DerivedInputs43.lean) | A uniform bound on the number of cluster components crossing suitable annuli. |
| 10.2 | [`IsSimpleLoop`](HarmonicBalls/Defs/Geometry.lean) | Loops, arcs and their simple forms. |
| 10.3 | [`IsLocallyConnectedSet`](HarmonicBalls/Defs/Geometry.lean) | Local connectedness. |
| 10.4 | [`IsCutPoint`](HarmonicBalls/Defs/Geometry.lean) | Cut points. |
| 10.5 | [`firstPass_10_5_corrected_derivedInputs46`](HarmonicBalls/FirstPass/Phase2/DerivedInputs46.lean) | Finitely many small-scale crossings give local connectedness of a complementary boundary. |
| 10.6 | [`firstPass_10_6_derivedInputs46`](HarmonicBalls/FirstPass/Phase2/DerivedInputs46.lean) | Boundaries of the complementary components of an interior cluster are simple loops. |
| 10.7 | [`Closure.closure_10_7_derivedInputs46`](HarmonicBalls/FirstPass/Phase2/DerivedInputs46.lean) | The Jordan boundary property for the global harmonic ball. |
| 11.1 | [`IsLipschitzDomain`](HarmonicBalls/Defs/Geometry.lean) | Lipschitz domains. |
| 11.2 | [`firstPass_11_2_derivedInputs43`](HarmonicBalls/FirstPass/Phase2/DerivedInputs43.lean) | For almost every mass the ball centred at zero fails to be a Lipschitz domain. |
| 11.3 | [`IsCone`](HarmonicBalls/Defs/Geometry.lean) | Planar cones. |
| 11.4 | [`SatisfiesConeCondition`](HarmonicBalls/Defs/Geometry.lean) | Interior and exterior cone conditions. |
| 11.5 | [`firstPass_11_5_derivedInputs43`](HarmonicBalls/FirstPass/Phase2/DerivedInputs43.lean) | Failure of the cone condition at typical boundary points. |
| 11.6 | [`Closure.closure_11_6_derivedInputs43`](HarmonicBalls/FirstPass/Phase2/DerivedInputs43.lean) | An annular mass bound from a chain of harmonic comparisons. |
| 11.7 | [`manyConeBadScalesStmt_holds`](HarmonicBalls/FirstPass/Phase2/ConeBadScalesHolds.lean) | Scales obstructing a cone occur with positive frequency at quantum-typical points. |
| 11.8 | [`Closure.closure_11_8_derivedInputs43`](HarmonicBalls/FirstPass/Phase2/DerivedInputs43.lean) | The event obstructing a cone has positive probability at each admissible scale. |
| 11.9 | [`firstPass_11_9_derived`](HarmonicBalls/FirstPass/Phase2/FieldAxiomsConsequencesDerived.lean) | Small internal metric diameter and large quantum mass can occur together. |
| 11.10 | [`S11c.firstPass_11_10_derived`](HarmonicBalls/FirstPass/Phase2/FieldAxiomsDerived.lean) | The small-diameter, large-mass estimate for nested dyadic squares. |
| 11.11 | [`firstPass_11_11_forallXi_derived`](HarmonicBalls/FirstPass/Phase2/WeylExponentOfDG20.lean) | For almost every mass the origin-centred harmonic ball differs from every metric ball. |
| 11.12 | [`correctedLemma11_12_derived`](HarmonicBalls/FirstPass/Phase2/CorrectedLemma11_12Derived.lean) | A local configuration obstructing a metric ball has positive probability for every admissible insertion. |
| 11.13 | [`correctedLemma11_13_forallXi_derived`](HarmonicBalls/FirstPass/Phase2/WeylExponentOfDG20.lean) | At quantum-typical points these configurations occur at a positive fraction of scales. |
| 11.14 | [`firstPass_11_14_derived`](HarmonicBalls/FirstPass/Phase2/FieldAxiomsConsequencesDerived.lean) | The configuration forces parts of a metric ball to lie on specified sides of the pinch. |
| 11.15 | [`firstPass_11_15_derived`](HarmonicBalls/FirstPass/Phase2/FieldAxiomsConsequencesDerived.lean) | Positive probability of the first auxiliary event. |
| 11.16 | [`firstPass_11_16_derived`](HarmonicBalls/FirstPass/Phase2/FieldAxiomsDerived.lean) | Positive probability of the first two auxiliary events together. |
| 11.17 | [`pinchThirdEventPositiveStmt_derived`](HarmonicBalls/FirstPass/Phase2/FieldAxiomsDerived.lean) | Positive probability of all three auxiliary events together. |
| 11.18 | [`massDiamPositive_holds`](HarmonicBalls/Proofs/Sec11/MassDiamFullField.lean) | Large mass and small internal diameter have positive conditional probability given the outside field. |
| 11.19 | [`pinchPointEvent_of_auxiliary_events`](HarmonicBalls/FirstPass/S11e/Include.lean) | The three auxiliary events imply the pinch configuration. |
| 11.20 | [`IsWholePlaneGFF.pinchLocal_first_positive_by_shift`](HarmonicBalls/Proofs/Sec11/PinchActualFirstTwoPositive.lean) | The first local metric event has positive probability for the inserted field. |
| 11.21 | [`IsWholePlaneGFF.pinchLocal_first_two_positive`](HarmonicBalls/Proofs/Sec11/PinchActualFirstTwoPositive.lean) | The first two local events occur together with positive probability. |
| 11.22 | [`IsWholePlaneGFF.pinchLocal_three_positive`](HarmonicBalls/Proofs/Sec11/PinchActualThreePositive.lean) | All three local events occur together with positive probability. |
| 11.23 | [`canonicalMixingAlphaLaw_holds`](HarmonicBalls/FirstPass/Phase2/PinchSourceForms.lean) | Dilation is mixing and ergodic on the field modulo constants, including a logarithmic insertion. |
| 11.24 | [`pinchKeyholeMetricBallPrinted_holds`](HarmonicBalls/FirstPass/Phase2/PinchSourceForms.lean) | Deterministic metric-ball inclusions at a pinch point. |
| A.1 | [`Closure.closure_A_1`](HarmonicBalls/FirstPass/Closure/SecA45.lean) | Existence and continuity of the least superharmonic majorant of the obstacle. |
| A.2 | [`Closure.closure_A_2`](HarmonicBalls/FirstPass/Closure/SecA45.lean) | The noncoincidence set is open and connected, and the majorant is harmonic there. |
| A.3 | [`Closure.closure_A_3`](HarmonicBalls/FirstPass/Closure/SecA45.lean) | Monotonicity of the obstacle clusters. |
| A.4 | [`Closure.closure_A_4`](HarmonicBalls/FirstPass/Closure/SecA45.lean) | The odometer vanishes on the boundary of the disk. |
| A.5 | [`Closure.closure_A_5`](HarmonicBalls/FirstPass/Closure/SecA45.lean) | The obstacle cluster has mass at most its prescribed mass, with equality under the boundary conditions. |
| A.6 | [`Closure.closure_A_6`](HarmonicBalls/FirstPass/Closure/SecA45.lean) | Compatibility of the obstacle construction across disks. |

## Corrections

The statements follow the corrected draft. Its 44 correction labels cover notation, parameter ranges, geometric hypotheses and proofs.
Proposition 9.2 identifies the subharmonic ball with the regularized cluster when the ball is regular open.
Lemma 10.5 uses a finite-crossing criterion for the topology of complementary boundaries. [List of corrections](CORRECTIONS.md) · [Corrected draft](paper/lqg_harmonic_ball-corrected.tex)

## Scope

- In Fact 2.1, adding any continuous function $f$ to the field multiplies area by $e^{γ f}$ along all radii. Coordinate covariance holds along dyadic radii for all invertible complex affine maps.
- Fact 2.2 identifies the Weyl exponent with $γ/d_γ$ for the Liouville first-passage percolation parameter $d_γ$. Its Hausdorff dimension interpretation and the bound $d_γ>2$ are outside the formalization. [Precise statements](ASSUMPTIONS.md)
- Proposition 2.6 uses closed axis-parallel squares. Its heat kernel is a density with respect to quantum area and is continuous at positive times.
- Positive inner probability means that an event contains a measurable subset of positive probability. [Paper correspondence](CORRESPONDENCE.md)

## Checking the proofs

- The library proofs contain no `sorry`. The [axiom audit](checks/AxiomGate.lean) checks the numbered results and auxiliary declarations for dependence on axioms outside `propext`, `Classical.choice` and `Quot.sound`.
- [CI](.github/workflows/build.yml) requires zero project warnings and runs the audit. Dependency warnings remain visible in the build log. To run the audit after building, use `lake env lean checks/AxiomGate.lean`.
- The [comparator](.github/workflows/comparator.yml) checks that the challenge and solution statements agree, including their definitions. It replays the proofs with Lean and the independent nanoda kernel.
- The challenges import the statement modules for [the introduction](HarmonicBallsAudit/Introduction) and [Facts 2.1 and 2.2](HarmonicBallsAudit/Section2). Only the challenge files use placeholders.

## Building

Lean and Mathlib use `v4.35.0-rc2`. The other direct dependencies are MarkovProcess (`666cda0`), EllipticRegularityLean (`1e29da0`) and Lattice-Probability (`4813e841`). [Toolchain](lean-toolchain) · [Pinned revisions](lake-manifest.json)

```sh
lake exe cache get
lake build
```

## Repository layout

| Directory | Contents |
| --- | --- |
| [HarmonicBalls](HarmonicBalls) | Definitions, paper statements, auxiliary estimates and proofs. |
| [HarmonicBallsAudit](HarmonicBallsAudit) | Comparator challenges and solutions. |
| [checks](checks) | Axiom audits. |
| [docs](docs) | Numbered inventory with Lean module and TeX locations. |
| [paper](paper) | The arXiv source, corrected draft and figures. |

## How this was built

The Lean code was written with AI assistance, using models from Anthropic (Claude) and OpenAI (GPT), under the direction of Ahmed Bou-Rabee.
Every proof is checked by the Lean kernel.

## Acknowledgements

The Lattice-Probability dependency contains an "LQG, GFF and mated-CRT library adapted from Leonardo Bonanno's lean-formalizations".

## Authors and citation

The Lean formalization is by Ahmed Bou-Rabee (Department of Mathematics, University of Pennsylvania). The paper is by Ahmed Bou-Rabee and Ewain Gwynne.

```bibtex
@misc{bou-rabee-gwynne-harmonic-balls,
  author = {Ahmed Bou-Rabee and Ewain Gwynne},
  title = {Harmonic balls in Liouville quantum gravity},
  eprint = {2208.11795},
  archivePrefix = {arXiv}
}
```

## License

The Lean library, software, documentation and included paper are distributed under the
[Apache License 2.0](LICENSE). Individual files retain their authors' copyright notices. Cited
third-party works and dependencies retain their own licenses.
