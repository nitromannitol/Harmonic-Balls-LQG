# Correspondence with the paper

The table in the [README](README.md#all-numbered-results) gives one entry for every numbered
result and definition in the [corrected draft](paper/lqg_harmonic_ball-corrected.tex).
The [inventory](docs/INVENTORY.tsv) also gives the TeX label or line, full Lean name and defining module.
Definitions 10.2, 11.3 and 11.4 introduce several related terms. The inventory lists them all.

Facts 2.1 and 2.2 have the scopes described in [ASSUMPTIONS.md](ASSUMPTIONS.md).
For Proposition 9.2 the formalization proves [C51]. For Lemma 10.5 it proves [C48].
The corrected Lemmas 11.12 and 11.13 cover logarithmic insertions.
The continuity and positivity in Proposition 2.6 are for reflected Liouville Brownian motion
on closed axis-parallel squares. The [spectral proof](HarmonicBalls/Proofs/Potential/ReflectedLBMHeatKernelProved.lean)
gives positivity improvement for this time change. It replaces the general citation of
Keller–Lenz–Vogt–Wojciechowski, Theorem A.2, and the two lemmas that specialized it.
See the [corrections](CORRECTIONS.md).
