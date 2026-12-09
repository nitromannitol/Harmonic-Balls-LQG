import Lake
open Lake DSL

package «harmonic-balls-lqg» where
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.35.0-rc2"

require MarkovProcess from git
  "https://github.com/scottnarmstrong/MarkovProcess" @ "666cda029098a1106914fc9fa7abd1727573284a"

require elliptic_regularity from git
  "https://github.com/scottnarmstrong/EllipticRegularityLean" @ "1e29da02bcc6e3c2359a5b8e0559e76d02ec4002"

-- The lean-v4.35 line of Lattice-Probability: LQG, GFF and mated-CRT library adapted from Leonardo Bonanno's lean-formalizations.
require «lattice-probability» from git
  "https://github.com/nitromannitol/Lattice-Probability.git" @ "5f146466ee0837750cf4a6dab3f945e956790e56"

@[default_target]
lean_lib «HarmonicBalls» where
  globs := #[.andSubmodules `HarmonicBalls]

/-- Comparator challenges and solutions for the introduction and the scoped forms of Facts 2.1 and 2.2.
Build on demand with `lake build HarmonicBallsAudit`. -/
lean_lib HarmonicBallsAudit where
  globs := #[.submodules `HarmonicBallsAudit]
