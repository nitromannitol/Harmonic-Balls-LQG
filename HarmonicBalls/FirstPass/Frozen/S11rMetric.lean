module

public import HarmonicBalls.FirstPass.S11r.LocalMetricReplacement

@[expose] public section

/-! # Local reconstruction of the LQG metric -/

namespace HarmonicBalls

/-- The local metric on a disk is recovered from local field observations up to a positive
scalar, as specified by `LocalMetricReplacementStmt`. -/
def LocalMetricReplacementFrozen.{u} (γ ξ : ℝ) (c₁ c₂ : ℂ) (r₁ r₂ : ℝ) : Prop :=
  LocalMetricReplacementStmt.{u} γ ξ c₁ c₂ r₁ r₂

end HarmonicBalls
