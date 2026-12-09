module

public import HarmonicBalls.Defs.LQGMetric
public import HarmonicBalls.Defs.GFF

@[expose] public section

/-!
# Frozen inputs for Lemma 11.15 and 11.17

FROZEN inputs of `firstPass_11_15`. Each is a `def ... : Prop` (never an axiom). The field-level input is
stated for realized LQG metrics (`IsLQGMetricOfField`, almost everywhere) and only for carriers in `Type`, the form
chosen for the statement (never quantify over all `IsLQGMetric`).
-/

namespace HarmonicBalls

open MeasureTheory

/-- At insertion zero, evaluating the realized LQG metric at two fixed points gives an almost everywhere measurable random variable. See Fact 2.2 II and Gwynne–Miller, Section 1.2. -/
def LQGMetricPointwiseAEMeasurableFrozen : Prop :=
  ∀ (γ ξ : ℝ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ) (D : Ω → ℂ → ℂ → ℝ),
    IsWholePlaneGFF P hC hcirc → 0 < γ → γ < 2 → IsLQGMetricOfField P γ ξ 0 hC D →
    ∀ x y : ℂ, AEMeasurable (fun ω => D ω x y) P

end HarmonicBalls
