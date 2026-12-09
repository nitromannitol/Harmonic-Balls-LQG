module

public import HarmonicBalls.Defs.GFF
public import HarmonicBalls.Defs.LQGMetric
public import HarmonicBalls.Proposed.LQG

@[expose] public section

/-! # Euclidean length property after a Weyl shift

Lemma 11.12 uses the length-space property of the LQG metric after adding a smooth compactly supported field. -/

namespace HarmonicBalls

open MeasureTheory

universe u

/-- For a subcritical insertion the Weyl shift by a smooth, compactly supported function is almost surely a Euclidean length metric. Its proof is `lqgMetricAlphaWeylShiftLength_holds`. -/
def LQGMetricAlphaWeylShiftLengthFrozen : Prop :=
  ∀ (γ ξ α : ℝ) (𝔇 : ((ℂ → ℝ) → ℝ) → ℂ → ℂ → ℝ), 0 < γ → γ < 2 → α < lqgQ γ → IsLQGMetric γ ξ 𝔇 →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ),
    IsWholePlaneGFF P hC hcirc → ∀ f : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
    ∀ᵐ ω ∂P, IsEuclideanLengthMetric (fun x y =>
      (weylScaling (fun u v => (weylScaling (𝔇 (hC ω)) ξ (fun z => -α * Real.log ‖z‖) u v).toReal) ξ f x y).toReal)

end HarmonicBalls
