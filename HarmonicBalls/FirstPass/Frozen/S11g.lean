module

public import HarmonicBalls.Defs.GFF
public import HarmonicBalls.Defs.LQGMetric

@[expose] public section

/-!
# Frozen inputs for Lemma 11.17

FROZEN inputs for `firstPass_11_17` (paper `lemma:third-event-proof`, corrected draft lines 3726-3756).
Each is a `def ... : Prop` (never an axiom). Only general LQG metric background is frozen here; nothing about the
pinch configuration is frozen.
-/

universe u

namespace HarmonicBalls

open MeasureTheory

/-- Fact 2.2 I–IV for a whole-plane GFF plus a random continuous function on a sample space in any universe. The same field axioms can be transported along the joint field law. See Dubédat et al., arXiv:1905.00380, and Gwynne–Miller, Theorem 1.2. -/
def LQGMetricSatisfiesAxiomsUnivFrozen : Prop :=
  ∀ (γ ξ : ℝ) (𝔇 : ((ℂ → ℝ) → ℝ) → ℂ → ℂ → ℝ), IsLQGMetric γ ξ 𝔇 →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ)
    (f : Ω → ℂ → ℝ), IsWholePlaneGFF P hC hcirc → (∀ ω, Continuous (f ω)) →
    (∀ x, Measurable fun ω => f ω x) →
    SatisfiesLQGMetricAxioms P γ ξ 𝔇 (fun ω => addFunPairing (hC ω) (f ω))

/-- For endpoints of a closed set, its internal metric is the infimum over compact truncations of the supremum over shrinking open neighbourhoods. -/
def InternalMetricClosedEqIInfThickeningFrozen : Prop :=
  ∀ (D : ℂ → ℂ → ℝ) (C : Set ℂ), IsClosed C → IsEuclideanLengthMetric D →
    ∀ {x y : ℂ}, x ∈ C → y ∈ C →
      internalMetric D C x y = ⨅ n : ℕ, ⨆ k : ℕ,
        internalMetric D (Metric.thickening (((k : ℝ) + 1)⁻¹) (C ∩ Metric.closedBall 0 ((n : ℝ) + 1))) x y

/-- A continuous compactly supported Weyl weight preserves the Euclidean length-metric property. The exponential weight is bounded above and bounded away from zero. -/
def WeylScaledEuclideanFrozen : Prop :=
  ∀ (D : ℂ → ℂ → ℝ) (ξ : ℝ) (f : ℂ → ℝ), IsEuclideanLengthMetric D → Continuous f → HasCompactSupport f →
    IsEuclideanLengthMetric (fun u v => (weylScaling D ξ f u v).toReal)

end HarmonicBalls
