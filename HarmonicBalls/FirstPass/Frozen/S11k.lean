module

public import HarmonicBalls.Proofs.Sec11.ModConstPairingLaw
public import HarmonicBalls.Draft.Section11

@[expose] public section

/-! # Conditional mass and metric diameter

The argument for Lemma 11.16 uses the domain Markov property and measurability of quantum area and internal metric on subdomains. -/

namespace HarmonicBalls

open MeasureTheory Metric Set Filter
open scoped ENNReal

universe u

/-- The domain Markov decomposition transfers positivity of the specified field event under the stated shifts inside the domain. See Miller–Sheffield, Imaginary Geometry IV, Propositions 2.8 and 2.9. -/
def DomainMarkovConditionalPositiveFrozen : Prop :=
  ∀ (α₀ : ℝ) (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ), IsWholePlaneGFF P hC hcirc →
  ∀ (W O : Set ℂ), (∃ (c : ℂ) (r : ℝ), 0 < r ∧ W = ball c r) → IsOpen O → closure O ⊆ W →
  ∀ A : Set Ω, MeasurableSet[fieldSigmaAlgebra α₀ hC O] A → 0 < P A →
    ∀ᵐ ω ∂P, 0 < (P[A.indicator (1 : Ω → ℝ) |
      MeasurableSpace.comap (localModConstPairings α₀ hC (closure W)ᶜ) inferInstance]) ω

/-- The local quantum area of a deterministic set has a version measurable with respect to the field inside the domain. See Fact 2.1 II. -/
def LQGMassInnerMeasurableFrozen : Prop :=
  ∀ (γ α₀ : ℝ) (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ) (μ : Ω → Measure ℂ),
    IsWholePlaneGFF P hC hcirc → 0 < γ → γ < 2 → α₀ < lqgQ γ → IsLQGMeasureOfField P γ α₀ hcirc μ →
    ∀ (O U : Set ℂ), IsOpen O → IsOpen U → Bornology.IsBounded U → closure U ⊆ O →
    ∃ g : Ω → ℝ≥0∞, Measurable[fieldSigmaAlgebra α₀ hC O] g ∧ ∀ᵐ ω ∂P, μ ω U = g ω

/-- The internal-diameter observable admits a version measurable in the field on the ambient open set. See Fact 2.2 II and Gwynne–Miller, Section 1.2, Axiom II. -/
def LQGInternalDiamInnerMeasurableFrozen : Prop :=
  ∀ (γ ξ α₀ : ℝ) (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ) (D : Ω → ℂ → ℂ → ℝ),
    IsWholePlaneGFF P hC hcirc → 0 < γ → γ < 2 → α₀ < lqgQ γ → IsLQGMetricOfField P γ ξ α₀ hC D →
    ∀ (δ : ℝ) (A : Set ℂ), 0 < δ → IsCompact A →
    ∃ g : Ω → ℝ≥0∞, Measurable[fieldSigmaAlgebra α₀ hC (thickening δ A)] g ∧
      ∀ᵐ ω ∂P, internalDiam (D ω) δ A = g ω

end HarmonicBalls
