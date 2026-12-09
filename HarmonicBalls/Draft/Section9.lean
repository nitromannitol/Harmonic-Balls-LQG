module

public import HarmonicBalls.Draft.Section5

@[expose] public section

/-! # Comparison and uniqueness of subharmonic balls

The test class includes Green potentials of charges outside the domain. For the corrected uniqueness statement,
a subharmonic ball lies between the cluster and its regularization. Both differences have zero quantum area. See [C51] in CORRECTIONS.md. -/

namespace HarmonicBalls

open MeasureTheory Metric Set

/-- Lemma 9.1 (lemma:obstacle-comp, line 2279; Theorem 2.1 of Shahgholian-Sjödin 2013 and Sakai 1984, with a
complete proof printed at lines 2291-2313). Let `R > 0`, `z ∈ B_R`, and let `A` be a domain with `closure A ⊆ B_R`
containing `z`. Let `f(x) = μ_h(A) G_{B_R}(x,z) - ∫_A G_{B_R}(x,y) μ_h(dy)` (eq:obstacle-comp, line 2281).
1. If `A` is a subharmonic ball centred at `z`, then `f ≥ 0` on `B_R` (off the pole `z`, where the paper's `f` is
   `+∞`).
2. If `A` is a harmonic ball centred at `z`, then `f = 0` on `B_R \ A`. -/
def ObstacleComparisonStmt : Prop :=
  ∀ γ α₀ : ℝ, 0 < γ → γ < 2 → α₀ < lqgQ γ →
  ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ)
    (μ : Ω → Measure ℂ), IsWholePlaneGFF P hC hcirc → IsLQGMeasureOfField P γ α₀ hcirc μ →
  ∀ ω : Ω, ∀ R : ℝ, 0 < R → ∀ z ∈ ball (0 : ℂ) R, ∀ A : Set ℂ, IsOpen A → IsConnected A →
    closure A ⊆ ball (0 : ℂ) R → z ∈ A →
    (IsSubharmonicBall (μ ω) A z → ∀ x ∈ ball (0 : ℂ) R, x ≠ z →
      0 ≤ (μ ω).real A * greenFunction (ball 0 R) x z - ∫ y in A, greenFunction (ball 0 R) x y ∂(μ ω)) ∧
    (IsHarmonicBallGen (μ ω) A z → ∀ x ∈ ball (0 : ℂ) R \ A,
      (μ ω).real A * greenFunction (ball 0 R) x z - ∫ y in A, greenFunction (ball 0 R) x y ∂(μ ω) = 0)

/-- Proposition 9.2 as printed. For the proved inclusions and the equality under regular openness, see [C51] in CORRECTIONS.md. -/
def SubharmonicBallUniquenessStmt : Prop :=
  ∀ γ α₀ : ℝ, 0 < γ → γ < 2 → α₀ < lqgQ γ →
  ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ)
    (μ : Ω → Measure ℂ), IsWholePlaneGFF P hC hcirc → IsLQGMeasureOfField P γ α₀ hcirc μ →
  ∀ᵐ ω ∂P, ∀ (A : Set ℂ) (z : ℂ) (t R : ℝ), 0 < t → 0 < R → z ∈ ball (0 : ℂ) R →
    closure A ⊆ ball (0 : ℂ) R → IsSubharmonicBall (μ ω) A z → μ ω A = ENNReal.ofReal t →
    regularizedCluster (μ ω) R z t ⊆ A ∧ μ ω (A \ regularizedCluster (μ ω) R z t) = 0

/-- Proposition 9.2, weak form. On an event of probability 1: if
`A ⋐ B_R` is a subharmonic ball centred at `z ∈ B_R` with `μ_h(A) = t` for some `t, R > 0`, then the cluster
`Λ^{B_R;z}_t` (eq:non-co-set) is contained in `A`, and `μ_h(A \ Λ̂^{B_R;z}_t) = 0` for the regularized cluster
`Λ̂^{B_R;z}_t = int(closure Λ^{B_R;z}_t)` (eq:regular-cluster). -/
def SubharmonicBallUniquenessWeakStmt : Prop :=
  ∀ γ α₀ : ℝ, 0 < γ → γ < 2 → α₀ < lqgQ γ →
  ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ)
    (μ : Ω → Measure ℂ), IsWholePlaneGFF P hC hcirc → IsLQGMeasureOfField P γ α₀ hcirc μ →
  ∀ᵐ ω ∂P, ∀ (A : Set ℂ) (z : ℂ) (t R : ℝ), 0 < t → 0 < R → z ∈ ball (0 : ℂ) R →
    closure A ⊆ ball (0 : ℂ) R → IsSubharmonicBall (μ ω) A z → μ ω A = ENNReal.ofReal t →
    cluster (μ ω) R z t ⊆ A ∧ μ ω (A \ regularizedCluster (μ ω) R z t) = 0

/-- Lemma 9.3 (lemma:contains-boundary, line 2336). Let `{Λ_t(z)}_{t > 0, z ∈ ℂ}` be given by Theorem 5.5. Almost
surely, every harmonic ball `A ⋐ B_R` centred at `z ∈ B_R` with `t = μ_h(A) > 0` satisfies
`∂A ⊆ closure Λ_t(z)`.

* `Λ_t(z)` is `Λhat ω z t` for a random family which almost surely, for every `z`, has the properties of
  Theorem 5.5 (`IsRegularizedClusterFamily`), as in `UniquenessHarmonicBallsStmt` (module docstring).
* "Harmonic ball" is `IsHarmonicBallGen` ([C7]). Line 2332 says "in the sense of eq:harmonic-ball"; with that
  narrow class the Lebesgue analogue fails (concentric annuli, module docstring), and the proof (Lemma 9.1(2) at
  line 2351) needs the enlarged class.
* `R > 0` is implicit (`z ∈ B_R`). `A ⋐ B_R` is `closure A ⊆ B_R`; the radius `R` may be enlarged in the proof
  (line 2342). -/
def HarmonicBallBoundarySubsetStmt : Prop :=
  ∀ γ α₀ : ℝ, 0 < γ → γ < 2 → α₀ < lqgQ γ →
  ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ)
    (μ : Ω → Measure ℂ), IsWholePlaneGFF P hC hcirc → IsLQGMeasureOfField P γ α₀ hcirc μ →
  ∀ Λhat : Ω → ℂ → ℝ → Set ℂ, (∀ᵐ ω ∂P, ∀ z : ℂ, IsRegularizedClusterFamily (μ ω) (Λhat ω z) z) →
  ∀ᵐ ω ∂P, ∀ (A : Set ℂ) (z : ℂ) (R t : ℝ), z ∈ ball (0 : ℂ) R → closure A ⊆ ball (0 : ℂ) R →
    IsHarmonicBallGen (μ ω) A z → 0 < t → μ ω A = ENNReal.ofReal t →
    frontier A ⊆ closure (Λhat ω z t)

/-- Lemma 9.4 (lemma:regular-open-ae, line 2394). Almost surely, the following is true. Let `X` and `Y` be open
subsets of `ℂ` with `int(closure X) = X` and `int(closure Y) = Y`. If `μ_h(X \ Y) = μ_h(Y \ X) = 0`, then `X = Y`.

The openness hypotheses are kept as printed (they follow from regularity, `IsRegularOpen.isOpen`). The proof
(lines 2399-2409) uses only that `μ_h` charges every nonempty open set (input I1). -/
def RegularOpenEqOfAEEqStmt : Prop :=
  ∀ γ α₀ : ℝ, 0 < γ → γ < 2 → α₀ < lqgQ γ →
  ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ)
    (μ : Ω → Measure ℂ), IsWholePlaneGFF P hC hcirc → IsLQGMeasureOfField P γ α₀ hcirc μ →
  ∀ᵐ ω ∂P, ∀ X Y : Set ℂ, IsOpen X → IsOpen Y → IsRegularOpen X → IsRegularOpen Y →
    μ ω (X \ Y) = 0 → μ ω (Y \ X) = 0 → X = Y

end HarmonicBalls
