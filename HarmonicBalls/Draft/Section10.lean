module

public import HarmonicBalls.Defs.GFF
public import HarmonicBalls.Defs.LQG
public import HarmonicBalls.Defs.Obstacle
public import HarmonicBalls.Defs.Geometry
public import HarmonicBalls.Draft.Section1

@[expose] public section

/-! # Crossings and the topology of complementary boundaries

The corrected argument obtains local connectedness and the absence of cut points from finite crossing bounds.
The complementary components of the cluster closure in the plane have simple-loop boundaries. See [C48–C50] in CORRECTIONS.md. -/

namespace HarmonicBalls

open MeasureTheory Metric Set Filter Topology

/-- Lemma 10.1 (lemma:cannot-cross, line 2496). There is a deterministic `α = α(γ) ∈ (0,1)` (the constant of
Proposition 6.2, prop:harnack-type-stronger-property, line 1078) such that, with `K := ⌈1/α⌉`, almost surely, for
each small enough `ε > 0` and each `w ∈ B_1 \ B_{20 √ε}` there is a radius `ρ ∈ [ε, ε^{1/2}]` (depending on `w`)
such that for every `t > 0` and `z ∈ ℂ` with `Λ_t(z) ⋐ B_1`, at most `K` connected components of
`Λ_t(z) ∩ B_{2ρ}(w)` cross the annulus `𝔸_{ρ/3,2ρ}(w)` (their closures meet both `∂B_{ρ/3}(w)` and `∂B_{2ρ}(w)`).

`α` depends on `γ` only, as printed, so it is chosen before `α₀`. The link with Proposition 6.2 is recorded only in
this docstring: the content of the lemma is the deterministic bound `⌈1/α⌉`. For `z ∉ B_1` the cluster is empty
(`cluster` is a subset of `B_1` containing no pole) and the conclusion is trivial; `z ∈ ℂ` is kept as printed. -/
def ClusterBoundedCrossingsStmt : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 2 → ∃ α ∈ Ioo (0 : ℝ) 1, ∀ α₀ : ℝ, α₀ < lqgQ γ →
  ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ)
    (μ : Ω → Measure ℂ), IsWholePlaneGFF P hC hcirc → IsLQGMeasureOfField P γ α₀ hcirc μ →
  ∀ᵐ ω ∂P, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ w ∈ ball (0 : ℂ) 1 \ ball 0 (20 * Real.sqrt ε),
    ∃ ρ ∈ Icc ε (Real.sqrt ε), ∀ t : ℝ, 0 < t → ∀ z : ℂ, closure (cluster (μ ω) 1 z t) ⊆ ball 0 1 →
      (crossingComponents (cluster (μ ω) 1 z t ∩ ball w (2 * ρ)) w (ρ / 3) (2 * ρ)).encard ≤ ⌈1 / α⌉₊

/-- Lemma 10.5 as printed, with simple connectivity read in the Riemann sphere. See [C48] in CORRECTIONS.md for the proved crossing criterion. -/
def CrossingComponentContainsClusterCrossingStmt : Prop :=
  ∀ γ α₀ : ℝ, 0 < γ → γ < 2 → α₀ < lqgQ γ →
  ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ)
    (μ : Ω → Measure ℂ), IsWholePlaneGFF P hC hcirc → IsLQGMeasureOfField P γ α₀ hcirc μ →
  ∀ᵐ ω ∂P, ∀ (w : ℂ) (s₁ s₂ : ℝ), 0 < s₁ → s₁ < s₂ → closure (annulus w s₁ s₂) ⊆ ball 0 1 →
    ∀ t : ℝ, 0 < t → ∀ z ∈ ball (0 : ℂ) 1, closure (cluster (μ ω) 1 z t) ⊆ ball 0 1 →
    ∀ U ∈ connectedComponentsIn (closure (cluster (μ ω) 1 z t))ᶜ, IsConnected Uᶜ →
    closure (frontier U) ⊆ ball 0 1 →
    ∀ C ∈ crossingComponents (Uᶜ ∩ annulus w s₁ s₂) w s₁ s₂,
      ∃ C' ∈ crossingComponents (cluster (μ ω) 1 z t ∩ annulus w s₁ s₂) w s₁ s₂, C' ⊆ C

/-- Proposition 10.6 (prop:boundary-simple-loop, line 2622), corrected. Almost surely, for all `t > 0` and `z ∈ B_1`
with `Λ_t(z) ⋐ B_1`, each connected component of `ℂ \ closure Λ_t(z)` has a boundary which is a simple loop. -/
def ComplementComponentBoundarySimpleLoopStmt : Prop :=
  ∀ γ α₀ : ℝ, 0 < γ → γ < 2 → α₀ < lqgQ γ →
  ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ)
    (μ : Ω → Measure ℂ), IsWholePlaneGFF P hC hcirc → IsLQGMeasureOfField P γ α₀ hcirc μ →
  ∀ᵐ ω ∂P, ∀ t : ℝ, 0 < t → ∀ z ∈ ball (0 : ℂ) 1, closure (cluster (μ ω) 1 z t) ⊆ ball 0 1 →
    ∀ C ∈ connectedComponentsIn (closure (cluster (μ ω) 1 z t))ᶜ, IsSimpleLoop (frontier C)

/-- Proposition 10.7 (prop:boundary-simple-loop-full-cluster, line 2684). Almost surely, for all `t > 0` and
`z ∈ ℂ`, each connected component of `ℂ \ closure Λ̂_t(z)` has a boundary which is a simple loop.

`Λ̂_t(z)` is the harmonic ball family of Theorem 5.5 / Theorem 1.1 centred at `z`: the statement is made for any
random family `Λ ω z t` which is almost surely, for every `z`, a harmonic ball family at `z`
(`IsHarmonicBallFamily`); given the uniqueness of Theorem 1.1 this is the printed statement. -/
def HarmonicBallComplementBoundaryJordanStmt : Prop :=
  ∀ γ α₀ : ℝ, 0 < γ → γ < 2 → α₀ < lqgQ γ →
  ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ)
    (μ : Ω → Measure ℂ), IsWholePlaneGFF P hC hcirc → IsLQGMeasureOfField P γ α₀ hcirc μ →
  ∀ Λ : Ω → ℂ → ℝ → Set ℂ, (∀ᵐ ω ∂P, ∀ z : ℂ, IsHarmonicBallFamily (μ ω) (Λ ω z) z) →
  ∀ᵐ ω ∂P, ∀ t : ℝ, 0 < t → ∀ z : ℂ,
    ∀ C ∈ connectedComponentsIn (closure (Λ ω z t))ᶜ, IsSimpleLoop (frontier C)

end HarmonicBalls
