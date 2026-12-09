module

public import HarmonicBalls.Defs.GFF
public import HarmonicBalls.Defs.LQG
public import HarmonicBalls.Defs.Obstacle

@[expose] public section

/-! # Bounds on cluster growth and continuity in time

Before a cluster meets the boundary of the unit disk, its increase over a short time is contained
in a Euclidean neighbourhood of the earlier cluster. -/

namespace HarmonicBalls

open MeasureTheory Metric Set Filter Topology
open scoped Pointwise

/-- Proposition 7.1 (prop:upper-bound-polynomially-high-prob, line 1956). For each `r ∈ (0,1)`, on an event which
occurs with polynomially high probability as `T → 0`,
`closure (Λ_t^z) ⊆ B_{r/2}(z)` for all `t ≤ T` and all `z ∈ B_{1/2}`.

Reading: the event is `{∀ t ∈ (0, T], ∀ z ∈ B_{1/2}, closure Λ_t^z ⊆ B_{r/2}(z)}` (the mass parameter is positive,
see the module docstring); the polynomial rate (exponent and constant of `PolyHighProb`) may depend on `r`. The
statement holds for all `z ∈ B_{1/2}` and all `t ≤ T` simultaneously on one event, as printed (line 1964). The proof
(lines 1968-2006) needs the cover repair G26 near the origin, which keeps the statement. -/
def ClusterUpperBoundPolyHighProbStmt : Prop :=
  ∀ γ α₀ : ℝ, 0 < γ → γ < 2 → α₀ < lqgQ γ →
  ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ)
    (μ : Ω → Measure ℂ), IsWholePlaneGFF P hC hcirc → IsLQGMeasureOfField P γ α₀ hcirc μ →
  ∀ r ∈ Ioo (0 : ℝ) 1,
    PolyHighProb P (fun T => {ω | ∀ t ∈ Ioc (0 : ℝ) T, ∀ z ∈ ball (0 : ℂ) (1 / 2),
      closure (cluster (μ ω) 1 z t) ⊆ ball z (r / 2)})

/-- Proposition 7.2 (prop:continuity-of-clusters, line 2021). On an event of probability one: for each `t > 0` and
`z ∈ B_1` with `Λ_t^z ⋐ B_1`, for all `ε > 0` sufficiently small (depending on `t`),
`Λ_{t+ε}^z ⋐ Λ_t^z + B_δ` with `δ = C ε^{1/(4β⁻)}`, where `β⁻` is an exponent of Lemma 2.4 and `C > 0` is a
deterministic constant.

Readings (see the module docstring for the Minkowski sum and the range of `β⁻`):
* quantifier order as printed: `∀ β⁻`, `∃ C` (deterministic), then almost surely `∀ t, ∀ z`, then "for all small
  `ε`" (`∀ᶠ ε in 𝓝[>] 0`; the threshold depends on `ω`, `t` and `z`);
* `C = C(β⁻)` is printed; the proof gives `C = 4 √2 α^{-1/(4β⁻)}` with `α = α(γ)` the constant of Proposition 6.1,
  which may also depend on `α₀` (Issue G19(iii)). So `C` is chosen after `γ`, `α₀` and `β⁻`;
* only right-continuity is claimed (Issue G7). -/
def ClusterTimeContinuityStmt : Prop :=
  ∀ γ α₀ : ℝ, 0 < γ → γ < 2 → α₀ < lqgQ γ →
  ∀ βminus : ℝ, max ((2 + γ) ^ 2 / 2) (γ * (lqgQ γ - α₀)) < βminus →
  ∃ C : ℝ, 0 < C ∧
  ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ)
    (μ : Ω → Measure ℂ), IsWholePlaneGFF P hC hcirc → IsLQGMeasureOfField P γ α₀ hcirc μ →
  ∀ᵐ ω ∂P, ∀ t : ℝ, 0 < t → ∀ z ∈ ball (0 : ℂ) 1, closure (cluster (μ ω) 1 z t) ⊆ ball 0 1 →
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      closure (cluster (μ ω) 1 z (t + ε)) ⊆ cluster (μ ω) 1 z t + ball (0 : ℂ) (C * ε ^ (1 / (4 * βminus)))

end HarmonicBalls
