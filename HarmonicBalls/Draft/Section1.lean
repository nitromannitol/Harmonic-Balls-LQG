module

public import HarmonicBalls.Defs.GFF
public import HarmonicBalls.Defs.LQG
public import HarmonicBalls.Defs.LQGMetric
public import HarmonicBalls.Defs.HarmonicBall
public import HarmonicBalls.Defs.Geometry

@[expose] public section

/-! # Existence, uniqueness, boundary geometry and locality of harmonic balls

The growing family is centred at an arbitrary point of the plane. At positive times it is regular open.
The mean-value identity uses test functions on a neighbourhood of the closure, as in [C7] of CORRECTIONS.md. -/

namespace HarmonicBalls

open MeasureTheory Set

/-- The conditions (a)-(b) of Theorem 1.1 (theorem:harmonic-balls, lines 152-160) on a family `{Λ_t}_{t > 0}` of
sets, for the measure `μ` (`μ = μ_h` in the paper) and the centre `z`:
* (a) for each `t > 0`, `μ(Λ_t) = t`, `μ(∂Λ_t) = 0` (line 156, with correction [C6]: the printed `∂Λ_t(x)` is
  `∂Λ_t(z)`), and `Λ_t` is equal to the interior of its closure (`IsRegularOpen`);
* (b) the sets `Λ_t` are bounded, connected, contain `z`, increase continuously in `t` in the Hausdorff topology
  (`MonotoneOn` and `HausdorffContinuousOn` on `t > 0`), and `⋂_{t > 0} Λ_t = {z}` (line 157).

The family is indexed by `t > 0`; the values `Λ t` for `t ≤ 0` are not constrained. "Connected" is `IsConnected`
(nonempty and preconnected). -/
structure SatisfiesHarmonicBallConditions (μ : Measure ℂ) (Λ : ℝ → Set ℂ) (z : ℂ) : Prop where
  /-- (a) `μ(Λ_t) = t`. -/
  measure_eq : ∀ t : ℝ, 0 < t → μ (Λ t) = ENNReal.ofReal t
  /-- (a) `μ(∂Λ_t) = 0` (correction [C6]). -/
  measure_frontier : ∀ t : ℝ, 0 < t → μ (frontier (Λ t)) = 0
  /-- (a) `Λ_t` is equal to the interior of its closure. -/
  isRegularOpen : ∀ t : ℝ, 0 < t → IsRegularOpen (Λ t)
  /-- (b) `Λ_t` is bounded. -/
  isBounded : ∀ t : ℝ, 0 < t → Bornology.IsBounded (Λ t)
  /-- (b) `Λ_t` is connected. -/
  isConnected : ∀ t : ℝ, 0 < t → IsConnected (Λ t)
  /-- (b) `Λ_t` contains `z`. -/
  mem : ∀ t : ℝ, 0 < t → z ∈ Λ t
  /-- (b) `Λ_t` increases in `t`. -/
  monotoneOn : MonotoneOn Λ (Ioi 0)
  /-- (b) `Λ_t` is continuous in `t` for the Hausdorff topology. -/
  hausdorffContinuousOn : HausdorffContinuousOn Λ (Ioi 0)
  /-- (b) `⋂_{t > 0} Λ_t = {z}`. -/
  iInter_eq : ⋂ t ∈ Ioi (0 : ℝ), Λ t = {z}

/-- `{Λ_t}_{t > 0}` is a *family of harmonic balls* centred at `z` for `μ` *satisfying the conditions of
Theorem 1.1* (theorem:harmonic-balls, lines 152-160): each `Λ_t`, `t > 0`, is a harmonic ball centred at `z` for the
enlarged class of test functions of lines 136-146 (`IsHarmonicBallGen`, with correction [C7]), and the family
satisfies (a)-(b) (`SatisfiesHarmonicBallConditions`). -/
def IsHarmonicBallFamily (μ : Measure ℂ) (Λ : ℝ → Set ℂ) (z : ℂ) : Prop :=
  (∀ t : ℝ, 0 < t → IsHarmonicBallGen μ (Λ t) z) ∧ SatisfiesHarmonicBallConditions μ Λ z

/-- Theorem 1.1 (theorem:harmonic-balls, line 152). On an event of probability one, for each `z ∈ ℂ`, there exists a
unique family of harmonic balls `{Λ_t(z)}_{t > 0}` for `μ_h` centred at `z` satisfying (a) and (b)
(`IsHarmonicBallFamily`). -/
def ExistenceUniquenessHarmonicBallsStmt : Prop :=
  ∀ γ α₀ : ℝ, 0 < γ → γ < 2 → α₀ < lqgQ γ →
  ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ)
    (μ : Ω → Measure ℂ), IsWholePlaneGFF P hC hcirc → IsLQGMeasureOfField P γ α₀ hcirc μ →
  ∀ᵐ ω ∂P, ∀ z : ℂ, ∃ Λ : ℝ → Set ℂ, IsHarmonicBallFamily (μ ω) Λ z ∧
    ∀ Λ' : ℝ → Set ℂ, IsHarmonicBallFamily (μ ω) Λ' z → EqOn Λ' Λ (Ioi 0)

/-- Theorem 1.2 (theorem:harmonic-balls-properties, line 170). On an event of probability 1, for Lebesgue-a.e. `t`,
`Λ_t(0)` is neither a Lipschitz domain nor an LQG-metric ball, and for each `t > 0` the boundaries of the connected
components of `ℂ \ closure Λ_t(0)` are Jordan curves. -/
def HarmonicBallNoveltyStmt : Prop :=
  ∀ γ α₀ : ℝ, 0 < γ → γ < 2 → α₀ < lqgQ γ →
  ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ)
    (μ : Ω → Measure ℂ), IsWholePlaneGFF P hC hcirc → IsLQGMeasureOfField P γ α₀ hcirc μ →
  ∀ Λ : Ω → ℝ → Set ℂ, (∀ᵐ ω ∂P, IsHarmonicBallFamily (μ ω) (Λ ω) 0) →
  (∀ᵐ ω ∂P,
    (∀ᵐ t ∂volume, 0 < t → ¬ IsLipschitzDomain (Λ ω t)) ∧
    ∀ t : ℝ, 0 < t → ∀ C ∈ connectedComponentsIn (closure (Λ ω t))ᶜ, IsSimpleLoop (frontier C)) ∧
  ∀ (ξ : ℝ) (D : Ω → ℂ → ℂ → ℝ), IsLQGMetricOfField P γ ξ α₀ hC D →
    ∀ᵐ ω ∂P, ∀ᵐ t ∂volume, 0 < t → ∀ (w : ℂ) (s : ℝ), Λ ω t ≠ lqgMetricBall (D ω) w s

/-- Proposition 1.3 (prop:locally-determined, line 179). For each fixed `t ≥ 0` and `x ∈ ℂ`, the closed LQG harmonic
ball `closure Λ_t(x)` is a local set for `h` (Schramm-Sheffield, *A contour line of the continuum Gaussian free
field*, PTRF 157 (2013), Lemma 3.9): for each deterministic open set `U ⊆ ℂ`, the event
`{closure Λ_t(x) ⊆ U}` is measurable with respect to `σ(h|_U)`. -/
def HarmonicBallLocalSetStmt : Prop :=
  ∀ γ α₀ : ℝ, 0 < γ → γ < 2 → α₀ < lqgQ γ →
  ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ)
    (μ : Ω → Measure ℂ), IsWholePlaneGFF P hC hcirc → IsLQGMeasureOfField P γ α₀ hcirc μ →
  ∀ (x : ℂ) (Λ : Ω → ℝ → Set ℂ), (∀ᵐ ω ∂P, IsHarmonicBallFamily (μ ω) (Λ ω) x) →
  ∀ t : ℝ, 0 ≤ t → ∀ U : Set ℂ, IsOpen U →
    ∃ E : Set Ω, MeasurableSet[fieldSigmaAlgebra α₀ hC U] E ∧
      {ω | (if t = 0 then {x} else closure (Λ ω t)) ⊆ U} =ᵐ[P] E

end HarmonicBalls
