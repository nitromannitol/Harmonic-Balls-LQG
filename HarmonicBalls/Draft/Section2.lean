module

public import HarmonicBalls.Defs.Green
public import HarmonicBalls.Defs.Laplacian
public import HarmonicBalls.Defs.LQG
public import HarmonicBalls.Defs.LBM

@[expose] public section

/-! # Quantum area and reflected Liouville Brownian motion

The volume estimates account for a logarithmic insertion at the origin. The Green potential integrates against quantum area,
which is also the reference measure for the reflected heat kernel. The scope of the two background facts is in ASSUMPTIONS.md. -/

namespace HarmonicBalls

open MeasureTheory ProbabilityTheory MarkovProcess Metric Filter Topology Set
open scoped ENNReal NNReal

/-! ### Proposition 2.3: the Green function of a ball -/

open scoped ContDiff in
/-- Proposition 2.3 (prop:green-properties, line 480). For `R > 0` and every `x ∈ B_R = B_R(0)`, the Green function
`G_{B_R}(x,·)` of the ball

* is a fundamental solution: `ΔG_{B_R}(x,·) = -δ_x` on `B_R`, in the distributional sense (line 326);
* is positive on `B_R` (off the pole `x`, where the paper's value is `+∞` and `greenFunction` has the junk value `0`);
* has zero boundary values on `∂B_R`: it vanishes there and `G_{B_R}(x,y) → 0` as `y → ∂B_R` within `B_R`;
* is infinitely differentiable (`C^∞`) away from the pole, on `B_R \ {x}`. -/
def GreenFunctionBallStmt : Prop :=
  ∀ R : ℝ, 0 < R → ∀ x ∈ ball (0 : ℂ) R,
    HasLaplacian (greenFunction (ball 0 R) x) 0 (Measure.dirac x) (ball 0 R) ∧
    (∀ y ∈ ball (0 : ℂ) R, y ≠ x → 0 < greenFunction (ball 0 R) x y) ∧
    (∀ y ∈ sphere (0 : ℂ) R, greenFunction (ball 0 R) x y = 0 ∧
      Tendsto (greenFunction (ball 0 R) x) (𝓝[ball 0 R] y) (𝓝 0)) ∧
    ContDiffOn ℝ ∞ (greenFunction (ball 0 R) x) (ball 0 R \ {x})

/-! ### Lemma 2.4: LQG mass of balls and annuli -/

/-- Lemma 2.4 (lemma:volume-growth, line 497), with correction [C1]. For each `β⁺ ∈ (0, min {(2-γ)²/2, γ(Q-α₀)})` and
each `β⁻ > max {(2+γ)²/2, γ(Q-α₀)}`:

* (eq:ball-volume) with polynomially high probability as `ε → 0`, `ε^{β⁻} ≤ μ_h(B_ε(z)) ≤ ε^{β⁺}` for all `z ∈ B_1`;
* (eq:ann-volume) for each `0 < r₁ < r₂` there are constants `C₁, C₂ > 0` such that, with polynomially high
  probability as `ε → 0`, `C₂ ε^{β⁻} ≤ μ_h(𝔸_{r₁ε, r₂ε}(z)) ≤ C₁ ε^{β⁺}` for all `z ∈ B_1`.

The annulus bound is uniform in `z ∈ B_1` on the good event, as the paper's derivation from eq:ball-volume gives. The
exponent `γ(Q-α₀)` is the scaling exponent of `μ_h(B_ε(0))` (from the log singularity `-α₀ log |·|`); for
`|z| ≍ ε^s`, `s ∈ [0, 1]`, the exponent of `μ_h(B_ε(z))` ranges over convex combinations of `(2∓γ)²/2` and
`γ(Q-α₀)`, whence the ranges of [C1]. For `α₀ ∈ [-2, 2]` they are the printed ranges. -/
def LiouvilleVolumeGrowthStmt : Prop :=
  ∀ γ α₀ : ℝ, 0 < γ → γ < 2 → α₀ < lqgQ γ →
  ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ)
    (μ : Ω → Measure ℂ), IsWholePlaneGFF P hC hcirc → IsLQGMeasureOfField P γ α₀ hcirc μ →
  ∀ βplus βminus : ℝ, 0 < βplus → βplus < min ((2 - γ) ^ 2 / 2) (γ * (lqgQ γ - α₀)) →
    max ((2 + γ) ^ 2 / 2) (γ * (lqgQ γ - α₀)) < βminus →
    PolyHighProb P (fun ε => {ω | ∀ z ∈ ball (0 : ℂ) 1,
        ENNReal.ofReal (ε ^ βminus) ≤ μ ω (ball z ε) ∧ μ ω (ball z ε) ≤ ENNReal.ofReal (ε ^ βplus)}) ∧
    ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      PolyHighProb P (fun ε => {ω | ∀ z ∈ ball (0 : ℂ) 1,
        ENNReal.ofReal (C₂ * ε ^ βminus) ≤ μ ω (annulus z (r₁ * ε) (r₂ * ε)) ∧
          μ ω (annulus z (r₁ * ε) (r₂ * ε)) ≤ ENNReal.ofReal (C₁ * ε ^ βplus)})

/-! ### Unnumbered consequences: full support (I1) and volume growth at all small scales (I2) -/

/-- Almost surely the quantum measure gives positive mass to every nonempty open set. -/
def LQGMeasureFullSupportStmt : Prop :=
  ∀ γ α₀ : ℝ, 0 < γ → γ < 2 → α₀ < lqgQ γ →
  ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ)
    (μ : Ω → Measure ℂ), IsWholePlaneGFF P hC hcirc → IsLQGMeasureOfField P γ α₀ hcirc μ →
  ∀ᵐ ω ∂P, ∀ U : Set ℂ, IsOpen U → U.Nonempty → 0 < μ ω U

/-- Almost surely, the two-sided ball bounds of Appendix A hold at all sufficiently small radii on each fixed bounded disk. -/
def LQGVolumeGrowthAllScalesStmt : Prop :=
  ∀ γ α₀ : ℝ, 0 < γ → γ < 2 → α₀ < lqgQ γ →
  ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ)
    (μ : Ω → Measure ℂ), IsWholePlaneGFF P hC hcirc → IsLQGMeasureOfField P γ α₀ hcirc μ →
  ∀ᵐ ω ∂P, ∀ R : ℝ, 0 < R → ∀ βplus βminus : ℝ, 0 < βplus →
    βplus < min ((2 - γ) ^ 2 / 2) (γ * (lqgQ γ - α₀)) → max ((2 + γ) ^ 2 / 2) (γ * (lqgQ γ - α₀)) < βminus →
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ → ∀ z ∈ ball (0 : ℂ) R,
      ENNReal.ofReal (r ^ βminus) ≤ μ ω (ball z r) ∧ μ ω (ball z r) ≤ ENNReal.ofReal (r ^ βplus)

/-! ### Proposition 2.5: expected exit time of LBM and Green potentials of `μ_h` -/

open scoped ContDiff in
/-- `O` is a *smooth bounded open set* (Proposition 2.5, line 525): `O` is bounded and has a `C^∞` defining function,
i.e. `O = {ρ < 0}` for some `ρ ∈ C^∞(ℂ, ℝ)` whose differential does not vanish on `{ρ = 0}` (then `{ρ = 0} = ∂O`).
This is the usual notion of a bounded open set with `C^∞` boundary (equivalently, `∂O` is locally the graph of a
`C^∞` function with `O` on one side, as in Gilbarg-Trudinger §6.2); `O` need not be connected. -/
def IsSmoothBoundedOpen (O : Set ℂ) : Prop :=
  Bornology.IsBounded O ∧
    ∃ ρ : ℂ → ℝ, ContDiff ℝ ∞ ρ ∧ O = {z | ρ z < 0} ∧ ∀ z, ρ z = 0 → fderiv ℝ ρ z ≠ 0

/-- Proposition 2.5. In every smooth bounded domain the expected exit time of Liouville Brownian motion is finite and Hölder continuous under the stated clock hypothesis. The Green potential of an essentially bounded density is Hölder continuous on the closure. -/
def GreenPotentialLiouvilleHolderStmt : Prop :=
  ∀ γ α₀ : ℝ, 0 < γ → γ < 2 → α₀ < lqgQ γ →
  ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ)
    (μ : Ω → Measure ℂ), IsWholePlaneGFF P hC hcirc → IsLQGMeasureOfField P γ α₀ hcirc μ →
  (∀ F : Ω → ℂ → ContinuousPath ℂ → ℝ≥0 → ℝ,
    (∀ᵐ ω ∂P, ∀ x : ℂ, IsLQGClock planarBrownianMotion γ (fieldCircleAverage α₀ (hcirc ω)) x (F ω x)) →
    ∀ᵐ ω ∂P, ∀ O : Set ℂ, IsSmoothBoundedOpen O →
      (∀ x ∈ O, expectedLBMExitTime (F ω x) O x < ⊤) ∧
        ∃ C r : ℝ≥0, 0 < r ∧ HolderOnWith C r (fun x => (expectedLBMExitTime (F ω x) O x).toReal) O) ∧
  ∀ᵐ ω ∂P, ∀ O : Set ℂ, IsSmoothBoundedOpen O →
    ∀ f : ℂ → ℝ, MemLp f ⊤ ((μ ω).restrict (closure O)) →
      (∀ x ∈ closure O, IntegrableOn (fun y => greenFunction O x y * f y) O (μ ω)) ∧
      ∃ C r : ℝ≥0, 0 < r ∧
        HolderOnWith C r (fun x => ∫ y in O, greenFunction O x y * f y ∂(μ ω)) (closure O)

/-- Proposition 2.5 (prop:lbm-exit-time, line 524), Green-potential clause. Almost surely, for every smooth bounded
open set `O` and every `f ∈ L^∞(closure O)` (essentially bounded with respect to `μ_h` on `closure O`), the Green
potential `q(x) = ∫_O G_O(x,y) f(y) μ_h(dy)` is finite (the integral converges absolutely) for every `x ∈ closure O`
and is Hölder continuous on `closure O`. -/
def GreenPotentialHolderStmt : Prop :=
  ∀ γ α₀ : ℝ, 0 < γ → γ < 2 → α₀ < lqgQ γ →
  ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ)
    (μ : Ω → Measure ℂ), IsWholePlaneGFF P hC hcirc → IsLQGMeasureOfField P γ α₀ hcirc μ →
  ∀ᵐ ω ∂P, ∀ O : Set ℂ, IsSmoothBoundedOpen O →
    ∀ f : ℂ → ℝ, MemLp f ⊤ ((μ ω).restrict (closure O)) →
      (∀ x ∈ closure O, IntegrableOn (fun y => greenFunction O x y * f y) O (μ ω)) ∧
      ∃ C r : ℝ≥0, 0 < r ∧
        HolderOnWith C r (fun x => ∫ y in O, greenFunction O x y * f y ∂(μ ω)) (closure O)

universe u

/-- The printed Proposition 2.5 implies its Green-potential clause `GreenPotentialHolderStmt`: it is the second
conjunct, which carries no clock hypothesis (fix (5) of 2026-11-03; an earlier version put both clauses under the
clock premise, and this lemma then needed an LQG clock from every start, outside the scope of the cited sources
[NCS1]). The proof consumes `GreenPotentialHolderStmt` directly. -/
theorem greenPotentialLiouvilleHolderStmt_green (h : GreenPotentialLiouvilleHolderStmt.{u}) :
    GreenPotentialHolderStmt.{u} := by
  intro γ α₀ hγ hγ2 hα Ω _ P hC hcirc μ hGFF hLQG
  exact (h γ α₀ hγ hγ2 hα Ω P hC hcirc μ hGFF hLQG).2

/-! ### Proposition 2.6: the heat kernel of reflected LBM in a square -/

/-- Proposition 2.6 (prop:lbm-continuity, line 554), with correction [C5]. Let `K = closedSquare a L` (`L > 0`) and
let `F ω x` be the LQG clock of Brownian motion reflected in `K` (`reflectedPlanarBrownianMotion a L`) started from
`x ∈ K`, for the field `h(ω)`. Almost surely, the heat kernel `p^K_t(x,y)` of γ-LBM with Neumann (reflecting) boundary
conditions on `K` exists (`IsLBMHeatKernel`: `P[𝓑^x_t ∈ dy | h] = p^K_t(x,y) μ_h(dy)` on `K`, eq:defining-property-of-
kernel with [C5]), is finite (real-valued), jointly continuous on `(0,∞) × K × K`, and strictly positive there. -/
def ReflectedLBMHeatKernelStmt : Prop :=
  ∀ γ α₀ : ℝ, 0 < γ → γ < 2 → α₀ < lqgQ γ →
  ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ)
    (μ : Ω → Measure ℂ), IsWholePlaneGFF P hC hcirc → IsLQGMeasureOfField P γ α₀ hcirc μ →
  ∀ (a : ℂ) (L : ℝ), 0 < L →
  ∀ F : Ω → ℂ → ContinuousPath ℂ → ℝ≥0 → ℝ,
    (∀ᵐ ω ∂P, ∀ x ∈ closedSquare a L,
      IsLQGClock (reflectedPlanarBrownianMotion a L) γ (fieldCircleAverage α₀ (hcirc ω)) x (F ω x)) →
  ∀ᵐ ω ∂P, ∃ p : ℝ → ℂ → ℂ → ℝ,
    IsLBMHeatKernel (reflectedPlanarBrownianMotion a L) (F ω) (closedSquare a L) (μ ω) p ∧
    ContinuousOn (fun s : ℝ × ℂ × ℂ => p s.1 s.2.1 s.2.2)
      (Ioi 0 ×ˢ closedSquare a L ×ˢ closedSquare a L) ∧
    ∀ t : ℝ, 0 < t → ∀ x ∈ closedSquare a L, ∀ y ∈ closedSquare a L, 0 < p t x y

end HarmonicBalls
