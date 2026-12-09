module

public import HarmonicBalls.Proposed.LQG
public import LatticeProb.LQG.Metric.Statement.Dimension

@[expose] public section

/-! # The measure and metric properties of Facts 2.1 and 2.2 -/

universe u

namespace HarmonicBalls

open MeasureTheory Set Filter Topology

/-- `ε^{γ²/2} e^{γ hε ε z} dz → m` vaguely on the open set `V` as `ε → 0` along all positive radii (eq:measure-lim,
line 403): for every continuous `f` with compact support contained in `V`,
`∫ f d(lqgApprox γ hε ε) → ∫ f dm` as `ε → 0⁺`. The paper's "weak limit" is read in this vague sense, the limits
being infinite Radon measures. -/
def TendstoLQGApproxOn (γ : ℝ) (hε : ℝ → ℂ → ℝ) (V : Set ℂ) (m : Measure ℂ) : Prop :=
  ∀ f : ℂ → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ V →
    Tendsto (fun ε : ℝ => ∫ z, f z ∂(lqgApprox γ hε ε)) (𝓝[>] 0) (𝓝 (∫ z, f z ∂m))

namespace Section2Cited

/-- The dyadic scales `2^{-k}` tend to `0` from the right. -/
theorem tendsto_dyadicScale_nhdsGT : Tendsto dyadicScale atTop (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k => dyadicScale_pos k⟩
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- A locally finite vague limit along all radii is in particular the dyadic limit `IsLQGLimit`. -/
theorem isLQGLimit_of_tendstoLQGApproxOn {γ : ℝ} {hε : ℝ → ℂ → ℝ} {m : Measure ℂ}
    (hm : IsLocallyFiniteMeasure m) (h : TendstoLQGApproxOn γ hε univ m) : IsLQGLimit γ hε m where
  isLocallyFiniteMeasure := hm
  tendsto_integral f hf hfs := (h f hf hfs (subset_univ _)).comp tendsto_dyadicScale_nhdsGT

/-- The measure `μ_h` of the cited fact is an `IsLQGMeasureOfField`. -/
theorem isLQGMeasureOfField_of_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {γ α₀ : ℝ}
    {hcirc : Ω → ℝ → ℂ → ℝ} {μ : Ω → Measure ℂ}
    (hlim : ∀ᵐ ω ∂P, TendstoLQGApproxOn γ (fieldCircleAverage α₀ (hcirc ω)) univ (μ ω))
    (hfin : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (μ ω)) : IsLQGMeasureOfField P γ α₀ hcirc μ := by
  show ∀ᵐ ω ∂P, IsLQGLimit γ (fieldCircleAverage α₀ (hcirc ω)) (μ ω)
  filter_upwards [hlim, hfin] with ω h1 h2
  exact isLQGLimit_of_tendstoLQGApproxOn h2 h1

end Section2Cited

/-- Fact 2.1 for the subcritical whole-plane field with a logarithmic insertion. The measure
exists as a locally finite vague limit along all radii, has no atoms and is local.
Weyl scaling by every continuous function holds along all radii on a common event.
Covariance under all invertible complex affine maps holds for the dyadic approximations. -/
def LQGMeasureFact : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (γ α : ℝ)
    (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ),
    LQGMeasureExistence P γ α hC hcirc ∧ LQGMeasureNonatomic P γ α hC hcirc ∧
    LQGMeasureLocality P γ α hC hcirc ∧ LQGMeasureWeylScaling P γ α hC hcirc ∧
    LQGMeasureCoordChange P γ α hC hcirc ∧
    (IsWholePlaneGFF P hC hcirc → 0 < γ → γ < 2 → α < lqgQ γ →
      ∀ μ : Ω → Measure ℂ, IsLQGMeasureOfField P γ α hcirc μ →
        ∀ᵐ ω ∂P, TendstoLQGApproxOn γ (fieldCircleAverage α (hcirc ω)) univ (μ ω) ∧
          ∀ f : ℂ → ℝ, Continuous f →
            TendstoLQGApproxOn γ (addCircleAverage (fieldCircleAverage α (hcirc ω)) f) univ
              ((μ ω).withDensity fun z => ENNReal.ofReal (Real.exp (γ * f z))))

/-- Fact 2.2 for the subcritical metric. It exists, is unique up to a deterministic positive
constant and satisfies I–IV for every admissible exponent and insertion. Every such exponent
equals γ divided by the LFPP dimension parameter. The identification with Hausdorff dimension
and the strict lower bound of two lie outside this statement. -/
def LQGMetricFact : Prop :=
  LQGMetricExistenceUniqueness ∧
    (∀ (γ ξ α : ℝ) (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
      (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ), LQGMetricFieldAxioms P γ ξ α hC hcirc) ∧
    (∀ γ ξ : ℝ, 0 < γ → γ < 2 → ∀ 𝔇 : ((ℂ → ℝ) → ℝ) → ℂ → ℂ → ℝ, IsLQGMetric γ ξ 𝔇 →
      ξ = LQGMetric.xiGamma γ)

end HarmonicBalls
