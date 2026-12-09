module

public import HarmonicBalls.FirstPass.S11.MetricBall
public import HarmonicBalls.Proposed.MetricProperness
public import HarmonicBalls.FirstPass.Phase2.MetricPropernessCrossing
public import HarmonicBalls.FirstPass.S11aa
public import HarmonicBalls.FirstPass.Phase2.WeylExponentOfDG20
public import HarmonicBalls.Proofs.GFF.LQGMetricUniquenessDerived
public import LatticeProb.LQG.Metric.Papers.GM.S1.Eq115

@[expose] public section

/-!
# Compactness from large-scale metric crossings

The deterministic conclusion of the proof of Dubédat, Falconet, Gwynne,
Pfeffer and Sun, Lemma 3.8: sufficiently large crossings force metric balls
to lie in bounded Euclidean sets.
-/

namespace HarmonicBalls

/-- Large metric distances across arbitrarily large annuli imply compactness
of all closed metric balls in the Euclidean topology. -/
theorem IsEuclideanLengthMetric.isCompact_closedBall_of_far_crossing
    {D : ℂ → ℂ → ℝ} (hD : IsEuclideanLengthMetric D)
    (hfar : ∀ N R : ℝ, ∃ ρ : ℝ, R ≤ ρ ∧ ∀ x y : ℂ,
      ‖x‖ ≤ ρ → 3 / 2 * ρ ≤ ‖y‖ → N ≤ D x y)
    (z : ℂ) (R : ℝ) : IsCompact {w : ℂ | D z w ≤ R} := by
  obtain ⟨ρ, hz, hρ⟩ := hfar (R + 1) ‖z‖
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (FirstPassS11.continuous_dist_right hD z) continuous_const) ?_
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 3 / 2 * ρ)).subset ?_
  intro w hw
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hn
  push Not at hn
  have h := hρ z w hz hn.le
  change D z w ≤ R at hw
  linarith

/-- The distribution-valued form of an LQG metric satisfies the weak metric
axioms with its natural scaling constants. -/
theorem isWeakLQGMetric_distributionMetric {γ ξ : ℝ} (hγ : 0 < γ) (hγ₂ : γ < 2)
    {𝔇 : ((ℂ → ℝ) → ℝ) → ℂ → ℂ → ℝ} (h𝔇 : IsLQGMetric γ ξ 𝔇) :
    LQGMetric.IsWeakLQGMetric γ (distributionMetric 𝔇)
      (fun r => r ^ (LQGMetric.xiGamma γ * LQGMetric.Q γ)) := by
  have hξ := xi_eq_xiGamma_derived γ ξ hγ hγ₂ 𝔇 h𝔇
  have hcm : ∀ D : ℂ → ℂ → ℝ, LatticeProb.LQG.IsEuclideanLengthMetric D →
      ∃ d : LQGMetric.ContMetric, (∀ u v, d.1 (u, v) = D u v) ∧ d.IsLength :=
    fun _ hD => LatticeProb.LQG.exists_contMetric_of_isEuclideanLengthMetric hD
  apply LQGMetric.GM.gm_eq1_15 hγ
  refine ⟨measurable_distributionMetric h𝔇.measurable_apply, ?_, ?_, ?_, ?_⟩
  · intro Ω _ P _ h hh
    exact ae_isLength_distributionMetric h𝔇 hcm hh
  · intro Ω _ P _ h hh U
    exact locality_distributionMetric h𝔇 hcm hh U
  · intro Ω _ P _ h hh
    simpa only [hξ] using ae_weylScale_distributionMetric h𝔇 hcm hh
  · intro Ω _ P _ h hh r hr z
    exact ae_coord_distributionMetric h𝔇 hcm hh hr z

/-- The distribution-valued assignment agrees almost surely with the metric
of the original whole-plane field. -/
theorem IsWholePlaneGFF.ae_distributionMetric_reconstructedGFF
    {Ω : Type} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {hC : Ω → (ℂ → ℝ) → ℝ} {hcirc : Ω → ℝ → ℂ → ℝ}
    {γ ξ : ℝ} {𝔇 : ((ℂ → ℝ) → ℝ) → ℂ → ℂ → ℝ}
    (hh : IsWholePlaneGFF P hC hcirc) (h𝔇 : IsLQGMetric γ ξ 𝔇) :
    ∀ᵐ ω ∂P, ∀ u v : ℂ,
      (distributionMetric 𝔇 (reconstructedGFF hC ω)).1 (u, v) = 𝔇 (hC ω) u v := by
  have hcm : ∀ D : ℂ → ℂ → ℝ, LatticeProb.LQG.IsEuclideanLengthMetric D →
      ∃ d : LQGMetric.ContMetric, (∀ u v, d.1 (u, v) = D u v) ∧ d.IsLength :=
    fun _ hD => LatticeProb.LQG.exists_contMetric_of_isEuclideanLengthMetric hD
  have hf : ∀ ω : Ω, Continuous (fun _ : ℂ => (0 : ℝ)) := fun _ => continuous_const
  have hm : ∀ z : ℂ, Measurable (fun _ : Ω => (0 : ℝ)) := fun _ => measurable_const
  have h := hh.ae_distributionMetric_shiftedReconstructedGFF h𝔇 hcm
    (fun X Y hXY F hF => ae_eq_comp_of_ae_eq_testPairing X Y hXY F hF)
    (fun _ _ => 0) hf hm
  simpa only [shiftedReconstructedGFF, continuousShift, show (⟨fun _ : ℂ => (0 : ℝ), continuous_const⟩ : C(ℂ, ℝ)) = 0 from rfl, LQGMetric.GM.ofCont_zero_eq, add_zero, addFunPairing_const_zero] using h

/-- Closed balls of a whole-plane LQG metric are compact almost surely. -/
theorem ae_isCompact_closedBall_wholePlane
    {Ω : Type} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {hC : Ω → (ℂ → ℝ) → ℝ} {hcirc : Ω → ℝ → ℂ → ℝ}
    {γ ξ : ℝ} {𝔇 : ((ℂ → ℝ) → ℝ) → ℂ → ℂ → ℝ}
    (hh : IsWholePlaneGFF P hC hcirc) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (h𝔇 : IsLQGMetric γ ξ 𝔇) :
    ∀ᵐ ω ∂P, ∀ z : ℂ, ∀ R : ℝ, IsCompact {w : ℂ | 𝔇 (hC ω) z w ≤ R} := by
  let : MeasureTheory.IsProbabilityMeasure P := hh.isProbabilityMeasure
  have hfar := ae_far_crossing_power hγ (isWeakLQGMetric_distributionMetric hγ hγ₂ h𝔇)
    P (reconstructedGFF hC) hh.reconstructedGFF_normalized
  have heq := hh.ae_distributionMetric_reconstructedGFF h𝔇
  have hmetric := FirstPassS11aa.ae_isEuclideanLengthMetric_universe h𝔇 hh 0 continuous_zero
  filter_upwards [hfar, heq, hmetric] with ω hfar heq hmetric
  have hmetric' : IsEuclideanLengthMetric (𝔇 (hC ω)) := by
    change IsEuclideanLengthMetric (𝔇 (addFunPairing (hC ω) (fun _ => 0))) at hmetric
    rwa [addFunPairing_const_zero] at hmetric
  apply hmetric'.isCompact_closedBall_of_far_crossing
  intro N R
  obtain ⟨ρ, hρ, hcross⟩ := hfar N R
  refine ⟨ρ, hρ, ?_⟩
  intro x y hx hy
  rw [← heq x y]
  exact hcross x y hx hy

/-- Bounded compactness of the whole-plane LQG metric. -/
theorem wholePlaneLQGMetricBoundedlyCompact
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (γ ξ : ℝ)
    (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ) :
    WholePlaneLQGMetricBoundedlyCompact P γ ξ hC hcirc := by
  intro hh hγ hγ₂ 𝔇 h𝔇
  obtain ⟨G0, hG0m, hG0, hG0c⟩ := FirstPassS11aa.exists_good_set hh.ae_continuousOn_circle
  have hGFF' := FirstPassS11aa.isWholePlaneGFF_map_sample hh hG0m hG0 hG0c
  have hproper := ae_isCompact_closedBall_wholePlane hGFF' hγ hγ₂ h𝔇
  have h1 := MeasureTheory.ae_of_ae_map
    (FirstPassS11aa.measurable_sample hG0m hh.measurable_pairing hh.measurable_circle hG0c).aemeasurable
    (p := fun s : FirstPassS11aa.CircleSample => ∀ z : ℂ, ∀ R : ℝ,
      IsCompact {w : ℂ | 𝔇 s.1.1 z w ≤ R}) hproper
  filter_upwards [h1, hG0] with ω hω hωG
  simpa only [FirstPassS11aa.sample_fst_eq hG0c hωG] using hω

end HarmonicBalls
