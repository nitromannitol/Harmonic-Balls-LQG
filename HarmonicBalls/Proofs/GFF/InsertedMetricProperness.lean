module

public import HarmonicBalls.FirstPass.Phase2.MetricPropernessProved
public import LatticeProb.LQG.WeylScalingAndLengthMetrics.WeylScalingAnnulusCrossing
public import HarmonicBalls.FirstPass.Phase2.FieldAxiomsDerived
public import HarmonicBalls.Steps.Sec11.MetricField

@[expose] public section

/-!
# Large-scale crossings for a logarithmic insertion

The normalized crossing estimate retains the scale factor and the circle
average needed to compare the metric with a logarithmic Weyl scaling.
The annulus comparison adapts the crossing argument in
`LatticeProb.LQG.WeylScalingAndLengthMetrics.WeylScalingAnnulusCrossing`.
-/

noncomputable section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace HarmonicBalls

open LQGMetric LQGMetric.Blueprint LQGMetric.DFGPS.L38 LQGMetric.GM.Tight

/-- Infinitely many annuli have the normalized lower crossing bound for the
whole-plane metric, simultaneously for all pairs crossing each annulus. -/
theorem ae_frequently_normalized_far_crossing {γ : ℝ} {D : DistC → ContMetric}
    (hD : IsWeakLQGMetric γ D (fun r => r ^ (xiGamma γ * Q γ)))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistC) (hh : IsNormalizedWPGFF h P) :
    ∃ s : ℝ, 0 < s ∧ ∀ᵐ ω ∂P, ∀ m : ℕ, ∃ j : ℕ, m ≤ j ∧
      ∀ x y : ℂ, ‖x‖ ≤ 8 ^ j / 4 → 3 * 8 ^ j / 8 ≤ ‖y‖ →
        s * (8 ^ j : ℝ) ^ (xiGamma γ * Q γ) *
          Real.exp (xiGamma γ * circleAvg (h ω) (8 ^ j) 0) ≤ (D (h ω)).1 (x, y) := by
  obtain ⟨p, hp0, hp1, HA⟩ := ae_frequently_crossing LQGMetric.LM.lmLem3_1a
  obtain ⟨s, hs, Hev⟩ := exists_crossing_event hD (ε := ENNReal.ofReal (1 - p))
    (ENNReal.ofReal_pos.2 (by linarith))
  refine ⟨s, hs, ?_⟩
  have hwp := hh.1
  choose E hEm hEc hEae using fun ρ : {ρ : ℝ // 0 < ρ} => Hev P h hwp ρ.1 ρ.2
  have hEp : ∀ ρ, ENNReal.ofReal p ≤ P (E ρ) := fun ρ => by
    have h1 : (1 : ℝ≥0∞) ≤ P (E ρ) + P (E ρ)ᶜ := by
      rw [← measure_univ (μ := P)]
      exact (measure_mono (union_compl_self (E ρ)).symm.subset).trans (measure_union_le _ _)
    have h2 : ENNReal.ofReal p + ENNReal.ofReal (1 - p) = 1 := by
      rw [← ENNReal.ofReal_add hp0.le (by linarith)]
      simp
    rw [← h2] at h1
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1
      (h1.trans (add_le_add le_rfl (hEc ρ).le))
  have hEall : ∀ᵐ ω ∂P, ∀ j : ℕ, ω ∈ E ⟨8 ^ j, by positivity⟩ →
      ∀ u ∈ sphere (0 : ℂ) (8 ^ j / 4), ∀ v ∈ sphere (0 : ℂ) (3 * 8 ^ j / 8),
        ENNReal.ofReal (s * (8 ^ j : ℝ) ^ (xiGamma γ * Q γ) *
          Real.exp (xiGamma γ * circleAvg (h ω) (8 ^ j) 0)) ≤
          (D (h ω)).internal (LQGMetric.Blueprint.annulus 0 (1 / 8 * 8 ^ j) (1 / 2 * 8 ^ j)) u v :=
    ae_all_iff.2 fun j => hEae ⟨8 ^ j, by positivity⟩
  filter_upwards [HA P h hh E hEm hEp,
    hD.length P h (isGFFPlusCont_of_wp hwp), hEall] with ω hfreq hlen hcross
  intro m
  obtain ⟨j, hj, hjE⟩ := hfreq m
  refine ⟨j, hj, fun x y hx hy => ?_⟩
  have hU : {w : ℂ | 8 ^ j / 4 ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ 3 * 8 ^ j / 8} ⊆
      (LQGMetric.Blueprint.annulus 0 (1 / 8 * 8 ^ j) (1 / 2 * 8 ^ j) : Set ℂ) := fun w hw => by
    show 1 / 8 * 8 ^ j < ‖w - 0‖ ∧ ‖w - 0‖ < 1 / 2 * (8 : ℝ) ^ j
    constructor <;> linarith [hw.1, hw.2, show (0 : ℝ) < 8 ^ j by positivity]
  exact le_of_forall_internal_crossing (y := y) hlen (by linarith [show (0 : ℝ) < 8 ^ j by positivity]) hU
    (by simpa only [sub_zero] using hx) (by simpa only [sub_zero] using hy) (hcross j hjE)

/-- A lower bound on the Weyl weight and on the unweighted distance between
annular boundaries gives a lower bound on every crossing of the annulus. -/
theorem ofReal_exp_mul_le_weylScaling_of_annulus_crossing
    {D : ℂ → ℂ → ℝ} {ξ : ℝ} {f : ℂ → ℝ} {r r' m c : ℝ}
    (hrr' : r < r')
    (hm : ∀ z : ℂ, r < ‖z‖ → ‖z‖ < r' → m ≤ ξ * f z)
    (hc : ∀ a b : ℂ, ‖a‖ = r → ‖b‖ = r' → c ≤ D a b)
    {x y : ℂ} (hx : r' ≤ ‖x‖) (hy : ‖y‖ < r) :
    ENNReal.ofReal (Real.exp m * c) ≤ LatticeProb.LQG.weylScaling D ξ f x y := by
  unfold LatticeProb.LQG.weylScaling
  refine le_iInf₂ fun T p => le_iInf₂ fun hp h0 => le_iInf fun hT => ?_
  have h0' : r' ≤ ‖p 0‖ := by rw [h0]; exact hx
  have hTy : ‖p T‖ < r := by rw [hT]; exact hy
  obtain ⟨s₀, s₁, hs₀, hs₀₁, hs₁, hn₀, hn₁, hmid⟩ :=
    LatticeProb.LQG.exists_norm_crossing_interval hp.2.1 hrr' h0' ⟨hp.1, le_rfl⟩ hTy
  have hlen : LatticeProb.LQG.curveLength D p s₀ s₁ = ENNReal.ofReal (s₁ - s₀) :=
    hp.2.2 s₀ s₁ hs₀ hs₀₁ hs₁
  have hcD : ENNReal.ofReal c ≤ ENNReal.ofReal (s₁ - s₀) :=
    (ENNReal.ofReal_le_ofReal (hc _ _ hn₁ hn₀)).trans
      ((LatticeProb.LQG.two_point_le_curveLength (D := D) p hs₀₁).trans hlen.le)
  calc ENNReal.ofReal (Real.exp m * c) = ENNReal.ofReal (Real.exp m) * ENNReal.ofReal c :=
        ENNReal.ofReal_mul (Real.exp_pos m).le
    _ ≤ ENNReal.ofReal (Real.exp m) * ENNReal.ofReal (s₁ - s₀) := by gcongr
    _ = ∫⁻ _ in Ioo s₀ s₁, ENNReal.ofReal (Real.exp m) := by
        rw [setLIntegral_const, Real.volume_Ioo, mul_comm]
    _ ≤ ∫⁻ t in Ioo s₀ s₁, ENNReal.ofReal (Real.exp (ξ * f (p t))) :=
        setLIntegral_mono' measurableSet_Ioo fun t ht =>
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hm _ (hmid t ht).1 (hmid t ht).2))
    _ ≤ ∫⁻ t in Icc 0 T, ENNReal.ofReal (Real.exp (ξ * f (p t))) :=
        lintegral_mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc hs₀ hs₁))

/-- The normalized crossing estimate holds for the original field and its
metric, with the circle-average factors of the same field. -/
theorem IsWholePlaneGFF.ae_frequently_normalized_far_crossing
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {hC : Ω → (ℂ → ℝ) → ℝ} {hcirc : Ω → ℝ → ℂ → ℝ}
    {γ ξ : ℝ} {𝔇 : ((ℂ → ℝ) → ℝ) → ℂ → ℂ → ℝ}
    (hh : IsWholePlaneGFF P hC hcirc) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (h𝔇 : IsLQGMetric γ ξ 𝔇) :
    ∃ s : ℝ, 0 < s ∧ ∀ᵐ ω ∂P, ∀ m : ℕ, ∃ j : ℕ, m ≤ j ∧
      ∀ x y : ℂ, ‖x‖ ≤ 8 ^ j / 4 → 3 * 8 ^ j / 8 ≤ ‖y‖ →
        s * (8 ^ j : ℝ) ^ (xiGamma γ * Q γ) *
          Real.exp (xiGamma γ * hcirc ω (8 ^ j) 0) ≤ 𝔇 (hC ω) x y := by
  let : IsProbabilityMeasure P := hh.isProbabilityMeasure
  obtain ⟨s, hs, hcross⟩ := HarmonicBalls.ae_frequently_normalized_far_crossing
    (isWeakLQGMetric_distributionMetric hγ hγ₂ h𝔇) P (reconstructedGFF hC)
    hh.reconstructedGFF_normalized
  refine ⟨s, hs, ?_⟩
  have hcircle : ∀ᵐ ω ∂P, ∀ j : ℕ,
      hcirc ω (8 ^ j) 0 = circleAvg (reconstructedGFF hC ω) (8 ^ j) 0 :=
    ae_all_iff.2 fun j => hh.ae_circleAvg_reconstructedGFF (by positivity) 0
  filter_upwards [hcross, hh.ae_distributionMetric_reconstructedGFF h𝔇, hcircle] with ω hcross heq hc
  intro m
  obtain ⟨j, hj, hjcross⟩ := hcross m
  refine ⟨j, hj, ?_⟩
  intro x y hx hy
  rw [hc j, ← heq x y]
  exact hjcross x y hx hy

/-- The logarithmic Weyl exponent has a uniform lower bound on a scaled
annulus, for insertions of either sign. -/
theorem log_weight_lower_on_scaled_annulus {ξ α R : ℝ} (hR : 0 < R)
    {z : ℂ} (hz₁ : R / 4 < ‖z‖) (hz₂ : ‖z‖ < 3 * R / 8) :
    -(ξ * α) * Real.log R - |ξ * α| * Real.log 4 ≤
      ξ * (-α * Real.log ‖z‖) := by
  have hz : 0 < ‖z‖ := (show 0 < R / 4 by positivity).trans hz₁
  have hlow : Real.log R - Real.log 4 ≤ Real.log ‖z‖ := by
    have h := Real.log_le_log (show 0 < R / 4 by positivity) hz₁.le
    rw [Real.log_div hR.ne' (by norm_num)] at h
    exact h
  have hupp : Real.log ‖z‖ ≤ Real.log R :=
    Real.log_le_log hz (by linarith)
  have habs : |Real.log ‖z‖ - Real.log R| ≤ Real.log 4 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hmul : ξ * α * (Real.log ‖z‖ - Real.log R) ≤ |ξ * α| * Real.log 4 := by
    calc ξ * α * (Real.log ‖z‖ - Real.log R)
        ≤ |ξ * α * (Real.log ‖z‖ - Real.log R)| := le_abs_self _
      _ = |ξ * α| * |Real.log ‖z‖ - Real.log R| := abs_mul _ _
      _ ≤ |ξ * α| * Real.log 4 := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
  nlinarith

/-- The inserted metric has normalized lower bounds on arbitrarily large
annular crossings, using the same field and metric assignment. -/
theorem IsWholePlaneGFF.ae_frequently_normalized_inserted_far_crossing
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {hC : Ω → (ℂ → ℝ) → ℝ} {hcirc : Ω → ℝ → ℂ → ℝ}
    {γ ξ α : ℝ} {D : Ω → ℂ → ℂ → ℝ}
    (hh : IsWholePlaneGFF P hC hcirc) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (hD : IsLQGMetricOfField P γ ξ α hC D) :
    ∃ s : ℝ, 0 < s ∧ ∀ᵐ ω ∂P, ∀ m : ℕ, ∃ j : ℕ, m ≤ j ∧
      ∀ x y : ℂ, ‖x‖ < 8 ^ j / 4 → 3 * 8 ^ j / 8 ≤ ‖y‖ →
        Real.exp (-(ξ * α) * Real.log (8 ^ j) - |ξ * α| * Real.log 4) *
          (s * (8 ^ j : ℝ) ^ (xiGamma γ * Q γ) *
            Real.exp (xiGamma γ * hcirc ω (8 ^ j) 0)) ≤ D ω y x := by
  obtain ⟨𝔇, h𝔇, hrepr⟩ := hD
  obtain ⟨s, hs, hcross⟩ := hh.ae_frequently_normalized_far_crossing hγ hγ₂ h𝔇
  refine ⟨s, hs, ?_⟩
  filter_upwards [hcross, hrepr] with ω hcross hrepr
  intro m
  obtain ⟨j, hj, hjcross⟩ := hcross m
  refine ⟨j, hj, ?_⟩
  intro x y hx hy
  have hR : (0 : ℝ) < 8 ^ j := by positivity
  have hbound := ofReal_exp_mul_le_weylScaling_of_annulus_crossing
    (D := 𝔇 (hC ω)) (ξ := ξ) (f := fun z => -α * Real.log ‖z‖)
    (r := (8 : ℝ) ^ j / 4) (r' := 3 * (8 : ℝ) ^ j / 8)
    (m := -(ξ * α) * Real.log (8 ^ j) - |ξ * α| * Real.log 4)
    (c := s * (8 ^ j : ℝ) ^ (xiGamma γ * Q γ) *
      Real.exp (xiGamma γ * hcirc ω (8 ^ j) 0))
    (by linarith) (fun z hz₁ hz₂ => log_weight_lower_on_scaled_annulus hR hz₁ hz₂)
    (fun a b ha hb => hjcross a b (by linarith) (by linarith)) (x := y) (y := x) hy hx
  have heq : ENNReal.ofReal (D ω y x) =
      LatticeProb.LQG.weylScaling (𝔇 (hC ω)) ξ (fun z => -α * Real.log ‖z‖) y x :=
    (hrepr y x).2
  rw [← heq] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (hrepr y x).1).mp hbound

/-- The normalized inserted crossing factors diverge when the circle
averages grow sublinearly and the insertion is subcritical. -/
theorem tendsto_inserted_crossing_factor_atTop (s ξ Q α : ℝ) (v : ℕ → ℝ)
    (hs : 0 < s) (hξ : 0 < ξ) (hα : α < Q)
    (hv : ∀ᶠ n : ℕ in atTop, -(((Q - α) * Real.log 8 / 2) * n) ≤ v n) :
    Tendsto (fun j : ℕ => Real.exp (-(ξ * α) * Real.log (8 ^ j) - |ξ * α| * Real.log 4) *
      (s * (8 ^ j : ℝ) ^ (ξ * Q) * Real.exp (ξ * v j))) atTop atTop := by
  let a : ℝ := (Q - α) * Real.log 8 / 2
  have ha : 0 < a := by dsimp [a]; exact div_pos (mul_pos (sub_pos.mpr hα) (Real.log_pos (by norm_num))) (by norm_num)
  let k : ℝ := ξ * a
  have hk : 0 < k := mul_pos hξ ha
  let C : ℝ := s * Real.exp (-|ξ * α| * Real.log 4)
  have hC : 0 < C := mul_pos hs (Real.exp_pos _)
  have hlim : Tendsto (fun j : ℕ => C * Real.exp (k * j)) atTop atTop :=
    ((Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hk)).const_mul_atTop hC)
  refine tendsto_atTop_mono' _ ?_ hlim
  filter_upwards [hv] with j hj
  have hj' : -(a * j) ≤ v j := hj
  have hprod := mul_le_mul_of_nonneg_left hj' hξ.le
  have harg : -|ξ * α| * Real.log 4 + k * j ≤
      (-(ξ * α) * (j * Real.log 8) - |ξ * α| * Real.log 4) +
        (ξ * Q * (j * Real.log 8) + ξ * v j) := by
    dsimp [k, a] at *
    nlinarith
  have hpow : (8 ^ j : ℝ) ^ (ξ * Q) = Real.exp (ξ * Q * (j * Real.log 8)) := by
    rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]
    congr 1
    ring
  have hexp := Real.exp_le_exp.mpr harg
  rw [Real.exp_add, Real.exp_add, Real.exp_add] at hexp
  rw [hpow, Real.log_pow]
  dsimp [C]
  nlinarith [Real.exp_pos (-|ξ * α| * Real.log 4), Real.exp_pos (k * j),
    Real.exp_pos (-(ξ * α) * (j * Real.log 8) - |ξ * α| * Real.log 4),
    Real.exp_pos (ξ * Q * (j * Real.log 8)), Real.exp_pos (ξ * v j)]

/-- Closed balls of the logarithmically inserted whole-plane metric are
almost surely compact when the insertion is subcritical. -/
theorem IsWholePlaneGFF.ae_isCompact_closedBall_inserted
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {hC : Ω → (ℂ → ℝ) → ℝ} {hcirc : Ω → ℝ → ℂ → ℝ}
    {γ ξ α : ℝ} {D : Ω → ℂ → ℂ → ℝ}
    (hh : IsWholePlaneGFF P hC hcirc) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (hα : α < lqgQ γ) (hD : IsLQGMetricOfField P γ ξ α hC D) :
    ∀ᵐ ω ∂P, ∀ z : ℂ, ∀ R : ℝ, IsCompact {w : ℂ | D ω z w ≤ R} := by
  let : IsProbabilityMeasure P := hh.isProbabilityMeasure
  obtain ⟨𝔇, h𝔇, hrepr⟩ := hD
  have hxi : ξ = xiGamma γ := xi_eq_xiGamma_derived γ ξ hγ hγ₂ 𝔇 h𝔇
  have hξ : 0 < ξ := by rw [hxi]; exact LQGMetric.GM.xiGamma_pos hγ
  have hα' : α < Q γ := hα
  let a : ℝ := (Q γ - α) * Real.log 8 / 2
  have ha : 0 < a := by dsimp [a]; exact div_pos (mul_pos (sub_pos.mpr hα')
    (Real.log_pos (by norm_num))) (by norm_num)
  have hgood := ae_eventually_circleAvg_good P (reconstructedGFF hC)
    hh.reconstructedGFF_normalized.1 ha
  have hcircle : ∀ᵐ ω ∂P, ∀ j : ℕ,
      hcirc ω (8 ^ j) 0 = circleAvg (reconstructedGFF hC ω) (8 ^ j) 0 :=
    ae_all_iff.2 fun j => hh.ae_circleAvg_reconstructedGFF (by positivity) 0
  have hzero := hh.ae_circleAvg_one_zero_reconstructedGFF
  have hmetric := ae_isEuclideanLengthMetric_of_metricFieldAxioms P γ ξ α hC hcirc D
    (lqgMetricFieldAxiomsUnivFrozen_derived Ω P γ ξ α hC hcirc) hh hγ hγ₂ hα
    ⟨𝔇, h𝔇, hrepr⟩
  obtain ⟨s, hs, hcross⟩ := hh.ae_frequently_normalized_inserted_far_crossing hγ hγ₂
    (D := D) ⟨𝔇, h𝔇, hrepr⟩
  filter_upwards [hgood, hcircle, hzero, hmetric, hcross] with ω hgood hcircle hzero hmetric hcross
  have havg : ∀ᶠ j : ℕ in atTop, -(a * j) ≤ hcirc ω (8 ^ j) 0 := by
    filter_upwards [hgood] with j hj
    rw [hcircle j]
    simpa only [mul_one, hzero, sub_zero] using hj.le
  have hgrowth := tendsto_inserted_crossing_factor_atTop s ξ (Q γ) α
    (fun j => hcirc ω (8 ^ j) 0) hs hξ hα' havg
  intro z R
  obtain ⟨j₁, hj₁⟩ := (hgrowth.eventually_gt_atTop (R + 1)).exists_forall_of_atTop
  obtain ⟨j₂, hj₂⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 8)).eventually
      (eventually_gt_atTop (4 * ‖z‖))).exists_forall_of_atTop
  obtain ⟨j, hj, hjcross⟩ := hcross (max j₁ j₂)
  have hj₁' : j₁ ≤ j := (le_max_left _ _).trans hj
  have hj₂' : j₂ ≤ j := (le_max_right _ _).trans hj
  have hinside : ‖z‖ < (8 : ℝ) ^ j / 4 := by linarith [hj₂ j hj₂']
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (FirstPassS11.continuous_dist_right hmetric z) continuous_const) ?_
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 3 * 8 ^ j / 8)).subset ?_
  intro w hw
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hn
  push Not at hn
  have hlow := hjcross z w hinside hn.le
  rw [hmetric.symm w z] at hlow
  have hlarge := hj₁ j hj₁'
  rw [← hxi] at hlow
  change D ω z w ≤ R at hw
  linarith

/-- All positive spatial rescalings and positive multiples of the inserted
metric have compact closed balls on the same full-measure event. -/
theorem IsWholePlaneGFF.ae_isCompact_closedBall_inserted_rescale
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {hC : Ω → (ℂ → ℝ) → ℝ} {hcirc : Ω → ℝ → ℂ → ℝ}
    {γ ξ α : ℝ} {D : Ω → ℂ → ℂ → ℝ}
    (hh : IsWholePlaneGFF P hC hcirc) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (hα : α < lqgQ γ) (hD : IsLQGMetricOfField P γ ξ α hC D) :
    ∀ᵐ ω ∂P, ∀ r : ℝ, 0 < r → ∀ c : ℝ, 0 < c → ∀ z : ℂ, ∀ R : ℝ,
      IsCompact {w : ℂ | c * D ω ((r : ℂ) * z) ((r : ℂ) * w) ≤ R} := by
  filter_upwards [hh.ae_isCompact_closedBall_inserted hγ hγ₂ hα hD] with ω hcompact
  intro r hr c hc z R
  let e : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (r : ℂ) (Complex.ofReal_ne_zero.mpr hr.ne')
  have h := e.isCompact_preimage.mpr (hcompact ((r : ℂ) * z) (R / c))
  convert h using 1
  ext w
  change (c * D ω ((r : ℂ) * z) ((r : ℂ) * w) ≤ R) ↔
    (D ω ((r : ℂ) * z) ((r : ℂ) * w) ≤ R / c)
  rw [le_div_iff₀ hc, mul_comm]

/-- Closed balls of the inserted metric are compact for a whole-plane field
on a sample space in any universe. -/
theorem IsWholePlaneGFF.ae_isCompact_closedBall_inserted_univ
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {hC : Ω → (ℂ → ℝ) → ℝ} {hcirc : Ω → ℝ → ℂ → ℝ}
    {γ ξ α : ℝ} {D : Ω → ℂ → ℂ → ℝ}
    (hh : IsWholePlaneGFF P hC hcirc) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (hα : α < lqgQ γ) (hD : IsLQGMetricOfField P γ ξ α hC D) :
    ∀ᵐ ω ∂P, ∀ z : ℂ, ∀ R : ℝ, IsCompact {w : ℂ | D ω z w ≤ R} := by
  obtain ⟨𝔇, h𝔇, hrepr⟩ := hD
  obtain ⟨G0, hG0m, hG0, hG0c⟩ := FirstPassS11aa.exists_good_set hh.ae_continuousOn_circle
  have hGFF' := FirstPassS11aa.isWholePlaneGFF_map_sample hh hG0m hG0 hG0c
  let S := FirstPassS11aa.sample hC hcirc G0 hG0c
  let P' := P.map S
  let D' : FirstPassS11aa.CircleSample → ℂ → ℂ → ℝ := fun t u v =>
    (weylScaling (𝔇 t.1.1) ξ (fun z => -α * Real.log ‖z‖) u v).toReal
  have hfin := (lqgMetricFieldAxiomsUnivFrozen_derived FirstPassS11aa.CircleSample P' γ ξ α
    (fun t => t.1.1) (fun t => t.1.2) hGFF' hγ hγ₂ hα 𝔇 h𝔇).1
  have hD' : IsLQGMetricOfField P' γ ξ α (fun t => t.1.1) D' := by
    refine ⟨𝔇, h𝔇, ?_⟩
    filter_upwards [hfin] with t ht u v
    exact ⟨ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ht.1 u v).ne⟩
  have hcompact := hGFF'.ae_isCompact_closedBall_inserted hγ hγ₂ hα hD'
  have hlift := ae_of_ae_map
    (FirstPassS11aa.measurable_sample hG0m hh.measurable_pairing hh.measurable_circle hG0c).aemeasurable
    (p := fun t : FirstPassS11aa.CircleSample => ∀ z : ℂ, ∀ R : ℝ,
      IsCompact {w : ℂ | D' t z w ≤ R}) hcompact
  filter_upwards [hlift, hG0, hrepr] with ω hcompact hω hrepr
  have heq : D ω = D' (S ω) := by
    funext u v
    dsimp [D', S]
    rw [FirstPassS11aa.sample_fst_eq hG0c hω, ← (hrepr u v).2,
      ENNReal.toReal_ofReal (hrepr u v).1]
  rw [heq]
  exact hcompact


/-- All positive spatial rescalings and positive multiples of the inserted
metric have compact closed balls on one event, in any universe. -/
theorem IsWholePlaneGFF.ae_isCompact_closedBall_inserted_rescale_univ
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {hC : Ω → (ℂ → ℝ) → ℝ} {hcirc : Ω → ℝ → ℂ → ℝ}
    {γ ξ α : ℝ} {D : Ω → ℂ → ℂ → ℝ}
    (hh : IsWholePlaneGFF P hC hcirc) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (hα : α < lqgQ γ) (hD : IsLQGMetricOfField P γ ξ α hC D) :
    ∀ᵐ ω ∂P, ∀ r : ℝ, 0 < r → ∀ c : ℝ, 0 < c → ∀ z : ℂ, ∀ R : ℝ,
      IsCompact {w : ℂ | c * D ω ((r : ℂ) * z) ((r : ℂ) * w) ≤ R} := by
  filter_upwards [hh.ae_isCompact_closedBall_inserted_univ hγ hγ₂ hα hD] with ω hcompact
  intro r hr c hc z R
  let e : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (r : ℂ) (Complex.ofReal_ne_zero.mpr hr.ne')
  have h := e.isCompact_preimage.mpr (hcompact ((r : ℂ) * z) (R / c))
  convert h using 1
  ext w
  change (c * D ω ((r : ℂ) * z) ((r : ℂ) * w) ≤ R) ↔
    (D ω ((r : ℂ) * z) ((r : ℂ) * w) ≤ R / c)
  rw [le_div_iff₀ hc, mul_comm]

end HarmonicBalls
