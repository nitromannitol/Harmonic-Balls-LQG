module

public import HarmonicBalls.Proofs.Sec6.DyadicMeasureScalingLaw

@[expose] public section

/-! # Singular-field size windows at dyadic scales

The imported Section 6 assembly uses Leonardo Bonanno's proof in
`LatticeProb.LQG.Metric.Papers.LM.L3_4M6`. The logarithmic singularity
is controlled by deterministic weight comparisons on annuli away from zero.
-/

namespace HarmonicBalls.Section6

open MeasureTheory Metric Set Filter ProbabilityTheory
open scoped ENNReal

universe u

/-- One pair of size windows works for every inverse dyadic scale and every
annulus separated from the singularity, uniformly over realizations. -/
theorem exists_universal_lqg_size_windows_dyadic
    (hgrowth : LQGVolumeGrowthAllScalesStmt.{u})
    {γ α₀ β : ℝ} (hγ : 0 < γ) (hγ₂ : γ < 2) (hβ : (2 + γ) ^ 2 / 2 < β)
    {Ω₀ : Type u} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    {hC₀ : Ω₀ → (ℂ → ℝ) → ℝ} {hcirc₀ : Ω₀ → ℝ → ℂ → ℝ} {μ₀ : Ω₀ → Measure ℂ}
    (h₀ : IsWholePlaneGFF P₀ hC₀ hcirc₀) (hμ₀ : IsLQGMeasureOfField P₀ γ 0 hcirc₀ μ₀)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ C₁m C₁p C₂m C₂p : ℝ,
      0 < C₁m ∧ 0 < C₁p ∧ 0 < C₂m ∧ 0 < C₂p ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
        (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ) (μ : Ω → Measure ℂ),
        IsWholePlaneGFF P hC hcirc → IsLQGMeasureOfField P γ α₀ hcirc μ →
        LQGMeasureExistence P γ 0 hC hcirc →
        WholePlaneGFFAffineInvariance P hC hcirc → ∀ (n : ℕ) (z : ℂ),
      dyadicScale n / 100 ≤ infDist (0 : ℂ) (annulus z (dyadicScale n / 4) (2 * dyadicScale n)) →
      P {ω | annulusBallMassSize (μ ω) β (dyadicScale n) z /
        (μ ω) (annulus z (dyadicScale n / 4) (2 * dyadicScale n)) ∉
        Icc (ENNReal.ofReal C₁m) (ENNReal.ofReal C₁p)} ≤ δ ∧
      P {ω | annulusGreenPotentialSup (μ ω) z (dyadicScale n / 4) (2 * dyadicScale n) /
        (μ ω) (annulus z (dyadicScale n / 4) (2 * dyadicScale n)) ∉
        Icc (ENNReal.ofReal C₂m) (ENNReal.ofReal C₂p)} ≤ δ := by
  obtain ⟨C₁m, C₁p, C₂m, C₂p, h₁m, h₁p, h₂m, h₂p, h⟩ :=
    exists_universal_wholePlane_size_windows_dyadic hgrowth hγ hγ₂ hβ P₀ h₀ hμ₀ hδ
  let e : ℝ := -(γ * α₀)
  let K : ℝ := ((401 : ℝ) ^ |e|) ^ 2
  have hK : 0 < K := sq_pos_of_pos (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨C₁m / K, K * C₁p, C₂m / K, K * C₂p,
    div_pos h₁m hK, mul_pos hK h₁p, div_pos h₂m hK, mul_pos hK h₂p, ?_⟩
  intro Ω _ P hC hcirc μ hgff hμ hEx hAff n z hd
  have hW := lqgMeasureWeylScaling Ω P γ 0 hC hcirc
  have hQ : (0 : ℝ) < lqgQ γ := by unfold lqgQ; positivity
  obtain ⟨ν, hν⟩ := hEx hgff hγ hγ₂ hQ
  have hweight : ∀ᵐ ω ∂P, (μ ω).restrict {0}ᶜ =
      ((ν ω).withDensity fun x => ENNReal.ofReal (‖x‖ ^ e)).restrict {0}ᶜ := by
    have h1 : ∀ᵐ ω ∂P, IsLQGLimit γ (fieldCircleAverage α₀ (hcirc ω)) (μ ω) := hμ
    filter_upwards [h1, hW hgff hγ hγ₂ hQ ν hν] with ω hω1 hω2
    exact restrict_compl_zero_eq_withDensity hω1 hω2
  have ht := size_window_failure_le_of_singular_weight P
    (β := β) (C₁m := C₁m) (C₁p := C₁p) (C₂m := C₂m) (C₂p := C₂p)
    (dyadicScale_pos n) hd hweight
  have hw := h Ω P hC hcirc ν hgff hν hAff n z
  exact ⟨ht.1.trans hw.1, ht.2.trans hw.2⟩

end HarmonicBalls.Section6
