module

public import HarmonicBalls.Proposed.PfefferMetricScaling

@[expose] public section

/-! # Logarithmic ratios for power laws -/

namespace HarmonicBalls

open Filter Topology Set

/-- For a power law `c x = x ^ s` on `(0, ∞)`, the quotient `log (c (δ r) / c r) / log δ` equals `s` for
`0 < δ < 1` and `r > 0`. -/
theorem log_power_ratio_div_log {s δ r : ℝ} {c : ℝ → ℝ} (hc : ∀ x : ℝ, 0 < x → c x = x ^ s)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hr : 0 < r) :
    Real.log (c (δ * r) / c r) / Real.log δ = s := by
  have hlog : Real.log δ ≠ 0 := (Real.log_neg hδ0 hδ1).ne
  rw [hc (δ * r) (mul_pos hδ0 hr), hc r hr, Real.mul_rpow hδ0.le hr.le,
    mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hr s).ne', Real.log_rpow hδ0,
    mul_div_cancel_right₀ _ hlog]

/-- Exact asymptotic type of (1.10): if `c` is a power law with exponent `s`, and for every `η > 0` the quotient
`log (c (δ r) / c r) / log δ` lies within `η` of `a` for all small `δ > 0` and all `r > 0`, then `s = a`. -/
theorem exponent_eq_of_asymptotic_power {s a : ℝ} {c : ℝ → ℝ} (hc : ∀ x : ℝ, 0 < x → c x = x ^ s)
    (H : ∀ η : ℝ, 0 < η → ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ r : ℝ, 0 < r →
      |Real.log (c (δ * r) / c r) / Real.log δ - a| ≤ η) :
    s = a := by
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  apply eq_of_forall_dist_le
  intro η hη
  obtain ⟨δ, hδ, hδI⟩ := ((H η hη).and hev).exists
  have h1 := hδ 1 one_pos
  rw [log_power_ratio_div_log hc hδI.1 hδI.2 one_pos] at h1
  rw [Real.dist_eq]
  exact h1

end HarmonicBalls
