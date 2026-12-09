module

public import HarmonicBalls.FirstPass.S11h.ThirdEventMeasurable

@[expose] public section

/-! # Measurability of the internal metric with a logarithmic insertion -/

namespace HarmonicBalls

open MeasureTheory Set Metric Filter
open scoped ENNReal

universe u

/-- Field-level a.s. measurability of `ω ↦ D^W(q, q')` for an LQG metric `D` of `hC` with insertion `α₀ < Q`
(`LQGInternalMetricWeylAeMeasurableFrozen` at `f = 0`, with `D = toReal (weylScaling 𝔇(hC))` almost surely). -/
theorem aemeasurable_internalMetric_alpha {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {γ ξ α₀ : ℝ} {hC : Ω → (ℂ → ℝ) → ℝ} {hcirc : Ω → ℝ → ℂ → ℝ} {D : Ω → ℂ → ℂ → ℝ}
    (hAe : LQGInternalMetricWeylAeMeasurableFrozen.{u}) (hgff : IsWholePlaneGFF P hC hcirc)
    (hγ : 0 < γ) (hγ2 : γ < 2) (hα : α₀ < lqgQ γ) (hD : IsLQGMetricOfField P γ ξ α₀ hC D)
    {W : Set ℂ} (hW : IsOpen W) (q q' : ℂ) :
    AEMeasurable (fun ω => internalMetric (D ω) W q q') P := by
  obtain ⟨𝔇, h𝔇, hDae⟩ := hD
  obtain ⟨Φ, hΦm, hΦ⟩ := hAe γ ξ α₀ Ω P hC hcirc 𝔇 hgff hγ hγ2 hα h𝔇 W hW q q'
  have hDeq : ∀ᵐ ω ∂P, D ω = fun u v =>
      (weylScaling (𝔇 (hC ω)) ξ (fun x => -α₀ * Real.log ‖x‖) u v).toReal := by
    filter_upwards [hDae] with ω hω
    funext u v
    obtain ⟨hnn, heq⟩ := hω u v
    rw [← heq, ENNReal.toReal_ofReal hnn]
  have h0 : ∀ᵐ ω ∂P, Φ (hC ω) =
      internalMetric (fun u v => (weylScaling (𝔇 (hC ω)) ξ (fun x => -α₀ * Real.log ‖x‖) u v).toReal) W q q' := by
    filter_upwards [hΦ (fun _ => 0) continuous_const] with ω hω
    rw [addFunPairing_const_zero] at hω
    exact hω
  have hmeasΦ : Measurable fun ω => Φ (hC ω) := hΦm.comp (measurable_hC_distribution hgff)
  refine hmeasΦ.aemeasurable.congr ?_
  filter_upwards [h0, hDeq] with ω h0ω hDω
  show Φ (hC ω) = internalMetric (D ω) W q q'
  rw [hDω, h0ω]

end HarmonicBalls
