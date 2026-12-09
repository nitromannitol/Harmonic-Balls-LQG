module

public import HarmonicBalls.FirstPass.Frozen.S11c
public import HarmonicBalls.Proofs.Sec8.ContinuousLocalVersions

@[expose] public section

/-! # Jointly measurable local circle averages from pointwise approximations -/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace HarmonicBalls.S11c

universe u

/-- Joint measurable version of the local circle averages of the whole-plane GFF on an open set `D`.
If each circle average `h_r(z)` (with `closedBall z r ⊆ D`), shifted by a fixed bump pairing `(h, ρ)`, is an in-probability
limit of mean-zero pairings with test functions in `D`, then there is a version `d` of `(ω, z) ↦ h_r(z) - (h, ρ)`,
jointly measurable for the observation σ-algebra of `D`, which is a.s. equal to it for all admissible `z`. -/
theorem exists_joint_local_circleAverage_version
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α₀ : ℝ}
    {hC : Ω → (ℂ → ℝ) → ℝ} {hcirc : Ω → ℝ → ℂ → ℝ}
    (hGFF : IsWholePlaneGFF P hC hcirc) {D : Set ℂ} (hD : IsOpen D) {r : ℝ} (hr : 0 < r)
    {ρ : ℂ → ℝ}
    (happrox : ∀ z, closedBall z r ⊆ D → ∃ φ : ℕ → ℂ → ℝ,
      (∀ n, IsTestFunction D (φ n) ∧ ∫ x, φ n x = 0) ∧
      TendstoInMeasure P (fun n ω => fieldPairing α₀ (hC ω) (φ n)) atTop
        (fun ω => fieldCircleAverage α₀ (hcirc ω) r z - fieldPairing α₀ (hC ω) ρ)) :
    ∃ d : Ω → ℂ → ℝ,
      @Measurable (Ω × ℂ) ℝ ((Section6.fieldSigmaAlgebraModConst α₀ hC D).prod inferInstance) _
        (Function.uncurry d) ∧
      ∀ᵐ ω ∂P, ∀ z, closedBall z r ⊆ D →
        d ω z = fieldCircleAverage α₀ (hcirc ω) r z - fieldPairing α₀ (hC ω) ρ := by
  apply exists_joint_local_version_of_pointwise
    (Section6.fieldSigmaAlgebraModConst α₀ hC D) (isOpen_centers_closedBall_subset r hD)
  · filter_upwards [hGFF.ae_continuous_fieldCircleAverage α₀ hr] with ω hω
    exact hω.sub continuous_const
  · intro z hz
    obtain ⟨φ, hφ, hlim⟩ := happrox z hz
    exact exists_measurable_version_of_tendstoInMeasure _ _ _
      (fun n => measurable_fieldPairing_modConst α₀ hC _ (φ n) (hφ n)) hlim

end HarmonicBalls.S11c
