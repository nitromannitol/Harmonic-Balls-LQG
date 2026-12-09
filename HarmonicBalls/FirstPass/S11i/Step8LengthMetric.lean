module

public import Mathlib
public import HarmonicBalls.Defs.LQGMetric
public import HarmonicBalls.Proposed.LQG

@[expose] public section

/-!
# Length-metric property of the physical metric `Dα` (Step 8)

`IsEuclideanLengthMetric (Dα ω)` is the hypothesis `hLen` of `ae_fitting_eventually_of_decoders`
(`FirstPass/S11i/Step8Fitting.lean`). It is not part of `SatisfiesLQGMetricAxioms` (`Defs/LQGMetric.lean`): axioms I-IV
are stated for `h^ℂ + f` with `f` continuous, not for the log-singular field `h^ℂ - α₀ log|·|`. So it is obtained from
the Proposed input `LQGMetricFieldAxioms` (`Proposed/LQG.lean`), item I (Fact 2.2 I for the field of the paper,
Gwynne-Miller 2021, Theorem 1.2 and Remark 1.5; Dubédat-Falconet-Gwynne-Pfeffer-Sun 2020, Theorem 1.10).
That input is an explicit hypothesis and is used here only as an explicit hypothesis.
-/

namespace HarmonicBalls.FirstPassS11iStep8LengthMetric

open MeasureTheory

/-- **Physical metric as the real part of the Weyl scaling.** If `D ω` is the physical metric of `h^ℂ - α₀ log|·|`
for the LQG metric `𝔇` (its `ENNReal` Weyl scaling is nonnegative and the real function `D ω` is nonnegative), then
almost surely `D ω = (weylScaling (𝔇 (hC ω)) ξ (-α₀ log|·|)).toReal` as functions. This is the form in which the
decoder clause of `LocalMetricReplacementStmt` (`S11r/LocalMetricReplacement.lean`) is stated. -/
theorem ae_eq_toReal_weylScaling {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ α₀ : ℝ} {hC : Ω → (ℂ → ℝ) → ℝ} {D : Ω → ℂ → ℂ → ℝ}
    {𝔇 : ((ℂ → ℝ) → ℝ) → ℂ → ℂ → ℝ}
    (hDω : ∀ᵐ ω ∂P, ∀ u v, 0 ≤ D ω u v ∧
      ENNReal.ofReal (D ω u v) = weylScaling (𝔇 (hC ω)) ξ (fun x => -α₀ * Real.log ‖x‖) u v) :
    ∀ᵐ ω ∂P, D ω = fun u v => (weylScaling (𝔇 (hC ω)) ξ (fun x => -α₀ * Real.log ‖x‖) u v).toReal := by
  filter_upwards [hDω] with ω hω
  funext u v
  rw [← (hω u v).2, ENNReal.toReal_ofReal (hω u v).1]

/-- **Fact 2.2 I for the physical metric.** Let `D` be the physical metric `D_α` of the field `h^ℂ - α₀ log|·|`,
given as the Weyl scaling of an LQG metric `𝔇` (`IsLQGMetric γ ξ 𝔇`, the same `𝔇` as in the decoder clauses), with
`hC` the pairings of a whole-plane GFF. Under the Proposed input `LQGMetricFieldAxioms` (item I, used as a hypothesis), almost surely `D_α` is a Euclidean length metric. -/
theorem ae_isEuclideanLengthMetric_of_fieldAxioms {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {γ ξ α₀ : ℝ} {hC : Ω → (ℂ → ℝ) → ℝ} {hcirc : Ω → ℝ → ℂ → ℝ} {D : Ω → ℂ → ℂ → ℝ}
    (hFact : LQGMetricFieldAxioms P γ ξ α₀ hC hcirc)
    (hGFF : IsWholePlaneGFF P hC hcirc) (hγ0 : 0 < γ) (hγ2 : γ < 2) (hα : α₀ < lqgQ γ)
    {𝔇 : ((ℂ → ℝ) → ℝ) → ℂ → ℂ → ℝ} (hL : IsLQGMetric γ ξ 𝔇)
    (hDω : ∀ᵐ ω ∂P, ∀ u v, 0 ≤ D ω u v ∧
      ENNReal.ofReal (D ω u v) = weylScaling (𝔇 (hC ω)) ξ (fun x => -α₀ * Real.log ‖x‖) u v) :
    ∀ᵐ ω ∂P, IsEuclideanLengthMetric (D ω) := by
  filter_upwards [(hFact hGFF hγ0 hγ2 hα 𝔇 hL).1, ae_eq_toReal_weylScaling hDω] with ω hI hfun
  rw [hfun]
  exact hI.2

end HarmonicBalls.FirstPassS11iStep8LengthMetric

