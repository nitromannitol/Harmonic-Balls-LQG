module

public import HarmonicBalls.Proofs.GFF.CommonContinuousCircleLQGVersion
public import HarmonicBalls.Proofs.Sec8.PhaseTorus
public import HarmonicBalls.Defs.LQG
public import HarmonicBalls.FirstPass.S8c.TorusTail

@[expose] public section

/-! # Frozen inputs of the Lemma 8.2 route

Two EXTERNAL facts: they are general GMC and ergodic-theory
facts, not statements about this paper's clusters, odometers, harmonic balls or IDLA processes. Each is stated in the
weakest form used by the profile instance of `LocalPhaseTailStep` (`FirstPass/S8d.lean`, to come). -/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace HarmonicBalls

universe u

/-- A measurable version of the continuous circle-average profile determines the random area measure by a measurable map. The measure agrees with that map almost surely. -/
def LQGMeasureOfProfileMeasurableFrozen : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (γ α : ℝ)
    (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ) (μ : Ω → Measure ℂ)
    (F : Ω → C(CircleParameter, ℝ)),
    IsWholePlaneGFF P hC hcirc → IsLQGMeasureOfField P γ α hcirc μ → Measurable F →
    (∀ p : CircleParameter, (fun ω => F ω p) =ᵐ[P] fun ω => hcirc ω p.1 p.2) →
    ∃ Dec : C(CircleParameter, ℝ) → Measure ℂ, Measurable Dec ∧
      (∀ᵐ ω ∂P, μ ω = Dec (F ω)) ∧
      (∀ᵐ y ∂(P.map F), IsLQGLimit γ (fieldCircleAverage α (circleProfile y)) (Dec y))

/-- The product of an ergodic transformation with doubling on the two-dimensional torus is ergodic with respect to the product probability measure. Torus doubling is mixing. -/
def PhaseTorusDoublingProductErgodicFrozen : Prop :=
  ∀ (Y : Type u) [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] (T : Y → Y),
    MeasurePreserving T ν ν → Ergodic T ν →
    Ergodic (fun p : PhaseTorus × Y => (phaseTorusDouble p.1, T p.2)) (phaseTorusFieldMeasure ν)

/-- Two locally finite Borel measures on the plane agree if their integrals agree on continuous compactly supported functions. -/
def RadonIntegralUniqueFrozen : Prop :=
  ∀ (m m' : Measure ℂ), IsLocallyFiniteMeasure m → IsLocallyFiniteMeasure m' →
    (∀ f : ℂ → ℝ, Continuous f → HasCompactSupport f → ∫ z, f z ∂m = ∫ z, f z ∂m') → m = m'

end HarmonicBalls
