module

public import HarmonicBalls.FirstPass.Cited.Section2Facts
public import HarmonicBalls.FirstPass.Phase2.CircleAverageLocalityLinkDerived
public import HarmonicBalls.FirstPass.Phase2.CoordChangeHolds
public import HarmonicBalls.FirstPass.Phase2.FieldAxiomsConsequencesDerived
public import HarmonicBalls.FirstPass.Phase2.LQGMeasureExistenceDerived
public import HarmonicBalls.FirstPass.Phase2.NonatomicHolds
public import HarmonicBalls.FirstPass.Phase2.WeylExponentOfDG20
public import HarmonicBalls.Proofs.GFF.LQGMeasureContinuumWeylScaling
public import HarmonicBalls.Proofs.GFF.LQGMetricUniquenessDerived

@[expose] public section

/-! # The proved forms of Facts 2.1 and 2.2 -/

open MeasureTheory Set

universe u

namespace HarmonicBalls

/-- Fact 2.1 with convergence and Weyl scaling along all radii, and dyadic affine covariance. -/
theorem lqgMeasureFact_holds : LQGMeasureFact.{u} := by
  intro Ω _ P γ α hC hcirc
  refine ⟨lqgMeasureExistence_derived P γ α hC hcirc, lqgMeasureNonatomic_holds Ω P γ α hC hcirc,
    lqgMeasureLocality_derived γ α Ω P hC hcirc, Section6.lqgMeasureWeylScaling Ω P γ α hC hcirc,
    lqgMeasureCoordChange_holds Ω P γ α hC hcirc, ?_⟩
  intro hh hγ hγ2 hα μ hμ
  filter_upwards [ae_tendsto_integral_singular_lqgApprox_continuum_all
    ((LPBridge.isWholePlaneGFF_iff P hC hcirc).1 hh) hγ hγ2 hα
    ((LPBridge.isLQGMeasureOfField_iff P γ α hcirc μ).1 hμ),
    ae_tendsto_integral_lqgApprox_continuum_add_continuous hh hγ hγ2 hα hμ] with ω hω hshift
  exact ⟨fun φ hφ hφc _ => hω φ hφ hφc,
    fun f hf φ hφ hφc _ => hshift f hf φ hφ hφc⟩

/-- Fact 2.2 with existence, uniqueness, field axioms I–IV and the LFPP Weyl exponent. -/
theorem lqgMetricFact_holds : LQGMetricFact.{u} :=
  ⟨lqgMetricExistenceUniqueness_derived, lqgMetricFieldAxioms_forall_derived, xi_eq_xiGamma_derived⟩

end HarmonicBalls
