import HarmonicBalls.FirstPass.Cited.Section2Facts
import HarmonicBalls.FirstPass.Phase2.CircleAverageLocalityLinkDerived
import HarmonicBalls.FirstPass.Phase2.CoordChangeHolds
import HarmonicBalls.FirstPass.Phase2.FieldAxiomsConsequencesDerived
import HarmonicBalls.FirstPass.Phase2.LQGMeasureExistenceDerived
import HarmonicBalls.FirstPass.Phase2.NonatomicHolds
import HarmonicBalls.FirstPass.Phase2.WeylExponentOfDG20
import HarmonicBalls.Proofs.GFF.LQGMeasureContinuumConvergence
import HarmonicBalls.Proofs.GFF.LQGMetricUniquenessDerived
import HarmonicBalls.Proofs.Sec6.LQGWeylScaling

/-! # The proved forms of Facts 2.1 and 2.2 -/

open MeasureTheory Set

universe u

namespace HarmonicBalls

/-- Fact 2.1 with convergence along all radii, dyadic Weyl scaling and affine covariance. -/
theorem lqgMeasureFact_holds : LQGMeasureFact.{u} := by
  intro Ω _ P γ α hC hcirc
  refine ⟨lqgMeasureExistence_derived P γ α hC hcirc, lqgMeasureNonatomic_holds Ω P γ α hC hcirc,
    lqgMeasureLocality_derived γ α Ω P hC hcirc, Section6.lqgMeasureWeylScaling Ω P γ α hC hcirc,
    lqgMeasureCoordChange_holds Ω P γ α hC hcirc, ?_⟩
  intro hh hγ hγ2 hα μ hμ
  filter_upwards [ae_tendsto_integral_singular_lqgApprox_continuum_all
    ((LPBridge.isWholePlaneGFF_iff P hC hcirc).1 hh) hγ hγ2 hα
    ((LPBridge.isLQGMeasureOfField_iff P γ α hcirc μ).1 hμ)] with ω hω
  exact fun f hf hfs _ => hω f hf hfs

/-- Fact 2.2 with existence, uniqueness, field axioms I–IV and the LFPP Weyl exponent. -/
theorem lqgMetricFact_holds : LQGMetricFact.{u} :=
  ⟨lqgMetricExistenceUniqueness_derived, lqgMetricFieldAxioms_forall_derived, xi_eq_xiGamma_derived⟩

end HarmonicBalls
