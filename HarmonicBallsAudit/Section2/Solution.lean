module

public import HarmonicBalls.Proofs.GFF.Section2Facts

@[expose] public section

universe u

namespace HarmonicBallsAudit.Section2

theorem area_measure : HarmonicBalls.LQGMeasureFact.{u} := HarmonicBalls.lqgMeasureFact_holds

theorem metric : HarmonicBalls.LQGMetricFact.{u} := HarmonicBalls.lqgMetricFact_holds

end HarmonicBallsAudit.Section2
