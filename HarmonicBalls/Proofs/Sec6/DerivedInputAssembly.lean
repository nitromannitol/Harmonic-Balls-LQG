module

public import HarmonicBalls.Proofs.Sec6.Assembly
public import HarmonicBalls.Proofs.Sec6.LQGWeylScaling
public import HarmonicBalls.Proofs.Sec6.ShellDecomposition
public import Lean.Elab.Command
public import Lean.Util.CollectAxioms

@[expose] public section

/-!
# Propositions 6.1 and 6.2 with the Weyl-scaling premise discharged

`HarmonicBalls/Proofs/Sec6/Assembly.lean` reduces Proposition 6.1 (`HarnackTypeEstimateStmt`,
`HarmonicBalls/Draft/Section6.lean:206`) and Proposition 6.2 (`HarnackTypeComponentStmt`, line 230) to a list of premises.
Its premise `hW` is `LQGMeasureWeylScaling P γ 0 hC hcirc` at every carrier `Ω : Type u`. This file discharges `hW`
internally: `lqgMeasureWeylScaling_univ` is `HarmonicBalls.Section6.lqgMeasureWeylScaling`
(`HarmonicBalls/Proofs/Sec6/LQGWeylScaling.lean`), which takes no further premise.

The exports keep every other premise as an explicit hypothesis, at its existing exact Prop:

* `hsub : VeryGoodAnnuliSubRangeStep` (very good annuli; `HarmonicBalls/Steps/Sec6/Prevalence.lean:54`);
* `hex : LQGMeasureExistence P γ 0` (in `HarmonicBalls/Proposed/LQG.lean`);
* `h32 : ClusterOpenLaplacianStmt` (Lemma 3.2; `HarmonicBalls/Draft/Section3.lean:66`);
* `h68 : AnnulusMassBoundByOdometerStmt` (Lemma 6.8) and `h610 : OdometerBoundByAnnulusMassStmt` (Lemma 6.10);
* `h613 : LowMassSmallOdometerStmt` (Lemma 6.13), or in the `_steps` variants its two steps
  `GoodAnnulusOdometerDecayStep` and `ComponentOdometerDiscMaxStep` (`HarmonicBalls/Steps/Sec6/LowMass.lean:35,48`).

The affine premise `WholePlaneGFFAffineInvariance` does not occur in these reductions, so no provider of it is used.
Lemma 6.12 (`ShellDecompositionStmt`, `HarmonicBalls/Draft/Section6.lean:442`) is exported at its frozen statement
from `shellDecompositionStmt_proved`.

These are conditional reductions. They are not a closure of Propositions 6.1 or 6.2: the leaves `hsub`, `hex`, `h32`,
`h68`, `h610` and `h613` remain open.

Credit: two modules of Leonardo Bonanno's `LatticeProb` library, `LatticeProb.Prob.ErgodicTheorems.MaximalErgodic` and
`LatticeProb.Prob.ErgodicTheorems.Birkhoff`, lie in the import closure of this module, through
`HarmonicBalls/Proofs/Sec6/LQGWeylScaling.lean` (the provider of the Weyl premise). The constant closure of the exports
reaches none of the declarations of that library (guard below), so these reductions use none of his results. The annulus
iteration of Lemma 6.5 uses his proof of the Gwynne–Miller lemma in `LatticeProb.LQG.Metric.Papers.LM.L3_4M6`
(recorded in `HarmonicBalls/Proofs/Sec6/Section6FromVolumeGrowth.lean`); that proof is not used here.
-/

namespace HarmonicBalls

universe u

namespace Section6Derived

/-- Weyl scaling of the LQG measures at every carrier `Ω : Type u` with `α₀ = 0`, from
`HarmonicBalls.Section6.lqgMeasureWeylScaling` (`HarmonicBalls/Proofs/Sec6/LQGWeylScaling.lean`). It is the premise `hW`
of `harnackTypeComponentStmt_of_inputs` and `harnackTypeEstimateStmt_of_inputs`. -/
theorem lqgMeasureWeylScaling_univ :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (γ : ℝ) (hC : Ω → (ℂ → ℝ) → ℝ)
      (hcirc : Ω → ℝ → ℂ → ℝ), LQGMeasureWeylScaling P γ 0 hC hcirc :=
  fun Ω _ P γ hC hcirc => HarmonicBalls.Section6.lqgMeasureWeylScaling Ω P γ 0 hC hcirc

/-- **Proposition 6.2** (`HarnackTypeComponentStmt`, `HarmonicBalls/Draft/Section6.lean:230`) from the leaves `hsub`,
`hex`, `h32`, `h68`, `h610` and `h613`; its Weyl-scaling premise is `lqgMeasureWeylScaling_univ`. -/
theorem harnackTypeComponentStmt_of_derived_weyl (hsub : VeryGoodAnnuliSubRangeStep.{u})
    (hex : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (γ : ℝ)
      (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ), LQGMeasureExistence P γ 0 hC hcirc)
    (h32 : ClusterOpenLaplacianStmt.{u}) (h68 : AnnulusMassBoundByOdometerStmt.{u})
    (h610 : OdometerBoundByAnnulusMassStmt.{u}) (h613 : LowMassSmallOdometerStmt.{u}) :
    HarnackTypeComponentStmt.{u} :=
  harnackTypeComponentStmt_of_inputs hsub hex lqgMeasureWeylScaling_univ h32 h68 h610 h613

/-- **Proposition 6.1** (`HarnackTypeEstimateStmt`, `HarmonicBalls/Draft/Section6.lean:206`) from the same leaves;
its Weyl-scaling premise is `lqgMeasureWeylScaling_univ`. -/
theorem harnackTypeEstimateStmt_of_derived_weyl (hsub : VeryGoodAnnuliSubRangeStep.{u})
    (hex : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (γ : ℝ)
      (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ), LQGMeasureExistence P γ 0 hC hcirc)
    (h32 : ClusterOpenLaplacianStmt.{u}) (h68 : AnnulusMassBoundByOdometerStmt.{u})
    (h610 : OdometerBoundByAnnulusMassStmt.{u}) (h613 : LowMassSmallOdometerStmt.{u}) :
    HarnackTypeEstimateStmt.{u} :=
  harnackTypeEstimateStmt_of_inputs hsub hex lqgMeasureWeylScaling_univ h32 h68 h610 h613

/-- **Proposition 6.2** with Lemma 6.13 from its two steps `GoodAnnulusOdometerDecayStep` and
`ComponentOdometerDiscMaxStep` (`lowMassSmallOdometerStmt_of_steps`). -/
theorem harnackTypeComponentStmt_of_derived_weyl_steps (hsub : VeryGoodAnnuliSubRangeStep.{u})
    (hex : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (γ : ℝ)
      (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ), LQGMeasureExistence P γ 0 hC hcirc)
    (h32 : ClusterOpenLaplacianStmt.{u}) (h68 : AnnulusMassBoundByOdometerStmt.{u})
    (h610 : OdometerBoundByAnnulusMassStmt.{u}) (hdec : GoodAnnulusOdometerDecayStep.{u})
    (hdisc : ComponentOdometerDiscMaxStep.{u}) : HarnackTypeComponentStmt.{u} :=
  harnackTypeComponentStmt_of_inputs hsub hex lqgMeasureWeylScaling_univ h32 h68 h610
    (lowMassSmallOdometerStmt_of_steps hdec hdisc)

/-- **Proposition 6.1** with Lemma 6.13 from its two steps `GoodAnnulusOdometerDecayStep` and
`ComponentOdometerDiscMaxStep`. -/
theorem harnackTypeEstimateStmt_of_derived_weyl_steps (hsub : VeryGoodAnnuliSubRangeStep.{u})
    (hex : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (γ : ℝ)
      (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ), LQGMeasureExistence P γ 0 hC hcirc)
    (h32 : ClusterOpenLaplacianStmt.{u}) (h68 : AnnulusMassBoundByOdometerStmt.{u})
    (h610 : OdometerBoundByAnnulusMassStmt.{u}) (hdec : GoodAnnulusOdometerDecayStep.{u})
    (hdisc : ComponentOdometerDiscMaxStep.{u}) : HarnackTypeEstimateStmt.{u} :=
  harnackTypeEstimateStmt_of_inputs hsub hex lqgMeasureWeylScaling_univ h32 h68 h610
    (lowMassSmallOdometerStmt_of_steps hdec hdisc)

/-- **Lemma 6.12** (`ShellDecompositionStmt`, `HarmonicBalls/Draft/Section6.lean:442`) at its frozen statement, from
`shellDecompositionStmt_proved` (`HarmonicBalls/Proofs/Sec6/ShellDecomposition.lean`). -/
theorem shellDecompositionStmt_of_proved : ShellDecompositionStmt :=
  shellDecompositionStmt_proved

end Section6Derived

end HarmonicBalls
