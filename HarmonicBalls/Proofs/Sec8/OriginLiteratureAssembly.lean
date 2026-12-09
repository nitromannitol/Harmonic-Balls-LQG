module

public import HarmonicBalls.Proofs.Sec8.OriginExplicitInputAssembly
public import HarmonicBalls.Proofs.Sec2.Assembly

@[expose] public section

/-! # Lemma 8.3 from Proposition 2.5 and explicit LQG inputs

The imported Section 8 proof uses Leonardo Bonanno's
`LatticeProb.Prob.ErgodicTheorems.Birkhoff` formalization of the ergodic theorem.
-/

namespace HarmonicBalls

open MeasureTheory

universe u

/-- The origin good-scale statement follows from the Green-potential clause
of Proposition 2.5 and the displayed staged LQG inputs. -/
theorem originManyGoodScalesStmt_of_literature
    (hholder : GreenPotentialHolderStmt.{u})
    (hDG : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (γ : ℝ)
      (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ),
      WholePlaneLQGBallMassBounds P γ hC hcirc)
    (hatom : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (γ α : ℝ)
      (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ),
      LQGMeasureNonatomic P γ α hC hcirc)
    (hAff : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
      (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ),
      WholePlaneGFFAffineInvariance P hC hcirc)
    (hCC : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (γ α : ℝ)
      (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ),
      LQGMeasureCoordChange P γ α hC hcirc)
    (hex : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (γ : ℝ)
      (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ),
      LQGMeasureExistence P γ 0 hC hcirc)
    (hW : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (γ : ℝ)
      (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ),
      LQGMeasureWeylScaling P γ 0 hC hcirc) : OriginManyGoodScalesStmt.{u} := by
  have hCC₀ : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (γ : ℝ)
      (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ),
      LQGMeasureCoordChange P γ 0 hC hcirc := fun Ω _ P γ hC hcirc => hCC Ω P γ 0 hC hcirc
  have hN₀ : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (γ : ℝ)
      (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ),
      LQGMeasureNonatomic P γ 0 hC hcirc := fun Ω _ P γ hC hcirc => hatom Ω P γ 0 hC hcirc
  exact originManyGoodScalesStmt_of_explicit_inputs hholder
    (lqgVolumeGrowthAllScalesStmt_of_literature hDG hAff hCC₀ hW hex hatom)
    hN₀ hAff hCC hex hW

end HarmonicBalls
