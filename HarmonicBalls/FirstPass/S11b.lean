module

public import HarmonicBalls.FirstPass.S11b.Counting
public import HarmonicBalls.Draft.Section11
public import HarmonicBalls.Proposed.LQG

@[expose] public section

/-! # The subcritical insertion and separation of a concentric annulus -/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace HarmonicBalls

open FirstPassS11 FirstPassS11b

/-- `γ < Q = 2/γ + γ/2` for `0 < γ < 2` (the rooted field with `α = γ` is admissible). -/
lemma lt_lqgQ_self {γ : ℝ} (h0 : 0 < γ) (h2 : γ < 2) : γ < lqgQ γ := by
  unfold lqgQ
  have h : γ / 2 < 2 / γ := by
    rw [div_lt_div_iff₀ (by norm_num) h0]
    nlinarith
  linarith

/-- The annulus `𝔸_{r,6r}(0) = {r < |w| < 6r}` lies at distance at least `r` from `0`. -/
lemma le_infDist_origin_annulus {r : ℝ} (hr : 0 < r) :
    r ≤ Metric.infDist (0 : ℂ) (annulus 0 r (6 * r)) := by
  have hmem : ∀ y ∈ annulus 0 r (6 * r), r < ‖y‖ := by
    intro y hy
    have hy2 : y ∉ Metric.closedBall (0 : ℂ) r := by
      unfold annulus at hy
      exact hy.2
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy2
    exact hy2
  have hne : (annulus 0 r (6 * r)).Nonempty := by
    refine ⟨((3 * r : ℝ) : ℂ), ?_⟩
    unfold annulus
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    · rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by linarith),
        not_le]
      linarith
  by_contra hcon
  obtain ⟨y, hy, hlt⟩ := (Metric.infDist_lt_iff hne).1 (not_le.1 hcon)
  have hyr := hmem y hy
  rw [dist_zero_left] at hlt
  linarith

end HarmonicBalls
