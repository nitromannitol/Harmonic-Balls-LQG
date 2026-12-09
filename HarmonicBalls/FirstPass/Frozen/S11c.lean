module

public import HarmonicBalls.Draft.Section11

@[expose] public section

/-! # Quantum mass, internal metric and changes of field

The statements describe small dyadic cells, Cameron–Martin shifts and the measurable reconstruction of local measures. -/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace HarmonicBalls

universe u

/-- The Weyl shift of an LQG pair `(ν, d)` (a measure and a metric on `ℂ`) by a function `f`: the measure acquires
the density `exp (γ f)` and the metric is the `d`-length weighted metric with weight `exp (ξ f)`, that is
`weylScaling d ξ f` (`Defs/LQGMetric.lean`). Paper Facts 2.1 and 2.2 give this as the transformation of
`(μ_h, D_h)` under `h ↦ h + f`. Caveat: the metric component is real-valued, so `toReal` is applied; the frozen
statement below is used only where the weighted distances are finite. -/
noncomputable def weylShiftPair (γ ξ : ℝ) (f : ℂ → ℝ) (p : Measure ℂ × (ℂ → ℂ → ℝ)) :
    Measure ℂ × (ℂ → ℂ → ℝ) :=
  (p.1.withDensity (fun z => ENNReal.ofReal (Real.exp (γ * f z))),
    fun u v => (weylScaling p.2 ξ f u v).toReal)

/-- The enlargement `Ŝ` of the dyadic cell `closedDyadicSquare n j k` used in the proof of Lemma 11.10 (paper
line 3010): the closed square with the same centre and side `2^{-n} + 2^{-n-2}`. -/
def enlargedDyadicCell (n j k : ℤ) : Set ℂ :=
  {z : ℂ | |z.re - ((j : ℝ) + 1 / 2) * (2 : ℝ) ^ (-n)| ≤ ((2 : ℝ) ^ (-n) + (2 : ℝ) ^ (-n - 2)) / 2 ∧
    |z.im - ((k : ℝ) + 1 / 2) * (2 : ℝ) ^ (-n)| ≤ ((2 : ℝ) ^ (-n) + (2 : ℝ) ^ (-n - 2)) / 2}

/-- Small internal diameter of the enlarged dyadic cells, simultaneously for all cells of one
level inside a closed dyadic square `S2` disjoint from the unit circle, in inner-probability form.
Why it holds (as printed): each cell has internal diameter tending to zero in probability as the level grows
(the pointwise small-scale continuity of the LQG metric).
Attribution: Dubédat-Falconet-Gwynne-Pfeffer-Sun, *Weak LQG metrics and Liouville first passage percolation*, arXiv:1905.00380v2. Quantitative locators: Proposition 3.10 (p. 34, internal square-diameter moments up to the boundary); Lemmas 3.19-3.20 (pp. 45-46, quantitative and simultaneous small-square estimates); Proposition 3.17 (pp. 43-44, admissible logarithmic singularity); equations (3.63) (failure tail) and (3.67) (simultaneous control). The simultaneous statement over the dyadic cells of level N is supplied by (3.63) and (3.67), not by a bare union bound. Source as cited by paper `dubedat2020weak` in the proof of Lemma 11.10 (paper lines 3010-3016). Used by: firstPass_11_10. The axioms
force ξ > 0, and quantitative square estimates and summable insertion bounds give the simultaneous inner-probability
statement. Source: consequence of DFGPS, arXiv:1905.00380v2, p. 34, Proposition 3.10; pp.
43-44, Proposition 3.17; pp. 45-46, Lemmas 3.19-3.20, (3.63), (3.67). -/
def DyadicCellDiamSmallFrozen : Prop :=
  ∀ (γ α₀ ξ : ℝ), 0 < γ → γ < 2 → α₀ < lqgQ γ →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ)
    (D : Ω → ℂ → ℂ → ℝ), IsWholePlaneGFF P hC hcirc → IsLQGMetricOfField P γ ξ α₀ hC D →
  ∀ S2 : Set ℂ, IsClosedDyadicSquare S2 → Disjoint S2 (sphere 0 1) →
  ∀ ε η : ℝ, 0 < ε → 0 < η →
  ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ A ⊆ {ω | ∀ j k : ℤ, closedDyadicSquare (N : ℤ) j k ⊆ S2 →
        ∀ u ∈ enlargedDyadicCell (N : ℤ) j k ∩ S2, ∀ v ∈ enlargedDyadicCell (N : ℤ) j k ∩ S2,
          internalMetric (D ω) (enlargedDyadicCell (N : ℤ) j k ∩ S2) u v ≤ ENNReal.ofReal ε},
      MeasurableSet A ∧ ENNReal.ofReal (1 - η) ≤ P A

/-- A closed axis-parallel rectangle `[a₁,a₂] × [b₁,b₂]` in `ℂ` (closed dyadic squares are special cases). -/
def IsClosedRectangle (R : Set ℂ) : Prop :=
  ∃ a₁ a₂ b₁ b₂ : ℝ, a₁ < a₂ ∧ b₁ < b₂ ∧ R = Icc a₁ a₂ ×ℂ Icc b₁ b₂

/-- A connected finite union of nondegenerate closed rectangles almost surely has finite internal diameter. Away from zero the boundary estimates give finite square coverings. Near zero the dyadic shell bounds are summable because ξ(Q − α₀) > 0. See Dubédat–Falconet–Gwynne–Pfeffer–Sun, arXiv:1905.00380v2, Propositions 3.10 and 3.17. -/
def ConnectedSquareUnionDiamFiniteFrozen : Prop :=
  ∀ (γ α₀ ξ : ℝ), 0 < γ → γ < 2 → α₀ < lqgQ γ →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ)
    (D : Ω → ℂ → ℂ → ℝ), IsWholePlaneGFF P hC hcirc → IsLQGMetricOfField P γ ξ α₀ hC D →
  ∀ K : Set ℂ, (∃ F : Finset (Set ℂ), (∀ R ∈ F, IsClosedRectangle R) ∧ K = ⋃ R ∈ F, R) → IsConnected K →
  ∀ᵐ ω ∂P, ∃ A : ℝ, ∀ u ∈ K, ∀ v ∈ K, internalMetric (D ω) K u v ≤ ENNReal.ofReal A

/-- Field-level measurability of the internal
supremum of the LQG metric over a finite union of closed rectangles: for such a set `K` (in particular a closed dyadic
square, and the rectangles and their unions used in Lemma 11.10), `ω ↦ sup_{u,v ∈ K} D_h(u,v; K)` is measurable.
This covers closed dyadic squares; the extension to finite unions of closed rectangles (the
enlarged pieces `Ŝ ∩ S₂` and the exterior set `K₁`) is not covered here.
Source: measurability of the LQG metric at field level (paper Fact 2.2 setting; locator: no exact source; standard via GM 1.2 and compact-path coding).
Used by: firstPass_11_10. -/
def LQGMetricSupMeasurableFrozen : Prop :=
  ∀ (γ α₀ ξ : ℝ), 0 < γ → γ < 2 → α₀ < lqgQ γ →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ)
    (D : Ω → ℂ → ℂ → ℝ), IsWholePlaneGFF P hC hcirc → IsLQGMetricOfField P γ ξ α₀ hC D →
  ∀ K : Set ℂ, (∃ F : Finset (Set ℂ), (∀ R ∈ F, IsClosedRectangle R) ∧ K = ⋃ R ∈ F, R) →
    AEMeasurable (fun ω => ⨆ u ∈ K, ⨆ v ∈ K, internalMetric (D ω) K u v) P

/-- Measurability of the LQG area measure
of a closed dyadic square: `ω ↦ μ_h(S)` is measurable.
Source: locality of the LQG measure, paper Fact 2.1 II (line 407: `μ_h(U)` is a measurable function of `h|_U`), applied to
open neighbourhoods of `S` and continuity from above of the finite measure; locator: DS Proposition 1.1.
Used by: firstPass_11_10. -/
def LQGMeasureSquareMeasurableFrozen : Prop :=
  ∀ (γ α₀ : ℝ), 0 < γ → γ < 2 → α₀ < lqgQ γ →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ)
    (μ : Ω → Measure ℂ), IsWholePlaneGFF P hC hcirc → IsLQGMeasureOfField P γ α₀ hcirc μ →
  ∀ S : Set ℂ, IsClosedDyadicSquare S → AEMeasurable (fun ω => μ ω S) P

/-- The LQG area measure charges every closed dyadic square with nonempty interior, almost surely.
Source: full support of the Gaussian multiplicative chaos measure (Duplantier-Sheffield 2011, Liouville quantum gravity
measure; the paper's introduction, line 138, states that `μ_h` assigns positive mass to open sets); locator: RV Theorem 2.12.
Used by: firstPass_11_10 (through the event `μ_h(S₁) > 0`). Every such
dyadic square contains an open ball away from 0, where the subcritical chaos measure has positive mass. Source: Rhodes-Vargas, arXiv:1305.6221v1, p. 11, Theorem 2.12; full support is also stated in HB
arXiv:2208.11795v3, §1.2, p. 3. -/
def LQGMeasureSquarePositiveFrozen : Prop :=
  ∀ (γ α₀ : ℝ), 0 < γ → γ < 2 → α₀ < lqgQ γ →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ)
    (μ : Ω → Measure ℂ), IsWholePlaneGFF P hC hcirc → IsLQGMeasureOfField P γ α₀ hcirc μ →
  ∀ S : Set ℂ, IsClosedDyadicSquare S → ∀ᵐ ω ∂P, 0 < μ ω S

/-- A smooth compactly supported shift that vanishes on the unit circle preserves positivity for the specified measurable field events under the Weyl transformation of area and distance. See Miller–Sheffield, Imaginary Geometry IV, Proposition 2.9, and Facts 2.1 III and 2.2 III. -/
def CameronMartinEventTransferFrozen : Prop :=
  ∀ (γ α₀ ξ : ℝ) (f : ℂ → ℝ), 0 < γ → γ < 2 → α₀ < lqgQ γ →
  ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f → (∀ z : ℂ, ‖z‖ = 1 → f z = 0) →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ)
    (μ : Ω → Measure ℂ) (D : Ω → ℂ → ℂ → ℝ) (S₁ S₂ : Set ℂ) (c C : ℝ≥0∞),
  IsWholePlaneGFF P hC hcirc → IsLQGMeasureOfField P γ α₀ hcirc μ → IsLQGMetricOfField P γ ξ α₀ hC D →
  IsClosedDyadicSquare S₁ → IsClosedDyadicSquare S₂ →
  AEMeasurable (fun ω => ⨆ u ∈ S₂, ⨆ v ∈ S₂, internalMetric (D ω) S₂ u v) P →
  AEMeasurable (fun ω => μ ω S₁) P →
  NullMeasurableSet {ω | (⨆ u ∈ S₂, ⨆ v ∈ S₂, internalMetric (weylShiftPair γ ξ f (μ ω, D ω)).2 S₂ u v) ≤ c ∧
    C ≤ (weylShiftPair γ ξ f (μ ω, D ω)).1 S₁} P →
  0 < P {ω | (⨆ u ∈ S₂, ⨆ v ∈ S₂, internalMetric (weylShiftPair γ ξ f (μ ω, D ω)).2 S₂ u v) ≤ c ∧
    C ≤ (weylShiftPair γ ξ f (μ ω, D ω)).1 S₁} →
  0 < P {ω | (⨆ u ∈ S₂, ⨆ v ∈ S₂, internalMetric (D ω) S₂ u v) ≤ c ∧ C ≤ μ ω S₁}

/-- FROZEN (the closed-set Weyl comparison for internal metrics
is EXTERNAL (Weyl scaling of the LQG metric), frozen in the weakest form used). Weyl comparison of internal metrics on a
closed set. Let `D` be a Euclidean length metric (the LQG metric, paper Fact 2.2 I), let `E` be the Weyl-scaled metric
`E = weylScaling D ξ f` (paper Fact 2.2 III, `D_{h+f}(u,v) = inf_P ∫ e^{ξf(P)} ds_D`), and let `U` be closed with `ξ f ≤ B`
on `U`. Then the internal metric of `E` on `U` is at most `e^B` times the internal metric of `D` on `U`.
Why it holds: a curve in `U` is a competitor, after reparametrization by `D`-arclength, in the infimum defining `weylScaling`
on each sub-arc, so its `E`-length is at most its weighted `D`-length, which is at most `e^B` times its `D`-length (the
weight is at most `e^B` on `U`); the infimum over curves in `U` gives the claim.
Source: paper Fact 2.2 III (corrected copy, lines 441-447) for the full metric; the internal form on closed sets is used in
the printed proof of `prop:mass-diam-gen` (lines 3108-3128, eq:use-weyl) without a separate statement; the repo has the
open-set version `IsEuclideanLengthMetric.internalMetric_weylScaling_le` (Steps/Sec11/WeylAnnulusBounds.lean, hypothesis
`IsOpen U`). locator: no exact source; standard via weighted path lengths, GM (1.8).
Used by: firstPass_11_10 (through S11c/Shifted.lean). Arclength
parametrization bounds every competing path's E-length by e^B times its D-length, and this upper bound needs no
measurability of f. Source: deterministic consequence of Gwynne-Miller, arXiv:1905.00383v3,
p. 5, (1.7), and p. 6, Axiom III, (1.8). -/
def WeylInternalClosedFrozen : Prop :=
  ∀ (D E : ℂ → ℂ → ℝ) (ξ B : ℝ) (f : ℂ → ℝ) (U : Set ℂ), IsEuclideanLengthMetric D →
    (∀ x y, 0 ≤ E x y) → (∀ x y, ENNReal.ofReal (E x y) = weylScaling D ξ f x y) → IsClosed U →
    (∀ z ∈ U, ξ * f z ≤ B) → ∀ x y, internalMetric E U x y ≤ ENNReal.ofReal (Real.exp B) * internalMetric D U x y

/-- FROZEN. EXTERNAL GFF/LQG
measurability, in AEMeasurable form, for the Weyl-shifted metric of the field: for the LQG measure `μ` and the LQG metric `D`
of a whole-plane GFF (`IsLQGMeasureOfField`, `IsLQGMetricOfField`) and a continuous compactly supported weight `f ≤ 0`, the
supremum over a closed dyadic square `S` of the internal metric of the Weyl-shifted metric `weylShiftPair γ ξ f (μ, D)` is
almost surely measurable. Not stated for arbitrary pairs.
Source: measurability of the LQG metric at field level after Weyl scaling (paper Fact 2.2 III); locator:
no exact source; standard via GM §1.2 and compact-path coding, as for `LQGMetricSupMeasurableFrozen` (rated implies).
Used by: firstPass_11_10 (through shifted_event_pos_11_10). -/
def WeylShiftedSupMeasurableFrozen : Prop :=
  ∀ (γ α₀ ξ : ℝ), 0 < γ → γ < 2 → α₀ < lqgQ γ →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ)
    (μ : Ω → Measure ℂ) (D : Ω → ℂ → ℂ → ℝ), IsWholePlaneGFF P hC hcirc → IsLQGMeasureOfField P γ α₀ hcirc μ →
    IsLQGMetricOfField P γ ξ α₀ hC D →
  ∀ f : ℂ → ℝ, Continuous f → HasCompactSupport f → (∀ z, f z ≤ 0) →
  ∀ S : Set ℂ, IsClosedDyadicSquare S →
    AEMeasurable (fun ω => ⨆ u ∈ S, ⨆ v ∈ S, internalMetric (weylShiftPair γ ξ f (μ ω, D ω)).2 S u v) P

/-- FROZEN. EXTERNAL GFF/LQG
measurability, in AEMeasurable form, for the Weyl-shifted measure of the field: for the LQG measure `μ` and the LQG metric `D`
of a whole-plane GFF and a continuous compactly supported weight `f ≤ 0`, the mass `(weylShiftPair γ ξ f (μ, D)).1 S` of a
closed dyadic square `S` is almost surely measurable. Not stated for arbitrary pairs.
Source: measurability of the LQG measure at field level after Weyl scaling (paper Fact 2.1 III); locator:
no exact source; standard via DS Proposition 1.1 and local Weyl multiplication, as for `LQGMassFunctionalMeasurableFrozen` (rated implies).
Used by: firstPass_11_10 (through shifted_event_pos_11_10). -/
def WeylShiftedMassMeasurableFrozen : Prop :=
  ∀ (γ α₀ ξ : ℝ), 0 < γ → γ < 2 → α₀ < lqgQ γ →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ)
    (μ : Ω → Measure ℂ) (D : Ω → ℂ → ℂ → ℝ), IsWholePlaneGFF P hC hcirc → IsLQGMeasureOfField P γ α₀ hcirc μ →
    IsLQGMetricOfField P γ ξ α₀ hC D →
  ∀ f : ℂ → ℝ, Continuous f → HasCompactSupport f → (∀ z, f z ≤ 0) →
  ∀ S : Set ℂ, IsClosedDyadicSquare S →
    AEMeasurable (fun ω => (weylShiftPair γ ξ f (μ ω, D ω)).1 S) P

/-- The marked restriction observation `(z, h|_D mod ℝ)` of the field `h = h^ℂ - α₀ log|·|` at a root `z`: the pairings of `h`
with the mean-zero test functions `φ` supported in `D` (`fieldSigmaAlgebraModConst`, Draft/Section6.lean:148; constants drop out). -/
noncomputable def campbellMarkedObs (α₀ : ℝ) (D : Set ℂ) (hC : (ℂ → ℝ) → ℝ) (z : ℂ) :
    ℂ × ({φ : ℂ → ℝ // IsTestFunction D φ ∧ ∫ x, φ x = 0} → ℝ) :=
  (z, fun φ => fieldPairing α₀ hC φ.1)

/-- The reference observation at a root `z`: the restriction to `D` (mod constants) of `g - γ log|·-z| + b`, with
`b(w) = -α₀ log|w| + γ log max(1,|w|)`. Since `fieldPairing α₀ hC φ = (g, φ) - α₀ ∫ φ log|·|`, the pairing with `φ` is
`fieldPairing α₀ hC φ - γ ∫ (log|w - z| - log max(1,|w|)) φ(w) dw`. -/
noncomputable def campbellReferenceObs (γ α₀ : ℝ) (D : Set ℂ) (hC : (ℂ → ℝ) → ℝ) (z : ℂ) :
    ℂ × ({φ : ℂ → ℝ // IsTestFunction D φ ∧ ∫ x, φ x = 0} → ℝ) :=
  (z, fun φ => fieldPairing α₀ hC φ.1 - γ * ∫ w, (Real.log ‖w - z‖ - Real.log (max 1 ‖w‖)) * φ.1 w)

/-- EXTERNAL local rooted-field (Campbell–Palm) absolute continuity for the LQG measure of a whole-plane
GFF: the rooted-field change of measure used in the proof of paper Lemma `lemma:mu_h-bad-and-harnack` (Lemma 11.7, paper
line 2896; proof lines 2936-2949), in its stated form. For disks `U = ball c₁ r₁` with `closedBall c₁ r₁ ⊆ D = ball c₂ r₂`,
`0 ∉ closedBall c₂ r₂`, the Campbell law `Q_U(dh, dz) = P(dh) 1_U(z) μ_h(dz) / μ_h(U)` of the LQG measure `μ_h` (insertion `α₀`)
has marked restriction `(z, h|_D mod ℝ)` absolutely continuous with respect to the Lebesgue mixture over `z ∈ U` of the
restrictions of `g - γ log|·-z| + b`, `b(w) = -α₀ log|w| + γ log max(1,|w|)`, where `g` is the GFF on the same space.
Stated as: every measurable set of marked observations that is null for the reference mixture is null for `Q_U`.
Only this one-sided, local statement is used; it is not a statement about cone events.
Source: Duplantier-Miller-Sheffield, arXiv:1409.7055v4, Lemma A.10 (rooting), with Duplantier-Sheffield, arXiv:0808.1560v2,
Proposition 1.1 (LQG measure), and the paper's rooted-field change of measure (line 2936ff); locator
: no exact source; standard via DMS Lemma A.10 + local Cameron–Martin/GMC pushforward (rated implies).
Not to be confused with `LocalRootedFieldMeasureDomination` (Frozen/S8c.lean), a different statement for Lemma 8.2.
Used by: firstPass_11_7 (route: event-specific transfer, not yet written). -/
def LocalCampbellMarkedRestrictionFrozen : Prop :=
  ∀ (γ α₀ : ℝ), 0 < γ → γ < 2 → α₀ < lqgQ γ →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ) (μ : Ω → Measure ℂ),
  IsWholePlaneGFF P hC hcirc → IsLQGMeasureOfField P γ α₀ hcirc μ →
  ∀ (c₁ c₂ : ℂ) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ → closedBall c₁ r₁ ⊆ ball c₂ r₂ → (0 : ℂ) ∉ closedBall c₂ r₂ →
  ∀ S : Set (ℂ × ({φ : ℂ → ℝ // IsTestFunction (ball c₂ r₂) φ ∧ ∫ x, φ x = 0} → ℝ)), MeasurableSet S →
    (∫⁻ z in ball c₁ r₁, (∫⁻ ω, S.indicator (fun _ => (1 : ℝ≥0∞))
        (campbellReferenceObs γ α₀ (ball c₂ r₂) (hC ω) z) ∂P)) = 0 →
    ∫⁻ ω, (μ ω (ball c₁ r₁))⁻¹ * ∫⁻ z in ball c₁ r₁,
        S.indicator (fun _ => (1 : ℝ≥0∞)) (campbellMarkedObs α₀ (ball c₂ r₂) (hC ω) z) ∂(μ ω) ∂P = 0

/-- The local mean-zero observation of the field `h = h^ℂ - α₀ log|·|` on a set `D`: the pairings of `h` with the
mean-zero test functions supported in `D` (the observation part of `campbellMarkedObs`, without the root). -/
noncomputable def localMeanZeroObs (α₀ : ℝ) (D : Set ℂ) (hC : (ℂ → ℝ) → ℝ) :
    {φ : ℂ → ℝ // IsTestFunction D φ ∧ ∫ x, φ x = 0} → ℝ :=
  fun φ => fieldPairing α₀ hC φ.1

/-- The circle averages of the rooted field `h - γ log|· - z|` (the field rooted at `z`, as in the Campbell law of
`LocalCampbellMarkedRestrictionFrozen`): `h_r(x) - γ · (average of log|· - z| over ∂B_r(x))`. -/
noncomputable def rootedCircleAverage (α₀ γ : ℝ) (z : ℂ) (hcirc : ℝ → ℂ → ℝ) (r : ℝ) (x : ℂ) : ℝ :=
  fieldCircleAverage α₀ hcirc r x - γ * Real.circleAverage (fun w => Real.log ‖w - z‖) x r

/-- The mean-zero observation of the rooted field `h - γ log|· - z|` on `D`: the pairings of `h` minus
`γ ∫ log|w - z| φ(w) dw` with the mean-zero test functions supported in `D`. -/
noncomputable def rootedMeanZeroObs (α₀ γ : ℝ) (D : Set ℂ) (z : ℂ) (hC : (ℂ → ℝ) → ℝ) :
    {φ : ℂ → ℝ // IsTestFunction D φ ∧ ∫ x, φ x = 0} → ℝ :=
  fun φ => fieldPairing α₀ hC φ.1 - γ * ∫ w, Real.log ‖w - z‖ * φ.1 w

/-- On a disk separated from the origin, an s-finite kernel of mean-zero field observations recovers quantum area up to scale. The same kernel works for every admissible insertion and for the rooted measure under the stated existence hypothesis. See Duplantier–Sheffield, arXiv:0808.1560v2, Section 3.1 and Propositions 1.1 and 3.1. -/
def LocalLQGDecoderCommonFrozen : Prop :=
  ∀ (γ : ℝ), 0 < γ → γ < 2 → ∀ (c₂ : ℂ) (r₂ : ℝ), 0 < r₂ → (0 : ℂ) ∉ closedBall c₂ r₂ →
  ∃ K : ProbabilityTheory.Kernel ({φ : ℂ → ℝ // IsTestFunction (ball c₂ r₂) φ ∧ ∫ x, φ x = 0} → ℝ) ℂ,
    ProbabilityTheory.IsSFiniteKernel K ∧
    (∀ α₀ : ℝ, α₀ < lqgQ γ → ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ) (μ : Ω → Measure ℂ),
      IsWholePlaneGFF P hC hcirc → IsLQGMeasureOfField P γ α₀ hcirc μ →
      ∀ᵐ ω ∂P, ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧
        K (localMeanZeroObs α₀ (ball c₂ r₂) (hC ω)) = c • (μ ω).restrict (ball c₂ r₂)) ∧
    (∀ α₀ : ℝ, α₀ < lqgQ γ → ∀ (z : ℂ) (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ) (μz : Ω → Measure ℂ),
      IsWholePlaneGFF P hC hcirc → IsLQGMeasure P γ (fun ω => rootedCircleAverage α₀ γ z (hcirc ω)) μz →
      ∀ᵐ ω ∂P, ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧
        K (rootedMeanZeroObs α₀ γ (ball c₂ r₂) z (hC ω)) = c • (μz ω).restrict (ball c₂ r₂))

/-- Non-smooth Cameron-Martin for the
shift `χ_b = b χ`. EXTERNAL, Cameron-Martin for locally Lipschitz compactly supported shifts of the
whole-plane GFF, read on the mean-zero pairings with the test functions supported in a set `D`: for `g` locally
Lipschitz with compact support (it lies in the Cameron-Martin space, which contains the compactly supported functions of
finite Dirichlet energy), a measurable set of observations that is null for the unshifted pairings `hC` is null for the
shifted pairings `hC + ∫ φ g`. Mean-zero pairings do not see the additive constant of the normalisation, so no unit-circle
average constraint is needed (contrast `CameronMartinGFFMutualAbsCont`, which needs smooth `g` with zero unit-circle
average). Only this one-sided direction is used. Source: Miller-Sheffield, Imaginary Geometry IV, arXiv:1302.4738v2,
Proposition 2.9 (Dirichlet space, section 2.2.1), which covers this shift. Used by: firstPass_11_7
(`FirstPass/S11c/ShiftCM11_7.lean`). -/
def CameronMartinLocallyLipschitzShiftAbsCont : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (hC : Ω → (ℂ → ℝ) → ℝ)
    (hcirc : Ω → ℝ → ℂ → ℝ) (D : Set ℂ) (g : ℂ → ℝ), IsWholePlaneGFF P hC hcirc → LocallyLipschitz g →
    HasCompactSupport g → ∀ S : Set ({φ : ℂ → ℝ // IsTestFunction D φ ∧ ∫ x, φ x = 0} → ℝ), MeasurableSet S →
    P {ω | (fun φ => hC ω φ.1) ∈ S} = 0 → P {ω | (fun φ => hC ω φ.1 + ∫ x, φ.1 x * g x) ∈ S} = 0

end HarmonicBalls
