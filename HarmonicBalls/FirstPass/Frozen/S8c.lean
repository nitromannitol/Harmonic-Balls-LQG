module

public import HarmonicBalls.FirstPass.S8c.LocalObservation

@[expose] public section

/-! # Frozen external input for Lemma 8.2

One EXTERNAL Prop, the local joint field-measure identification of the rooted comparison in Lemma 8.2
(`lemma:mu_h-doubling-and-harnack`, corrected paper, lines 2151-2220, and [C1] near the origin). It is stated
about the whole-plane GFF `P, hC, hcirc` and its LQG measures only (`μ` of insertion `α₀`, `ν` of insertion `γ`,
and the no-insertion measure `lam`). It mentions no cluster, odometer, harmonic ball or IDLA process.
Its objects are the Draft predicates `IsWholePlaneGFF` and `IsLQGMeasureOfField` and the displayed maps of
`FirstPass/S8c/LocalObservation.lean`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HarmonicBalls

universe u

/-- Local joint field-measure identification for Lemma 8.2 (local form, ball about `z`
avoiding `0`, normalised restricted measures). The root law is the normalised restriction `λ|B_1(0) / λ(B_1(0))`
of the no-insertion LQG measure `λ` of the whole-plane GFF, and the statement is domination of its observation
(`localRootObservation μ j`, recentred restriction of the `α₀`-measure `μ` at the root) by the reference
observation (`localReferenceObservation ν j`, `γ`-insertion measure `ν` on `B_{r_j}(0)`, with root `z` Lebesgue
distributed on `localDomain j` and independent of the field).
Source: Duplantier, Miller, Sheffield, arXiv:1409.7055v4, Lemma A.10, p. 184 (whole-plane paragraph, marked
sampling description), local joint form (the field marginal is printed; the joint
field-measure form is not).
Used by: firstPass_8_2 (through the local reduction in `FirstPass/S8c/`).
The three almost sure premises give every nonempty open set positive mass under `μ`, `ν`
and `lam`, so each normalised restriction (the root kernel `λ|B_1/λ(B_1)`, the recentred `μ` at the root, the
reference `ν` on `B_{r_j}(0)`) has a positive denominator. Local finiteness (Radon) is already part of
`IsLQGMeasureOfField` through `IsLQGLimit`. The conclusion is domination `≪`, not equality for normalised marked laws. Without the positivity premises a degenerate observation (zero measure) would give root
mass that the reference side need not carry. With the restriction kernel, the local marked-point
comparison gives domination, and almost-sure versions suffice. Both observations use the same B_{r_j/2} mass
normalization: `massNormalize` (HarmonicBalls/FirstPass/S8c/LocalObservation.lean:37) is used in
`localRootObservation` (line 41) and `localReferenceObservation` (line 46). Not checked: the body of
`weightedRestrictionKernel`, which `localRootKernel` (line 51) calls. The argument uses only the stated
normalized-restriction specification: almost surely, the restriction to `localDomain j` is absolutely continuous
with respect to λ_ω restricted there (the exact scalar is unnecessary for domination). Source: Duplantier-Miller-Sheffield, arXiv:1409.7055v4, pp. 184-185, Lemma A.10 (whole-plane paragraph, p. 184); HB,
arXiv:2208.11795v3, p. 42, proof of Lemma 8.2, around (8.10); Miller-Sheffield, Imaginary Geometry IV,
arXiv:1302.4738v2, p. 49, Proposition 2.9, (2.8). The normalized measure-valued pushforward statement is a corollary
of these printed comparisons.

Not derivable from the
staged unmarked DMS inputs (§3). Derivable from a marked joint `(z, hC, hcirc)` DMS input (§4-§5). The existing
marked input `DMSLemmaA10WholePlaneMarked` (`FirstPass/Frozen/S11i.lean:39`) tests `hC` only and carries one circle average
`hcirc ω 1 0`, not the circle profile that `LQGMeasureOfProfileMeasurableFrozen` (`FirstPass/Frozen/S8d.lean:33`) needs,
so it does not supply the joint input. -/
def LocalRootedFieldMeasureDomination : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (γ α₀ : ℝ) (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ) (μ ν lam : Ω → Measure ℂ),
    ∀ hGFF : IsWholePlaneGFF P hC hcirc, 0 < γ → γ < 2 → α₀ < lqgQ γ →
    IsLQGMeasureOfField P γ α₀ hcirc μ → IsLQGMeasureOfField P γ γ hcirc ν →
    ∀ hlam : IsLQGMeasureOfField P γ 0 hcirc lam,
    (∀ᵐ ω ∂P, ∀ U : Set ℂ, IsOpen U → U.Nonempty → 0 < μ ω U) →
    (∀ᵐ ω ∂P, ∀ U : Set ℂ, IsOpen U → U.Nonempty → 0 < ν ω U) →
    (∀ᵐ ω ∂P, ∀ U : Set ℂ, IsOpen U → U.Nonempty → 0 < lam ω U) →
    ∀ j : ℕ, 1 ≤ j →
      ((P ⊗ₘ localRootKernel P lam (hGFF.aemeasurable_lqgMeasure hlam)).restrict
          (Prod.snd ⁻¹' localDomain j)).map (localRootObservation μ j) ≪
        ((volume.restrict (localDomain j)).prod P).map (localReferenceObservation ν j)

/-- Off the origin the measure without insertion is the product of the inserted measure and the weight with exponent γα₀. See Fact 2.1(III) and the proof of Lemma 8.2. The theorem is `localLQGInsertionWeylOffOrigin_derived`. -/
def LocalLQGInsertionWeylOffOrigin : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (γ α₀ : ℝ) (hC : Ω → (ℂ → ℝ) → ℝ) (hcirc : Ω → ℝ → ℂ → ℝ) (μ lam : Ω → Measure ℂ),
    ∀ _hGFF : IsWholePlaneGFF P hC hcirc, 0 < γ → γ < 2 → α₀ < lqgQ γ →
    IsLQGMeasureOfField P γ α₀ hcirc μ → ∀ _hlam : IsLQGMeasureOfField P γ 0 hcirc lam,
    ∀ᵐ ω ∂P, ∀ s : Set ℂ, MeasurableSet s → (0 : ℂ) ∉ s →
      lam ω s = ∫⁻ z in s, ENNReal.ofReal (‖z‖ ^ (γ * α₀)) ∂(μ ω)

/-- Birkhoff's pointwise ergodic theorem for bounded measurable functions: for a probability space,
an ergodic measure-preserving map `T` and a measurable `f` with `|f| ≤ 1`, the Cesàro averages of `f ∘ T^[n]` converge
almost surely to `∫ f`. Source: Birkhoff (1931); standard (e.g. Walters, An Introduction to Ergodic
Theory, GTM 79, the pointwise ergodic theorem). Used by: firstPass_8_2 (through FirstPass/S8c/Frequency.lean). A bounded
measurable f is integrable, and ergodicity makes its Birkhoff limit the integral. Source: Einsiedler-Ward, Ergodic Theory with a view towards Number Theory (draft dated 21 June 2010), p. 44, Theorem 2.30. -/
def BirkhoffPointwiseErgodic : Prop :=
  ∀ (Y : Type u) [MeasurableSpace Y] (ν : MeasureTheory.Measure Y) [MeasureTheory.IsProbabilityMeasure ν]
    (T : Y → Y) (f : Y → ℝ),
    MeasureTheory.MeasurePreserving T ν ν → Ergodic T ν → Measurable f → (∀ y, |f y| ≤ 1) →
    ∀ᵐ y ∂ν, Filter.Tendsto (fun k : ℕ => (∑ n ∈ Finset.range k, f (T^[n] y)) / (k : ℝ)) Filter.atTop
      (nhds (∫ z, f z ∂ν))

end HarmonicBalls
