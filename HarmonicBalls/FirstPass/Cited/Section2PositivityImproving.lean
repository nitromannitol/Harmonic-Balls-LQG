module

public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-!
# Irreducibility and positivity improvement on L²

These definitions describe the transition semigroup of reflected Liouville Brownian motion.
Irreducibility means that a closed subspace invariant under the semigroup and multiplication by
bounded measurable functions is trivial or the whole space. Positivity improvement at time
`t` means that the semigroup maps each nonzero nonnegative function to a strictly positive
function almost everywhere. See Keller, Lenz, Vogt and Wojciechowski, *Note on basic features
of large time behaviour of heat kernels*, Section 2 and Definition A.1.
-/

namespace HarmonicBalls

open MeasureTheory Filter
open scoped ENNReal NNReal InnerProductSpace

variable {X : Type*} [MeasurableSpace X]

/-- `IsSymmetricMarkovSemigroup m T`: `T` is a strongly continuous semigroup of self-adjoint contractions of the real
space `L²(X, m)`, positivity preserving and sub-Markov: `T 0 = 1`, `T (s + t) = T s ∘ T t`, `t ↦ T t f` continuous,
`⟪T t f, g⟫ = ⟪f, T t g⟫`, `‖T t f‖ ≤ ‖f‖`, `f ≥ 0` a.e. implies `T t f ≥ 0` a.e., and `f ≤ 1` a.e. implies
`T t f ≤ 1` a.e. for `0 ≤ f`. -/
structure IsSymmetricMarkovSemigroup (m : Measure X) (T : ℝ≥0 → Lp ℝ 2 m →L[ℝ] Lp ℝ 2 m) :
    Prop where
  /-- `T 0` is the identity. -/
  map_zero : T 0 = ContinuousLinearMap.id ℝ (Lp ℝ 2 m)
  /-- The semigroup law. -/
  map_add : ∀ s t, T (s + t) = (T s).comp (T t)
  /-- Strong continuity. -/
  continuous : ∀ f, Continuous fun t => T t f
  /-- Each `T t` is symmetric. -/
  symm : ∀ t f g, ⟪T t f, g⟫_ℝ = ⟪f, T t g⟫_ℝ
  /-- Each `T t` is a contraction. -/
  norm_le : ∀ t f, ‖T t f‖ ≤ ‖f‖
  /-- Positivity preserving. -/
  nonneg : ∀ t (f : Lp ℝ 2 m), 0 ≤ᵐ[m] (f : X → ℝ) → 0 ≤ᵐ[m] (T t f : X → ℝ)
  /-- Sub-Markov. -/
  le_one : ∀ t (f : Lp ℝ 2 m), (∀ᵐ x ∂m, 0 ≤ (f : X → ℝ) x ∧ (f : X → ℝ) x ≤ 1) →
    ∀ᵐ x ∂m, (T t f : X → ℝ) x ≤ 1

/-- A measurable set `E` is *invariant* for `T` when `T t (1_E f) = 1_E T t f` for all `t` and `f`. -/
def IsInvariantSet (m : Measure X) (T : ℝ≥0 → Lp ℝ 2 m →L[ℝ] Lp ℝ 2 m) (E : Set X) : Prop :=
  MeasurableSet E ∧ ∀ t (f h : Lp ℝ 2 m), (h : X → ℝ) =ᵐ[m] E.indicator (f : X → ℝ) →
    (T t h : X → ℝ) =ᵐ[m] E.indicator (T t f : X → ℝ)

/-- **Irreducibility** ([KLVW], Definition A.1): every closed subspace of `L²(X, m)` invariant under
multiplication by bounded measurable functions and under the semigroup is `{0}` or `L²(X, m)`. -/
def IsIrreducibleSemigroup (m : Measure X) (T : ℝ≥0 → Lp ℝ 2 m →L[ℝ] Lp ℝ 2 m) : Prop :=
  ∀ U : Submodule ℝ (Lp ℝ 2 m), IsClosed (U : Set (Lp ℝ 2 m)) →
    (∀ f ∈ U, ∀ (g : X → ℝ) (C : ℝ), Measurable g → (∀ x, |g x| ≤ C) →
      ∀ h : Lp ℝ 2 m, (h : X → ℝ) =ᵐ[m] (fun x => g x * (f : X → ℝ) x) → h ∈ U) →
    (∀ t, ∀ f ∈ U, T t f ∈ U) → U = ⊥ ∨ U = ⊤

/-- **Positivity improving at time `t`** ([KLVW], Section 2): `T t f` is strictly positive (`> 0` almost
everywhere) for every positive `f` (`f ≥ 0` almost everywhere and `⟪f, f⟫ > 0`). -/
def IsPositivityImprovingAt (m : Measure X) (T : ℝ≥0 → Lp ℝ 2 m →L[ℝ] Lp ℝ 2 m) (t : ℝ≥0) :
    Prop :=
  ∀ f : Lp ℝ 2 m, 0 ≤ᵐ[m] (f : X → ℝ) → 0 < ⟪f, f⟫_ℝ → ∀ᵐ x ∂m, 0 < (T t f : X → ℝ) x

end HarmonicBalls
