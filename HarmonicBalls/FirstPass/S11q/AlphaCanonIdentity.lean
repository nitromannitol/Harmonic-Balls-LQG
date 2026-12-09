module

public import HarmonicBalls.FirstPass.S11i.AlphaCanonical
public import HarmonicBalls.FirstPass.S11i.Faithful

@[expose] public section

/-! # Identities for the canonically normalized field

The canonical observation of a field with logarithmic insertion is evaluation against its mean-zero test functions. -/

namespace HarmonicBalls

open Set

/-- Canonical-field identity: `alphaCanon α₀ hC ω` is the pairing
`φ ↦ fieldPairing α₀ (hC ω) φ` on the mean-zero test functions. -/
theorem alphaCanon_eq_fieldPairing {Ω : Type*} (α₀ : ℝ) (hC : Ω → (ℂ → ℝ) → ℝ) (ω : Ω) :
    alphaCanon α₀ hC ω = fun i => fieldPairing α₀ (hC ω) i.1 :=
  rfl

/-- The second identity: `alphaCanon α₀ hC ω = localModConstField α₀ hC univ ω`,
the restriction to the whole plane modulo constants. -/
theorem alphaCanon_eq_localModConstField {Ω : Type*} (α₀ : ℝ) (hC : Ω → (ℂ → ℝ) → ℝ) (ω : Ω) :
    alphaCanon α₀ hC ω = localModConstField α₀ hC univ ω :=
  rfl

end HarmonicBalls
