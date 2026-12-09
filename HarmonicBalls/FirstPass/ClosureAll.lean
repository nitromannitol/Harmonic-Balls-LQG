module

public import HarmonicBalls.FirstPass.Closure
public import HarmonicBalls.FirstPass.Closure.Faithful12
public import HarmonicBalls.FirstPass.S2S3S4S9SA.GreenPole
public import HarmonicBalls.FirstPass.Closure.Sec8Weyl
public import HarmonicBalls.FirstPass.Closure.NoWeylMain
public import HarmonicBalls.FirstPass.Closure.Sec11NoWeyl
public import HarmonicBalls.FirstPass.Canonical.Stmts
public import HarmonicBalls.FirstPass.Canonical.Novelty
public import HarmonicBalls.FirstPass.Canonical.NotMetricBall
public import HarmonicBalls.FirstPass.Closure.Sec11Canonical
public import HarmonicBalls.FirstPass.Closure.Main12Canonical
public import HarmonicBalls.FirstPass.Closure.PaperExponent
public import HarmonicBalls.FirstPass.S8dNoWeyl
public import HarmonicBalls.FirstPass.Closure.Sec11CanonicalOf13
public import HarmonicBalls.FirstPass.Closure.Main12CanonicalOf13
public import HarmonicBalls.FirstPass.Closure.PaperExponentOf13
public import HarmonicBalls.FirstPass.Closure.C1112Clean
public import HarmonicBalls.FirstPass.Closure.LocalRootKernelAc
public import HarmonicBalls.FirstPass.S11i.Final11_13Close

@[expose] public section

/-!
# Top-level closure module

This module imports every numbered closure theorem `closure_N_M`:

* the chain of `FirstPass/Closure.lean`, which imports `Closure/Sec6`, `Closure/SecA45`, `Closure/Sec78910`,
  `Closure/Sec11` and `Closure/Bridge12`;
* `closure_1_2_faithful` (`FirstPass/Closure/Faithful12.lean`). `Faithful12.lean` imports `Closure.lean`, so
  `Closure.lean` cannot import it back (import cycle);
* `closure_2_3_withPole` (this file): the closure of Proposition 2.3 with the pole clause, that is
  `GreenFunctionBallWithPoleStmt` (`FirstPass/S2S3S4S9SA/GreenPole.lean`). It is stated here, not in `Closure.lean`,
  so that `Closure.lean` keeps its import list.
* `firstPass_11_13_closed` (`FirstPass/S11i/Final11_13Close.lean`), the counted Lemma 11.13 with no open binder. Nothing
  in the import closure above reaches it, so this module imports it; it declares nothing here.

This module adds no hypothesis. Its only declaration is `closure_2_3_withPole`.
-/

namespace HarmonicBalls.Closure

/-- Closure of Proposition 2.3 with the pole clause. Unconditional. -/
theorem closure_2_3_withPole : GreenFunctionBallWithPoleStmt := firstPass_2_3_withPole

end HarmonicBalls.Closure
