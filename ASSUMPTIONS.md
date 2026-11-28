# Hypotheses and scope

Theorems 1.1 and 1.2 and Proposition 1.3 quantify over a whole-plane Gaussian free field,
its subcritical quantum area measure and, for the metric assertion, a Liouville quantum gravity metric
of the same field. The parameter satisfies $0<γ<2$ and the logarithmic insertion has strength
$α_0<Q=2/γ+γ/2$. The library proves the existence of these objects and the auxiliary literature
results used by the three proofs.

Fact 2.1 includes existence of the nonatomic, locally finite measure, vague convergence through all
positive radii, and locality. The transformed measures in the Weyl-scaling and coordinate-change
clauses use dyadic approximations. The latter clause holds simultaneously for all invertible complex
affine maps. General conformal maps are outside its scope.

Fact 2.2 includes existence, uniqueness up to deterministic positive scaling, and properties I–IV
for every admissible Weyl exponent. The exponent is $γ/d_γ$ for the Liouville first-passage percolation dimension parameter.
The formal statement leaves open the identification of this parameter with the almost sure
Hausdorff dimension of the metric plane and the inequality $d_γ>2$.

The [statement module](HarmonicBalls/FirstPass/Cited/Section2Facts.lean) gives the precise quantifiers.
