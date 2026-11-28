# Joint measurability of across distance

Pfeffer, arXiv:2104.04020v3, p. 5, defines across distance as the distance
between the annulus boundaries. `pfefferAcross` is the infimum over the two
circles for real-valued distances. This is the intended expression for a
Euclidean annulus and a real-valued metric. The printed weak-metric setting
also permits infinite distances; a source-level equivalence for that more
general carrier is not established by these exports. Outside the ordinary
annulus domain the Lean definition gives infinity if either radius is
negative, as independently checked for both radii.

The universal-measurability export has one argument, an extended-nonnegative
threshold; its other inputs are the continuous-map and product Borel types.
The random export takes an arbitrary measurable space, two s-finite measures,
a distance family, pointwise almost-everywhere measurability and an almost
sure Euclidean length metric. The last property expands to the diagonal,
separation, symmetry, triangle, Euclidean-topology and length fields in
`IsEuclideanLengthMetric`. These are assumptions of the auxiliary result;
the paper's definition of across distance is not itself this theorem.

The strict sublevel is the projection of the measurable relation containing
both circle equations and the strict distance inequality. The projection
result applies to standard Borel spaces and yields universal measurability,
which is pulled back under the measurable map using one continuous metric
representative. That representative equals the original family at all pairs
on one full-measure event. The product transfer uses the s-finite first
projection and does not require uncountably many separate null-set choices.
The parameter space is exactly `ℂ × (ℝ × ℝ)` with its product Borel structure.

The two measurability theorems and their common representative depend only on
`propext`, `Classical.choice` and `Quot.sound`. Their scope is the across
distance on the real-valued metric carrier, with the measurability and metric
hypotheses stated above.
