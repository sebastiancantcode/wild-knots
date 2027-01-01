# Quadrisecants in Lean

The project has two main results. The counting result gives **exactly two alternating supporting lines** on one embedded analytic curve. The local result concerns an arbitrary topologically embedded one-manifold without boundary in a finite-dimensional real inner product space.

## What a nonflat point forces

Let $K$ be the image of the embedding. At a point $p$ assume there is no homeomorphism of open ambient neighborhoods taking the germ of $K$ to a straight line. In **every** neighborhood $U$ of $p$, one or both of the following must occur.

1. Infinitely many distinct four-point collinear subsets of $K\cap U$ contain $p$.
2. Infinitely many distinct lines meet $K\cap U$ in exactly three points, with $p$ at one end of the triple.

This is [`Star.dichotomy`](Quadrisecants/Star.lean). The intersections in the second alternative are local. Further hits outside $U$ are allowed. The lines are sets of points in the ambient space, so reversing the direction of a line cannot create an extra line. The result applies in dimension three and in higher ambient dimensions for curves.

**The wild-knot conjecture remains open in this formalization.** The second alternative leaves a genuine gap. A proof of a fourth hit may need to use a line missing $p$. The local result uses no hypothesis about general position, differentiability, Brouwer degree or the topology of knot complements.

### Why the result holds

First consider a compact arc parameterized on $[-B,B]$ about $p=0$. If the angular map on the two punctured halves together is injective, every ray meets the arc in at most one noncentral point. Assign that point new radius $|t|$. The following steps show this straightens the arc.

* [Height](Quadrisecants/Height.lean) extends strictly increasing data on closed subsets of a product with a compact interval. The construction compares two weighted one-sided distances to the graph. [Prescription](Quadrisecants/Prescription.lean) uses the extension to prescribe these radii and [Regrade](Quadrisecants/Regrade.lean) descends the change through the polar quotient.
* [Midpoint](Quadrisecants/Midpoint.lean) sends two distinct unit directions to antipodes by subtracting their midpoint and normalizing. [Turns](Quadrisecants/Turns.lean) and [Radius](Quadrisecants/Radius.lean) patch pairs of reflections along the positive radii. [Polar](Quadrisecants/Polar.lean) extends the resulting sphere maps across the center.
* [Diameter](Quadrisecants/Diameter.lean), [Straighten](Quadrisecants/Straighten.lean), [Rays](Quadrisecants/Rays.lean) and [Repeated](Quadrisecants/Repeated.lean) turn this construction into the ambient local-flatness statement `Repeated.flat_of_injOn`. Thus every neighborhood of a nonflat point has a repeated ray. The set of participating noncentral points must be infinite, since shrinking the neighborhood avoids any finite set.
* Every participating point belongs to either a four-point set through $p$ or a line with precisely the three indicated hits. Finitely many of each would cover only finitely many points. This finishes the count.

## Reproduce

Run from the directory containing this README. The local toolchain file selects Lean 4.36.0. Mathlib is pinned by commit in the Lake configuration.

```sh
lake exe cache get
lake build
lake env lean Verify.lean
```

[Verify.lean](Verify.lean) prints the main statements and their axiom dependencies. The finite certificates use kernel reduction. There are no admitted proofs or project-specific axioms.

## What the formal statements count

A marking is a set of four distinct hits. If their order on the line is 1, 2, 3, 4, alternation means cyclic order 1, 3, 2, 4 on the curve up to reversal. A supporting line counts just once, even when it admits several choices of four hits.

### The analytic curve

For a parameter $(q,t)$ on the unit circle $q^2+t^2=1$, set

$$
(x,y,z) = (8q^5-2q^3-3q,\ (8q^4+2q^2-1)t,\ 2qt).
$$

At $q=\cos u$ and $t=\sin u$ this is the usual torus parametrization $x+iy=(2+\cos 2u)e^{3iu}$, $z=\sin 2u$. This is a rigid image, allowing reflection, of the example $T_3$ in [Jin, §2](https://mathsci.kaist.ac.kr/~jin/papers/quad-small-xing/quad-small-xing.pdf#page=3). The identification as a nontrivial trefoil uses the classical torus-knot classification outside Lean.

* [Embedding.lean](Quadrisecants/Embedding.lean) proves `LineModel.closed_embedding` on the unit circle.
* [LineModel.lean](Quadrisecants/LineModel.lean) defines the curve, order tests and line carriers. Every line of varying height has a unique affine presentation $x=u+vz$, $y=w+rz$. For a horizontal line we instead specify outer hits and two ordered interior segment parameters. Lines are compared as subsets of three-space.
* [Witness.lean](Quadrisecants/Witness.lean) constructs a four-hit witness using a real root in $[0.133,0.134]$. A half-turn supplies a second line.
* [Torus.lean](Quadrisecants/Torus.lean) derives polynomial constraints directly from four hits, then proves uniqueness up to the half-turn. [Exhaustion.lean](Quadrisecants/Exhaustion.lean) rules out extra heights, and [Horizontal.lean](Quadrisecants/Horizontal.lean) excludes horizontal alternating lines.
* [Exact.lean](Quadrisecants/Exact.lean) combines these arguments. The unconditional theorems `LineModel.exactly_two` and `LineModel.alternating_four_hits` count the supporting lines and give exactly four distinct hit heights on each.

In the formal definition of alternation, the chord between the first two unit-circle parameters separates the other two, and the chord between the outer parameters leaves the middle pair on the same side. These signed area tests encode the cyclic order above. This interpretation follows from the two arcs cut out by a chord of the circle. The definition uses the tests directly.

### The two polygons

[Axis.lean](Quadrisecants/Axis.lean) proves `Axis.unique_alternating_line` using arbitrary real hit parameters along a seven-edge polygon. The five hits on the axis are visited at abscissas 0, 2, 4, 1, 3. Removing 0, 2 or 4 gives the three alternating subsets. The module checks the projection and a nonconstant Fox coloring.

[Heptagon.lean](Quadrisecants/Heptagon.lean) verifies the exact finite calculation for a different seven-edge polygon. Among four hit edges two must be adjacent. Their plane cuts the other edges, leaving twelve candidate constructions. Seven pass, four survive deduplication, and two alternate. Here the reduction of the geometric problem to this candidate list is a separate paper argument. The topological interpretation of the diagrams, corner rounding and smooth stability are also outside Lean.

## Further steps toward the wild-knot conjecture

[Wild](Quadrisecants/Wild.lean) defines the ambient germ, proves the wild set is closed for closed embeddings, and shrinks any neighborhood to a compact arc with the same germ. Its theorem `Wild.infinite_of_straightening` **takes `ArcStraightening E` as an explicit input**. In dimension three this says every compact embedded arc containing no four collinear points is locally flat at each interior point. [Local](Quadrisecants/Local.lean) counts markings and, with finite line incidence, supporting lines.

The other modules below address separate steps. They do not supply that input.

| Files | Checked implication | Missing input or further step |
| --- | --- | --- |
| [Limits](Quadrisecants/Limits.lean) | Select tolerances and take the limit of successive changes, with protection against new angular coincidences | Construct arbitrarily small changes for the prescribed contacts |
| [Angular](Quadrisecants/Angular.lean) | Without four hits, angular fibers have at most two points. The ordered coincidence graph straightens by a shear | Extract a nonzero-degree family when straightening fails |
| [Columns](Quadrisecants/Columns.lean), [Secant](Quadrisecants/Secant.lean) | Ordered remote arcs give one-hit boxes with continuous graph and clear caps. Two deformations preserve the zero conditions | Degree, selection of a disk, and local-coefficient transfer |
| [Slides](Quadrisecants/Slides.lean) | Construct opposite slides and nullhomotopies under the column and cap assumptions | Use them to lift linking classes by excision and transfer |
| [Projective](Quadrisecants/Projective.lean) | The module presented by the crossed-homomorphism relations is projective iff crossed maps lift modulo principal ones | Obtain this lifting property from topological cohomology |
| [Kernel](Quadrisecants/Kernel.lean), [Support](Quadrisecants/Support.lean), [Rank](Quadrisecants/Rank.lean) | Pass from a finite matrix comparison to a common-kernel bound, obtain containment in a finitely generated subgroup, and prove coordinate and linking rigidity under the stated hypotheses | Supply the division-ring results, coefficient and homology comparisons and connect the individual statements |
| [Ends](Quadrisecants/Ends.lean) | Localize a controlled deformation through a single connected component | Construct the required exterior and collars, justify compactification and apply a tameness criterion |

[Sources and dependencies](Sources.md) documents candidate public Lean sources and the unresolved topology. These are source references. The compiled library depends only on Mathlib and its dependencies. See [Kuperberg’s Conjecture 21](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Kuperberg/Kuperberg4.pdf#page=9) for the original question.

