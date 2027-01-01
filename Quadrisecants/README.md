# Alternating quadrisecants in Lean

This self-contained Lake project checks **exactly two alternating supporting lines** on one explicit embedded analytic circle in three-space. It also gives an explicit polygon with **one** alternating supporting line, which carries three alternating markings.

The investigations of wild knots and of the minimum count have different scopes. The last section describes the steps toward the wild-knot statement that are checked here.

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

## Scope of the wild-knot formalization

* [Secant.lean](Quadrisecants/Secant.lean) proves identities for affine secant columns, the zero-set equivalences of the two deformations, and the continuous graph and cap clearance conclusion under the stated box hypotheses.
* [Rank.lean](Quadrisecants/Rank.lean) proves the coefficient telescoping argument and `Rank.linking_injective` under the stated rank, independence and augmentation hypotheses.
* [Local.lean](Quadrisecants/Local.lean) proves that local existence of four-point collinear sets implies infinitely many distinct markings. With finite incidence on every affine line it gives infinitely many different lines.

**The implication from wildness to local existence remains outside this Lean project.** In particular the angular splitting argument, Brouwer degree, local-system transfer, division-ring rank bound and 3-manifold tameness arguments are not machine checked here. These modules do not on their own establish [Kuperberg’s Conjecture 21](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Kuperberg/Kuperberg4.pdf#page=9).

