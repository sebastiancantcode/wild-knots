# From the paper to Lean

[Paper](../paper/product-embeddings.pdf) · [Statements](../Check.lean) · [Verification](../verification/README.md)

The main theorem is [`WildKnot.cardinal_path_components_embeddings_product_of_open`](../Product/Components.lean#L77).
Only the examples at the two ends of a putative isotopy have to be products. An intervening embedding can leave the product chart altogether.

## 1. Statements and corollaries

The formalization writes $\mathbb R^3$ as $\mathbb C\times\mathbb R$.
[`Poles.Sphere k`](../Product/APoles.lean#L19) is the unit sphere in real Euclidean space of dimension $k+4$.
The space of embeddings is the subtype of continuous maps satisfying `Topology.IsEmbedding`.
The subtype inherits the compact-open topology, and Mathlib’s `ZerothHomotopy` takes the quotient by paths.

- [Product/Smooth.lean](../Product/Smooth.lean) and [Product/DiskEuclidean.lean](../Product/DiskEuclidean.lean) apply invariance of domain to the interior of the disk product. The manifold hypothesis uses Euclidean charts with no boundary.
- [Product/Rolfsen.lean](../Product/Rolfsen.lean) constructs the open chart by stereographic projection, takes $F$ to be `Unit`, and transports the result across the homeomorphism of embedding spaces induced by $S^1\times\{\ast\}\cong S^1$.
- [Product/Torus.lean](../Product/Torus.lean) supplies the open chart for $F=S^1$ using polar coordinates.

## 2. Completed chains

The [coefficient field](../WildKnot/Coefficients.lean) is $\mathbb Q((h))$. With $t=1+h$ and $s=1-t^{-1}$, the valuation of $s^r$ is $r$ and the valuation of $t$ is zero. This is why only the angular coordinate controls the allowed loss of height.

[Completion](../WildKnot/Completion.lean) and [Contraction](../WildKnot/Contraction.lean) pass from controlled finite fillings to completed chains. The [comparison for the track](../Product/Compare.lean) and the [tube calculation](../Simple/Vanishing.lean) use the two cases of Lemma 1. In the Lean rank sequences, index $n$ corresponds to the paper’s exponent $r=n+1$.

## 3. Isotopies and the track complement

[Transfer](../Product/Transfer.lean) suspends a relative cycle and applies the shear of Lemma 2. [Local](../Product/Local.lean) compares the ends of a short isotopy with its track, using [Retraction](../Product/Retraction.lean) to control the change of lifted height.

The paper invokes the classification of maps to the circle by integral first cohomology. Lean constructs the map. It proves [integral relative vanishing](../Product/Integral/Motion.lean), extends the [winding cocycle](../Product/Integral/Winding.lean), and [averages local primitives](../Product/Primitive.lean). This gives [continuation](../Product/Continue.lean) of a prescribed initial twist.

The comparison with a fixed track may use a different subdivision for each $r$. The finite set of chart changes is chosen first. [ATransition](../Product/ATransition.lean) bounds the cost of each change uniformly in $r$ using finite covers, and [Ambient](../Product/Ambient.lean) combines the estimates on the sphere.

## 4. Products and thin tubes

In [MProduct](../Product/MProduct.lean) inclusion of a slice surjects on completed first homology. When the twist comes from the slice, projection gives the reverse map. This distinction lets [Examples](../Product/Examples.lean) use the pullback of the linking class at one end and allow any continued class at the other.

The [single-line argument](../WildKnot/SingularSingle.lean) and [whole-cylinder calculation](../Simple/WholeCylinder.lean) give the vanishing used in a thin tube. The key quantifiers in [Multiplicity](../Product/Multiplicity.lean) are that the bound depends on the core, while the neighborhood can depend on the exponent.

## 5. The construction and the binary tree

[TubeLiftDiagram](../WildKnot/TubeLiftDiagram.lean) gives the pattern. The paper records a single seam label and uses an affine cocycle. Lean keeps the additional seam labels in the [crossing relations](../WildKnot/Fox.lean) and works with the [lifted calculation](../WildKnot/Cover.lean). [Blocks](../Simple/Blocks.lean) and [Branch](../Simple/Branch.lean) give the lower bound from repeated layers. The initial linking character is constructed using the [Berry phase](../Product/MInitial.lean).

[MFusion](../Product/MFusion.lean) tests each bit together with its complement so that separation works in either prescribed direction. In the paper one orders the two words at a differing bit. The [last step](../Product/Components.lean) injects the binary sequences into the path components and bounds the cardinality above by evaluation on a countable dense set.

The earlier [direct proof for the circle](../Simple/Components.lean) remains available. The product theorem uses the shared three-dimensional construction. The [new corollary](../Product/Rolfsen.lean#L34) derives the circle result from that theorem.
