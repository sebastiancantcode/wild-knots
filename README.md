# Embeddings of S¹ × F in codimension two

[Paper · 3 pages](paper/product-embeddings.pdf) · [LaTeX](paper/product-embeddings.tex) · [Main theorem](Product/Components.lean#L77) · [Rolfsen’s corollary](Product/Rolfsen.lean#L34) · [Verification](verification/README.md)

This repository contains a Lean 4 proof that certain spaces of **topological embeddings** have continuum many path components. We give $\operatorname{Emb}(X,Y)$ the compact-open topology. An isotopy is a path in this space. It may pass through wild embeddings, and it need not extend to an ambient isotopy.

## Main theorem

Let $k\geq 0$ be an integer and let $F$ be a nonempty, compact, path-connected, separable Hausdorff space. If $\mathbb{R}^3\times F$ embeds as an open subset of $S^{k+3}$, then

$$
\left|\pi_0\operatorname{Emb}(S^1\times F,S^{k+3})\right|=2^{\aleph_0}.
$$

In particular, the conclusion holds for every **closed connected topological $k$-manifold** $F$ for which $D^3\times F$ embeds in $S^{k+3}$. Invariance of domain gives the required open embedding on the interior. No smoothness or orientability assumption is needed.

### Corollary · Rolfsen’s question

Taking $k=0$ and $F$ to be a point gives $2^{\aleph_0}$ path components of $\operatorname{Emb}(S^1,S^3)$. In particular, **some knots are not isotopic to the unknot**. This answers [Rolfsen’s question (2), p. 983](https://doi.org/10.4153/CJM-1974-091-6) and [Freedman’s Problem 1.81(a)](https://math.berkeley.edu/sites/default/files/surv-295-ruberman-watermarked-author-pdf.pdf#page=74).

For another example, taking $F=S^1$ gives continuum many isotopy classes of [embedded tori in the four-sphere](Product/Torus.lean#L47). The open chart comes from $\mathbb{R}^3\times S^1\cong\mathbb{C}\times\mathbb{C}^{\times}$.

## How the knots are distinguished

![Three successive finite stages of a nested clasp construction, with an enlargement of the upper clasp at each stage](paper/finite-stages.png)

*Three finite stages, with the upper clasp enlarged below. The degrees 6, 36 and 36 illustrate how a layer can be repeated. The proof chooses degrees inductively and distinguishes the limiting embeddings.*

Start with a solid torus. At each step, replace its core by a cyclic lift of a winding-one pattern and take a thinner torus around the new core. A layer of degree $r$ contributes at least one class to a completed twisted homology group of rank $b_r$. Repeating the layer makes $b_r$ large. Staying sufficiently close to the preceding core keeps it bounded.

An isotopy can change a knot complement. Comparing the two ends with the complement of the track shows that the ranks can change by only a bounded amount as $r$ varies. For products, the lower bound uses one chosen twist, while the upper bound holds for every twist that could reach the other end. A binary tree of choices then gives an unbounded discrepancy for each pair of distinct branches.

The [proof guide](docs/proof.md) matches the paper to the Lean files. The argument leaves the isotopy class of the particular Bing sling open.

## Check the proof

Install [Elan](https://github.com/leanprover/elan#installation) and run the following in the repository root. The [toolchain](lean-toolchain) and [dependency revisions](lake-manifest.json) are pinned.

```sh
lake build
lake env lean Check.lean
lake env lean Audit.lean
```

[Check.lean](Check.lean) restates the results directly in Mathlib notation. [Audit.lean](Audit.lean) checks project declarations against the three permitted axioms `propext`, `Classical.choice` and `Quot.sound`. See the [verification records](verification/README.md) for dependency caches and a second check using Nanoda.

To use the results in Lean, import `Product`. All names below are in the `WildKnot` namespace.

| Result | Lean declaration |
| --- | --- |
| Main theorem | [`cardinal_path_components_embeddings_product_of_open`](Product/Components.lean#L77) |
| Closed manifold case | [`cardinal_path_components_embeddings_circle_prod_sphere`](Product/Components.lean#L87) |
| Rolfsen’s corollary | [`Rolfsen.cardinal_path_components_embeddings_circle_sphere`](Product/Rolfsen.lean#L34) |
| Failure of path connectedness | [`Rolfsen.not_pathConnectedSpace_embeddings_circle_sphere`](Product/Rolfsen.lean#L49) |
| Two-torus in the four-sphere | [`cardinal_path_components_embeddings_torus_four_sphere`](Product/Torus.lean#L47) |
