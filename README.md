# Path components of the space of knots

Lean proves that the compact-open space of all topological embeddings of the circle in the unit three-sphere has exactly continuum many path components. No local flatness, smoothness or extension to an ambient isotopy is assumed.

The main theorem is in [Simple/Components.lean](Simple/Components.lean), in the namespace `WildKnot`.

```lean
theorem cardinal_path_components_embeddings_circle_sphere :
    #(ZerothHomotopy
      {f : C(Circle, Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) //
        Topology.IsEmbedding f}) = 𝔠
```

Here `ZerothHomotopy` is Mathlib's quotient by paths. The subtype has the topology induced by the compact-open topology on the space of continuous maps. The same file proves `WildKnot.Simple.not_pathConnectedSpace_embeddings_circle_sphere` as a corollary.

## Build and check

Use the Lean version specified by `lean-toolchain` and keep the exact dependency revisions in `lake-manifest.json`. From the directory containing this file, run

```sh
lake build
lake env lean Check.lean
lake env lean Audit.lean
```

Lake needs the pinned dependencies on the first run. The source archive omits generated build files, external packages and the large JSONL proof export. The recorded checks are in [verification.txt](verification.txt). [Check.lean](Check.lean) states both targets directly in Mathlib terms. [Audit.lean](Audit.lean) checks every declaration in the imported project against the axiom allowlist, including generated and private declarations.

For independent checking with `leanexport` and Nanoda installed, run

```sh
lake env leanexport Simple.Components -- \
  WildKnot.cardinal_path_components_embeddings_circle_sphere \
  WildKnot.Simple.not_pathConnectedSpace_embeddings_circle_sphere > components.jsonl
lake env nanoda_bin check.json
```

## How the proof works

1. **Compare the ends of an isotopy.** [Local](Simple/Local.lean) compares each endpoint with the complement of the same short track. In the lifted angular cover, [Spatial](Simple/Spatial.lean) extends a small displacement prescribed on the track. [Motion](Simple/Motion.lean) slides along the track while holding the knot parameter fixed. The extension need not be injective. [Transfer](Simple/Transfer.lean) uses suspension and a diagonal shear to fill ordinary relative cycles. [Retraction](Simple/Retraction.lean) puts the fillings back in the cover with controlled loss of height. [Compare](Simple/Compare.lean) passes to the completed twisted chains. The result is an isomorphism of first homology groups, which implies equality of ranks.
2. **Change the angular coordinate.** [Axis](Simple/Axis.lean) and [Invariant](Simple/Invariant.lean) bound the effect of changing neighborhoods and angular coordinates uniformly in the exponent. They also prove that finiteness agrees on both sides of a coordinate change. This avoids a global finiteness theorem for arbitrary wild knots.
3. **Remove the tail.** [WholeCylinder](Simple/WholeCylinder.lean) uses the ordinary cylinder filling for a cycle minus its positive translate. The deck difference is invertible after completion. [Vanishing](Simple/Vanishing.lean) deduces vanishing of the first homology in a sufficiently close tube. [OuterBound](Simple/OuterBound.lean) applies Mayer–Vietoris. The rank bound is chosen before the exponent, although the required closeness can depend on the exponent.
4. **Separate a continuum of examples.** [Branch](Simple/Branch.lean) supplies independent classes from a block of repeated cyclic lifts of the clasp. [Controlled](Simple/Controlled.lean) chooses nested tubes with prescribed bounds for the remaining motion. At stage n the bound also guarantees finiteness at exponent n + 1. [Fusion](Simple/Fusion.lean) repeatedly tests each binary digit. For the finitely many current branches with digit one, choose long blocks. For those with digit zero, keep the tail close enough to the current core at all the finitely many test exponents. The discrepancies at a differing digit grow without bound. [Separation](Simple/Separation.lean) assembles this into pairwise nonisotopic embeddings indexed by binary sequences, all with finite ranks in the chosen axis.
5. **Pass to the sphere.** [SpherePassage](WildKnot/SpherePassage.lean) shows that stereographic inclusion reflects isotopy using a moving pole. [Components](Simple/Components.lean) injects the binary sequences into the set of components. Evaluation on a countable dense subset gives the matching upper bound.

## Relation to the three-page paper

This formalizes the circle theorem by a variant of the simplified track argument. The geometric graph approximation and the finite-graph rank-continuity theorem from the original proof have been eliminated. Some source files and algebraic names still contain `Graph`. They supply previously developed tools for ordinary chains, deck transformations, labels, finite covers and exact sequences. For the track, the subspace used in the relative chain complex is an end slice. For the tube, the omitted subspace is empty.

The paper uses relative Alexander duality. Lean proves the needed filling statement directly, in a five-dimensional thickening of the lifted track, and uses the earlier Laurent-series implementation of the twist. The paper calculates every layer's exact rank. Lean combines lower bounds from classes in the clasp blocks with the upper bounds near earlier cores. Thus it does not require the exact off-diagonal rank formula.

The additional modules [Slides](Simple/Slides.lean), [LiftedChains](Simple/LiftedChains.lean), [Lifting](Simple/Lifting.lean), [SquareTwist](Simple/SquareTwist.lean) and [Eigenvalues](Simple/Eigenvalues.lean) check separate ingredients of the paper's presentation. These include the two slides, the lifting argument using the square of the formal variable and a dimension calculation given the characteristic polynomial. They are built and audited separately from the main theorem's dependency tree. The higher-dimensional product extension and the final backtracking remark are outside the formalized theorem. The examples here are limits of clasp blocks. There is no assertion about the ordinary Bing sling.

## Size comparison

| Result | Lines in reachable declarations | Lines in all imported project files |
|---|---:|---:|
| Original Euclidean nonisotopy | 26,792 | 51,655 |
| Original sphere non-path-connectedness | 27,103 | 52,211 |
| New sphere non-path-connectedness | 22,129 | 44,587 |
| New sphere continuum theorem | 22,119 | 44,587 |
| Original local rank equality | 16,817 | 48,439 |
| New local isomorphism | 7,106 | 39,975 |

The two local rows are subproofs. Their dependencies overlap the global rows. The non-path-connectedness corollary uses the continuum theorem and adds ten covered lines.

The 311 project source files imported by the new theorem contain 4,956 lines in 30 `Simple` files and 39,631 in 281 `WildKnot` files. The former includes adaptations of previous code. The latter reuses 280 files unchanged, plus a shortened coordinate module. Of the 22,119 reachable lines, 3,347 are in `Simple` and 18,772 in `WildKnot`. The five supplementary files add 1,016 physical lines outside the main import tree. Counting all library module files in both distributions gives 45,603 here and 54,942 in the original sphere project, excluding root import lists and checking scripts.

[Reach.lean](Reach.lean) follows constants in kernel types and proof bodies, including private declarations. It counts each project source line covered by at least one recorded declaration range once. This includes comments inside the ranges and omits imports and any generated declarations with no source location of their own. This is a source coverage measure. It does not estimate the effort of writing the proof. The physical count includes comments, blank lines and unused declarations in transitively imported project files. Both measures exclude Lean, Mathlib, Tau Ceti and other external dependencies.

To reproduce the main counts, run

```sh
lake env lean --run Reach.lean Simple.Components WildKnot.cardinal_path_components_embeddings_circle_sphere --list > track.tsv
python3 measure.py Simple.Components track.tsv
lake env lean --run Reach.lean Simple.Components WildKnot.Simple.not_pathConnectedSpace_embeddings_circle_sphere
lake env lean --run Reach.lean Simple.Local WildKnot.Track.local_equivalence
```

For the old proof, copy `Reach.lean` and `measure.py` into the original sphere project and run the following after its build.

```sh
lake env lean --run Reach.lean WildKnot.SphereStatement WildKnot.not_pathConnectedSpace_embeddings_circle_sphere --list > old.tsv
python3 measure.py WildKnot.SphereStatement old.tsv
lake env lean --run Reach.lean WildKnot.GraphChartContinuity WildKnot.Energy.local_ranks
lake env lean --run Reach.lean WildKnot.Statement WildKnot.exists_nonisotopic_circle
```

The [counts](counts) directory contains the six declaration lists used for the comparison. Columns give module, constant, first line and last line. Zeroes mark constants without a recorded source range.
