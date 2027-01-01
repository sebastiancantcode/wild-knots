# Quadrisecants in Lean

The project covers both counting and the local topology of wild curves. The counting result gives **exactly two alternating supporting lines** on one embedded analytic curve. The local result concerns an arbitrary topologically embedded one-manifold without boundary in a finite-dimensional real inner product space.

## A conditional theorem for wild curves

[Wild.infinite_of_bands](Quadrisecants/WildCuts.lean) concludes that the set of marked collinear quadruples is infinite for an embedded one-manifold with a wild point in a three-dimensional real inner product space. A mark specifies four distinct points. Different marks may lie on the same line. This theorem imposes no alternating-order condition.

**Six hypotheses remain.** Lean checks the implication. It does not yet prove the wild-knot conjecture unconditionally.

| Input | Where it enters |
| --- | --- |
| [Face.DiskTheorem](Quadrisecants/RawDisk.lean) | Parametrize complementary domains of planar path images by disks with continuous boundary values. |
| [Indicate.GridCriterion](Quadrisecants/IndicateGrid.lean) | Obtain local indicability for the group associated with a finite cubical region. |
| [Wild.CannonCriterion](Quadrisecants/FlatIntervals.lean) | Infer local flatness at interior parameters from uniform control of local commutators. |
| [TreeForIndicable](Quadrisecants/FiniteInterior.lean) | Use the crossed-map [splitting statement](Quadrisecants/CutImage.lean) for locally indicable groups. |
| [LevelBands](Quadrisecants/SeparatorCut.lean) | Construct separating bands whose components meeting the arc have free, finitely generated groups after the arc is removed. |
| [EndCollar.CompactificationCriterion](Quadrisecants/EndCollarComplete.lean) | Compactify the complement with one or two balls attached at endpoints and retain the specified boundary data. |

### How the proof uses the hypotheses

[Family.ParamArc.duality](Quadrisecants/ArcIntegral.lean) constructs integral arc duality in dimension three. Its proof uses a [Mayer–Vietoris sequence](Quadrisecants/MeshMV.lean) for dyadic approximations and a [polygonal description of abelianized loops](Quadrisecants/PolygonGroupHurewicz.lean). In particular, the abelianization of the whole arc complement is trivial. This alone does not imply triviality of the fundamental group.

[Family.box_condition_of_grid](Quadrisecants/GridBox.lean) uses integral duality and finite models of the punctured overlap to obtain the box condition under the disk theorem and cubical criterion. [Wild.flat_of_grid](Quadrisecants/GridBox.lean) also uses Cannon’s criterion to get a flat point in every nondegenerate subinterval. At this stage the wild set might still be nonempty.

[CutHeight](Quadrisecants/CutHeight.lean) places two zeros on flat subarcs. [SeparatorSelect](Quadrisecants/SeparatorSelect.lean) uses parallel transport to select one component of a band as a separating overlap. [OpenCutRange](Quadrisecants/OpenCutRange.lean) applies the tree hypothesis to obtain finite generation of an image group. [FiniteInterior](Quadrisecants/FiniteInterior.lean) and [FiniteSubarc](Quadrisecants/FiniteSubarc.lean) then put small local loop images inside finitely generated subgroups. This controls both endpoints of a smaller arc because they lie in the interior of the original one. The [collar argument](Quadrisecants/EndCollarComplete.lean) uses the compactification hypothesis to rule out residual wild points.

## Local boxes and flat points

The following steps explain the earlier [flat interval theorem](Quadrisecants/FlatIntervals.lean) used in this proof.

1. [ConeContact](Quadrisecants/ConeContact.lean) turns a remote arc with injective radial directions into an interior flat point. On a wholly wild interval this forces a singleton core. [ConeFaces](Quadrisecants/ConeFaces.lean) obtains three independent linear forms from a single strict height inequality. [LocalBox](Quadrisecants/LocalBox.lean) then constructs the boxes and a common inner ball at **every** point of a compact subarc strictly inside the viewing interval. This covers the endpoints of the smaller subarc. It requires the planar disk hypothesis. [PlaneContactBox](Quadrisecants/PlaneContactBox.lean) describes the compact contact set as an inverse limit of finite partitions.
2. [ConePatchPaths](Quadrisecants/ConePatchPaths.lean) proves path connectedness of open connected three-dimensional regions after deleting compact subsets of an embedded arc. [BoxBoundaryProduct](Quadrisecants/BoxBoundaryProduct.lean) supplies an inward collar disjoint from the arc. [VanKampen](Quadrisecants/VanKampen.lean) proves the group pushout theorem for a two-set cover by interiors, with the stated path-connectedness assumptions. [VanKampenCollarApply](Quadrisecants/VanKampenCollarApply.lean) applies it in the small ball and the whole space.
3. [LiftedSplit](Quadrisecants/LiftedSplit.lean) constructs the equivariant period lift from a group pushout, a free basis on the overlap and injectivity on overlap cycles. [LiftedPathsCharts](Quadrisecants/LiftedPathsCharts.lean) uses the two contractions to produce the sheets and chart comparisons. [ConeContractsPresentation](Quadrisecants/ConeContractsPresentation.lean) connects them with affine transfer.
4. [BoxDuality](Quadrisecants/BoxDuality.lean) derives the rational tail tests and the integral unit-height loop from one integral input. [BoxContraction](Quadrisecants/BoxContraction.lean) gives the local condition for the round inner ball at every basepoint. [CannonUniform](Quadrisecants/CannonUniform.lean) passes from local to uniform control by a Lebesgue number argument.

The proof uses smaller subarcs with extensions at both ends. An isolated endpoint of an arc without an extension is outside the scope of this argument.

## From a secant box to the local abelianization criterion

[LocalContraction](Quadrisecants/LocalContraction.lean) gives the earlier formulation. Under the geometric and homological inputs below, both `Family.Patch.Moving.endpoint_contraction` and `interior_contraction` prove `Trace.KillsNullHomology`. If a based loop becomes trivial under abelianization in the small open set, its class maps to the identity in the ambient fundamental group. The endpoint theorem is written with the distinguished parameter at the left end.

The following constructions produce the affine lifts used by transfer.

1. [Source](Quadrisecants/Source.lean) allows a different open refinement above every target chart. [SourceAtlasTopology](Quadrisecants/SourceAtlasTopology.lean) constructs the local homeomorphism of possible origins using sheets parametrized by a kernel coordinate. [SourceAtlas](Quadrisecants/SourceAtlas.lean) proves that the chart differences form an atlas and that a source section gives a trivialization. The linear changes must preserve the coefficient kernel.
2. [PeriodCharts](Quadrisecants/PeriodCharts.lean) constructs the universal source lift by comparing the two pullbacks of a period lift. The comparisons work independently on the overlap. [PeriodPresentation](Quadrisecants/PeriodPresentation.lean) gives the affine presentation and projectivity from these data.
3. [SlidePatch](Quadrisecants/SlidePatch.lean) parametrizes the actual secant columns over the unit interval. [TailFace](Quadrisecants/TailFace.lean) selects a violated strict inequality. [ArcTails](Quadrisecants/ArcTails.lean) bounds every exterior tail away from one central parameter neighborhood. [TailRegion](Quadrisecants/TailRegion.lean) gives one open neighborhood for all the resulting cuts via `Faces.common`.
4. [SlideOriginMap](Quadrisecants/SlideOriginMap.lean) kills the based word of a slide loop even when the basepoint moves during the contraction. [SlideOrigin](Quadrisecants/SlideOrigin.lean) uses paths within each component to construct the two sections. [TailAtlas](Quadrisecants/TailAtlas.lean) constructs the scalar lift and its section over the smaller preimage. [SlideAtlas](Quadrisecants/SlideAtlas.lean) converts both to the inputs of transfer.
5. [TailRestriction](Quadrisecants/TailRestriction.lean) proves extension of the scalar period by subtracting two evaluations. [TailImages](Quadrisecants/TailImages.lean) obtains a trivial image at the endpoint and an isomorphism onto the integers by height in the interior. [EvaluationHeight](Quadrisecants/EvaluationHeight.lean) realizes a unit-height loop from integral evaluations. [LoopAbelian](Quadrisecants/LoopAbelian.lean) proves both cases of the abelianization criterion.
6. For the separate finite cut, [CutPushoutRange](Quadrisecants/CutPushoutRange.lean) proves finite generation from two pushout squares of groups, trivial whole-complement abelianization, a finitely generated surface image, local indicability, the universal presentation and the stated tree input. [CutPushout](Quadrisecants/CutPushout.lean) allows changes of the inside and surface models by isomorphisms.

The local calculation above now uses the geometric constructions in the preceding section. The finite-cut argument still needs its separate geometric and tree inputs.

## From the transferred charts to local fundamental groups

The Lean results in this section are **conditional**. Each of the three local conclusions uses a moving secant patch, a based system of charts and a specified lift upstairs. The group of the smaller open set enters via the image of its inclusion on Mathlib's fundamental groups, defined in [LocalLoops](Quadrisecants/LocalLoops.lean).

1. [BasedFrame](Quadrisecants/BasedFrame.lean) associates a based loop to a change of charts. The right factor is traversed first. [AffinePath](Quadrisecants/AffinePath.lean) and [FrameAction](Quadrisecants/FrameAction.lean) track parallel transport on path classes. [FrameDescent](Quadrisecants/FrameDescent.lean) recovers a crossed map projecting exactly to the prescribed one. A section over the full preimage gives a fixed point downstairs, hence a principal restriction on the image of the smaller group.
2. [OneLift](Quadrisecants/OneLift.lean) and [UniversalDescent](Quadrisecants/UniversalDescent.lean) reduce projectivity to lifting just the universal crossed map through its free presentation. The resulting section retains the original group elements as basis labels.
3. [SecantImages](Quadrisecants/SecantImages.lean) proves the trivial endpoint image and the interior isomorphism onto the integers by height. [TailTests](Quadrisecants/TailTests.lean) uses differences between exterior values and the endpoint value on the same side. Inputs include an evaluation map injective modulo constants, local indicability, scalar atlases with sections over the same smaller set and, for the interior, an integral height attaining one.
4. [SurfaceCharacters](Quadrisecants/SurfaceCharacters.lean) proves finite generation of the image in the finite cut case. Extending characters by zero in the whole complement and extending permutations in the local complement use separate gluing properties. [CutRestrict](Quadrisecants/CutRestrict.lean) trims coefficients to the image subgroup. [CutFactor](Quadrisecants/CutFactor.lean) proves descent after deleting the labels used by surface generators. [CutCollapseLabels](Quadrisecants/CutCollapseLabels.lean) proves that the deleted labels generate the image. [CutImage](Quadrisecants/CutImage.lean) states the precise external consequence of the tree theorem as `TreeInput`.

## Transferring affine lifts

The main statement is [Face.DiskTheorem.wild_transfer](Quadrisecants/WildTransfer.lean). Given planar disk extension and a wild point on a closed embedded one-manifold without boundary in three-space, either the specified neighborhood has infinitely many collinear four-point subsets or there are arbitrarily small secant boxes with affine descent. The descent takes as input an [atlas of possible origins](Quadrisecants/TraceAtlas.lean) for the prescribed lift upstairs. It constructs a lift of the affine transition equations on a refined cover downstairs. The same lift admits a parallel origin on every open set whose full preimage admits one.

[Face.DiskTheorem.arc_transfer](Quadrisecants/ArcTransfer.lean) is the compact arc version. On a symmetric closed interval it assumes a wild midpoint, an embedding and no four collinear points. Under the same disk theorem it supplies secant boxes with affine descent in every open neighborhood of the translated midpoint. This argument makes no assumption about the endpoints of the arc.

[Family.Patch.Moving.transfer](Quadrisecants/MovingTransfer.lean) is the corresponding theorem for a single patch. It works over every subset of a sufficiently small ball. The integer index and surjectivity are conclusions of the geometric construction.

### Why the weights exist

1. [MovingColumn](Quadrisecants/MovingColumn.lean) keeps the original affine lines fixed. At a hit with viewpoint $y$ the reverse triangle inequality bounds the absolute height by $\|y\|$. [MovingPatch](Quadrisecants/MovingPatch.lean) identifies each fiber with the zero set of a planar difference of directions, in one angular chart for the whole family.
2. [GridIncrement](Quadrisecants/GridIncrement.lean) records the integer difference between the change of argument on an edge and the change of its principal endpoint arguments, measured in turns. [GridMarks](Quadrisecants/GridMarks.lean) labels closed cells according to which part of the fiber they meet. A zero on a shared edge forces equal labels on both sides. [GridFlux](Quadrisecants/GridFlux.lean) cancels these edges before any argument calculation.
3. [GridValue](Quadrisecants/GridValue.lean) proves independence by common refinement. [GridStable](Quadrisecants/GridStable.lean) shows that moving the viewpoint changes surviving edge increments by vertex differences. They sum to zero around each boundary. [GridIndex](Quadrisecants/GridIndex.lean) establishes the index axioms for a proper map with a planar diagram. [MovingIndex](Quadrisecants/MovingIndex.lean) supplies the same nonzero total on all smaller targets, including disconnected ones.

### How transfer uses the weights

1. **How the geometry enters.** [Coordinates](Quadrisecants/CornerPatch.lean) records the two original visit times before the shear. On a fixed fiber at least one time uniquely specifies each point. Otherwise three parameter pairs share alternate endpoints, forcing four hits on one line. [FiberCut](Quadrisecants/FiberCut.lean) cuts any nonsingleton subset into two proper pieces intersecting in at most one point. [FiberInduction](Quadrisecants/FiberInduction.lean) proves the corresponding compact induction principle.
2. **Origins.** [FiberSection](Quadrisecants/FiberSection.lean) glues local sections of a homogeneous local homeomorphism over a compact fiber. [TraceAtlas](Quadrisecants/TraceAtlas.lean) uses properness to get a section on the full preimage of a smaller neighborhood. Its input consists of the spaces of possible origins over prescribed origins, with locally constant differences in compatible linear coordinates.
3. **Signed averaging.** [LocalIndex](Quadrisecants/LocalIndex.lean) derives conserved rational weights on clopen fiber subsets from an integer index with nonzero total, additivity, excision and local stability. [FiberSum](Quadrisecants/FiberSum.lean) and [TraceLocal](Quadrisecants/TraceLocal.lean) average locally constant vector functions even on infinite fibers. [TraceTransfer](Quadrisecants/TraceTransfer.lean) checks the affine cocycle and section equations after averaging.
4. **Periods.** [AffinePeriodSplit](Quadrisecants/AffinePeriodSplit.lean) constructs a lift on a possibly disconnected groupoid, with an isomorphism over the prescribed system for each deck translate, given the homology splitting, overlap lift and period data. The two-sheet comparison now yields a source atlas once the path and coordinate data of the lifted charts are supplied.

[CapLift](Quadrisecants/CapLift.lean) and [BeltSphere](Quadrisecants/BeltSphere.lean) record independent checks of the two-set arguments. In particular a loop in an overlap of contractible sets extends to a sphere respecting the cover, with a belt on which the map is independent of latitude.

## From a wild point to a family of secants

The main geometric theorem is [Face.DiskTheorem.wild_family](Quadrisecants/WildFamily.lean). Assume the disk theorem below and a closed embedding of a one-manifold without boundary into a real three-dimensional inner product space. Fix a wild point and any neighborhood of it. Either this neighborhood contains infinitely many collinear four-point subsets of the curve or it contains a fixed arc free of such subsets which supplies the following construction at every smaller scale. Translate the point to zero.

* [WildPatch](Quadrisecants/WildPatch.lean) gives a box of secants whose image lies in an arbitrarily small neighborhood. Each affine column has two distinct hits on the arc beyond its top end. Inside the box the preimage of the whole translated curve is a continuous height graph over a closed subset, missing both caps.
* [EssentialBall](Quadrisecants/EssentialBall.lean) gives one positive radius per box. For every point in that ball the boundary map into its complement is not nullhomotopic. Every continuous filling of the same boundary covers that ball. For every open subset of the ball the full preimage in the box is open and maps properly and surjectively onto the subset.
* [PatchCover](Quadrisecants/PatchCover.lean) covers the complement of the graph in the box by two relatively open contractible sets. Their overlap consists of all columns missing the curve. The manuscript uses these sets to glue two pullbacks from the universal cover.

The obstruction has a concrete proof. [Clutching](Quadrisecants/Clutching.lean) rules out a continuous nonzero section of the complex lines assigned to the boundary. Such a section would give two continuous arguments on the equator whose difference lifts a map of nonzero winding. [SpinTransport](Quadrisecants/SpinTransport.lean) carries the section test along compact homotopies. [ChartTransport](Quadrisecants/ChartTransport.lean) and [StableValues](Quadrisecants/StableValues.lean) take the obstruction back to the actual secants and allow small translations.

### Finding the local winding

In dimension three [Face.DiskTheorem.wild](Quadrisecants/Universal.lean) reduces the interior case to a specific crossing of the angular map, assuming one planar disk extension result. Either every neighborhood has infinitely many four-point markings, or a neighborhood with only finitely many markings contains a marking-free subarc with a crossing. The second case gives more information than the repeated-ray alternative below.

* [RawDisk](Quadrisecants/RawDisk.lean) states the remaining planar hypothesis. For each complementary component of a nondegenerate path image on the sphere there is a parametrization by the open disk which extends continuously over its closure. The boundary map need not be injective. [DiskData](Quadrisecants/DiskData.lean) deduces the two boundary properties used by the face argument. [SlitDisk](Quadrisecants/SlitDisk.lean) derives planar arc straightening by matching the two sides of a slit.
* [Winding](Quadrisecants/Winding.lean) identifies a unique nonzero integer. It is the difference of the terminal angles of the two routes around the rectangle, divided by $2\pi$. A compatible boundary lift exists exactly when this difference vanishes.
* [Focus](Quadrisecants/Focus.lean) proves `Face.Crossing.focus`. A fixed closed interval, possibly a point, supports a graph of angular coincidences. Every open neighborhood of that graph contains a sheared rectangle of nonzero winding whose coincidences have just one radial order. [JumpSupport](Quadrisecants/JumpSupport.lean) finds the interval using the last place where the accumulated turn is zero. [MiddleTurn](Quadrisecants/MiddleTurn.lean) removes the zero-free bands above and below the graph.
* The disk theorem, the one-sided case at an arc endpoint and the common cone of heights on a wholly wild interval remain open in Lean.

## Local groups without division rings

The following results isolate the algebra used after transfer. Write $G$ for the group of the smaller complement, $H$ for the ambient group, $A$ for a subgroup of $G$, and $φ:G→H$ for the comparison map. The algebra need not assume $φ$ injective.

- [Strebel](Quadrisecants/Strebel.lean) proves `SupportDrop.row_detects` for locally indicable groups over any field. If the augmented equations are injective on finite rows, so are the group-algebra equations. The proof stacks coefficients by height and strictly reduces the union of group supports. The family of output tests may be infinite.
- [TrivialAction](Quadrisecants/TrivialAction.lean) identifies the trivial-action presentation with the abelianization tensored with the coefficient ring. [Projective](Quadrisecants/Projective.lean) proves that lifting crossed homomorphisms modulo principal maps is equivalent to projectivity of the presentation.
- Assume local indicability of $H$, the lifting property, and a family of crossed homomorphisms whose restrictions to $A$ are principal. If their augmented common kernel has dimension zero, `SupportDrop.endpoint_image` gives $φ(A)=1$. If its dimension is at most one and the image contains an element of height one, [LocalImage.cyclic_image](Quadrisecants/CyclicImage.lean) proves that height on $φ(A)$ is bijective onto the integers. [HeightRows](Quadrisecants/HeightRows.lean) supplies the extra injectivity test by retaining the nonzero-height coefficients of the boundary.
- The argument uses no division rings. The external group inputs for the finite cut are recorded above.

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

## Which repeated rays can obstruct straightening?

Write $s \prec t$ when the images lie on the same open ray and $s$ gives the nearer hit. For a compact arc centered at the origin, ask for a continuous strictly increasing change of time $\theta$ fixing zero, with $|\theta(s)|<|\theta(t)|$ whenever $s\prec t$. [`Branches.feasible_iff`](Quadrisecants/OrderCriterion.lean) gives a complete criterion. There are just two ways it can fail.

* An inversion occurs on one branch, with $st>0$, $s\prec t$ and $|s|>|t|$.
* Across the two branches there are $a\le b<0<c\le d$ with $a\prec c$ and $d\prec b$. They would force $|\theta(b)|\le |\theta(a)|<|\theta(c)|\le |\theta(d)|<|\theta(b)|$.

The sufficiency proof fixes the negative time scale. [Constraints](Quadrisecants/Constraints.lean) puts upper and lower bounds for the positive time scale into two compact subsets of a square. [Barrier](Quadrisecants/Barrier.lean) constructs a strictly increasing graph separating them by balancing two weighted one-sided distances. [Branches](Quadrisecants/Branches.lean) handles the change of parameter. [`Branches.flat_of_order`](Quadrisecants/OrderCriterion.lean) then applies the radial extension and sphere straightening. This criterion is necessary and sufficient for the specified radial prescription. An arbitrary flat arc may have inversions.

### What if there are only finitely many quadrisecants nearby?

[`Recurrence.local_alternatives`](Quadrisecants/Recurrence.lean) gives a further unconditional result for a nonflat point. In every neighborhood, either there are infinitely many collinear four-point subsets, or there is a centered subarc in that neighborhood containing no such subset and displaying one of two recurring configurations. Consider the space of pairs $(s,t)$ in its open punctured time interval with $s<t$ and equal direction.

1. At arbitrarily small scales there are inversions belonging to compact connected components of this space or to reversed folds.
2. At arbitrarily small scales there are two pairs $(a,c),(b,d)$ with $a<b<0<c<d$, $a\prec c$ and $d\prec b$. They belong to different compact components and to different supporting lines.

In each alternative **any finite list of components can be avoided**. The components refer to the one fixed arc. A fold pairs $[a,u)$ with $(u,b]$ along a simple angular arc traversed out and back. A reversed fold has the wrong radial order.

The proof uses the bound of two visits per direction. [Matching](Quadrisecants/Matching.lean) shows the partner varies homeomorphically on each component. [EndsOfPairs](Quadrisecants/EndsOfPairs.lean) bounds the number of components reaching the four parameter ends by four. If a single component accumulated at $(0,0)$ it would pair both entire short tails with constant radial order. [Obstruction](Quadrisecants/Obstruction.lean) and [Families](Quadrisecants/Families.lean) rule this out at a nonflat point. Away from the ends [Fold](Quadrisecants/Fold.lean) classifies all noncompact components as folds. These facts give the two alternatives above.

### From a finite change to an infinite construction

[`Pipeline.flat_of_patches`](Quadrisecants/Pipeline.lean) is **conditional**. For each compact component one must supply a relatively open patch containing it, and each reversed fold must also be treated. From every permitted state, one must be able to separate the requested patch or fold on the tracked subarc, with arbitrarily small angular and ambient displacement. The new state must preserve radii, keep all previously distinct directions distinct and have uniformly continuous ambient inverse. An identity state is required. No bound on the number of contacts in a patch is imposed.

[CompactPairs](Quadrisecants/CompactPairs.lean), [FoldCover](Quadrisecants/FoldCover.lean) and [Schedule](Quadrisecants/Schedule.lean) give the countability results. [Limits](Quadrisecants/Limits.lean) controls inverse convergence and protects every previously separated pair, even on the punctured interval. The limit is an ambient homeomorphism. The surviving pairs cannot violate the radial order criterion near the center.

[`Stages.flat_two_phases`](Quadrisecants/Stages.lean) separates the work into two successive constructions. During the compact phase the finite states must preserve every original noncompact pair on the tracked arc. The theorem proves that the limit retains exactly these pairs. On a smaller arc a different system of moves can now process each reversed fold once. The fold hypothesis is imposed only after the first limit.

### What a single chart achieves

[Collar](Quadrisecants/Collar.lean) proves a disk restriction statement given a suitable parametrization. [Opening](Quadrisecants/Opening.lean), [Clamp](Quadrisecants/Clamp.lean), [Realize](Quadrisecants/Realize.lean) and [OpeningData](Quadrisecants/OpeningData.lean) give a splitting formula and homeomorphism in box coordinates under explicit sidedness, embedding and continuity hypotheses.

[`Patch.open_arc`](Quadrisecants/Patch.lean) takes a spherical chart and compact path data covering all noncentral visits to that chart on a centered subarc. For every positive displacement bound it produces an ambient homeomorphism preserving radii and meeting the bound in both position and direction. The new ray pairs equal the old ones minus exactly the contacts assigned opposite sides.

The key to the ambient extension is a compact graph. [Sector](Quadrisecants/Sector.lean) relates old and new angular heights using their products with the radius. [Cone](Quadrisecants/Cone.lean) and [Ambient](Quadrisecants/Ambient.lean) take this graph into physical coordinates. At radius zero the entire angular ambiguity collapses to one pair of origins. [Glue](Quadrisecants/Glue.lean) extends by the identity across the sector boundary. [Motion](Quadrisecants/Motion.lean) gives simultaneous control of angular and physical displacement.

[ChartTrack](Quadrisecants/ChartTrack.lean) obtains the track from the embedded arc itself. [Sided](Quadrisecants/Sided.lean), [Footprint](Quadrisecants/Footprint.lean) and [Windows](Quadrisecants/Windows.lean) reduce the geometric input to the two projected path pieces. A double direction has no third visit. Consequently, a chart satisfying the side conditions on just those pieces controls the entire tracked arc. `Windows.Window.delete` verifies the exact set of surviving pairs.

### Whole compact components at separated scales

[Scales.separated](Quadrisecants/Scales.lean) strengthens the recurrence result in dimension three under **one explicit input**, [Slit.ArcTheorem](Quadrisecants/Reindex.lean). The input says that a homeomorphism of the plane can take any simple compact planar arc to the unit segment. It is a classical theorem. Its proof is outside this Lean project.

Suppose the arc is nonflat at the center and each direction is visited at most twice. There are distinct compact components $C_n$ of the original ordered pair space and positive numbers $r_n$ tending to zero, with $r_0=B$ and $r_{n+1}<r_n/2$, such that

$$
(s,t)\in C_n \quad\Longrightarrow\quad \{|s|,|t|\}\subset(r_{n+1},r_n).
$$

Both parameters of **every pair** in the component lie in that range in absolute value. These are scales of the curve parameter. The theorem gives no lower bound on the number of quadrisecants.

To see the gain, first use [Planar.compact_recurs](Quadrisecants/Planar.lean) to find a compact component with a pair near the center while excluding any finite list. At scale $b$ exclude components using either $b$ or $-b$. There are at most two because a parameter has at most one partner. The two projections of a component are intervals, so both projections of the selected component stay strictly inside $(-b,b)$. They are compact and avoid zero. Choose the next scale below their distance from zero and below $b/2$. [Confined](Quadrisecants/Confined.lean) and [Annuli](Quadrisecants/Annuli.lean) verify this argument.

[Scales.local_alternatives](Quadrisecants/Scales.lean) applies this to any neighborhood of a wild point. Under the same planar theorem, either there are infinitely many local markings or one fixed subarc without markings has both the earlier order obstruction and this sequence of compact components. The two conclusions can have different witnesses.

### Failure of disk separation

[Obstructions.wild_alternatives](Quadrisecants/DiskObstruction.lean) strengthens the second branch above. The same single input about planar arcs suffices. For a marked-free arc, the two-visit bound includes the endpoints of the closed interval. Select the sequence so that **every selected component fails the disk test**.

Take ordered disjoint compact intervals $I<J$ of times enclosing the two projections of the component. Require every common direction to come from the interiors of both intervals. [CrossGaps](Quadrisecants/CrossGaps.lean) and [VisitsExist](Quadrisecants/VisitsExist.lean) prove that such visits always exist. Write $U=h(I)$, $V=h(J)$ for the spherical images. No such choice admits an embedded disk whose closed image contains $V$ and meets $U$ precisely in $U\cap V$, with $V\setminus U$ in the interior and $U$ disjoint from the interior. The precise quantifiers, including more general choices of visits, are in [Visits](Quadrisecants/Visits.lean) and [Region](Quadrisecants/Region.lean).

Here is why.

1. [ParamDisk](Quadrisecants/ParamDisk.lean) and [FaceRegion](Quadrisecants/FaceRegion.lean) turn an open parametrization of the face with continuous extension and uniqueness over the contacts into such a disk. The radius is determined by distance to the inverse image of the second visit.
2. The contacts embed in the first parameter interval, so they miss a point of the boundary circle. [CircleArc](Quadrisecants/CircleArc.lean) selects a single arc containing them. [OrientedBoundary](Quadrisecants/OrientedBoundary.lean) uses planar straightening and the connected half-squares to put the visits on opposite sides. [ContactChart](Quadrisecants/ContactChart.lean) produces the chart data needed for an opening.
3. Away from the split contacts the vertical prescription uses $y/\max(\delta(x),|y|)$. On any compact set of untouched directions that denominator is bounded below by a positive constant. [PositiveWidth](Quadrisecants/PositiveWidth.lean) raises the width to that constant wherever necessary. The result extends to a sphere homeomorphism agreeing with the split prescription on this compact set.
4. [History](Quadrisecants/History.lean) and [Transport](Quadrisecants/Transport.lean) compose these homeomorphisms on the retained pieces. The entire original chart can be transported at once. [OriginalCharts.flat](Quadrisecants/OriginalCharts.lean) proves local flatness if all compact components confined to one sufficiently small scale admit such charts. Its contrapositive and the construction of the radii give the result.

### The face test

[Face.one_face](Quadrisecants/PathFace.lean) takes two parts of the same path and a compact boundary missed by the interior of the second part. Assume that on every relevant rectangle without boundary coincidences the direction of the difference admits a continuous real argument around the boundary. This is the boundary formulation of zero planar degree. The Lean statement uses the lift condition directly.

[CommonAngle](Quadrisecants/CommonAngle.lean) compares opposite sides and descends the resulting argument to the first image together with the boundary. For two points $v,w$ on the second path outside this union, place $v$ at zero and $w$ at infinity by the coordinate $(z-v)/(z-w)$. If they lay in different faces, the face of zero would be bounded. Extend the argument by Tietze and paste its exponential inside that face to the radial direction outside. [NoAngle](Quadrisecants/NoAngle.lean) rules this out by lifting from the entire plane.

### From the face test to a rectangle with nonzero winding

[Face.wild_rectangle](Quadrisecants/WildBox.lean) proves the following conditional alternative in dimension three. In every neighborhood of a wild point there are infinitely many four-point markings, or one embedded arc through that point has no markings and its angular map has a [bad rectangle](Quadrisecants/BadBox.lean). For one fixed pole, every choice of plane coordinates at that pole gives some such rectangle. Its two parameter intervals are separated. The four edges have no coincidences and there is no continuous real argument for the difference direction around them. [BoxHit](Quadrisecants/BoxHit.lean) proves that an interior coincidence must occur.

The intermediate theorem takes three planar inputs. [Universal](Quadrisecants/Universal.lean) now supplies all three from the single disk extension hypothesis. The first is the planar arc theorem used above. The other two are stated in [FaceInputs](Quadrisecants/FaceInputs.lean) for a complementary domain of a nondegenerate path image in the sphere.

* `Extension` supplies a disk map with continuous extension to the closed disk and a unique preimage at each boundary point whose removal leaves the path image connected.
* `ArcBoundary` says an arc in the path image lies in the face boundary if its endpoints do and deleting the arc leaves the path image connected.

[Face.flat_of_zero](Quadrisecants/DegreeFlat.lean) gives the contrapositive under these inputs. Here is the key simplification. The entire set of common values of two separated visits embeds in the real line. [CompactLift](Quadrisecants/CompactLift.lean) lifts a circle map on any compact subset of the line. The same pasting proof then gives [paths avoiding the common values and a spare pole](Quadrisecants/FacePathJoin.lean). One path through the four endpoint images suffices. Cut back to the first hits of this path on each side of each visit. [FrameExists](Quadrisecants/FrameExists.lean) checks this construction.

The first path and the connecting path together form an obstacle. [FrameNoCut](Quadrisecants/FrameNoCut.lean) proves that deleting any connected subset of contacts leaves this obstacle connected. [ContactEnds](Quadrisecants/ContactEnds.lean) locates the ends of the contact intervals. [FaceClosure](Quadrisecants/FaceClosure.lean) applies the two extra inputs to fill a face, giving the separating disk that nonflatness rules out.

The winding and localization argument above starts from this boundary obstruction. The integer counts the change of argument of a planar difference. It does not count quadrisecants.

### Removing reversed folds

1. [FoldTails](Quadrisecants/FoldTails.lean) chooses two possibly different cutoffs, leaving whole folds. [FoldState](Quadrisecants/FoldState.lean) proves that each proposed fold still having even one pair at a finite stage is intact.
2. [Approach](Quadrisecants/Approach.lean) derives the two disjoint incoming pieces. [Tip](Quadrisecants/Tip.lean) turns a suitable chart into a window. The amplitude tends to zero at the tip, so there is no continuity requirement on a side label there.
3. [Peel](Quadrisecants/Peel.lean) and [TailMoves](Quadrisecants/TailMoves.lean) keep the full pair relation on the larger interval while allowing deletions only on the shortened tails. [`Planar.after_compacts`](Quadrisecants/Planar.lean) proves flatness from the separation hypothesis and a radius-preserving change that removes exactly the compact components on the tracked interval. If a smaller interval already misses them, the identity supplies the required change.

### How the planar step works

[Scales.planar](Quadrisecants/Scales.lean) derives `Planar.Separates` in dimension three from `Slit.ArcTheorem`. Two incoming paths end at the base of a simple arc on the sphere. Each path may touch itself. Off the common base they miss each other and the arc. A chart is required that straightens the arc and puts the approaching tails on strictly opposite sides.

1. [SpherePlane](Quadrisecants/SpherePlane.lean) finds a stereographic chart containing the simple arc. [Reindex](Quadrisecants/Reindex.lean) turns setwise straightening into straightening with a prescribed parametrization. Apply it first to take the given arc to the unit segment starting at zero.
2. [Trimmed](Quadrisecants/Trimmed.lean) cuts the paths at their last entrances to a small disk. [SlitPolar](Quadrisecants/SlitPolar.lean) and [LiftSets](Quadrisecants/LiftSets.lean) put the two closed obstacles in half-strip coordinates. The two entrances give distinct points on the finite edge. The sign changes once between them. [StripSigns](Quadrisecants/StripSigns.lean) selects a sign function and [StripArc](Quadrisecants/StripArc.lean) gives a mesh tolerance on each compact band.
3. [Spacing](Quadrisecants/Spacing.lean) and [Zipper](Quadrisecants/Zipper.lean) allow neighboring rows to have different numbers of subdivisions. Merging the two ordered lists of heights gives a triangle at each advance. [Incidence](Quadrisecants/Incidence.lean) and [Rails](Quadrisecants/Rails.lean) prove the boundary crossing has one incident face and every other crossing has two. [CellSize](Quadrisecants/CellSize.lean) bounds each diameter.
4. [Slice](Quadrisecants/Slice.lean), [Interior](Quadrisecants/Interior.lean) and [Traversal](Quadrisecants/Traversal.lean) verify that the midpoint chords give an embedded drawing. [RayWalk](Quadrisecants/RayWalk.lean) follows the unique forward route. [Between](Quadrisecants/Between.lean) and [DiskCut](Quadrisecants/DiskCut.lean) construct the simple arc to zero, starting strictly between the entrances.
5. [Crosscut](Quadrisecants/Crosscut.lean) proves that a joining path must meet the arc. Compare radii and angles on a parameter square. A nonzero difference would admit a continuous argument. [BoundaryTurn](Quadrisecants/BoundaryTurn.lean) gets incompatible changes in that argument on the two routes between the same corners.
6. [Separation](Quadrisecants/Separation.lean) applies the crossing test to both trimmed tails. Straighten the union of the new arc and the original slit. In a small ball each open half is convex, so the tails have opposite signs. [SphericalSeparation](Quadrisecants/SphericalSeparation.lean) returns the required chart on the sphere.

The separation argument through step 5 uses no planar arc straightening hypothesis once the paths are given in slit coordinates. The first and second uses of straightening remain explicit in step 1 and step 6.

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
| [Rectangles](Quadrisecants/Rectangles.lean), [Boxes](Quadrisecants/Boxes.lean) | Enclose the ordered zeros in finitely many boxes with uniform boundary clearance. Total disconnectedness allows arbitrarily small subordinate boxes | The planar construction above works directly on a single rectangle |
| [Angular](Quadrisecants/Angular.lean) | Without four hits, angular fibers have at most two points. The ordered coincidence graph straightens by a shear | Prove the common cone assertion on a wholly wild interval |
| [Columns](Quadrisecants/Columns.lean), [Secant](Quadrisecants/Secant.lean) | Ordered remote arcs give one-hit boxes with continuous graph and clear caps. Two deformations preserve the zero conditions | Verify the topology connecting the cap contractions to the period argument |
| [Slides](Quadrisecants/Slides.lean) | Construct opposite slides and nullhomotopies under the column and cap assumptions | Construct the common cone of heights and provide the evaluation data |
| [Projective](Quadrisecants/Projective.lean) | The module presented by the crossed-homomorphism relations is projective iff crossed maps lift modulo principal ones | Realize the lifted charts and homology splitting for the geometric cover |
| [Kernel](Quadrisecants/Kernel.lean), [Support](Quadrisecants/Support.lean), [Rank](Quadrisecants/Rank.lean) | Earlier approach. Pass from a finite matrix comparison to a common-kernel bound, obtain containment in a finitely generated subgroup, and prove coordinate and linking rigidity under the stated hypotheses | This route assumes a matrix rank comparison. The new approach above avoids that input |
| [Ends](Quadrisecants/Ends.lean) | Localize a controlled deformation through a single connected component | Construct the required exterior and collars, justify compactification and apply a tameness criterion |

[Sources and dependencies](Sources.md) documents candidate public Lean sources and the unresolved topology. These are source references. The compiled library depends only on Mathlib and its dependencies. See [Kuperberg’s Conjecture 21](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Kuperberg/Kuperberg4.pdf#page=9) for the original question.

