module

public import Product.MBounds
public import Product.MReduce

@[expose] public section

/-!
# First homology of the completed product complex

For a phase pulled back from X, a slice is a split injection on first
homology. Conversely, if bounded horizontal loops of positive angular
winding are available, the slice surjects onto first homology even for
a meridional phase that varies along the other factor.
-/

namespace WildKnot.Multiplicity
open PathBar PathBar.Total Energy Energy.Compression Chains Set
noncomputable section

variable {X F : Type} [TopologicalSpace X] [TopologicalSpace F]

theorem inj (p : C(X,Target)) (r : ℕ) (c : F) :
    ∃ f : (cells p r).all.H₁ →ₗ[Coeff] (cells (base p F) r).all.H₁, Function.Injective f := by
  let g : C(X × F,X) := ContinuousMap.fst
  let A := push (base p F) r (slice c)
  let B := push p r g
  refine ⟨A.induced, Function.LeftInverse.injective
    (left A B (on₁ (base p F) r (slice c)) (on₁ p r g) rfl rfl ?_)⟩
  intro i
  obtain ⟨x,y,e⟩ := (show Arrow X from i)
  erw [← pack_single]
  change (on₁ p r g).linear ((on₁ (base p F) r (slice c)).linear (pack _ (arrow e))) =
    pack _ (arrow e)
  erw [on₁_arrow,on₁_arrow]
  rfl

variable (q : C(X × F,Target)) (r : ℕ) (c : F)

theorem hor_supported {x y : X} (d : Path x y) :
    arrow (hor d c) ∈ Finsupp.supported Coeff Coeff
      (part q r (range (slice c))).S₁ := by
  refine Finsupp.single_mem_supported Coeff 1 ?_
  rintro _ ⟨t,rfl⟩
  exact ⟨d t,rfl⟩

theorem residual (s : ∀ i : F, Path i c) (l : ∀ z : X, Path z z)
    (ht : ∀ z, tr q r (hor (l z) c)-1 ≠ 0)
    {x y : X} {u v : F} (d : Path x y) (b : Path u v) :
    arrow (d.prod b) - (faceBd q angleRoutes (character r) (H q r c s l (arrow (d.prod b))) +
      K c s (vertexBd q angleRoutes (character r) (arrow (d.prod b)))) ∈
    Finsupp.supported Coeff Coeff (part q r (range (slice c))).S₁ := by
  rw [H_arrow,slide_bd q r c s d b l (ht y)]
  let U : Submodule Coeff (Arrow (X × F) →₀ Coeff) :=
    Finsupp.supported Coeff Coeff (part q r (range (slice c))).S₁
  have he := hor_supported q r c (l y)
  exact U.sub_mem (U.smul_mem _ (hor_supported q r c d))
    (U.smul_mem _ (U.smul_mem _ (U.sub_mem (U.smul_mem _ he)
      (U.smul_mem _ (U.smul_mem _ he)))))

set_option maxHeartbeats 600000 in
theorem surj [PathConnectedSpace F] (h : ∀ i j, (q (i,j)).1 = (q (i,c)).1)
    (hr : 0 < r) (hb : LoopsBound (q.comp (slice c))) :
    ∃ f : (cells (q.comp (slice c)) r).all.H₁ →ₗ[Coeff] (cells q r).all.H₁,
      Function.Surjective f := by
  let s := fun i => PathConnectedSpace.somePath i c
  obtain ⟨B,hB,hb⟩ := hb
  choose l hl using hb
  have ht z := unit_order (loop_order q r c (e := l z) hr (hl z).1)
  let H' := Shift.op (wt₁ q r) (wt₂ q r) (-(B*r)) (H q r c s l)
    (H_bound q r c s h l B hB (fun z => (hl z).2) (fun z => (ht z).2))
  let K' := Shift.op (wt₀ q r) (wt₁ q r) (-(B*r)) (K c s) (K_bound q r c s h B hB)
  let U := part q r (range (slice c))
  have he : Topology.IsEmbedding (slice c : C(X,X × F)) :=
    Topology.IsEmbedding.of_leftInverse (g := slice c) (f := Prod.fst)
      (fun _ => rfl) continuous_fst (slice c).continuous
  let e := embeddingEquiv q r (slice c) he
  refine ⟨U.toAll.induced.comp e.toLinearMap, ?_⟩
  suffices hh : Function.Surjective U.toAll.induced by
    intro z
    obtain ⟨w,rfl⟩ := hh z
    exact ⟨e.symm w, congrArg U.toAll.induced (e.apply_symm_apply w)⟩
  refine compress U H' K' ?_
  intro i
  obtain ⟨⟨x,u⟩,⟨y,v⟩,a⟩ := (show Arrow (X × F) from i)
  erw [← pack_single]
  unfold H' K' cells
  simp only [extendCells]
  erw [Shift.on_pack,extendOperator_pack,extendOperator_pack,Shift.on_pack,
    ← map_add (pack (wt₁ q r)),← map_sub (pack (wt₁ q r)),pack_supported]
  exact residual q r c s l (fun z => (ht z).1) (a.map continuous_fst) (a.map continuous_snd)

end
end WildKnot.Multiplicity
