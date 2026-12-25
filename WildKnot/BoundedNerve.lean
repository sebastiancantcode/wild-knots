module

public import WildKnot.MayerVertices

@[expose] public section

/-!
# A finite-cover bound on completed first homology

Assign every edge and vertex to one patch containing it. Splitting a cycle
by the edge assignment produces local chains whose boundaries sum to zero.
Using the vertex assignment splits these boundaries into zero-chains on
pairwise overlaps. If their classes vanish there, choose connecting chains
on the overlaps and subtract their antisymmetric sums from the local chains.
The corrected local chains are cycles with the same total as before.

Consequently the rank of first homology is at most the sum of the ranks
of the zeroth homologies of the pairwise overlaps, provided local cycles
bound in the full complex. No finite-support condition on cycles is needed.
-/

namespace WildKnot
open Module
noncomputable section

namespace MV

abbrev Chain.H₀ (A : Chain) := A.C₀ ⧸ LinearMap.range A.d₁

/-- A connected graph of generators suffices, even with nontrivial transport. -/
theorem Graph.connected_bound {A : Chain} {r : ℕ} (P : Graph r A) (hc : P.Connected) :
    Module.Finite Coeff A.H₀ ∧ finrank Coeff A.H₀ ≤ 1 := by
  have ht : ∃ v : A.H₀, ∀ x, ∃ c : Coeff, c • v = P.H₀class x := by
    by_cases h : Nonempty P.V
    · obtain ⟨x⟩ := h
      refine ⟨P.H₀class x,fun y => ?_⟩
      obtain ⟨a,b,w⟩ := hc y x
      exact ⟨_,w.transport.symm⟩
    · exact ⟨0,fun x => (h ⟨x⟩).elim⟩
  obtain ⟨v,hv⟩ := ht
  let f := LinearMap.toSpanSingleton Coeff A.H₀ v
  let q := (LinearMap.range A.d₁).mkQ
  have hm : ⊤ ≤ (LinearMap.range f).comap q := by
    rw [← P.spans,Submodule.span_le]
    rintro _ ⟨x,rfl⟩
    exact hv x
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective (LinearMap.range A.d₁) y
    exact hm (Submodule.mem_top : x ∈ (⊤ : Submodule Coeff A.C₀))
  exact ⟨Module.Finite.of_surjective f hs,
    (LinearMap.finrank_le_finrank_of_surjective hs).trans_eq (finrank_self _)⟩
end MV

namespace Chains
namespace Partition

variable {ι J : Type} (w : ι → ℝ) (U : J → Set ι)

/-- Give each covered cell a single owner. -/
def owner (i : ι) : Option J := by
  classical
  exact if h : ∃ j, i ∈ U j then some h.choose else none

theorem owner_mem {i : ι} {j : J} (h : owner U i = some j) : i ∈ U j := by
  unfold owner at h
  split at h
  · next he =>
    rw [← Option.some.inj h]
    exact he.choose_spec
  · contradiction

/-- Keep just the cells assigned to patch j. -/
def piece (j : J) : space w →ₗ[Coeff] space w :=
  (supported w {i | owner U i = some j}).subtype.comp
    (keep w {i | owner U i = some j})

theorem piece_mem (x : space w) (j : J) :
    piece w U j x ∈ supported w (U j) :=
  supported_mono w (show {i | owner U i = some j} ⊆ U j from fun _ h => owner_mem _ h)
    (keep w _ x).property

theorem piece_supported {x : space w} {S : Set ι} (hx : x ∈ supported w S) (j : J) :
    piece w U j x ∈ supported w (S ∩ U j) := by
  classical
  intro i hi
  by_cases h : i ∈ S
  · exact piece_mem w U x j i (fun hu => hi ⟨h,hu⟩)
  · change {i | owner U i = some j}.indicator x.val i = 0
    rw [Set.indicator_apply]
    split
    · exact hx i h
    · rfl

theorem total [Fintype J] (x : space w)
    (hx : ∀ i, x.val i ≠ 0 → ∃ j, i ∈ U j) : ∑ j, piece w U j x = x := by
  classical
  apply Subtype.ext
  funext i
  rw [Submodule.coe_sum,Finset.sum_apply]
  change (∑ j, {i | owner U i = some j}.indicator x.val i) = x.val i
  by_cases he : x.val i = 0
  · simp [Set.indicator_apply,he]
  have h := hx i he
  have ho : owner U i = some h.choose := dite_eq_left h
  simp [Set.indicator_apply,ho]

end Partition

namespace Cells.Part
variable {D : Cells} {J : Type} (V : D.Part) (W : J → D.Part)

/-- All cycles in U are boundaries in V. -/
def BoundsIn (U V : D.Part) : Prop :=
  ∀ x : space D.w₁, x ∈ supported D.w₁ U.S₁ → D.d₁.linear x = 0 →
    ∃ y : space D.w₂, y ∈ supported D.w₂ V.S₂ ∧ D.d₂.linear y = x

theorem boundsIn_of_exact {U : D.Part} (h : Function.Exact U.complex.d₂ U.complex.d₁)
    (hs : U.S₂ ⊆ V.S₂) : U.BoundsIn V := by
  intro x hx he
  obtain ⟨y,hy⟩ := (h ⟨x,hx⟩).mp (Subtype.ext he)
  exact ⟨y.val,supported_mono _ hs y.property,congrArg Subtype.val hy⟩

namespace Nerve
open Partition

def edgePart (j : J) : space D.w₁ →ₗ[Coeff] space D.w₁ :=
  piece D.w₁ (fun i => (W i).S₁) j

def pointPart (j : J) : space D.w₀ →ₗ[Coeff] space D.w₀ :=
  piece D.w₀ (fun i => (W i).S₀) j

theorem edge_mem (x : space D.w₁) (i : J) :
    edgePart W i x ∈ supported D.w₁ (W i).S₁ :=
  piece_mem D.w₁ (fun i => (W i).S₁) x i

theorem point_mem (x : space D.w₁) (i : J) :
    D.d₁.linear (edgePart W i x) ∈ supported D.w₀ (W i).S₀ :=
  D.d₁.maps_supported (W i).face₁ (edge_mem W x i)

/-- The part of the boundary of patch i assigned to patch j. -/
def fragment (i j : J) :
    space D.w₁ →ₗ[Coeff] supported D.w₀ ((W i).S₀ ∩ (W j).S₀) :=
  ((pointPart W j).comp (D.d₁.linear.comp (edgePart W i))).codRestrict _
    (fun x => piece_supported _ (fun k => (W k).S₀) (point_mem W x i) j)

/-- Pairwise zeroth-homology classes of the fragments. -/
def measure : space D.w₁ →ₗ[Coeff]
    ((p : J × J) → ((W p.1).inter (W p.2)).complex.H₀) :=
  LinearMap.pi fun p => (LinearMap.range ((W p.1).inter (W p.2)).complex.d₁).mkQ.comp
    (fragment W p.1 p.2)

theorem null_fragment (x : space D.w₁) (h : measure W x = 0) (i j : J) :
    ∃ p : space D.w₁, p ∈ supported D.w₁ ((W i).S₁ ∩ (W j).S₁) ∧
      D.d₁.linear p = pointPart W j (D.d₁.linear (edgePart W i x)) := by
  let A := ((W i).inter (W j)).complex
  have hc : (LinearMap.range A.d₁).mkQ (fragment W i j x) = 0 := congrFun h (i,j)
  obtain ⟨y,hy⟩ := (Submodule.Quotient.mk_eq_zero (LinearMap.range A.d₁)).mp hc
  exact ⟨y.val,y.property,congrArg Subtype.val hy⟩

variable [Fintype J]

/-- The boundary correction in patch i subtracts all outgoing
connectors and restores the incoming ones. -/
theorem local_correction (x : space D.w₁)
    (hx : ∑ i, edgePart W i x = x) (hz : D.d₁.linear x = 0)
    (p : J → J → space D.w₁)
    (hp : ∀ i j, D.d₁.linear (p i j) = pointPart W j (D.d₁.linear (edgePart W i x))) (i : J) :
    D.d₁.linear (edgePart W i x - ∑ j, p i j + ∑ j, p j i) = 0 := by
  have ht : ∑ j, pointPart W j (D.d₁.linear (edgePart W i x)) =
      D.d₁.linear (edgePart W i x) :=
    total _ _ _ (fun k hk => ⟨i,by_contra fun h => hk (point_mem W x i k h)⟩)
  rw [map_add,map_sub,map_sum,map_sum]
  simp only [hp,ht,sub_self,zero_add]
  rw [← map_sum,← map_sum,hx,hz,map_zero]

theorem correction_supported (x : space D.w₁) (p : J → J → space D.w₁)
    (hp : ∀ i j, p i j ∈ supported D.w₁ ((W i).S₁ ∩ (W j).S₁)) (i : J) :
    edgePart W i x - ∑ j, p i j + ∑ j, p j i ∈ supported D.w₁ (W i).S₁ := by
  let S := supported D.w₁ (W i).S₁
  exact S.add_mem (S.sub_mem (edge_mem W x i)
    (S.sum_mem (fun j _ => supported_mono D.w₁ Set.inter_subset_left (hp i j))))
    (S.sum_mem (fun j _ => supported_mono D.w₁ Set.inter_subset_right (hp j i)))

theorem boundary_of_zero (cover : ∀ e ∈ V.S₁, ∃ j, e ∈ (W j).S₁)
    (fill : ∀ j, (W j).BoundsIn V) (x : V.complex.cycles)
    (hm : measure W x.val.val = 0) : V.complex.boundaries.mkQ x = 0 := by
  let u := x.val.val
  have hx : ∑ i, edgePart W i u = u :=
    total D.w₁ (fun i => (W i).S₁) u
      (fun k hk => cover k (by_contra fun h => hk (x.val.property k h)))
  have hz : D.d₁.linear u = 0 := congrArg Subtype.val
    (show V.complex.d₁ x.val = 0 from x.property)
  choose p hp he using null_fragment W u hm
  choose y hy hd using fun i => fill i _ (correction_supported W u p hp i)
    (local_correction W u hx hz p he i)
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨⟨∑ i, y i,(supported D.w₂ V.S₂).sum_mem (fun i _ => hy i)⟩,Subtype.ext ?_⟩
  change D.d₂.linear (∑ i, y i) = u
  rw [map_sum]
  simp only [hd,Finset.sum_add_distrib,Finset.sum_sub_distrib,hx]
  rw [Finset.sum_comm (f := p)]
  exact sub_add_cancel _ _

/-- A linear section of the cycle quotient turns the overlap measurements
into an injection on first homology. -/
theorem embedding (cover : ∀ e ∈ V.S₁, ∃ j, e ∈ (W j).S₁)
    (fill : ∀ j, (W j).BoundsIn V) :
    ∃ F : V.H₁ →ₗ[Coeff] ((p : J × J) → ((W p.1).inter (W p.2)).complex.H₀),
      Function.Injective F := by
  obtain ⟨s,hs⟩ := V.complex.boundaries.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _))
  let f := (supported D.w₁ V.S₁).subtype.comp (V.complex.cycles.subtype.comp s)
  refine ⟨(measure W).comp f,(injective_iff_map_eq_zero _).mpr ?_⟩
  intro x hx
  have he : V.complex.boundaries.mkQ (s x) = x := DFunLike.congr_fun hs x
  exact he.symm.trans (boundary_of_zero V W cover fill (s x) hx)

end Nerve

variable [Fintype J]

/-- A finite cover on edges gives a bound from zeroth homology on overlaps. -/
theorem cover_bound (cover : ∀ e ∈ V.S₁, ∃ j, e ∈ (W j).S₁)
    (fill : ∀ j, (W j).BoundsIn V)
    (fin : ∀ i j, Module.Finite Coeff ((W i).inter (W j)).complex.H₀) :
    Module.Finite Coeff V.H₁ ∧ finrank Coeff V.H₁ ≤
      ∑ p : J × J, finrank Coeff ((W p.1).inter (W p.2)).complex.H₀ := by
  have : ∀ p : J × J, Module.Finite Coeff ((W p.1).inter (W p.2)).complex.H₀ :=
    fun p => fin p.1 p.2
  obtain ⟨F,hF⟩ := Nerve.embedding V W cover fill
  exact ⟨Module.Finite.of_injective F hF,
    (LinearMap.finrank_le_finrank_of_injective hF).trans_eq (finrank_pi_fintype Coeff)⟩

/-- For connected overlap graphs the bound only depends on the size
of the cover, independently of the Laurent transport. -/
theorem graph_cover_bound (cover : ∀ e ∈ V.S₁, ∃ j, e ∈ (W j).S₁)
    (fill : ∀ j, (W j).BoundsIn V) {r : ℕ}
    (P : ∀ i j, MV.Graph r ((W i).inter (W j)).complex)
    (connected : ∀ i j, (P i j).Connected) :
    Module.Finite Coeff V.H₁ ∧ finrank Coeff V.H₁ ≤ Fintype.card J ^ 2 := by
  have h (i j : J) := (P i j).connected_bound (connected i j)
  obtain ⟨hf,hb⟩ := V.cover_bound W cover fill (fun i j => (h i j).1)
  refine ⟨hf,hb.trans ?_⟩
  have he := Finset.sum_le_sum (s := Finset.univ)
    (fun (p : J × J) _ => (h p.1 p.2).2)
  simpa [pow_two] using he

end Cells.Part
end Chains
end
end WildKnot
