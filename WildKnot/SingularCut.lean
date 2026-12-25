module

public import WildKnot.SingularBox

@[expose] public section

/-!
# Cutting a relative filling along an open cover

Subdivision gives small representatives modulo boundaries inside the
given support. First replace the part of the filling on the relative set,
then the filling itself, and split both along the cover. This is the
chain-level injectivity argument for suspension.
-/

namespace WildKnot.Singular
noncomputable section
open Set Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B U V : Set E} {n : ℕ}

abbrev small (n : ℕ) (A B : Set E) := onSet n A ⊔ onSet n B

theorem small_op (p : Affine.C n m) {x : Chain E n} (hx : x ∈ small n A B) :
    op p x ∈ small m A B := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_,op_mem _ ha,_,op_mem _ hb,rfl⟩

theorem small_adjust_aux (k : ℕ) (x : Chain E (n+1)) (hx : x ∈ onSet (n+1) (A ∪ B))
    (hd : boundary n x ∈ small n A B)
    (hk : (subdivide (n+1))^[k] x ∈ small (n+1) A B) :
    ∃ p ∈ onSet (n+2) (A ∪ B), x - boundary (n+1) p ∈ small (n+1) A B := by
  induction k generalizing x with
  | zero => exact ⟨0,zero_mem _,by simpa using hk⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hk
    have hd' : boundary n (subdivide (n+1) x) ∈ small n A B := by
      rw [boundary_subdivide]
      exact small_op _ hd
    obtain ⟨p,hp,he⟩ := ih _ (op_mem _ hx) hd' hk
    refine ⟨H (n+1) x + p,add_mem (op_mem _ hx) hp,?_⟩
    have he' : x - boundary (n+1) (H (n+1) x + p) =
        (subdivide (n+1) x - boundary (n+1) p) + H n (boundary n x) := by
      rw [map_add,eq_sub_iff_add_eq.mpr (homotopy x)]
      abel
    rw [he']
    exact add_mem he (small_op _ hd)

theorem small_adjust (ha : IsOpen A) (hb : IsOpen B) (x : Chain E (n+1))
    (hx : x ∈ onSet (n+1) (A ∪ B)) (hd : boundary n x ∈ small n A B) :
    ∃ p ∈ onSet (n+2) (A ∪ B), x - boundary (n+1) p ∈ small (n+1) A B := by
  let e := Function.Embedding.refl E
  have he : IsEmbedding e := IsEmbedding.id
  have he' (U : Set E) : e '' U = U := image_id _
  obtain ⟨k,hk⟩ := (subdivision he).shrink _ A B ha hb x
    (show x ∈ onSet _ (e '' (A ∪ B)) by rw [he'];exact hx)
  apply small_adjust_aux k x hx hd
  obtain ⟨a,ha,b,hb,h⟩ := AddSubgroup.mem_sup.mp hk
  change a ∈ onSet _ (e '' A) at ha
  change b ∈ onSet _ (e '' B) at hb
  rw [he'] at ha hb
  exact Submodule.mem_sup.mpr ⟨_,ha,_,hb,h⟩

theorem onSet_both {x : Chain E n} (ha : x ∈ onSet n A) (hb : x ∈ onSet n B) :
    x ∈ onSet n (A ∩ B) :=
  fun σ hσ u hu => ⟨ha σ hσ u hu,hb σ hσ u hu⟩

theorem cut_filling (ha : IsOpen A) (hb : IsOpen B) (hu : IsOpen U) (hv : IsOpen V)
    (hua : U ⊆ A) (hvb : V ⊆ B)
    {c : Chain E (n+1)} {a b : Chain E (n+2)}
    (hA : a ∈ onSet (n+2) A) (hB : b ∈ onSet (n+2) B)
    (hU : c - boundary (n+1) a ∈ onSet (n+1) U)
    (hV : c - boundary (n+1) b ∈ onSet (n+1) V)
    (h : BoundsRel (A ∪ B) (U ∪ V) (a - b)) :
    BoundsRel (A ∩ B) (U ∩ V) c := by
  obtain ⟨p,hp,hr⟩ := h
  have hdr : boundary (n+1) (a - b - boundary (n+2) p) ∈ small (n+1) U V := by
    rw [map_sub,map_sub,square,sub_zero]
    exact Submodule.mem_sup.mpr ⟨_,neg_mem hU,_,hV,by abel⟩
  obtain ⟨q,hq,hsmall⟩ := small_adjust hu hv _ hr hdr
  obtain ⟨u,hu',v,hv',he⟩ := Submodule.mem_sup.mp hsmall
  have hd : boundary (n+2) (p+q) ∈ small (n+2) A B := by
    refine Submodule.mem_sup.mpr ⟨a-u,sub_mem hA (onSet_mono hua hu'),
      -b-v,sub_mem (neg_mem hB) (onSet_mono hvb hv'),?_⟩
    rw [map_add,show a-u+(-b-v) = a-b-(u+v) by abel,he]
    abel
  obtain ⟨w,_,hw⟩ := small_adjust ha hb _ (add_mem hp (onSet_mono (union_subset_union hua hvb) hq)) hd
  obtain ⟨s,hs,t,ht,he'⟩ := Submodule.mem_sup.mp hw
  have heq : a - boundary (n+2) s - u = b + boundary (n+2) t + v := by
    have e := congrArg (boundary (n+2)) he'
    rw [map_add,map_sub,map_add,square,sub_zero] at e
    have er : a - b - (boundary (n+2) s + boundary (n+2) t) = u+v := by
      rw [e,he]
      abel
    calc
      _ = b + boundary (n+2) t +
          (a - b - (boundary (n+2) s + boundary (n+2) t)) - u := by abel
      _ = _ := by rw [er]; abel
  refine ⟨a - boundary (n+2) s - u,onSet_both
    (sub_mem (sub_mem hA (boundary_mem hs)) (onSet_mono hua hu')) ?_,onSet_both ?_ ?_⟩
  · rw [heq]
    exact add_mem (add_mem hB (boundary_mem ht)) (onSet_mono hvb hv')
  · rw [map_sub,map_sub,square,sub_zero,sub_sub_eq_add_sub]
    convert add_mem hU (boundary_mem hu') using 1
    abel
  · rw [heq,map_add,map_add,square,add_zero,← sub_sub]
    exact sub_mem hV (boundary_mem hv')

end
end WildKnot.Singular
