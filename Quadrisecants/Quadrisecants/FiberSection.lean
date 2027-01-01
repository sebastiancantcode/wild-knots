import Quadrisecants.FiberInduction
import Mathlib.Topology.IsLocalHomeomorph

/-! Sections of discrete torsors near a compact set with no corners. -/

namespace Quadrisecants.Fiber
open Set

variable {X T : Type*} [TopologicalSpace X] [TopologicalSpace T]
  {S A B U V : Set X} {π : T → X}

def HasSection (π : T → X) (U : Set X) : Prop :=
  ∃ s : X → T, ContinuousOn s U ∧ ∀ x ∈ U, π (s x) = x

/-- Transitivity by maps over the base, as for translations in a
torsor for a constant group. -/
def Homogeneous (π : T → X) : Prop :=
  ∀ a b : T, π a = π b → ∃ g : T → T, Continuous g ∧ (∀ t, π (g t) = π t) ∧ g a = b

private theorem small_section (p : IsLocalHomeomorph π) (r : S ⊆ range π) (d : X → T)
    (h : S.Subsingleton) : Near (HasSection π) S := by
  rcases h.eq_empty_or_singleton with rfl | ⟨a,rfl⟩
  · exact ⟨∅,isOpen_empty,Subset.rfl,d,continuousOn_empty _,by simp⟩
  obtain ⟨b,rfl⟩ := r (mem_singleton a)
  obtain ⟨e,he,rfl⟩ := p b
  exact ⟨e.target,e.open_target,singleton_subset_iff.mpr (e.map_source he),
    e.symm,e.continuousOn_symm,fun _ hx => e.right_inv hx⟩

private theorem align (p : IsLocalHomeomorph π) (r : Homogeneous π)
    (a : A ⊆ U) (b : B ⊆ V) (u : IsOpen U) (v : IsOpen V)
    (h : (A ∩ B).Subsingleton) {s t : X → T}
    (cs : ContinuousOn s U) (hs : ∀ x ∈ U, π (s x) = x)
    (ct : ContinuousOn t V) (ht : ∀ x ∈ V, π (t x) = x) :
    ∃ (t' : X → T) (W : Set X), ContinuousOn t' V ∧ (∀ x ∈ V, π (t' x) = x) ∧
      IsOpen W ∧ A ∩ B ⊆ W ∧ EqOn s t' W := by
  rcases (A ∩ B).eq_empty_or_nonempty with em | ⟨z,hz⟩
  · exact ⟨t,∅,ct,ht,isOpen_empty,em.subset,fun _ h' => False.elim h'⟩
  obtain ⟨g,cg,hg,e⟩ := r (t z) (s z) ((ht _ (b hz.2)).trans (hs _ (a hz.1)).symm)
  have ch := cg.comp_continuousOn ct
  obtain ⟨D,op,mem,inj⟩ := p.isLocallyInjective (s z)
  refine ⟨g ∘ t,(U ∩ s ⁻¹' D) ∩ (V ∩ (g ∘ t) ⁻¹' D),ch,
    fun x hx => (hg _).trans (ht x hx),
    (cs.isOpen_inter_preimage u op).inter (ch.isOpen_inter_preimage v op),?_,?_⟩
  · rw [h.eq_singleton_of_mem hz]
    exact singleton_subset_iff.mpr ⟨⟨a hz.1,mem⟩,b hz.2,show g (t z) ∈ D from e.symm ▸ mem⟩
  · intro x hx
    exact inj hx.1.2 hx.2.2 ((hs _ hx.1.1).trans ((hg _).trans (ht _ hx.2.1)).symm)

variable [T2Space X]

theorem glue (p : IsLocalHomeomorph π) (r : Homogeneous π)
    (ka : IsCompact A) (kb : IsCompact B) (h : (A ∩ B).Subsingleton)
    (sa : Near (HasSection π) A) (sb : Near (HasSection π) B) :
    Near (HasSection π) (A ∪ B) := by
  classical
  obtain ⟨U,u,a,s,cs,hs⟩ := sa
  obtain ⟨V,v,b,t,ct,ht⟩ := sb
  obtain ⟨g,W,cg,hg,w,sub,eq⟩ := align p r a b u v h cs hs ct ht
  obtain ⟨C,D,oc,od,hc,hd,dis⟩ := SeparatedNhds.of_isCompact_isCompact
    (ka.inter_right w.isClosed_compl) (kb.inter_right w.isClosed_compl)
    (disjoint_left.mpr (fun _ ha hb => ha.2 (sub ⟨ha.1,hb.1⟩)))
  let M := U ∩ (C ∪ W)
  let N := V ∩ (D ∪ W)
  have am : A ⊆ M := fun z hz => ⟨a hz,or_iff_not_imp_right.mpr fun hn => hc ⟨hz,hn⟩⟩
  have bn : B ⊆ N := fun z hz => ⟨b hz,or_iff_not_imp_right.mpr fun hn => hd ⟨hz,hn⟩⟩
  let f := M.piecewise s g
  have left : EqOn f s M := fun _ hx => piecewise_eq_of_mem _ _ _ hx
  have right : EqOn f g N := by
    intro x hx
    by_cases hm : x ∈ M
    · apply (left hm).trans
      apply eq
      by_contra hn
      exact disjoint_left.mp dis (hm.2.resolve_right hn) (hx.2.resolve_right hn)
    · exact piecewise_eq_of_notMem _ _ _ hm
  have mo := u.inter (oc.union w)
  have no := v.inter (od.union w)
  refine ⟨M ∪ N,mo.union no,union_subset_union am bn,f,
    ((cs.mono inter_subset_left).congr left).union_of_isOpen
      ((cg.mono inter_subset_left).congr right) mo no,?_⟩
  rintro x (hx|hx)
  · rw [left hx,hs _ hx.1]
  · rw [right hx,hg _ hx.1]

theorem NoCorner.section_near {x y : X → ℝ} (h : NoCorner S x y) (hk : IsCompact S)
    (cx : Continuous x) (cy : Continuous y) (p : IsLocalHomeomorph π)
    (sur : Function.Surjective π) (r : Homogeneous π) : Near (HasSection π) S :=
  h.induction hk cx cy (fun _ _ => small_section p (fun x _ => sur x) (Function.surjInv sur)) (fun _ _ _ _ => glue p r)

/-- A chart need only have origins over the points of the given fiber. -/
theorem NoCorner.section_local {x y : X → ℝ} (h : NoCorner S x y) (hk : IsCompact S)
    (cx : Continuous x) (cy : Continuous y) (p : IsLocalHomeomorph π)
    (ne : S.Nonempty) (sur : S ⊆ range π) (r : Homogeneous π) : Near (HasSection π) S := by
  obtain ⟨a,ha⟩ := ne
  obtain ⟨t,_⟩ := sur ha
  exact h.induction hk cx cy
    (fun _ sub => small_section p (sub.trans sur) (fun _ => t))
    (fun _ _ _ _ => glue p r)

end Quadrisecants.Fiber
