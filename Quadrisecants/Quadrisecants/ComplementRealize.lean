import Quadrisecants.ComplementDegrees

/-! Realizing every locally constant choice of degrees by gluing
across a single cut parameter at a time. -/

namespace Quadrisecants.Complement.Degrees
open Set
noncomputable section

variable {E : Type*} [TopologicalSpace E] {F : Groups E} (D : Degrees F)

theorem eq_on_small {K : Set E} (h : K.Subsingleton) (v w : F.H Kᶜ)
    (e : ∀ x (hx : x ∈ K), D.atPoint x hx v = D.atPoint x hx w) : v = w := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · exact D.empty.elim v w
  have k : K = {x} := h.eq_singleton_of_mem hx
  subst K
  have eq := (D.point x).injective (e x hx)
  exact (F.ident _ v).symm.trans (eq.trans (F.ident _ w))

theorem realize {S : Set ℝ} {f : ℝ → E} (hs : IsCompact S) (hf : ContinuousOn f S)
    (hi : InjOn f S) (u : LocallyConstant S ℤ) :
    ∃ w : F.H (f '' S)ᶜ, ∀ t : S,
      D.atPoint (f t) (mem_image_of_mem f t.property) w = u t := by
  let P (A : Set ℝ) := ∃ w : F.H (f '' A)ᶜ, ∀ t : S, ∀ ht : t.val ∈ A,
    D.atPoint (f t) (mem_image_of_mem f ht) w = u t
  suffices h : P S by
    obtain ⟨w,hw⟩ := h
    exact ⟨w,fun t => hw t t.property⟩
  apply CompactArc.binary_induction hs P
  · exact ⟨0, fun _ h => h.elim⟩
  · rintro A B ha hb s cut ⟨a,pa⟩ ⟨b,pb⟩
    have sa := subset_union_left.trans s
    have sb := subset_union_right.trans s
    have sub : ((f '' A) ∩ (f '' B)) ⊆ f '' (A ∩ B) := by
      rintro _ ⟨⟨x,hx,rfl⟩,⟨y,hy,e⟩⟩
      exact ⟨x,⟨hx,hi (sb hy) (sa hx) e ▸ hy⟩,rfl⟩
    have agree : F.res (inter_subset_left (t := f '' B)) a =
        F.res (inter_subset_right (s := f '' A)) b := by
      apply D.eq_on_small (fun _ hx _ hy => cut.image f (sub hx) (sub hy))
      intro x hx
      obtain ⟨t,ht,rfl⟩ := sub hx
      rw [D.at_res,D.at_res]
      exact (pa ⟨t,sa ht.1⟩ ht.1).trans (pb ⟨t,sa ht.1⟩ ht.2).symm
    obtain ⟨w,h₁,h₂⟩ := D.glue (ha.image_of_continuousOn (hf.mono sa))
      (hb.image_of_continuousOn (hf.mono sb)) a b agree
    have realize_union (T : Set E) (e : f '' (A ∪ B) = T)
        (v : F.H Tᶜ) (h : ∀ t : S, ∀ ht : t.val ∈ A ∪ B,
          D.atPoint (f t) (e.subset (mem_image_of_mem f ht)) v = u t) : P (A ∪ B) := by
      subst T
      exact ⟨v,h⟩
    refine realize_union _ (image_union ..) w ?_
    intro t ht
    rcases ht with ht | ht
    · exact (D.at_res subset_union_left (f t) (mem_image_of_mem f ht) w).symm.trans
        (by rw [h₁]; exact pa t ht)
    · exact (D.at_res subset_union_right (f t) (mem_image_of_mem f ht) w).symm.trans
        (by rw [h₂]; exact pb t ht)
  · intro x hx
    let t : S := ⟨x,hx⟩
    have op : IsOpen {z : S | u z = u t} := u.isLocallyConstant.isOpen_fiber (u t)
    obtain ⟨V,hV,he⟩ := isOpen_induced_iff.mp op
    have ht : t ∈ Subtype.val ⁻¹' V := he.symm ▸ (show t ∈ {z : S | u z = u t} from rfl)
    refine ⟨V,hV,ht,?_⟩
    intro A s ha sub
    obtain ⟨w,hw⟩ := D.constant (ha.image_of_continuousOn (hf.mono s)) (u t)
    refine ⟨w,fun y hy => ?_⟩
    have e : y ∈ Subtype.val ⁻¹' V := sub hy
    rw [he] at e
    exact (hw _ _).trans (show u y = u t from e).symm

end
end Quadrisecants.Complement.Degrees
