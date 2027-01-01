import Quadrisecants.ContactFree

/-! Closure properties of inclusions obtained by adjoining free generators. -/

namespace Quadrisecants.ContactFree
universe u

variable {A B C D : Type u} [Group A] [Group B] [Group C] [Group D]

def Adjoins (i : A →* B) : Prop := ∃ (T : Type u) (v : T → B), FreeStep i v

namespace Adjoins

theorem of_bijective {i : A →* B} (h : Function.Bijective i) : Adjoins i := by
  let e := MulEquiv.ofBijective i h
  refine ⟨PEmpty, PEmpty.elim, ?_⟩
  intro H _ f g
  refine ⟨f.comp e.symm.toMonoidHom,⟨?_,fun x => PEmpty.elim x⟩,?_⟩
  · exact MonoidHom.ext fun x => congrArg f (e.symm_apply_apply x)
  · rintro F ⟨rfl,_⟩
    exact MonoidHom.ext fun y => congrArg F (e.apply_symm_apply y).symm

theorem comp {j : B →* C} {i : A →* B} (hj : Adjoins j) (hi : Adjoins i) :
    Adjoins (j.comp i) := by
  obtain ⟨T,v,hv⟩ := hi
  obtain ⟨U,w,hw⟩ := hj
  refine ⟨T ⊕ U, Sum.elim (j ∘ v) w, ?_⟩
  intro H _ f g
  obtain ⟨F,⟨hF,hv'⟩,uF⟩ := hv f (g ∘ Sum.inl)
  obtain ⟨G,⟨hG,hw'⟩,uG⟩ := hw F (g ∘ Sum.inr)
  refine ⟨G,⟨?_,?_⟩,?_⟩
  · rw [← MonoidHom.comp_assoc,hG,hF]
  · rintro (t|s)
    · exact (DFunLike.congr_fun hG (v t)).trans (hv' t)
    · exact hw' s
  · rintro K ⟨hK,hg⟩
    exact uG K ⟨uF (K.comp j) ⟨hK,fun t => hg (.inl t)⟩,fun s => hg (.inr s)⟩

theorem of_square {i : A →* B} {j : C →* D} (e : A ≃* C) (d : B ≃* D)
    (h : ∀ x, d (i x) = j (e x)) (hi : Adjoins i) : Adjoins j := by
  have eq : d.toMonoidHom.comp (i.comp e.symm.toMonoidHom) = j := by
    apply MonoidHom.ext
    intro y
    exact (h (e.symm y)).trans (congrArg j (e.apply_symm_apply y))
  rw [← eq]
  exact (of_bijective d.bijective).comp (hi.comp (of_bijective e.symm.bijective))

theorem of_gluing {i : A →* B} {j : A →* C} {a : B →* D} {b : C →* D}
    (comm : a.comp i = b.comp j)
    (glue : ∀ {H : Type u} [Group H] (f : B →* H) (g : C →* H),
      f.comp i = g.comp j → ∃! F : D →* H, F.comp a = f ∧ F.comp b = g)
    (hj : Adjoins j) : Adjoins a := by
  obtain ⟨T,v,hv⟩ := hj
  refine ⟨T,b ∘ v,?_⟩
  intro H _ f w
  obtain ⟨g,⟨hg,hw⟩,ug⟩ := hv (f.comp i) w
  obtain ⟨F,⟨ha,hb⟩,uF⟩ := glue f g hg.symm
  refine ⟨F,⟨ha,fun t => (DFunLike.congr_fun hb (v t)).trans (hw t)⟩,?_⟩
  rintro K ⟨hk,hk'⟩
  apply uF
  refine ⟨hk,ug _ ⟨?_,hk'⟩⟩
  rw [MonoidHom.comp_assoc,← comm,← MonoidHom.comp_assoc,hk]

end Adjoins
end Quadrisecants.ContactFree
