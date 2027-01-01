import Quadrisecants.ContactFreeOps
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! A disk chart can live in a smaller universe than the surface.
The extension property works in arbitrary target groups, by factoring
through the quotient of a free group on the old and new labels. -/

namespace Quadrisecants.ContactFree
universe u v
variable {A B T : Type u} [Group A] [Group B] {i : A →* B} {w : T → B}

theorem FreeStep.ext {C : Type v} [Group C] (h : FreeStep i w)
    (F G : B →* C) (hi : F.comp i = G.comp i) (hw : ∀ t, F (w t) = G (w t)) :
    F = G := by
  let S := F.eqLocus G
  let f := i.codRestrict S (fun a => DFunLike.congr_fun hi a)
  let g : T → S := fun t => ⟨w t,hw t⟩
  obtain ⟨p,⟨hp,he⟩,_⟩ := h f g
  have eq : S.subtype.comp p = MonoidHom.id B := by
    apply (h i w).unique
    · refine ⟨?_,fun t => congrArg Subtype.val (he t)⟩
      rw [MonoidHom.comp_assoc,hp]
      rfl
    · exact ⟨rfl,fun _ => rfl⟩
  apply MonoidHom.ext
  intro b
  have e : (p b).val = b := DFunLike.congr_fun eq b
  rw [← e]
  exact (p b).property

theorem FreeStep.extend {C : Type v} [Group C] (h : FreeStep i w) (f : A →* C) (g : T → C) :
    ∃! F : B →* C, F.comp i = f ∧ ∀ t, F (w t) = g t := by
  let d : FreeGroup (A ⊕ T) →* C := FreeGroup.lift (Sum.elim f g)
  let p := QuotientGroup.kerLift d
  let e (x : A ⊕ T) := QuotientGroup.mk' d.ker (FreeGroup.of x)
  have pe (x) : p (e x) = Sum.elim f g x := by
    change d (FreeGroup.of x) = _
    exact FreeGroup.lift_apply_of
  have inj : Function.Injective p := QuotientGroup.kerLift_injective d
  let f' : A →* FreeGroup (A ⊕ T) ⧸ d.ker :=
    { toFun := fun a => e (.inl a)
      map_one' := inj (by rw [pe,map_one]; exact map_one f)
      map_mul' := by intro x y; apply inj; rw [map_mul,pe,pe,pe]; exact map_mul f x y }
  obtain ⟨r,⟨hr,hr'⟩,_⟩ := h f' (e ∘ Sum.inr)
  have h₁ : (p.comp r).comp i = f := by
    rw [MonoidHom.comp_assoc,hr]
    exact MonoidHom.ext (fun a => pe (.inl a))
  have h₂ (t) : p.comp r (w t) = g t := by
    rw [MonoidHom.comp_apply,hr']
    exact pe (.inr t)
  refine ⟨_,⟨h₁,h₂⟩,?_⟩
  rintro F ⟨e₁,e₂⟩
  exact h.ext F _ (e₁.trans h₁.symm) (fun t => (e₂ t).trans (h₂ t).symm)

theorem Adjoins.of_square_small {A B : Type} [Group A] [Group B] {i : A →* B}
    {C D : Type v} [Group C] [Group D] {j : C →* D}
    (a : A ≃* C) (b : B ≃* D) (comm : ∀ x, b (i x) = j (a x)) (hi : Adjoins i) :
    Adjoins j := by
  obtain ⟨X,w,hw⟩ := hi
  refine ⟨ULift.{v} X,fun x => b (w x.down),?_⟩
  intro H _ f g
  obtain ⟨F,⟨hf,hg⟩,uniq⟩ := hw.extend (f.comp a.toMonoidHom) (g ∘ ULift.up)
  refine ⟨F.comp b.symm.toMonoidHom,⟨?_,?_⟩,?_⟩
  · apply MonoidHom.ext
    intro x
    obtain ⟨x,rfl⟩ := a.surjective x
    change F (b.symm (j (a x))) = _
    rw [← comm,b.symm_apply_apply]
    exact DFunLike.congr_fun hf x
  · intro t
    change F (b.symm (b (w t.down))) = _
    rw [b.symm_apply_apply]
    exact hg t.down
  · rintro K ⟨hf',hg'⟩
    have eq : K.comp b.toMonoidHom = F := by
      refine uniq _ ⟨?_,fun t => hg' ⟨t⟩⟩
      apply MonoidHom.ext
      intro x
      change K (b (i x)) = _
      rw [comm]
      exact DFunLike.congr_fun hf' (a x)
    apply MonoidHom.ext
    intro y
    obtain ⟨y,rfl⟩ := b.surjective y
    change K (b y) = F (b.symm (b y))
    rw [b.symm_apply_apply]
    exact DFunLike.congr_fun eq y

end Quadrisecants.ContactFree
