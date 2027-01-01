import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Free groups along an exhaustion

Adjoining a family of free generators is expressed by the extension
property for homomorphisms. Each stage may adjoin an arbitrary family,
including the empty family. The basis for the union is indexed by the
disjoint union of all these families and the initial basis.
-/

namespace Quadrisecants.ContactFree
noncomputable section
universe u

variable {A B H : Type u} [Group A] [Group B] [Group H] {X : Type u}

/-- An inclusion as a free factor with a specified complementary basis. -/
def FreeStep (i : A →* B) (v : X → B) : Prop :=
  ∀ {C : Type u} [Group C] (f : A →* C) (g : X → C),
    ∃! F : B →* C, F.comp i = f ∧ ∀ t, F (v t) = g t

theorem FreeStep.injective {i : A →* B} {v : X → B} (h : FreeStep i v) :
    Function.Injective i := by
  obtain ⟨F,⟨hf,_⟩,_⟩ := h (MonoidHom.id A) (fun _ => 1)
  exact Function.LeftInverse.injective (f := i) (g := F) (fun a => DFunLike.congr_fun hf a)

/-- The universal property gives an explicit equivalence to a free group. -/
def equivalence (v : X → H)
    (h : ∀ {C : Type u} [Group C] (g : X → C), ∃! F : H →* C, ∀ t, F (v t) = g t) :
    H ≃* FreeGroup X := by
  let f := (h (FreeGroup.of : X → FreeGroup X)).choose
  have hf : ∀ t, f (v t) = FreeGroup.of t :=
    (h (FreeGroup.of : X → FreeGroup X)).choose_spec.1
  refine MonoidHom.toMulEquiv f (FreeGroup.lift v) ?_ ?_
  · apply (h v).unique
    · intro t
      rw [MonoidHom.comp_apply,hf,FreeGroup.lift_apply_of]
    · exact fun _ => rfl
  · apply FreeGroup.ext_hom
    intro t
    rw [MonoidHom.comp_apply,FreeGroup.lift_apply_of,hf,MonoidHom.id_apply]

variable {G : ℕ → Type u} [∀ n, Group (G n)]
    {step : ∀ n, G n →* G (n+1)} {ι : ∀ n, G n →* H}

structure IsColimit (step : ∀ n, G n →* G (n+1)) (ι : ∀ n, G n →* H) : Prop where
  compat : ∀ n, (ι (n+1)).comp (step n) = ι n
  desc : ∀ {C : Type u} [Group C] (f : ∀ n, G n →* C),
    (∀ n, (f (n+1)).comp (step n) = f n) → ∃! F : H →* C, ∀ n, F.comp (ι n) = f n

variable {T : ℕ → Type u} (e : G 0 ≃* FreeGroup (T 0))
  (v : ∀ n, T (n+1) → G (n+1)) (hs : ∀ n, FreeStep (step n) (v n))

def generators (ι : ∀ n, G n →* H) : (Σ n, T n) → H
  | ⟨0,t⟩ => ι 0 (e.symm (FreeGroup.of t))
  | ⟨n+1,t⟩ => ι (n+1) (v n t)

include hs in
theorem IsColimit.unique_extension (hc : IsColimit step ι)
    {C : Type u} [Group C] (g : (Σ n, T n) → C) :
    ∃! F : H →* C, ∀ t, F (generators e v ι t) = g t := by
  let f : ∀ n, G n →* C := Nat.rec
    (motive := fun n => G n →* C)
    ((FreeGroup.lift (fun t => g ⟨0,t⟩)).comp e.toMonoidHom)
    (fun n F => (hs n F (fun t => g ⟨n+1,t⟩)).choose)
  have rel (n) : (f (n+1)).comp (step n) = f n ∧ ∀ t, f (n+1) (v n t) = g ⟨n+1,t⟩ :=
    (hs n (f n) (fun t => g ⟨n+1,t⟩)).choose_spec.1
  obtain ⟨F,hF,uniq⟩ := hc.desc f (fun n => (rel n).1)
  have base (t) : f 0 (e.symm (FreeGroup.of t)) = g ⟨0,t⟩ := by
    change FreeGroup.lift (fun t => g ⟨0,t⟩) (e (e.symm (FreeGroup.of t))) = _
    rw [e.apply_symm_apply, FreeGroup.lift_apply_of]
  refine ⟨F,?_,?_⟩
  · rintro ⟨_|n,t⟩
    · exact (DFunLike.congr_fun (hF 0) _).trans (base t)
    · exact (DFunLike.congr_fun (hF (n+1)) _).trans ((rel n).2 t)
  · intro D hD
    apply uniq
    intro n
    induction n with
    | zero =>
      have aux : (D.comp (ι 0)).comp e.symm.toMonoidHom =
          (f 0).comp e.symm.toMonoidHom := by
        apply FreeGroup.ext_hom
        intro t
        exact (hD ⟨0,t⟩).trans (base t).symm
      apply MonoidHom.ext
      intro a
      obtain ⟨x,rfl⟩ := e.symm.surjective a
      exact DFunLike.congr_fun aux x
    | succ n ih =>
      apply (hs n (f n) (fun t => g ⟨n+1,t⟩)).unique _ (rel n)
      refine ⟨?_,fun t => hD ⟨n+1,t⟩⟩
      rw [MonoidHom.comp_assoc,hc.compat,ih]

/-- The colimit of an ascending chain of groups obtained by adjoining
free generators, starting with a free group, is free. -/
def IsColimit.free (hc : IsColimit step ι) (e : G 0 ≃* FreeGroup (T 0))
    (v : ∀ n, T (n+1) → G (n+1)) (hs : ∀ n, FreeStep (step n) (v n)) :
    H ≃* FreeGroup (Σ n, T n) :=
  equivalence (generators e v ι) (hc.unique_extension e v hs)

end
end Quadrisecants.ContactFree
