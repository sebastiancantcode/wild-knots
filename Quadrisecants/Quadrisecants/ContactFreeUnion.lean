import Quadrisecants.ContactFree

/-! Universal property for an increasing union of groups. -/

namespace Quadrisecants.ContactFree.IsColimit
universe u
variable {H : Type u} [Group H] {G : ℕ → Type u} [∀ n, Group (G n)]
    {step : ∀ n, G n →* G (n+1)} {ι : ∀ n, G n →* H}

/-- It suffices for each element to have a representative at some stage
and for any pair equal in the union to get the same value. -/
theorem of_cover (comm : ∀ n, (ι (n+1)).comp (step n) = ι n)
    (cover : ∀ y, ∃ n x, ι n x = y)
    (equalizes : ∀ {C : Type u} [Group C] (f : ∀ n, G n →* C),
      (∀ n, (f (n+1)).comp (step n) = f n) →
      ∀ n x y, ι n x = ι n y → f n x = f n y) :
    IsColimit step ι := by
  refine ⟨comm,?_⟩
  intro C _ f hf
  have later {m n} (h : m ≤ n) (x : G m) : ∃ y, ι n y = ι m x ∧ f n y = f m x := by
    induction n,h using Nat.le_induction with
    | base => exact ⟨x,rfl,rfl⟩
    | succ n _ ih =>
      obtain ⟨y,h₁,h₂⟩ := ih
      exact ⟨step n y, (DFunLike.congr_fun (comm n) y).trans h₁,
        (DFunLike.congr_fun (hf n) y).trans h₂⟩
  choose k r hr using cover
  let t : H → C := fun y => f (k y) (r y)
  have eval (n) (x : G n) : t (ι n x) = f n x := by
    let m := k (ι n x)
    obtain ⟨u,hu,eu⟩ := later (le_max_left m n) (r (ι n x))
    obtain ⟨v,hv,ev⟩ := later (le_max_right m n) x
    exact eu.symm.trans ((equalizes f hf _ u v
      (hu.trans ((hr _).trans hv.symm))).trans ev)
  have unit : t 1 = 1 := by simpa using eval 0 1
  have mul (x y) : t (x*y) = t x * t y := by
    obtain ⟨a,ha,ea⟩ := later (le_max_left (k x) (k y)) (r x)
    obtain ⟨b,hb,eb⟩ := later (le_max_right (k x) (k y)) (r y)
    have prod := eval _ (a*b)
    rw [map_mul,map_mul,ha,hb,hr,hr,ea,eb] at prod
    exact prod
  refine ⟨⟨⟨t,unit⟩,mul⟩,fun n => MonoidHom.ext (eval n),?_⟩
  intro F hF
  apply MonoidHom.ext
  intro y
  exact (congrArg F (hr y).symm).trans (DFunLike.congr_fun (hF (k y)) (r y))

theorem of_injective (comm : ∀ n, (ι (n+1)).comp (step n) = ι n)
    (cover : ∀ y, ∃ n x, ι n x = y) (inj : ∀ n, Function.Injective (ι n)) :
    IsColimit step ι :=
  of_cover comm cover (fun f _ n _ _ e => congrArg (f n) (inj n e))

end Quadrisecants.ContactFree.IsColimit
