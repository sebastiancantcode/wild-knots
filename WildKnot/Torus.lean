module

public import WildKnot.Coefficients

@[expose] public section

/-!
# The twisted cellular complex of a torus

T is the meridian multiplier and S is the longitude multiplier. Invertibility
of T-1 gives exactness, for arbitrary S.
-/

namespace WildKnot.Torus
noncomputable section

abbrev Pair := Coeff × Coeff

def d₁ (T S : Coeff) : Pair →ₗ[Coeff] Coeff :=
  (T-1) • LinearMap.fst Coeff Coeff Coeff + (S-1) • LinearMap.snd Coeff Coeff Coeff

def d₂ (T S : Coeff) : Coeff →ₗ[Coeff] Pair :=
  ((1-S) • LinearMap.id).prod ((T-1) • LinearMap.id)

abbrev H₁ (T S : Coeff) := ↥(LinearMap.ker (d₁ T S)) ⧸
  (LinearMap.range (d₂ T S)).comap (LinearMap.ker (d₁ T S)).subtype

variable {T : Coeff} (S : Coeff)

theorem exactness (ht : T ≠ 1) : Function.Exact (d₂ T S) (d₁ T S) := by
  rintro ⟨x,y⟩
  change (T-1)*x + (S-1)*y = 0 ↔ ∃ z : Coeff, ((1-S)*z, (T-1)*z) = (x,y)
  have hn : T-1 ≠ 0 := sub_ne_zero.mpr ht
  constructor
  · intro h
    refine ⟨y/(T-1), Prod.ext ?_ ?_⟩
    · change (1-S)*(y/(T-1)) = x
      field_simp
      linear_combination -h
    · exact mul_div_cancel₀ y hn
  · rintro ⟨z,h⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    ring

theorem onto (ht : T ≠ 1) : Function.Surjective (d₁ T S) := by
  intro y
  refine ⟨(y/(T-1),0),?_⟩
  change (T-1)*(y/(T-1)) + (S-1)*0 = y
  rw [mul_zero, add_zero, mul_div_cancel₀ _ (sub_ne_zero.mpr ht)]

theorem injective (ht : T ≠ 1) : Function.Injective (d₂ T S) := by
  intro x y h
  exact mul_left_cancel₀ (sub_ne_zero.mpr ht) (congrArg Prod.snd h)

theorem acyclic (ht : T ≠ 1) : Subsingleton (H₁ T S) := by
  have h (x : H₁ T S) : x = 0 := by
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Submodule.Quotient.mk_eq_zero]
    exact (exactness S ht x.val).mp x.property
  exact ⟨fun x y => (h x).trans (h y).symm⟩

theorem meridian : t ≠ 1 := by
  simpa [t] using h_ne

end
end WildKnot.Torus
