module

public import Product.Integral.Prism

@[expose] public section

/-!
# Extending an integral 1-cocycle across a homology equivalence

Fill the vertices and edges relative to the smaller space. The modified
edges lie in that space, and their sum around a triangle bounds there by
vanishing of relative H₂. All choices on the smaller space are zero.
-/

namespace WildKnot.Integral
open Set
open WildKnot.Singular (Simplex)
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X Y : Set E}

private theorem fillers {n : ℕ} (hv : RelativeVanish n X Y)
    (F : Chain E (n+1) →ₗ[ℤ] Chain E (n+1))
    (hf : ∀ x ∈ onSet (n+1) X, F x ∈ onSet (n+1) X)
    (hd : ∀ x ∈ onSet (n+1) X, boundary n (F x) ∈ onSet n Y)
    (hy : ∀ y ∈ onSet (n+1) Y, F y ∈ onSet (n+1) Y) :
    ∃ P : Chain E (n+1) →ₗ[ℤ] Chain E (n+2),
      (∀ x ∈ onSet (n+1) X, P x ∈ onSet (n+2) X) ∧
      (∀ x ∈ onSet (n+1) X, F x - boundary (n+1) (P x) ∈ onSet (n+1) Y) ∧
      (∀ y ∈ onSet (n+1) Y, P y = 0) := by
  have aux (σ : Simplex E (n+1)) : ∃ p ∈ onSet (n+2) X,
      (σ.Within X → F (gen σ) - boundary (n+1) p ∈ onSet (n+1) Y) ∧
      (σ.Within Y → p = 0) := by
    by_cases h : σ.Within Y
    · exact ⟨0,zero_mem _,fun _ => by rw [map_zero,sub_zero]; exact hy _ (gen_mem h),fun _ => rfl⟩
    by_cases k : σ.Within X
    · obtain ⟨p,hp,hp'⟩ := hv _ (hf _ (gen_mem k)) (hd _ (gen_mem k))
      exact ⟨p,hp,fun _ => hp',fun hy => (h hy).elim⟩
    exact ⟨0,zero_mem _,fun hx => (k hx).elim,fun _ => rfl⟩
  choose p hp hp' using aux
  let P : Chain E (n+1) →ₗ[ℤ] Chain E (n+2) := Finsupp.linearCombination ℤ p
  have eg (σ : Simplex E (n+1)) : P (gen σ) = p σ := by simp [P,gen]
  refine ⟨P,?_,?_,?_⟩
  · intro x hx
    exact gen_induction _ P (fun σ _ => by rw [eg]; exact hp σ) hx
  · intro x hx
    apply gen_induction _ (F - (boundary (n+1)).comp P) _ hx
    intro σ hσ
    rw [LinearMap.sub_apply,LinearMap.comp_apply,eg]
    exact (hp' σ).1 hσ
  · intro y hy'
    exact (Submodule.mem_bot ℤ).mp (gen_induction ⊥ P
      (fun σ hσ => by rw [eg,(hp' σ).2 hσ]; exact zero_mem _) hy')

/-- Every cocycle on Y admits an extension agreeing on all chains in Y.
In this augmented chain model geometric 1-chains have two vertices. -/
theorem extend_cocycle (hv : ∀ n, RelativeVanish n X Y)
    (c : Chain E 2 →ₗ[ℤ] ℤ) (hc : ∀ x ∈ onSet 3 Y, c (boundary 2 x) = 0) :
    ∃ d : Chain E 2 →ₗ[ℤ] ℤ, (∀ x ∈ onSet 3 X, d (boundary 2 x) = 0) ∧
      ∀ x ∈ onSet 2 Y, d x = c x := by
  have aug (z : Chain E 0) : z ∈ onSet 0 Y := by
    intro σ _ u hu
    simp at hu
  obtain ⟨P,hP,hP',hPy⟩ := fillers (hv 0) LinearMap.id
    (fun _ h => h) (fun _ _ => aug _) (fun _ h => h)
  let F : Chain E 2 →ₗ[ℤ] Chain E 2 := LinearMap.id - P.comp (boundary 1)
  have F_eq (x : Chain E 2) : F x = x - P (boundary 1 x) := rfl
  have F_id (x : Chain E 2) (hx : x ∈ onSet 2 Y) : F x = x := by
    rw [F_eq,hPy _ (boundary_mem hx),sub_zero]
  have hF (x : Chain E 2) (hx : x ∈ onSet 2 X) : F x ∈ onSet 2 X :=
    sub_mem hx (hP _ (boundary_mem hx))
  have dF (x : Chain E 2) (hx : x ∈ onSet 2 X) : boundary 1 (F x) ∈ onSet 1 Y := by
    rw [F_eq,map_sub]
    exact hP' _ (boundary_mem hx)
  obtain ⟨Q,hQ,hQ',hQy⟩ := fillers (hv 1) F hF dF
    (fun x hx => (F_id x hx).symm ▸ hx)
  let R : Chain E 2 →ₗ[ℤ] Chain E 2 := F - (boundary 2).comp Q
  have R_eq (x : Chain E 2) : R x = F x - boundary 2 (Q x) := rfl
  refine ⟨c.comp R,?_,?_⟩
  · intro x hx
    have eq : R (boundary 2 x) = boundary 2 (x - Q (boundary 2 x)) := by
      rw [R_eq,F_eq,square,map_zero,sub_zero,map_sub]
    obtain ⟨p,_,hp⟩ := hv 2 _ (sub_mem hx (hQ _ (boundary_mem hx)))
      (eq ▸ (show R (boundary 2 x) ∈ onSet 2 Y from hQ' _ (boundary_mem hx)))
    have h := hc _ hp
    rw [map_sub,square,sub_zero] at h
    rw [LinearMap.comp_apply,eq]
    exact h
  · intro x hx
    rw [LinearMap.comp_apply,R_eq,F_id _ hx,hQy _ hx,map_zero,sub_zero]

end
end WildKnot.Integral
