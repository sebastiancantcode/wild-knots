module

public import WildKnot.SingularSuspension

@[expose] public section

/-!
# Integral singular chains

Integral coefficients for the singular chain model in `WildKnot.Singular`.
The underlying simplices, their affine reparametrizations and the ordinary
simplex equivalence are shared with the rational theory.
-/

namespace WildKnot.Integral
noncomputable section

open Set NNReal Topology Filter
open WildKnot.Singular (Simplex Orthant Param cancel ins ins_comm ins_sum mass
  mass_cont mass_smul ordinary ordinary_face slice within_iff mapSimplex mapSimplex_face
  Couple ratio ratio_nonneg eventually_within)

section

variable {n : ℕ} (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Chain (n : ℕ) := Simplex E n →₀ ℤ

variable {E}

def gen (σ : Simplex E n) : Chain E n := Finsupp.single σ 1

def boundary (n : ℕ) : Chain E (n+1) →ₗ[ℤ] Chain E n :=
  Finsupp.linearCombination ℤ fun σ =>
    ∑ i : Fin (n+1), (-1 : ℤ) ^ i.val • gen (σ.face i)

def cone (p : E) (n : ℕ) : Chain E n →ₗ[ℤ] Chain E (n+1) :=
  Finsupp.linearCombination ℤ fun σ => gen (σ.cone p)

theorem boundary_gen (σ : Simplex E (n+1)) :
    boundary n (gen σ) = ∑ i : Fin (n+1), (-1 : ℤ) ^ i.val • gen (σ.face i) := by
  simp [boundary,gen]

theorem cone_gen (σ : Simplex E n) (p : E) : cone p n (gen σ) = gen (σ.cone p) := by
  simp [cone,gen]

theorem square_gen (σ : Simplex E (n+2)) :
    boundary n (boundary (n+1) (gen σ)) = 0 := by
  simp only [boundary_gen,map_sum,map_smul,Finset.smul_sum,smul_smul]
  apply cancel
  intro i j hij
  rw [σ.face_comm i j hij,Fin.val_castSucc,Fin.val_succ,pow_succ]
  rw [show ((-1 : ℤ) ^ j.val * -1) * (-1)^i.val = -((-1)^i.val * (-1)^j.val) by ring]
  rw [neg_smul,add_neg_cancel]

theorem square (x : Chain E (n+2)) :
    boundary n (boundary (n+1) x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
  | single σ q =>
    rw [← Finsupp.smul_single_one,map_smul,map_smul]
    exact (congrArg (q • ·) (square_gen σ)).trans (smul_zero _)

theorem contraction_gen (p : E) (σ : Simplex E (n+1)) :
    boundary (n+1) (cone p (n+1) (gen σ)) + cone p n (boundary n (gen σ)) = gen σ := by
  rw [cone_gen,boundary_gen,Fin.sum_univ_succ,boundary_gen,map_sum]
  simp [Singular.Simplex.face_cone_zero,Singular.Simplex.face_cone_succ,cone_gen,pow_succ,Finset.sum_neg_distrib]

theorem contraction (p : E) (x : Chain E (n+1)) :
    boundary (n+1) (cone p (n+1) x) + cone p n (boundary n x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add,map_add,map_add,map_add, add_add_add_comm,hx,hy]
  | single σ q =>
    rw [← Finsupp.smul_single_one,map_smul,map_smul,map_smul,map_smul,← smul_add]
    exact congrArg (q • ·) (contraction_gen p σ)

/-- Finite chains supported in a fixed set. -/
def onSet (n : ℕ) (A : Set E) : Submodule ℤ (Chain E n) where
  carrier := {x | ∀ σ ∈ x.support, σ.Within A}
  zero_mem' := by simp
  add_mem' := by
    classical
    intro x y hx hy σ h
    exact (Finset.mem_union.mp (Finsupp.support_add h)).elim (hx σ) (hy σ)
  smul_mem' := by
    intro q x hx σ h
    exact hx σ (Finsupp.support_smul h)

theorem gen_mem {A : Set E} {σ : Simplex E n} (h : σ.Within A) : gen σ ∈ onSet n A := by
  intro τ hτ
  have e : τ = σ := Finset.mem_singleton.mp (Finsupp.support_single_subset hτ)
  exact e.symm ▸ h

theorem gen_induction {A : Set E} {M : Type*} [AddCommGroup M]
    (N : Submodule ℤ M) (F : Chain E n →ₗ[ℤ] M)
    (h : ∀ σ : Simplex E n, σ.Within A → F (gen σ) ∈ N)
    {x : Chain E n} (hx : x ∈ onSet n A) : F x ∈ N := by
  have he : x = ∑ σ ∈ x.support, x σ • gen σ := by
    simpa only [gen,Finsupp.smul_single_one,Finsupp.sum] using x.sum_single.symm
  rw [he,map_sum]
  exact N.sum_mem (fun σ hσ => by rw [map_smul]; exact N.smul_mem _ (h σ (hx σ hσ)))

theorem boundary_mem {A : Set E} {x : Chain E (n+1)} (h : x ∈ onSet (n+1) A) :
    boundary n x ∈ onSet n A := by
  apply gen_induction _ _ _ h
  intro σ hσ
  rw [boundary_gen]
  exact (onSet n A).sum_mem fun i _ => (onSet n A).smul_mem _ (gen_mem (hσ.face i))

theorem cone_mem {A : Set E} {x : Chain E n} (h : x ∈ onSet n A) (hc : Convex ℝ A)
    {p : E} (hp : p ∈ A) : cone p n x ∈ onSet (n+1) A := by
  apply gen_induction _ _ _ h
  intro σ hσ
  rw [cone_gen]
  exact gen_mem (hσ.cone hc hp)

variable {X : Type*}

/-- The ambient chains are in E. Testing supports on the image of each subset
of X allows the model to use a closed disk as a transverse space. -/
def model (e : X ↪ E) : Cut.Supported X where
  C := Chain E
  d n := (boundary n).toAddMonoidHom
  sq _ _ := square _
  onSet n A := (onSet n (e '' A)).toAddSubgroup
  mono _ _ _ h _ hx σ hσ u hu := Set.image_mono h (hx σ hσ u hu)
  inter n A B := by
    rw [Set.image_inter e.injective]
    ext x
    constructor
    · intro h
      exact ⟨fun σ hσ u hu => (h σ hσ u hu).1,fun σ hσ u hu => (h σ hσ u hu).2⟩
    · rintro ⟨ha,hb⟩ σ hσ u hu
      exact ⟨ha σ hσ u hu,hb σ hσ u hu⟩
  boundary _ _ _ h := boundary_mem h

end

section

variable {n : ℕ} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def push (f : C(E, F)) (n : ℕ) : Chain E n →ₗ[ℤ] Chain F n :=
  Finsupp.lmapDomain ℤ ℤ (mapSimplex f)

theorem push_gen (f : C(E, F)) (σ : Simplex E n) : push f n (gen σ) = gen (mapSimplex f σ) := by
  simp [push,gen]

theorem push_boundary (f : C(E, F)) (x : Chain E (n+1)) :
    boundary n (push f (n+1) x) = push f n (boundary n x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | single σ q =>
    rw [← Finsupp.smul_single_one,map_smul,map_smul,map_smul,map_smul]
    apply congrArg (q • ·)
    change boundary _ (push f _ (gen σ)) = push f _ (boundary _ (gen σ))
    simp only [push_gen,boundary_gen,map_sum,map_smul,mapSimplex_face]

theorem push_mem (f : C(E, F)) {A : Set E} {B : Set F} (hf : MapsTo f A B)
    {x : Chain E n} (hx : x ∈ onSet n A) : push f n x ∈ onSet n B := by
  apply gen_induction _ _ _ hx
  intro σ hσ
  rw [push_gen]
  apply gen_mem
  rw [within_iff,mapSimplex,Equiv.apply_symm_apply]
  rintro _ ⟨u,rfl⟩
  exact hf (hσ _ u.property)

end

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def BoundsRel {n : ℕ} (X Y : Set E) (x : Chain E (n+1)) : Prop :=
  ∃ p ∈ onSet (n+2) X, x - boundary (n+1) p ∈ onSet (n+1) Y

end

end
end WildKnot.Integral
