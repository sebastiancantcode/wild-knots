module

public import WildKnot.SingularPrism

@[expose] public section

/-!
# Homotopy invariance for supported chains

The universal prism gives a chain homotopy supported in the homotopy
track. Hence relative acyclicity passes to homotopy retracts of pairs.
-/

open Set NNReal

namespace WildKnot.Singular
noncomputable section

variable {m n : ℕ} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Time slice of a homotopy on the ambient spaces. -/
def atTime (R : C(ℝ × E, F)) (t : ℝ) : C(E, F) :=
  ⟨fun x => R (t,x),R.continuous.comp (continuous_const.prodMk continuous_id)⟩

variable (R : C(ℝ × E, F))

namespace Prism

def track (σ : Simplex E m) (p : P m n) : C(↥(slice n), F) where
  toFun u := R (↑(p.2.val u.val 0),σ.val (p.1.val u.val))
  continuous_toFun := R.continuous.comp
    ((NNReal.continuous_coe.comp ((continuous_apply 0).comp
      (p.2.cont.comp continuous_subtypeVal))).prodMk
        (σ.cont.comp (p.1.cont.comp continuous_subtypeVal)))

def image (σ : Simplex E m) (p : P m n) : Simplex F n := ordinary.symm (track R σ p)

theorem face_image (σ : Simplex E m) (p : P m (n+1)) (i : Fin (n+1)) :
    (image R σ p).face i = image R σ (face p i) := by
  apply ordinary.injective
  rw [ordinary_face,image,image,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rfl

theorem image_mem {A : Set E} {B : Set F} (hr : ∀ t ∈ Icc (0:ℝ) 1, MapsTo (atTime R t) A B)
    {σ : Simplex E m} (h : σ.Within A) (p : P m n) :
    (image R σ p).Within B := by
  rw [within_iff,image,Equiv.apply_symm_apply]
  rintro _ ⟨u,rfl⟩
  have ht : p.2.val u.val 0 ≤ 1 :=
    (Finset.single_le_sum (f := p.2.val u.val) (fun _ _ => zero_le) (Finset.mem_univ 0)).trans
      ((p.2.mass u.val).trans u.property).le
  exact hr _ ⟨NNReal.coe_nonneg _, by exact_mod_cast ht⟩ (h _ ((p.1.mass u.val).trans u.property))

def realize (σ : Simplex E m) (n : ℕ) : C m n →ₗ[ℚ] Chain F n :=
  Finsupp.lmapDomain ℚ ℚ (image R σ)

theorem realize_e (σ : Simplex E m) (p : P m n) :
    realize R σ _ (e p) = gen (image R σ p) := by
  simp [realize,e,gen]

theorem realize_top (σ : Simplex E n) :
    realize R σ _ (ends 0 n) = gen (mapSimplex (atTime R 1) σ) := by
  rw [ends,realize_e]
  apply congrArg gen
  apply ordinary.injective
  rw [image,mapSimplex,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  ext u
  change R (↑((time 0 n).val u.val 0),σ.val u.val) = R (1,σ.val u.val)
  simp [time,show mass u.val = 1 from u.property]

theorem realize_base (σ : Simplex E n) :
    realize R σ _ (ends 1 n) = gen (mapSimplex (atTime R 0) σ) := by
  rw [ends,realize_e]
  apply congrArg gen
  apply ordinary.injective
  rw [image,mapSimplex,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  ext u
  change R (↑((time 1 n).val u.val 0),σ.val u.val) = R (0,σ.val u.val)
  simp [time]

theorem realize_push (σ : Simplex E (m+1)) (i : Fin (m+1)) (x : C m n) :
    realize R σ _ (push (Param.faceIn i) _ x) = realize R (σ.face i) _ x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | single p q =>
    rw [← Finsupp.smul_single_one,map_smul,map_smul,map_smul]
    apply congrArg (q • ·)
    change realize R σ _ (push (Param.faceIn i) _ (e p)) =
      realize R (σ.face i) _ (e p)
    rw [push_e,realize_e,realize_e]
    rfl

theorem realize_d (σ : Simplex E m) (x : C m (n+1)) :
    boundary n (realize R σ (n+1) x) = realize R σ n (d n x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | single p a =>
    rw [← Finsupp.smul_single_one,map_smul,map_smul,map_smul,map_smul]
    apply congrArg (a • ·)
    change boundary n (realize R σ _ (e p)) = realize R σ _ (d _ (e p))
    rw [realize_e,boundary_gen,d_e,map_sum]
    simp only [map_smul,realize_e,face_image]

theorem realize_mem {σ : Simplex E m} {A : Set E} {B : Set F}
    (hr : ∀ t ∈ Icc (0:ℝ) 1, MapsTo (atTime R t) A B) (h : σ.Within A) (x : C m n) :
    realize R σ n x ∈ onSet n B := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | single p q =>
    rw [← Finsupp.smul_single_one,map_smul]
    apply (onSet _ _).smul_mem
    change realize R σ _ (e p) ∈ _
    rw [realize_e]
    exact gen_mem (image_mem R hr h _)

def op (p : C m n) : Chain E m →ₗ[ℚ] Chain F n :=
  Finsupp.linearCombination ℚ fun σ => realize R σ n p

theorem op_gen (σ : Simplex E m) (p : C m n) :
    op R p (gen σ) = realize R σ n p := by simp [op,gen]

theorem op_mem {A : Set E} {B : Set F}
    (hr : ∀ t ∈ Icc (0:ℝ) 1, MapsTo (atTime R t) A B) (p : C m n) {x : Chain E m} (hx : x ∈ onSet m A) :
    op R p x ∈ onSet n B := by
  apply gen_induction _ _ _ hx
  intro σ hσ
  rw [op_gen]
  exact realize_mem R hr hσ p

theorem op_d (σ : Simplex E (m+1)) (p : C m n) :
    op R p (boundary m (gen σ)) = realize R σ n (alt m p) := by
  simp only [boundary_gen,alt_apply,map_sum,map_smul,op_gen,realize_push]


end Prism

def prism (n : ℕ) : Chain E n →ₗ[ℚ] Chain F (n+1) := Prism.op R (Prism.hom n)

theorem prism_mem {A : Set E} {B : Set F}
    (hr : ∀ t ∈ Icc (0:ℝ) 1, MapsTo (atTime R t) A B)
    {x : Chain E n} (hx : x ∈ onSet n A) : prism R n x ∈ onSet (n+1) B :=
  Prism.op_mem R hr _ hx

theorem prism_identity (x : Chain E (n+1)) :
    boundary (n+1) (prism R (n+1) x) + prism R n (boundary n x) =
      push (atTime R 1) (n+1) x - push (atTime R 0) (n+1) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add,map_add,map_add,map_add, add_add_add_comm,hx,hy,map_add,map_add]
    abel
  | single σ q =>
    rw [← Finsupp.smul_single_one,map_smul,map_smul,map_smul,map_smul,← smul_add,
      map_smul,map_smul,← smul_sub]
    apply congrArg (q • ·)
    change boundary _ (prism R _ (gen σ)) + prism R _ (boundary _ (gen σ)) =
      push _ _ (gen σ) - push _ _ (gen σ)
    unfold prism
    rw [Prism.op_gen,Prism.op_d,Prism.realize_d,← map_add,Prism.d_hom,map_sub,
      Prism.realize_top,Prism.realize_base,push_gen,push_gen]

theorem push_id (x : Chain E n) : push (ContinuousMap.id E) n x = x := by
  have he (σ : Simplex E n) : mapSimplex (ContinuousMap.id E) σ = σ := by
    rw [mapSimplex]
    exact ordinary.symm_apply_apply σ
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,hx,hy]
  | single σ q =>
    rw [← Finsupp.smul_single_one,map_smul]
    change q • push _ _ (gen σ) = q • gen σ
    rw [push_gen,he]

/-- Vanishing of relative singular homology in geometric degree n. -/
def RelativeVanish (n : ℕ) (A B : Set E) : Prop :=
  ∀ x ∈ onSet (n+1) A, boundary n x ∈ onSet n B →
    ∃ p ∈ onSet (n+2) A, x - boundary (n+1) p ∈ onSet (n+1) B

theorem onSet_mono {A B : Set E} (h : A ⊆ B) : onSet n A ≤ onSet n B :=
  fun _ hx σ hσ u hu => h (hx σ hσ u hu)

/-- A one-sided homotopy inverse suffices for the transfer. -/
theorem RelativeVanish.retract {A B U V : Set E} (h : RelativeVanish n U V)
    (ha : A ⊆ U) (hb : B ⊆ V) (R : C(ℝ × E, E))
    (h0 : ∀ x, R (0,x) = x)
    (hu : MapsTo (atTime R 1) U A) (hv : MapsTo (atTime R 1) V B)
    (hra : ∀ t ∈ Icc (0:ℝ) 1, MapsTo (atTime R t) A A)
    (hrb : ∀ t ∈ Icc (0:ℝ) 1, MapsTo (atTime R t) B B) :
    RelativeVanish n A B := by
  intro x hx hdx
  obtain ⟨p,hp,hq⟩ := h x (onSet_mono ha hx) (onSet_mono hb hdx)
  refine ⟨push (atTime R 1) (n+2) p - prism R (n+1) x,
    sub_mem (push_mem _ hu hp) (prism_mem _ hra hx),?_⟩
  have hi : atTime R 0 = ContinuousMap.id E := ContinuousMap.ext h0
  have he := prism_identity R x
  rw [hi,push_id] at he
  have he' : x - boundary (n+1) (push (atTime R 1) (n+2) p - prism R (n+1) x) =
      push (atTime R 1) (n+1) (x - boundary (n+1) p) - prism R n (boundary n x) := by
    rw [map_sub, push_boundary,map_sub,eq_sub_iff_add_eq.mpr he]
    abel
  rw [he']
  exact sub_mem (push_mem _ hv hq) (prism_mem _ hrb hdx)

end
end WildKnot.Singular
