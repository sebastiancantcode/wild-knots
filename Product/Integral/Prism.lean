module

public import Product.Integral.Chains

@[expose] public section

/-!
# Integral prism operators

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

namespace Prism
variable {k m n : ℕ}

abbrev P (m n : ℕ) := Param m n × Param 2 n

def face (p : P m (n+1)) (i : Fin (n+1)) : P m n := (p.1.face i, p.2.face i)
def join (p : P (m+1) n) : P (m+1) (n+1) := (p.1.cone, p.2.cone)
def act (p : Param k m) (q : P m n) : P k n := (p.comp q.1,q.2)

theorem face_join_zero (p : P (m+1) n) : face (join p) 0 = p :=
  Prod.ext (Singular.Param.face_cone_zero _) (Singular.Param.face_cone_zero _)

theorem face_join_succ (p : P (m+1) (n+1)) (i : Fin (n+1)) :
    face (join p) i.succ = join (face p i) :=
  Prod.ext (Singular.Param.face_cone_succ _ _) (Singular.Param.face_cone_succ _ _)

abbrev C (m n : ℕ) := P m n →₀ ℤ

def e (p : P m n) : C m n := Finsupp.single p 1

def d (n : ℕ) : C m (n+1) →ₗ[ℤ] C m n :=
  Finsupp.linearCombination ℤ fun p =>
    ∑ i : Fin (n+1), (-1 : ℤ) ^ i.val • e (face p i)

def cone (n : ℕ) : C (m+1) n →ₗ[ℤ] C (m+1) (n+1) :=
  Finsupp.lmapDomain ℤ ℤ join

def push (p : Param k m) (n : ℕ) : C m n →ₗ[ℤ] C k n :=
  Finsupp.lmapDomain ℤ ℤ (act p)

theorem d_e (p : P m (n+1)) :
    d n (e p) = ∑ i : Fin (n+1), (-1 : ℤ) ^ i.val • e (face p i) := by simp [d,e]

theorem cone_e (p : P (m+1) n) : cone n (e p) = e (join p) := by
  simp [cone,e]

theorem push_e (p : Param k m) (q : P m n) : push p n (e q) = e (act p q) := by
  simp [push,e]

theorem contraction (x : C (m+1) (n+1)) :
    d (n+1) (cone (n+1) x) + cone n (d n x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,add_add_add_comm,hx,hy]
  | single p q =>
    rw [← Finsupp.smul_single_one,map_smul,map_smul,map_smul,map_smul,← smul_add]
    apply congrArg (q • ·)
    change d _ (cone _ (e p)) + cone _ (d _ (e p)) = e p
    rw [cone_e,d_e,Fin.sum_univ_succ,d_e,map_sum]
    simp [face_join_zero,face_join_succ,cone_e,pow_succ,Finset.sum_neg_distrib]

theorem d_push (p : Param k m) (x : C m (n+1)) :
    d n (push p _ x) = push p _ (d n x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | single q a =>
    rw [← Finsupp.smul_single_one,map_smul,map_smul,map_smul,map_smul]
    apply congrArg (a • ·)
    change d n (push p _ (e q)) = push p _ (d n (e q))
    rw [push_e,d_e,d_e,map_sum]
    simp only [map_smul,push_e]
    rfl

/-- Alternating sum of the affine inclusions of all the faces. -/
def alt (m : ℕ) : C m n →ₗ[ℤ] C (m+1) n :=
  ∑ i : Fin (m+1), (-1 : ℤ) ^ i.val • push (Singular.Param.faceIn i) n

theorem alt_apply (x : C m n) :
    alt m x = ∑ i : Fin (m+1), (-1 : ℤ) ^ i.val • push (Singular.Param.faceIn i) n x := by
  simp [alt,LinearMap.sum_apply]

theorem alt_sq (x : C m n) : alt (m+1) (alt m x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
  | single p q =>
    rw [← Finsupp.smul_single_one,map_smul,map_smul]
    change q • alt (m+1) (alt m (e p)) = 0
    suffices alt (m+1) (alt m (e p)) = 0 by rw [this,smul_zero]
    rw [alt_apply]
    simp only [alt_apply, map_sum, map_smul, Finset.smul_sum, smul_smul,push_e]
    apply cancel
    intro i j hij
    have he : (Singular.Param.faceIn i.castSucc).comp ((Singular.Param.faceIn j).comp p.1) =
        (Singular.Param.faceIn j.succ).comp ((Singular.Param.faceIn i).comp p.1) :=
      Singular.Param.ext (funext fun u => ins_comm i j hij (p.1.val u))
    unfold act
    simp only [he]
    rw [Fin.val_castSucc,Fin.val_succ,pow_succ]
    rw [show ((-1 : ℤ) ^ j.val * -1) * (-1)^i.val = -((-1)^i.val * (-1)^j.val) by ring]
    rw [neg_smul,add_neg_cancel]

theorem d_alt (x : C m (n+1)) :
    d n (alt m x) = alt m (d n x) := by
  simp only [alt_apply,map_sum,map_smul,d_push]


def time (i : Fin 2) (n : ℕ) : Param 2 n where
  val u := mass u • Pi.single i 1
  cont := mass_cont.smul continuous_const
  add x y := by simp [mass, Finset.sum_add_distrib,add_smul]
  hom t x := by rw [mass_smul,mul_smul]
  mass u := by simp [Pi.single_apply,mass]

theorem time_face (i : Fin 2) (j : Fin (n+1)) : (time i (n+1)).face j = time i n := by
  apply Singular.Param.ext
  funext u
  simp only [time,Singular.Param.face,Singular.Param.comp,Singular.Param.faceIn,mass,ins_sum]

def ends (i : Fin 2) (n : ℕ) : C n n := e (Singular.Param.identity n,time i n)

theorem d_ends (i : Fin 2) (n : ℕ) : d n (ends i (n+1)) = alt n (ends i n) := by
  simp only [ends,d_e,alt_apply,push_e,face,act,time_face]
  rfl

theorem ends_zero : ends 1 0 = ends 0 0 := by
  have he : time 1 0 = time 0 0 := by
    apply Singular.Param.ext
    funext u
    simp [time,mass]
  rw [ends,ends,he]

/-- The homotopy from the lower to the upper end. -/
def hom : ∀ n : ℕ, C n (n+1)
  | 0 => 0
  | n+1 => cone (n+1) (ends 0 (n+1) - ends 1 (n+1) - alt n (hom n))

theorem d_hom (n : ℕ) : d (n+1) (hom (n+1)) + alt n (hom n) =
    ends 0 (n+1) - ends 1 (n+1) := by
  induction n with
  | zero =>
    have h := contraction (ends 0 1 - ends 1 1 - alt 0 (hom 0))
    have he : d 0 (ends 0 1 - ends 1 1 - alt 0 (hom 0)) = 0 := by
      rw [map_sub,map_sub,d_ends 0 0,d_ends 1 0,ends_zero,
        sub_self,show hom 0 = 0 from rfl,map_zero,map_zero,sub_zero]
    rw [he,map_zero,add_zero] at h
    exact eq_sub_iff_add_eq.mp h
  | succ n ih =>
    have he : d (n+1) (ends 0 (n+2) - ends 1 (n+2) - alt (n+1) (hom (n+1))) = 0 := by
      rw [map_sub,map_sub,d_ends 0,d_ends 1,d_alt,← map_sub,← ih,map_add,alt_sq,add_zero,sub_self]
    have h := contraction (ends 0 (n+2) - ends 1 (n+2) - alt (n+1) (hom (n+1)))
    rw [he,map_zero,add_zero] at h
    exact eq_sub_iff_add_eq.mp h

end Prism

end

section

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

def realize (σ : Simplex E m) (n : ℕ) : C m n →ₗ[ℤ] Chain F n :=
  Finsupp.lmapDomain ℤ ℤ (image R σ)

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
    realize R σ _ (push (Singular.Param.faceIn i) _ x) = realize R (σ.face i) _ x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | single p q =>
    rw [← Finsupp.smul_single_one,map_smul,map_smul,map_smul]
    apply congrArg (q • ·)
    change realize R σ _ (push (Singular.Param.faceIn i) _ (e p)) =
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

def op (p : C m n) : Chain E m →ₗ[ℤ] Chain F n :=
  Finsupp.linearCombination ℤ fun σ => realize R σ n p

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

def prism (n : ℕ) : Chain E n →ₗ[ℤ] Chain F (n+1) := Prism.op R (Prism.hom n)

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


end

end
end WildKnot.Integral
