module

public import WildKnot.SingularAffine

@[expose] public section

/-!
# Barycentric subdivision and its chain homotopy

Define universal subdivision recursively by joining each subdivided boundary
to the barycenter. Coning the residual gives a universal homotopy. Both
constructions are transported to singular chains by reparametrization,
so the image of a simplex never increases.
-/

open Set NNReal

namespace WildKnot.Singular
noncomputable section
namespace Affine

def whole (n : ℕ) := e (Param.identity n)

theorem d_whole (n : ℕ) : d n (whole (n+1)) = alt n (whole n) := by
  simp only [whole,d_e,alt_apply,push_e]
  rfl

/-- Universal barycentric subdivision. -/
def sd : ∀ n : ℕ, C n n
  | 0 => whole 0
  | n+1 => cone n (alt n (sd n))

theorem d_sd (n : ℕ) : d n (sd (n+1)) = alt n (sd n) := by
  induction n with
  | zero => exact d_cone_zero _
  | succ n ih =>
    have h := contraction (alt (n+1) (sd (n+1)))
    rw [d_alt,ih,alt_sq,map_zero,add_zero] at h
    exact h

/-- The homotopy from subdivision to the identity. -/
def hom : ∀ n : ℕ, C n (n+1)
  | 0 => 0
  | n+1 => cone (n+1) (whole (n+1) - sd (n+1) - alt n (hom n))

theorem d_hom (n : ℕ) : d (n+1) (hom (n+1)) + alt n (hom n) =
    whole (n+1) - sd (n+1) := by
  induction n with
  | zero =>
    have h := contraction (whole 1 - sd 1 - alt 0 (hom 0))
    have he : d 0 (whole 1 - sd 1 - alt 0 (hom 0)) = 0 := by
      rw [map_sub,map_sub,d_whole 0,d_sd 0,show sd 0 = whole 0 from rfl,
        sub_self,show hom 0 = 0 from rfl,map_zero,map_zero,sub_zero]
    rw [he,map_zero,add_zero] at h
    exact eq_sub_iff_add_eq.mp h
  | succ n ih =>
    have he : d (n+1) (whole (n+2) - sd (n+2) - alt (n+1) (hom (n+1))) = 0 := by
      rw [map_sub,map_sub,d_whole,d_sd,d_alt,← map_sub,← ih,map_add,alt_sq,add_zero,sub_self]
    have h := contraction (whole (n+2) - sd (n+2) - alt (n+1) (hom (n+1)))
    rw [he,map_zero,add_zero] at h
    exact eq_sub_iff_add_eq.mp h

end Affine

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {m n : ℕ}

def Simplex.param (σ : Simplex E m) (p : Param m n) : Simplex E n where
  val u := σ.val (p.val u)
  cont := σ.cont.comp p.cont
  hom t u := by rw [p.hom,σ.hom]

theorem Simplex.Within.param {σ : Simplex E m} {A : Set E} (h : σ.Within A)
    (p : Param m n) : (σ.param p).Within A :=
  fun u hu => h _ ((p.mass u).trans hu)

def realize (σ : Simplex E m) (n : ℕ) : Affine.C m n →ₗ[ℚ] Chain E n :=
  Finsupp.lmapDomain ℚ ℚ σ.param

theorem realize_e (σ : Simplex E m) (p : Param m n) :
    realize σ _ (Affine.e p) = gen (σ.param p) := by
  simp [realize,Affine.e,gen]

theorem realize_whole (σ : Simplex E n) :
    realize σ n (Affine.whole n) = gen σ := by
  rw [Affine.whole,realize_e]
  rfl

theorem realize_push (σ : Simplex E (m+1)) (i : Fin (m+1)) (x : Affine.C m n) :
    realize σ _ (Affine.push (Param.faceIn i) _ x) = realize (σ.face i) _ x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | single p q =>
    rw [← Finsupp.smul_single_one,map_smul,map_smul,map_smul]
    apply congrArg (q • ·)
    change realize σ _ (Affine.push (Param.faceIn i) _ (Affine.e p)) =
      realize (σ.face i) _ (Affine.e p)
    rw [Affine.push_e,realize_e,realize_e]
    rfl

theorem realize_d (σ : Simplex E m) (x : Affine.C m (n+1)) :
    boundary n (realize σ (n+1) x) = realize σ n (Affine.d n x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | single p a =>
    rw [← Finsupp.smul_single_one,map_smul,map_smul,map_smul,map_smul]
    apply congrArg (a • ·)
    change boundary n (realize σ _ (Affine.e p)) = realize σ _ (Affine.d _ (Affine.e p))
    rw [realize_e,boundary_gen,Affine.d_e,map_sum]
    simp only [map_smul,realize_e]
    rfl

theorem realize_mem {σ : Simplex E m} {A : Set E} (h : σ.Within A) (x : Affine.C m n) :
    realize σ n x ∈ onSet n A := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | single p q =>
    rw [← Finsupp.smul_single_one,map_smul]
    apply (onSet _ _).smul_mem
    change realize σ _ (Affine.e p) ∈ _
    rw [realize_e]
    exact gen_mem (h.param _)

def op (p : Affine.C m n) : Chain E m →ₗ[ℚ] Chain E n :=
  Finsupp.linearCombination ℚ fun σ => realize σ n p

theorem op_gen (σ : Simplex E m) (p : Affine.C m n) :
    op p (gen σ) = realize σ n p := by simp [op,gen]

theorem op_mem {A : Set E} (p : Affine.C m n) {x : Chain E m} (hx : x ∈ onSet m A) :
    op p x ∈ onSet n A := by
  apply gen_induction _ _ _ hx
  intro σ hσ
  rw [op_gen]
  exact realize_mem hσ p

theorem op_d (σ : Simplex E (m+1)) (p : Affine.C m n) :
    op p (boundary m (gen σ)) = realize σ n (Affine.alt m p) := by
  simp only [boundary_gen,Affine.alt_apply,map_sum,map_smul,op_gen,realize_push]

def subdivide (n : ℕ) : Chain E n →ₗ[ℚ] Chain E n := op (Affine.sd n)
def H (n : ℕ) : Chain E n →ₗ[ℚ] Chain E (n+1) := op (Affine.hom n)

theorem boundary_subdivide (x : Chain E (n+1)) :
    boundary n (subdivide (n+1) x) = subdivide n (boundary n x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | single σ q =>
    rw [← Finsupp.smul_single_one,map_smul,map_smul,map_smul,map_smul]
    apply congrArg (q • ·)
    change boundary _ (op (Affine.sd (n+1)) (gen σ)) = op (Affine.sd n) (boundary _ (gen σ))
    rw [op_gen,realize_d,Affine.d_sd,op_d]

theorem homotopy (x : Chain E (n+1)) :
    boundary (n+1) (H (n+1) x) + H n (boundary n x) = x - subdivide (n+1) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add,map_add,map_add,map_add, add_add_add_comm,hx,hy,map_add]
    abel
  | single σ q =>
    rw [← Finsupp.smul_single_one,map_smul,map_smul,map_smul,map_smul,← smul_add,
      map_smul,← smul_sub]
    apply congrArg (q • ·)
    change boundary _ (H _ (gen σ)) + H _ (boundary _ (gen σ)) = gen σ - subdivide _ (gen σ)
    unfold H subdivide
    rw [op_gen,op_gen,op_d,realize_d,← map_add,Affine.d_hom,map_sub,realize_whole]

end
end WildKnot.Singular
