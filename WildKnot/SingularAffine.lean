module

public import WildKnot.Singular

@[expose] public section

/-!
# Chains of affine reparametrizations

The input to universal subdivision is the identity simplex in barycentric
coordinates. Affine simplices are represented by total-mass-preserving linear
maps on the positive orthant. Postcomposition with a singular simplex then
takes the result back to singular chains.
-/

open Set NNReal

namespace WildKnot.Singular
noncomputable section

/-- An affine simplex with m target coordinates and n vertices. -/
@[ext] structure Param (m n : ℕ) where
  val : Orthant n → Orthant m
  cont : Continuous val
  add : ∀ x y, val (x+y) = val x + val y
  hom : ∀ t : ℝ≥0, ∀ x, val (t • x) = t • val x
  mass : ∀ x, ∑ i, val x i = ∑ i, x i

namespace Param
variable {k m n : ℕ}

def identity (n : ℕ) : Param n n where
  val x := x
  cont := continuous_id
  add _ _ := rfl
  hom _ _ := rfl
  mass _ := rfl

def comp (s : Param k m) (p : Param m n) : Param k n where
  val u := s.val (p.val u)
  cont := s.cont.comp p.cont
  add x y := by rw [p.add,s.add]
  hom t x := by rw [p.hom,s.hom]
  mass x := by rw [s.mass,p.mass]

def faceIn (i : Fin (n+1)) : Param (n+1) n where
  val := ins i
  cont := ins_cont i
  add x y := by
    unfold ins
    rw [← Fin.insertNth_add,add_zero]
  hom t x := ins_smul i x t
  mass := ins_sum i

def face (s : Param m (n+1)) (i : Fin (n+1)) : Param m n :=
  s.comp (faceIn i)

theorem face_comm (s : Param m (n+2)) (i j : Fin (n+1)) (h : i ≤ j) :
    (s.face i.castSucc).face j = (s.face j.succ).face i := by
  apply Param.ext
  funext u
  exact congrArg s.val (ins_comm i j h u)

def center (m : ℕ) : Orthant (m+1) := fun _ => ((m : ℝ≥0)+1)⁻¹

theorem center_sum (m : ℕ) : ∑ i, center m i = 1 := by
  simp only [center,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  exact mul_inv_cancel₀ (by positivity)

/-- Cone with vertex at the barycenter of the target simplex. -/
def cone (s : Param (m+1) n) : Param (m+1) (n+1) where
  val x := x 0 • center m + s.val (fun i => x i.succ)
  cont := (Continuous.smul (continuous_apply 0) continuous_const).add
    (s.cont.comp (continuous_pi fun i => continuous_apply i.succ))
  add x y := by
    have he : (fun i : Fin n => (x+y) i.succ) =
        (fun i : Fin n => x i.succ) + (fun i : Fin n => y i.succ) := rfl
    rw [he,s.add,Pi.add_apply,add_smul,add_add_add_comm]
  hom t x := by
    have e : (fun i : Fin n => (t • x) i.succ) = t • (fun i : Fin n => x i.succ) := rfl
    rw [e,s.hom,Pi.smul_apply,smul_eq_mul,mul_smul,smul_add]
  mass x := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
      ← Finset.mul_sum,center_sum,mul_one,s.mass]
    exact (Fin.sum_univ_succ x).symm

theorem face_cone_zero (s : Param (m+1) n) : s.cone.face 0 = s := by
  apply Param.ext
  funext u
  simp [face,faceIn,comp,cone,ins_zero]

theorem face_cone_succ (s : Param (m+1) (n+1)) (i : Fin (n+1)) :
    s.cone.face i.succ = (s.face i).cone := by
  apply Param.ext
  funext u
  obtain ⟨a,t,rfl⟩ : ∃ (a : ℝ≥0) (t : Orthant n), u = Fin.cons a t :=
    ⟨u 0, Fin.tail u, (Fin.cons_self_tail u).symm⟩
  simp [face,faceIn,comp,cone,ins_cons]

end Param

namespace Affine
variable {k m n : ℕ}

abbrev C (m n : ℕ) := Param m n →₀ ℚ

def e (p : Param m n) : C m n := Finsupp.single p 1

def d (n : ℕ) : C m (n+1) →ₗ[ℚ] C m n :=
  Finsupp.linearCombination ℚ fun p =>
    ∑ i : Fin (n+1), (-1 : ℚ) ^ i.val • e (p.face i)

def cone (n : ℕ) : C (m+1) n →ₗ[ℚ] C (m+1) (n+1) :=
  Finsupp.lmapDomain ℚ ℚ Param.cone

def push (p : Param k m) (n : ℕ) : C m n →ₗ[ℚ] C k n :=
  Finsupp.lmapDomain ℚ ℚ p.comp

theorem d_e (p : Param m (n+1)) :
    d n (e p) = ∑ i : Fin (n+1), (-1 : ℚ) ^ i.val • e (p.face i) := by simp [d,e]

theorem cone_e (p : Param (m+1) n) : cone n (e p) = e p.cone := by
  simp [cone,e]

theorem push_e (p : Param k m) (q : Param m n) : push p n (e q) = e (p.comp q) := by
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
    simp [Param.face_cone_zero,Param.face_cone_succ,cone_e,pow_succ,Finset.sum_neg_distrib]

theorem d_cone_zero (x : C (m+1) 0) : d 0 (cone 0 x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | single p q =>
    rw [← Finsupp.smul_single_one,map_smul,map_smul]
    apply congrArg (q • ·)
    change d 0 (cone 0 (e p)) = e p
    simp [cone_e,d_e,Param.face_cone_zero]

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
def alt (m : ℕ) : C m n →ₗ[ℚ] C (m+1) n :=
  ∑ i : Fin (m+1), (-1 : ℚ) ^ i.val • push (Param.faceIn i) n

theorem alt_apply (x : C m n) :
    alt m x = ∑ i : Fin (m+1), (-1 : ℚ) ^ i.val • push (Param.faceIn i) n x := by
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
    have he : (Param.faceIn i.castSucc).comp ((Param.faceIn j).comp p) =
        (Param.faceIn j.succ).comp ((Param.faceIn i).comp p) :=
      Param.ext (funext fun u => ins_comm i j hij (p.val u))
    rw [he,Fin.val_castSucc,Fin.val_succ,pow_succ]
    rw [show ((-1 : ℚ) ^ j.val * -1) * (-1)^i.val = -((-1)^i.val * (-1)^j.val) by ring]
    rw [neg_smul,add_neg_cancel]

theorem d_alt (x : C m (n+1)) :
    d n (alt m x) = alt m (d n x) := by
  simp only [alt_apply,map_sum,map_smul,d_push]

end Affine
end
end WildKnot.Singular
