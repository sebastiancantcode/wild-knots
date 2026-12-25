module

public import WildKnot.SingularOrdinary

@[expose] public section

/-!
# The singular prism

A simplex of the prism is a pair of affine maps into the standard simplex and
the standard interval. Coning recursively, simultaneously in both variables,
gives the universal prism homotopy. It can be realized in any ambient space.
-/

open Set NNReal

namespace WildKnot.Singular
noncomputable section

namespace Prism
variable {k m n : ℕ}

abbrev P (m n : ℕ) := Param m n × Param 2 n

def face (p : P m (n+1)) (i : Fin (n+1)) : P m n := (p.1.face i, p.2.face i)
def join (p : P (m+1) n) : P (m+1) (n+1) := (p.1.cone, p.2.cone)
def act (p : Param k m) (q : P m n) : P k n := (p.comp q.1,q.2)

theorem face_join_zero (p : P (m+1) n) : face (join p) 0 = p :=
  Prod.ext (Param.face_cone_zero _) (Param.face_cone_zero _)

theorem face_join_succ (p : P (m+1) (n+1)) (i : Fin (n+1)) :
    face (join p) i.succ = join (face p i) :=
  Prod.ext (Param.face_cone_succ _ _) (Param.face_cone_succ _ _)

abbrev C (m n : ℕ) := P m n →₀ ℚ

def e (p : P m n) : C m n := Finsupp.single p 1

def d (n : ℕ) : C m (n+1) →ₗ[ℚ] C m n :=
  Finsupp.linearCombination ℚ fun p =>
    ∑ i : Fin (n+1), (-1 : ℚ) ^ i.val • e (face p i)

def cone (n : ℕ) : C (m+1) n →ₗ[ℚ] C (m+1) (n+1) :=
  Finsupp.lmapDomain ℚ ℚ join

def push (p : Param k m) (n : ℕ) : C m n →ₗ[ℚ] C k n :=
  Finsupp.lmapDomain ℚ ℚ (act p)

theorem d_e (p : P m (n+1)) :
    d n (e p) = ∑ i : Fin (n+1), (-1 : ℚ) ^ i.val • e (face p i) := by simp [d,e]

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
    have he : (Param.faceIn i.castSucc).comp ((Param.faceIn j).comp p.1) =
        (Param.faceIn j.succ).comp ((Param.faceIn i).comp p.1) :=
      Param.ext (funext fun u => ins_comm i j hij (p.1.val u))
    unfold act
    simp only [he]
    rw [Fin.val_castSucc,Fin.val_succ,pow_succ]
    rw [show ((-1 : ℚ) ^ j.val * -1) * (-1)^i.val = -((-1)^i.val * (-1)^j.val) by ring]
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
  apply Param.ext
  funext u
  simp only [time,Param.face,Param.comp,Param.faceIn,mass,ins_sum]

def ends (i : Fin 2) (n : ℕ) : C n n := e (Param.identity n,time i n)

theorem d_ends (i : Fin 2) (n : ℕ) : d n (ends i (n+1)) = alt n (ends i n) := by
  simp only [ends,d_e,alt_apply,push_e,face,act,time_face]
  rfl

theorem ends_zero : ends 1 0 = ends 0 0 := by
  have he : time 1 0 = time 0 0 := by
    apply Param.ext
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
end WildKnot.Singular
