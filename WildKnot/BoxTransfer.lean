module

public import WildKnot.SingularBox
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# A threefold suspension argument for complementary pairs

Write a point of the box as (a,x), with a and x both in real three-space.
First shear to (a,x−a), and then deform to (x−H(t,x−a),x−a). During the
second motion only points with x = H(t,x−a) can meet the equator of the
threefold suspension. A displacement bound keeps these off the large faces.
-/

namespace WildKnot.Singular
open Set
noncomputable section

namespace Transfer
abbrev E := ℝ × ℂ
abbrev B := Box E
abbrev triple (X : Set E) := susp (susp (susp X))

def vector (p : B) : E := (p.1, (p.2.1 : ℂ) + (p.2.2.1 : ℂ) * Complex.I)
def body (p : B) : E := p.2.2.2
def pair (a x : E) : B := (a.1,a.2.re,a.2.im,x)

@[fun_prop] theorem vector_cont : Continuous vector := by unfold vector; fun_prop
@[fun_prop] theorem body_cont : Continuous body := by unfold body; fun_prop

@[simp] theorem pair_vector (p : B) : pair (vector p) (body p) = p := by
  simp [pair,vector,body]

@[simp] theorem vector_pair (a x : E) : vector (pair a x) = a := by
  simp [pair,vector]

theorem triple_mem {a x : E} {X : Set E} (h : a = 0 → x ∈ X) : pair a x ∈ triple X := by
  change a.1 ≠ 0 ∨ a.2.re ≠ 0 ∨ a.2.im ≠ 0 ∨ x ∈ X
  by_cases h₁ : a.1 = 0
  · by_cases h₂ : a.2.re = 0
    · by_cases h₃ : a.2.im = 0
      · exact .inr (.inr (.inr (h (Prod.ext h₁ (Complex.ext h₂ h₃)))))
      · exact .inr (.inr (.inl h₃))
    · exact .inr (.inl h₂)
  · exact .inl h₁

theorem size (p : B) {R : ℝ} (h : R ≤ |p.1| ∨ R ≤ |p.2.1| ∨ R ≤ |p.2.2.1|) :
    R ≤ ‖vector p‖ := by
  have h₂ : |p.2.1| ≤ ‖(vector p).2‖ := by
    simpa [vector] using Complex.abs_re_le_norm (vector p).2
  have h₃ : |p.2.2.1| ≤ ‖(vector p).2‖ := by
    simpa [vector] using Complex.abs_im_le_norm (vector p).2
  rw [Prod.norm_def]
  rcases h with h | h | h
  · exact le_max_of_le_left (by simpa [vector] using h)
  · exact le_max_of_le_right (h.trans h₂)
  · exact le_max_of_le_right (h.trans h₃)

def shear : C(ℝ × B,B) where
  toFun p := pair (vector p.2) (body p.2 - p.1 • vector p.2)
  continuous_toFun := by unfold pair; fun_prop

theorem shear_zero : atTime shear 0 = ContinuousMap.id B := by
  ext1 p
  change pair _ (body p - (0:ℝ) • vector p) = p
  rw [zero_smul,sub_zero,pair_vector]

theorem shear_in {X : Set E} (t : ℝ) : MapsTo (atTime shear t) (inBox X) (triple X) := by
  intro p hp
  apply triple_mem
  intro h
  simp only [h,smul_zero,sub_zero]
  exact hp

theorem shear_side {X Y : Set E} {R : ℝ} (hr : 0 < R) (t : ℝ) :
    MapsTo (atTime shear t) (boxSide R X Y) (triple Y) := by
  intro p hp
  apply triple_mem
  intro h
  simp only [h,smul_zero,sub_zero]
  rcases hp with hy|⟨_,hs⟩
  · exact hy
  · have he := size p hs
    rw [h,norm_zero] at he
    exact (hr.not_ge he).elim

variable (H : C(ℝ × E,E))

def move : C(ℝ × B,B) where
  toFun p := pair (body p.2 - H (p.1,body p.2 - vector p.2)) (body p.2 - vector p.2)
  continuous_toFun := by unfold pair; fun_prop

theorem move_zero (h0 : ∀ x, H (0,x) = x) : atTime (move H) 0 = atTime shear 1 := by
  ext1 p
  change pair (body p - H (0,body p - vector p)) _ = pair _ (body p - (1:ℝ) • vector p)
  rw [h0,sub_sub_cancel,one_smul]

theorem move_in {X Y : Set E} {t : ℝ} (h : MapsTo (atTime H t) Yᶜ Xᶜ) :
    MapsTo (atTime (move H) t) (inBox X) (triple Y) := by
  intro p hp
  apply triple_mem
  intro he
  by_contra hY
  exact h hY ((sub_eq_zero.mp he) ▸ (show body p ∈ X from hp))

theorem move_side {X Y : Set E} {R t : ℝ} (hY : MapsTo (atTime H t) Yᶜ Yᶜ)
    (hb : ∀ y ∈ Yᶜ, atTime H t y ∈ X → ‖atTime H t y - y‖ < R) :
    MapsTo (atTime (move H) t) (boxSide R X Y) (triple Y) := by
  intro p hp
  apply triple_mem
  intro he
  have eq : atTime H t (body p - vector p) = body p := (sub_eq_zero.mp he).symm
  by_contra hy
  rcases hp with h|⟨hx,hs⟩
  · exact hY hy (eq.symm ▸ (show body p ∈ Y from h))
  have hh := hb _ hy (by rw [eq]; exact hx)
  rw [eq,sub_sub_cancel] at hh
  exact hh.not_ge (size p hs)

end Transfer
open Transfer

theorem box_transfer {n : ℕ} {X Y : Set (ℝ × ℂ)} {R : ℝ} (hR : 0 < R)
    (H : C(ℝ × (ℝ × ℂ), ℝ × ℂ)) (h0 : ∀ x, H (0,x) = x)
    (hX : ∀ t ∈ Icc (0:ℝ) 1, MapsTo (atTime H t) Xᶜ Xᶜ)
    (hY : ∀ t ∈ Icc (0:ℝ) 1, MapsTo (atTime H t) Yᶜ Yᶜ)
    (h1 : MapsTo (atTime H 1) Yᶜ Xᶜ)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, ∀ y ∈ Yᶜ, atTime H t y ∈ X → ‖atTime H t y - y‖ < R)
    {p : Chain (Box (ℝ × ℂ)) (n+1)} (hp : p ∈ onSet (n+1) (inBox X))
    (hdp : boundary n p ∈ onSet n (boxSide R X Y)) :
    BoundsRel (susp (susp (susp X))) (susp (susp (susp Y))) p := by
  refine ⟨-(prism shear (n+1) p + prism (move H) (n+1) p), neg_mem (add_mem
    (prism_mem _ (fun t _ => shear_in t) hp)
    (prism_mem _ (fun t ht => move_in H (hX t ht)) hp)),?_⟩
  have a := prism_identity shear p
  have b := prism_identity (move H) p
  rw [shear_zero,push_id] at a
  rw [move_zero H h0] at b
  rw [map_neg,map_add,eq_sub_iff_add_eq.mpr a,eq_sub_iff_add_eq.mpr b]
  have h := sub_mem (sub_mem (push_mem _ (move_in H h1) hp)
    (prism_mem _ (fun t _ => shear_side hR t) hdp))
    (prism_mem _ (fun t ht => move_side H (hY t ht) (hb t ht)) hdp)
  convert h using 1
  abel

end
end WildKnot.Singular
