module

public import Simple.Space
public import WildKnot.SingularTransfer

@[expose] public section

/-!
# The diagonal shear for a pair of open thickenings in dimension five

A motion which pushes the complement of V off X makes every relative
cycle supported on (X,Y) bound in (U,V). Suspend twice and then apply
the threefold cube construction. Only points on the equator can leave
the fivefold suspension. The given displacement bound excludes the faces.
-/

namespace WildKnot.Track
open Set Singular
noncomputable section

namespace MovingBox

abbrev B := Box (ℝ × ℝ × E)
abbrev quint (X : Set E) := susp (susp (susp (susp (susp X))))
abbrev inside (X : Set E) := inBox (full (full X))
abbrev sides (R : ℝ) (X Y : Set E) :=
  boxSide R (full (full X)) (ends R (full X) (ends R X Y))

def vector (p : B) : E := (p.1, p.2.1, p.2.2.1, (p.2.2.2.1 : ℂ) + (p.2.2.2.2.1 : ℂ) * Complex.I)
def body (p : B) : E := p.2.2.2.2.2
def pair (a x : E) : B := (a.1,a.2.1,a.2.2.1,a.2.2.2.re,a.2.2.2.im,x)

@[fun_prop] theorem vector_cont : Continuous vector := by unfold vector; fun_prop
@[fun_prop] theorem body_cont : Continuous body := by unfold body; fun_prop

@[simp] theorem pair_vector (p : B) : pair (vector p) (body p) = p := by
  simp [pair,vector,body]

@[simp] theorem vector_pair (a x : E) : vector (pair a x) = a := by
  simp [pair,vector]

theorem quint_mem {a x : E} {X : Set E} (h : a = 0 → x ∈ X) : pair a x ∈ quint X := by
  change a.1 ≠ 0 ∨ a.2.1 ≠ 0 ∨ a.2.2.1 ≠ 0 ∨ a.2.2.2.re ≠ 0 ∨ a.2.2.2.im ≠ 0 ∨ x ∈ X
  by_contra! h'
  obtain ⟨h₁,h₂,h₃,h₄,h₅,hx⟩ := h'
  exact hx (h (Prod.ext h₁ (Prod.ext h₂ (Prod.ext h₃ (Complex.ext h₄ h₅)))))

theorem sides_mem {X Y : Set E} {R : ℝ} {p : B} (hp : p ∈ sides R X Y) :
    body p ∈ Y ∨ (body p ∈ X ∧ R ≤ ‖vector p‖) := by
  have h₄ : |p.2.2.2.1| ≤ ‖(vector p).2.2.2‖ := by
    simpa [vector] using Complex.abs_re_le_norm (vector p).2.2.2
  have h₅ : |p.2.2.2.2.1| ≤ ‖(vector p).2.2.2‖ := by
    simpa [vector] using Complex.abs_im_le_norm (vector p).2.2.2
  rw [Prod.norm_def,Prod.norm_def,Prod.norm_def]
  rcases hp with ((hy|⟨hx,hs⟩)|⟨hx,hs⟩)|⟨hx,hs|hs|hs⟩
  · exact .inl hy
  · exact .inr ⟨hx,le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (hs.trans h₅)))⟩
  · exact .inr ⟨hx,le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (hs.trans h₄)))⟩
  · exact .inr ⟨hx,le_max_of_le_left (by simpa [vector] using hs)⟩
  · exact .inr ⟨hx,le_max_of_le_right (le_max_of_le_left (by simpa [vector] using hs))⟩
  · exact .inr ⟨hx,le_max_of_le_right (le_max_of_le_right (le_max_of_le_left
      (by simpa [vector] using hs)))⟩

def shear : C(ℝ × B,B) where
  toFun p := pair (vector p.2) (body p.2 - p.1 • vector p.2)
  continuous_toFun := by unfold pair; fun_prop

theorem shear_zero : atTime shear 0 = ContinuousMap.id B := by
  ext1 p
  change pair _ (body p - (0:ℝ) • vector p) = p
  rw [zero_smul,sub_zero,pair_vector]

theorem shear_in {X U : Set E} (hx : X ⊆ U) (t : ℝ) : MapsTo (atTime shear t) (inside X) (quint U) := by
  intro p hp
  apply quint_mem
  intro h
  simp only [h,smul_zero,sub_zero]
  exact hx hp

theorem shear_side {X Y V : Set E} (hyv : Y ⊆ V) {R : ℝ} (hr : 0 < R) (t : ℝ) :
    MapsTo (atTime shear t) (sides R X Y) (quint V) := by
  intro p hp
  apply quint_mem
  intro h
  simp only [h,smul_zero,sub_zero]
  rcases sides_mem hp with hy|⟨_,hs⟩
  · exact hyv hy
  · rw [h,norm_zero] at hs
    exact (hr.not_ge hs).elim

variable (H : C(ℝ × E,E))

def move : C(ℝ × B,B) where
  toFun p := pair (body p.2 - H (p.1,body p.2 - vector p.2)) (body p.2 - vector p.2)
  continuous_toFun := by unfold pair; fun_prop

theorem move_zero (h0 : ∀ x, H (0,x) = x) : atTime (move H) 0 = atTime shear 1 := by
  ext1 p
  change pair (body p - H (0,body p - vector p)) _ = pair _ (body p - (1:ℝ) • vector p)
  rw [h0,sub_sub_cancel,one_smul]

theorem move_in {X Y : Set E} {t : ℝ} (h : MapsTo (atTime H t) Yᶜ Xᶜ) :
    MapsTo (atTime (move H) t) (inside X) (quint Y) := by
  intro p hp
  apply quint_mem
  intro he
  by_contra hY
  exact h hY ((sub_eq_zero.mp he) ▸ (show body p ∈ X from hp))

theorem move_side {X Y V : Set E} {R t : ℝ} (hY : MapsTo (atTime H t) Vᶜ Yᶜ)
    (hb : ∀ y ∈ Vᶜ, atTime H t y ∈ X → ‖atTime H t y - y‖ < R) :
    MapsTo (atTime (move H) t) (sides R X Y) (quint V) := by
  intro p hp
  apply quint_mem
  intro he
  have eq : atTime H t (body p - vector p) = body p := (sub_eq_zero.mp he).symm
  by_contra hy
  rcases sides_mem hp with h|⟨hx,hs⟩
  · exact hY hy (eq.symm ▸ (show body p ∈ Y from h))
  have hh := hb _ hy (by rw [eq]; exact hx)
  rw [eq,sub_sub_cancel] at hh
  exact hh.not_ge hs

end MovingBox
open MovingBox

set_option maxHeartbeats 1200000 in
theorem box_shift {n : ℕ} {X Y U V : Set E} {R : ℝ}
    (hx : X ⊆ U) (hy : Y ⊆ V) (hR : 0 < R)
    (H : C(ℝ × E,E)) (h0 : ∀ x, H (0,x) = x)
    (hX : ∀ t ∈ Icc (0:ℝ) 1, MapsTo (atTime H t) Uᶜ Xᶜ)
    (hY : ∀ t ∈ Icc (0:ℝ) 1, MapsTo (atTime H t) Vᶜ Yᶜ)
    (h1 : MapsTo (atTime H 1) Vᶜ Xᶜ)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, ∀ y ∈ Vᶜ, atTime H t y ∈ X → ‖atTime H t y - y‖ < R)
    {p : Chain B (n+1)} (hp : p ∈ onSet (n+1) (inside X))
    (hdp : boundary n p ∈ onSet n (sides R X Y)) :
    BoundsRel (quint U) (quint V) p := by
  refine ⟨-(prism shear (n+1) p + prism (move H) (n+1) p), neg_mem (add_mem
    (prism_mem _ (fun t _ => shear_in hx t) hp)
    (prism_mem _ (fun t ht => move_in H (hX t ht)) hp)),?_⟩
  have a := prism_identity shear p
  have b := prism_identity (move H) p
  rw [shear_zero,push_id] at a
  rw [move_zero H h0] at b
  rw [map_neg,map_add,eq_sub_iff_add_eq.mpr a,eq_sub_iff_add_eq.mpr b]
  have h := sub_mem (sub_mem (push_mem _ (move_in H h1) hp)
    (prism_mem _ (fun t _ => shear_side hy hR t) hdp))
    (prism_mem _ (fun t ht => move_side H (hY t ht) (hb t ht)) hdp)
  convert h using 1
  abel

set_option maxHeartbeats 1200000 in
/-- Transfer for a motion of the complementary pair in five dimensions. -/
theorem relative_of_motion {X Y U V : Set E} {R : ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hvu : V ⊆ U) (hx : X ⊆ U) (hy : Y ⊆ V)
    (hr : 0 < R) (H : C(ℝ × E,E)) (h0 : ∀ x, H (0,x) = x)
    (hx' : ∀ t ∈ Icc (0:ℝ) 1, MapsTo (atTime H t) Uᶜ Xᶜ)
    (hy' : ∀ t ∈ Icc (0:ℝ) 1, MapsTo (atTime H t) Vᶜ Yᶜ)
    (h1 : MapsTo (atTime H 1) Vᶜ Xᶜ)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, ∀ y ∈ Vᶜ, atTime H t y ∈ X → ‖atTime H t y - y‖ < R)
    (n : ℕ) {x : Chain E (n+1)} (hc : x ∈ onSet (n+1) X)
    (hd : boundary n x ∈ onSet n Y) : BoundsRel U V x := by
  have hm := suspend_mem R hc
  have hm' := suspend_mem R hm
  have hd' := boundary_suspend R hm (boundary_suspend R hc hd)
  have h := box_shift hx hy hr H h0 hx' hy' h1 hb (cube_mem hm') (boundary_cube hm' hd')
  have hcU := onSet_mono hx hc
  have hdV := onSet_mono hy hd
  have hu := onSet_mono (full_susp U) (suspend_mem R hcU)
  have hv := onSet_mono (ends_susp hr) (boundary_suspend R hcU hdV)
  have hu' := onSet_mono (full_susp (susp U)) (suspend_mem R hu)
  have hv' := onSet_mono (ends_susp hr) (boundary_suspend R hu hv)
  have h₂ := desuspend_cube (susp_open (susp_open hU)) (susp_open (susp_open hV))
    (susp_mono (susp_mono hvu)) hr hu' hv' h
  have h₁ := desuspend (susp_open hU) (susp_open hV) (susp_mono hvu) hr hu hv h₂
  exact desuspend hU hV hvu hr hcU hdV h₁

end
end WildKnot.Track
