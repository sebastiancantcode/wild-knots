module

public import Product.Integral.DSuspend

@[expose] public section

/-!
# Transfer along a motion of closed complements

The argument works in any finite-dimensional real normed space, including
dimension zero. Suspend once for each coordinate, apply the two motions
on the double space, then desuspend. Only the equator matters to the
support of the final filling, and the bound on displacement excludes
the sides of the box.
-/

namespace WildKnot.Integral
open Set
open WildKnot.Singular (susp ends)
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace MovingBox

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] (e : B ≃ₜ E × E)

def vector (p : B) : E := (e p).1
def body (p : B) : E := (e p).2
def pair (a x : E) : B := e.symm (a,x)

omit [NormedSpace ℝ E] [NormedSpace ℝ B] in
theorem equator_mem {a x : E} {X : Set E} (h : a = 0 → x ∈ X) : pair e a x ∈ equator e X := by
  change (e (e.symm (a,x))).1 ≠ 0 ∨ (e (e.symm (a,x))).2 ∈ X
  rw [e.apply_symm_apply]
  exact or_iff_not_imp_left.mpr fun hh => h (not_not.mp hh)

def shear : C(ℝ × B,B) where
  toFun p := pair e (vector e p.2) (body e p.2 - p.1 • vector e p.2)
  continuous_toFun := by unfold pair vector body; fun_prop

omit [NormedSpace ℝ B] in
theorem shear_zero : atTime (shear e) 0 = ContinuousMap.id B := by
  ext1 p
  change pair e _ (body e p - (0:ℝ) • vector e p) = p
  rw [zero_smul,sub_zero]
  exact e.symm_apply_apply p

omit [NormedSpace ℝ B] in
theorem shear_in {X U : Set E} (hx : X ⊆ U) (t : ℝ) : MapsTo (atTime (shear e) t) (inside e X) (equator e U) := by
  intro p hp
  apply equator_mem
  intro h
  simp only [h,smul_zero,sub_zero]
  exact hx hp

omit [NormedSpace ℝ B] in
theorem shear_side {X Y V : Set E} (hyv : Y ⊆ V) {R : ℝ} (hr : 0 < R) (t : ℝ) :
    MapsTo (atTime (shear e) t) (sides e R X Y) (equator e V) := by
  intro p hp
  apply equator_mem
  intro h
  simp only [h,smul_zero,sub_zero]
  rcases hp with hy|⟨_,hs⟩
  · exact hyv hy
  · change R ≤ ‖vector e p‖ at hs
    rw [h,norm_zero] at hs
    exact (hr.not_ge hs).elim

variable (H : C(ℝ × E,E))

def move : C(ℝ × B,B) where
  toFun p := pair e (body e p.2 - H (p.1,body e p.2 - vector e p.2)) (body e p.2 - vector e p.2)
  continuous_toFun := by unfold pair vector body; fun_prop

omit [NormedSpace ℝ B] in
theorem move_zero (h0 : ∀ x, H (0,x) = x) : atTime (move e H) 0 = atTime (shear e) 1 := by
  ext1 p
  change pair e (body e p - H (0,body e p - vector e p)) _ = pair e _ (body e p - (1:ℝ) • vector e p)
  rw [h0,sub_sub_cancel,one_smul]

omit [NormedSpace ℝ E] [NormedSpace ℝ B] in
theorem move_in {X Y : Set E} {t : ℝ} (h : MapsTo (atTime H t) Yᶜ Xᶜ) :
    MapsTo (atTime (move e H) t) (inside e X) (equator e Y) := by
  intro p hp
  apply equator_mem
  intro he
  by_contra hY
  exact h hY ((sub_eq_zero.mp he) ▸ (show body e p ∈ X from hp))

omit [NormedSpace ℝ E] [NormedSpace ℝ B] in
theorem move_side {X Y V : Set E} {R t : ℝ} (hY : MapsTo (atTime H t) Vᶜ Yᶜ)
    (hb : ∀ y ∈ Vᶜ, atTime H t y ∈ X → ‖atTime H t y - y‖ < R) :
    MapsTo (atTime (move e H) t) (sides e R X Y) (equator e V) := by
  intro p hp
  apply equator_mem
  intro he
  have eq : atTime H t (body e p - vector e p) = body e p := (sub_eq_zero.mp he).symm
  by_contra hy
  rcases hp with h|⟨hx,hs⟩
  · exact hY hy (eq.symm ▸ (show body e p ∈ Y from h))
  have hh := hb _ hy (by rw [eq]; exact hx)
  rw [eq,sub_sub_cancel] at hh
  exact hh.not_ge hs


set_option maxHeartbeats 1200000 in
theorem box_shift {n : ℕ} {X Y U V : Set E} {R : ℝ}
    (hx : X ⊆ U) (hy : Y ⊆ V) (hR : 0 < R)
    (H : C(ℝ × E,E)) (h0 : ∀ x, H (0,x) = x)
    (hX : ∀ t ∈ Icc (0:ℝ) 1, MapsTo (atTime H t) Uᶜ Xᶜ)
    (hY : ∀ t ∈ Icc (0:ℝ) 1, MapsTo (atTime H t) Vᶜ Yᶜ)
    (h1 : MapsTo (atTime H 1) Vᶜ Xᶜ)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, ∀ y ∈ Vᶜ, atTime H t y ∈ X → ‖atTime H t y - y‖ < R)
    {p : Chain B (n+1)} (hp : p ∈ onSet (n+1) (inside e X))
    (hdp : boundary n p ∈ onSet n (sides e R X Y)) :
    BoundsRel (equator e U) (equator e V) p := by
  refine ⟨-(prism (shear e) (n+1) p + prism (move e H) (n+1) p), neg_mem (add_mem
    (prism_mem _ (fun t _ => shear_in e hx t) hp)
    (prism_mem _ (fun t ht => move_in e H (hX t ht)) hp)),?_⟩
  have a := prism_identity (shear e) p
  have b := prism_identity (move e H) p
  rw [shear_zero e,push_id] at a
  rw [move_zero e H h0] at b
  rw [map_neg,map_add,eq_sub_iff_add_eq.mpr a,eq_sub_iff_add_eq.mpr b]
  have h := sub_mem (sub_mem (push_mem _ (move_in e H h1) hp)
    (prism_mem _ (fun t _ => shear_side e hy hR t) hdp))
    (prism_mem _ (fun t ht => move_side e H (hY t ht) (hb t ht)) hdp)
  convert h using 1
  abel

end MovingBox

/-- Transfer for a motion of the complementary pair in an arbitrary
finite-dimensional real normed vector space. -/
theorem relative_of_motion [FiniteDimensional ℝ E] {X Y U V : Set E} {R : ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hvu : V ⊆ U) (hx : X ⊆ U) (hy : Y ⊆ V)
    (hr : 0 < R) (H : C(ℝ × E,E)) (h0 : ∀ x, H (0,x) = x)
    (hx' : ∀ t ∈ Icc (0:ℝ) 1, MapsTo (atTime H t) Uᶜ Xᶜ)
    (hy' : ∀ t ∈ Icc (0:ℝ) 1, MapsTo (atTime H t) Vᶜ Yᶜ)
    (h1 : MapsTo (atTime H 1) Vᶜ Xᶜ)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, ∀ y ∈ Vᶜ, atTime H t y ∈ X → ‖atTime H t y - y‖ < R)
    (n : ℕ) {x : Chain E (n+1)} (hc : x ∈ onSet (n+1) X)
    (hd : boundary n x ∈ onSet n Y) : BoundsRel U V x := by
  obtain ⟨B,nb,sb,e,d⟩ := double E
  exact d hU hV hvu hx hy hr
    (fun _ _ hp hd' => MovingBox.box_shift e hx hy hr H h0 hx' hy' h1 hb hp hd') n x hc hd

end
end WildKnot.Integral
