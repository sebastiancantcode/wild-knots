module

public import WildKnot.SingularSuspension
public import WildKnot.BoxTransfer

@[expose] public section

/-!
# Transfer from a motion of the closed complements

Suspend a relative cycle three times. Its support and boundary are now
suited to the diagonal shear in `box_transfer`. Desuspend the resulting
relative filling. The argument requires no duality or triangulation theorem.
-/

namespace WildKnot.Singular
noncomputable section
open Set

variable {E : Type} {n : ℕ}
  {X Y : Set E} {R : ℝ}

theorem ends_susp (hR : 0 < R) : ends R X Y ⊆ susp Y := by
  rintro p (h|⟨_,h⟩)
  · exact Or.inr h
  exact Or.inl (abs_pos.mp (hR.trans_le h))

theorem full_susp (X : Set E) : full X ⊆ susp X := fun _ h => Or.inr h

theorem ends_cube : ends R (full (full X)) (ends R (full X) (ends R X Y)) ⊆ boxSide R X Y := by
  rintro p (((h|⟨h,h'⟩)|⟨h,h'⟩)|⟨h,h'⟩)
  · exact Or.inl h
  · exact Or.inr ⟨h,Or.inr (Or.inr h')⟩
  · exact Or.inr ⟨h,Or.inr (Or.inl h')⟩
  · exact Or.inr ⟨h,Or.inl h'⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

def cube (R : ℝ) (x : Chain E (n+1)) : Chain (Box E) (n+4) :=
  suspend R (n+3) (suspend R (n+2) (suspend R (n+1) x))

theorem cube_mem {x : Chain E (n+1)} (hx : x ∈ onSet (n+1) X) :
    cube R x ∈ onSet (n+4) (inBox X) := by
  have h := suspend_mem R (suspend_mem R (suspend_mem R hx))
  exact h

theorem boundary_cube {x : Chain E (n+1)} (hx : x ∈ onSet (n+1) X)
    (hdx : boundary n x ∈ onSet n Y) :
    boundary (n+3) (cube R x) ∈ onSet (n+3) (boxSide R X Y) := by
  have hu := suspend_mem R hx
  have hv := suspend_mem R hu
  have h := boundary_suspend R hv (boundary_suspend R hu (boundary_suspend R hx hdx))
  exact onSet_mono ends_cube h

theorem desuspend_cube (hX : IsOpen X) (hY : IsOpen Y) (hyx : Y ⊆ X) (hr : 0 < R)
    {x : Chain E (n+1)} (hx : x ∈ onSet (n+1) X) (hdx : boundary n x ∈ onSet n Y)
    (h : BoundsRel (susp (susp (susp X))) (susp (susp (susp Y))) (cube R x)) :
    BoundsRel X Y x := by
  have hx' := onSet_mono (full_susp X) (suspend_mem R hx)
  have hd' := onSet_mono (ends_susp hr) (boundary_suspend R hx hdx)
  have hx'' := onSet_mono (full_susp (susp X)) (suspend_mem R hx')
  have hd'' := onSet_mono (ends_susp hr) (boundary_suspend R hx' hd')
  have h'' := desuspend (susp_open (susp_open hX)) (susp_open (susp_open hY))
    (susp_mono (susp_mono hyx)) hr hx'' hd'' h
  have h' := desuspend (susp_open hX) (susp_open hY) (susp_mono hyx) hr hx' hd' h''
  exact desuspend hX hY hyx hr hx hdx h'

/-- A motion carrying the complement of Y onto the complement of X,
preserving both closed sets and uniformly bounded where it matters,
forces the relative homology of the open pair to vanish. -/
theorem relative_of_motion {X Y : Set (ℝ × ℂ)} (hX : IsOpen X) (hY : IsOpen Y)
    (hyx : Y ⊆ X) (hr : 0 < R) (H : C(ℝ × (ℝ × ℂ), ℝ × ℂ))
    (h0 : ∀ x, H (0,x) = x)
    (hx' : ∀ t ∈ Icc (0:ℝ) 1, MapsTo (atTime H t) Xᶜ Xᶜ)
    (hy' : ∀ t ∈ Icc (0:ℝ) 1, MapsTo (atTime H t) Yᶜ Yᶜ)
    (h1 : MapsTo (atTime H 1) Yᶜ Xᶜ)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, ∀ y ∈ Yᶜ, atTime H t y ∈ X → ‖atTime H t y - y‖ < R)
    (n : ℕ) : RelativeVanish n X Y := by
  intro x hx hdx
  have h := box_transfer hr H h0 hx' hy' h1 hb (cube_mem hx) (boundary_cube hx hdx)
  exact desuspend_cube hX hY hyx hr hx hdx h

end
end WildKnot.Singular
