module

public import Product.Integral.Suspension
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
# Relative suspension through an arbitrary number of real coordinates

A box is built one interval at a time.  Its interior carries the suspended
cycle.  An equatorial filling there desuspends to a filling downstairs.
We keep a homeomorphism to coordinates (normal, base) so that this
construction is independent of the parenthesization of the products.
-/

namespace WildKnot.Integral
open Set
open WildKnot.Singular (susp ends)
noncomputable section

variable {E A B : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

variable (e : B ≃ₜ A × E)

def inside (X : Set E) : Set B := {p | (e p).2 ∈ X}

def sides (R : ℝ) (X Y : Set E) : Set B :=
  {p | (e p).2 ∈ Y ∨ ((e p).2 ∈ X ∧ R ≤ ‖(e p).1‖)}

def equator (U : Set E) : Set B := {p | (e p).1 ≠ 0 ∨ (e p).2 ∈ U}

omit [NormedSpace ℝ A] [NormedSpace ℝ B] [NormedSpace ℝ E] in
theorem equator_open {U : Set E} (hu : IsOpen U) : IsOpen (equator e U) :=
  (isOpen_ne_fun e.continuous.fst continuous_const).union (hu.preimage e.continuous.snd)

omit [NormedSpace ℝ A] [NormedSpace ℝ B] [NormedSpace ℝ E] in
theorem equator_mono {U V : Set E} (h : V ⊆ U) : equator e V ⊆ equator e U :=
  fun _ hp => Or.imp_right (@h _) hp

omit [NormedSpace ℝ A] [NormedSpace ℝ B] [NormedSpace ℝ E] in
theorem inside_equator {X U : Set E} (h : X ⊆ U) : inside e X ⊆ equator e U :=
  fun _ hp => Or.inr (h hp)

omit [NormedSpace ℝ A] [NormedSpace ℝ B] [NormedSpace ℝ E] in
theorem sides_equator {X Y V : Set E} {R : ℝ} (h : Y ⊆ V) (hr : 0 < R) :
    sides e R X Y ⊆ equator e V := by
  rintro p (hp|⟨_,hp⟩)
  · exact Or.inr (h hp)
  exact Or.inl (norm_pos_iff.mp (hr.trans_le hp))

def extend : (ℝ × B) ≃ₜ (ℝ × A) × E :=
  ((Homeomorph.refl ℝ).prodCongr e).trans (Homeomorph.prodAssoc ℝ A E).symm

omit [NormedSpace ℝ A] [NormedSpace ℝ B] [NormedSpace ℝ E] in
theorem equator_extend (U : Set E) :
    equator (extend e) U = susp (equator e U) := by
  ext p
  change ((p.1, (e p.2).1) ≠ (0,0) ∨ (e p.2).2 ∈ U) ↔
    p.1 ≠ 0 ∨ (e p.2).1 ≠ 0 ∨ (e p.2).2 ∈ U
  simp only [ne_eq, Prod.mk.injEq]
  tauto

omit [NormedSpace ℝ A] [NormedSpace ℝ B] [NormedSpace ℝ E] in
theorem ends_sides {X Y : Set E} {R : ℝ} :
    ends R (inside e X) (sides e R X Y) ⊆ sides (extend e) R X Y := by
  intro p hp
  change (e p.2).2 ∈ Y ∨ ((e p.2).2 ∈ X ∧ R ≤ ‖(p.1,(e p.2).1)‖)
  rw [Prod.norm_def,Real.norm_eq_abs]
  rcases hp with (hy | ⟨hx,h⟩) | ⟨hx,h⟩
  · exact Or.inl hy
  · exact Or.inr ⟨hx, le_max_of_le_right h⟩
  · exact Or.inr ⟨hx, le_max_of_le_left h⟩

/-- Desuspension implication for all open receiving pairs, at every radius. -/
def Desuspends : Prop :=
  ∀ {X Y U V : Set E} {R : ℝ},
  IsOpen U → IsOpen V → V ⊆ U → X ⊆ U → Y ⊆ V → 0 < R →
  (∀ n : ℕ, ∀ x : Chain B (n+1), x ∈ onSet (n+1) (inside e X) →
    boundary n x ∈ onSet n (sides e R X Y) → BoundsRel (equator e U) (equator e V) x) →
  ∀ n : ℕ, ∀ x : Chain E (n+1), x ∈ onSet (n+1) X →
    boundary n x ∈ onSet n Y → BoundsRel U V x

omit [NormedSpace ℝ A] in
theorem Desuspends.step (d : Desuspends e) : Desuspends (extend e) := by
  intro X Y U V R hU hV hvu hx hy hr filler
  refine d hU hV hvu hx hy hr ?_
  intro n x hc hd
  have hs := filler (n+1) (suspend R _ x) (suspend_mem R hc)
    (onSet_mono (ends_sides e) (boundary_suspend R hc hd))
  rw [equator_extend,equator_extend] at hs
  exact desuspend (equator_open e hU) (equator_open e hV) (equator_mono e hvu) hr
    (onSet_mono (inside_equator e hx) hc) (onSet_mono (sides_equator e hy hr) hd) hs

theorem base : Desuspends (Homeomorph.uniqueProd (Fin 0 → ℝ) E).symm := by
  intro X Y U V R hU hV hvu hx hy hr filler n x hc hd
  have h (Z : Set E) : equator (Homeomorph.uniqueProd (Fin 0 → ℝ) E).symm Z = Z := by
    ext p
    let a := ((Homeomorph.uniqueProd (Fin 0 → ℝ) E).symm p).1
    change (a ≠ 0 ∨ p ∈ Z) ↔ p ∈ Z
    simp [Subsingleton.elim a 0]
  have hf := filler n x hc (onSet_mono (fun _ h => Or.inl h) hd)
  rwa [h U,h V] at hf

/-- There is a choice of coordinates supporting desuspension for any
finite number of normal directions. -/
theorem exists_desuspends (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (d : ℕ) :
    ∃ (A : Type) (_ : NormedAddCommGroup A) (_ : NormedSpace ℝ A)
      (_ : FiniteDimensional ℝ A) (B : Type) (_ : NormedAddCommGroup B)
      (_ : NormedSpace ℝ B) (e : B ≃ₜ A × E), Module.finrank ℝ A = d ∧ Desuspends e := by
  induction d with
  | zero =>
    refine ⟨Fin 0 → ℝ,inferInstance,inferInstance,inferInstance,E,inferInstance,inferInstance,
      (Homeomorph.uniqueProd (Fin 0 → ℝ) E).symm,?_,base⟩
    exact Module.finrank_zero_of_subsingleton
  | succ d ih =>
    obtain ⟨A,na,sa,fd,B,nb,sb,e,dim,h⟩ := ih
    refine ⟨ℝ × A,inferInstance,inferInstance,inferInstance,ℝ × B,inferInstance,inferInstance,
      extend e,?_,Desuspends.step e h⟩
    rw [Module.finrank_prod,Module.finrank_self,dim,Nat.add_comm]

/-- Desuspension is independent of continuous linear coordinates on the
suspending variables. Increase the side length to absorb distortion. -/
theorem Desuspends.change (d : Desuspends e) (f : A ≃L[ℝ] E) :
    Desuspends (e.trans (f.toHomeomorph.prodCongr (Homeomorph.refl E))) := by
  let e' := e.trans (f.toHomeomorph.prodCongr (Homeomorph.refl E))
  intro X Y U V R hU hV hvu hx hy hr filler
  let C := ‖f.symm.toContinuousLinearMap‖
  have hC : 0 ≤ C := norm_nonneg _
  let D := C * R + 1
  have hD : 0 < D := add_pos_of_nonneg_of_pos (mul_nonneg hC hr.le) one_pos
  have sides_sub : sides e D X Y ⊆ sides e' R X Y := by
    rintro p (h|⟨hp,ha⟩)
    · exact Or.inl h
    refine Or.inr ⟨hp,?_⟩
    change R ≤ ‖f (e p).1‖
    by_contra! h
    have key := f.symm.toContinuousLinearMap.le_opNorm (f (e p).1)
    change ‖f.symm (f (e p).1)‖ ≤ C * ‖f (e p).1‖ at key
    rw [f.symm_apply_apply] at key
    have bad : C * R + 1 ≤ C * R := ha.trans (key.trans (mul_le_mul_of_nonneg_left h.le hC))
    exact (lt_add_one _).not_ge bad
  have eq (Z : Set E) : equator e' Z = equator e Z := by
    ext p
    change (f (e p).1 ≠ 0 ∨ (e p).2 ∈ Z) ↔ (e p).1 ≠ 0 ∨ (e p).2 ∈ Z
    simp
  refine d hU hV hvu hx hy hD ?_
  intro n x hc hd
  have hv : BoundsRel (equator e' U) (equator e' V) x :=
    filler n x hc (onSet_mono sides_sub hd)
  rwa [eq U, eq V] at hv

theorem double (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : NormedSpace ℝ B)
      (e : B ≃ₜ E × E), Desuspends e := by
  obtain ⟨A,na,sa,fd,B,nb,sb,e,dim,d⟩ := exists_desuspends E (Module.finrank ℝ E)
  exact ⟨B,nb,sb,_, Desuspends.change e d (ContinuousLinearEquiv.ofFinrankEq dim)⟩

end
end WildKnot.Integral
