module

public import WildKnot.SingularCut

@[expose] public section

/-!
# Singular suspension and desuspension

Sweep an open relative cycle from the equator to each end of a closed
interval. The two sweeps agree on the equator. A relative filling of their
difference can be cut along the two open half-spaces and projected back,
giving a relative filling of the original cycle.
-/

namespace WildKnot.Singular
noncomputable section
open Set

variable {E : Type} {n : ℕ}

def full (X : Set E) : Set (ℝ × E) := Prod.snd ⁻¹' X

def ends (R : ℝ) (X Y : Set E) : Set (ℝ × E) :=
  {p | p.2 ∈ Y ∨ (p.2 ∈ X ∧ R ≤ |p.1|)}

def above (X : Set E) : Set (ℝ × E) := {p | 0 < p.1 ∨ p.2 ∈ X}
def below (X : Set E) : Set (ℝ × E) := {p | p.1 < 0 ∨ p.2 ∈ X}

variable {X Y : Set E} {R : ℝ}

theorem above_open [TopologicalSpace E] (hX : IsOpen X) : IsOpen (above X) :=
  (isOpen_lt continuous_const continuous_fst).union (hX.preimage continuous_snd)
theorem below_open [TopologicalSpace E] (hX : IsOpen X) : IsOpen (below X) :=
  (isOpen_lt continuous_fst continuous_const).union (hX.preimage continuous_snd)

theorem above_union_below (X : Set E) : above X ∪ below X = susp X := by
  ext x
  constructor
  · rintro ((h|h)|(h|h))
    · exact Or.inl h.ne'
    · exact Or.inr h
    · exact Or.inl h.ne
    · exact Or.inr h
  · rintro (h|h)
    · exact h.lt_or_gt.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inl (Or.inl h))
    exact Or.inl (Or.inr h)

theorem above_inter_below (X : Set E) : above X ∩ below X = full X := by
  ext x
  constructor
  · rintro ⟨h|h,h'|h'⟩
    · exact (h.not_gt h').elim
    · exact h'
    · exact h
    · exact h
  · intro h
    exact ⟨Or.inr h,Or.inr h⟩

theorem susp_open [TopologicalSpace E] (hX : IsOpen X) : IsOpen (susp X) := by
  rw [← above_union_below]
  exact (above_open hX).union (below_open hX)

theorem susp_mono (hYX : Y ⊆ X) : susp Y ⊆ susp X :=
  fun _ h => Or.imp_right (@hYX _) h

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

def level (R : ℝ) : C(E, ℝ × E) := ⟨fun x => (R,x),continuous_const.prodMk continuous_id⟩

def project : C(ℝ × E,E) := ⟨Prod.snd, continuous_snd⟩

def sweep (R : ℝ) : C(ℝ × E,ℝ × E) :=
  ⟨fun p => (p.1 * R,p.2),(continuous_fst.mul continuous_const).prodMk continuous_snd⟩

def half (R : ℝ) (n : ℕ) : Chain E n →ₗ[ℚ] Chain (ℝ × E) (n+1) :=
  -prism (sweep R) n

def suspend (R : ℝ) (n : ℕ) : Chain E n →ₗ[ℚ] Chain (ℝ × E) (n+1) :=
  half R n - half (-R) n

theorem push_project_level (x : Chain E n) :
    push project n (push (level R) n x) = x := by
  have he (σ : Simplex E n) : mapSimplex project (mapSimplex (level R) σ) = σ := by
    apply ordinary.injective
    rw [mapSimplex,mapSimplex,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    rfl
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | single σ q =>
    rw [← Finsupp.smul_single_one,map_smul,map_smul]
    change q • push _ _ (push _ _ (gen σ)) = q • gen σ
    rw [push_gen,push_gen,he]

omit [NormedSpace ℝ E] in
theorem project_maps (X : Set E) : MapsTo project (full X) X := by
  intro p hp
  change p.2 ∈ X
  exact hp

omit [NormedSpace ℝ E] in
theorem sweep_maps (X : Set E) (R t : ℝ) :
    MapsTo (atTime (sweep R) t) X (full X) := by
  intro p hp
  change p ∈ X
  exact hp

theorem project_bounds {x : Chain E (n+1)}
    (h : BoundsRel (full X) (full Y) (push (level R) (n+1) x)) :
    BoundsRel X Y x := by
  obtain ⟨p,hp,he⟩ := h
  have hs := push_mem project (project_maps Y) he
  rw [map_sub,push_project_level,← push_boundary] at hs
  have ht := push_mem project (project_maps X) hp
  exact ⟨_,ht,hs⟩

theorem half_identity (R : ℝ) (x : Chain E (n+1)) :
    push (level 0) (n+1) x - boundary (n+1) (half R (n+1) x) =
      push (level R) (n+1) x + half R n (boundary n x) := by
  have he := prism_identity (sweep R) x
  have h1 : atTime (sweep R) 1 = (level R : C(E, ℝ × E)) := by
    ext x <;> simp [sweep,atTime,level]
  have h0 : atTime (sweep R) 0 = (level 0 : C(E, ℝ × E)) := by
    ext x <;> simp [sweep,atTime,level]
  rw [h1,h0] at he
  rw [half,half,LinearMap.neg_apply,LinearMap.neg_apply,map_neg,eq_sub_iff_add_eq.mpr he]
  abel

theorem half_mem (R : ℝ) {x : Chain E n} (hx : x ∈ onSet n X) :
    half R n x ∈ onSet (n+1) (full X) :=
  by
    rw [half,LinearMap.neg_apply]
    have hm := prism_mem (sweep R) (fun t _ => sweep_maps X R t) hx
    exact neg_mem hm

theorem suspend_mem (R : ℝ) {x : Chain E n} (hx : x ∈ onSet n X) :
    suspend R n x ∈ onSet (n+1) (full X) :=
  sub_mem (half_mem _ hx) (half_mem _ hx)

theorem boundary_suspend (R : ℝ) {x : Chain E (n+1)} (hx : x ∈ onSet (n+1) X)
    (hdx : boundary n x ∈ onSet n Y) :
    boundary (n+1) (suspend R (n+1) x) ∈ onSet (n+1) (ends R X Y) := by
  have he : boundary (n+1) (suspend R (n+1) x) =
      (push (level (-R)) (n+1) x + half (-R) n (boundary n x)) -
      (push (level R) (n+1) x + half R n (boundary n x)) := by
    rw [← half_identity,← half_identity,suspend,LinearMap.sub_apply,map_sub]
    abel
  have hy : full Y ⊆ ends R X Y := fun _ h => Or.inl h
  have hp (r : ℝ) (h : R ≤ |r|) : MapsTo (level r) X (ends R X Y) :=
    fun _ hz => Or.inr ⟨hz,h⟩
  rw [he]
  exact sub_mem (add_mem (push_mem _ (hp (-R) (by rw [abs_neg];exact le_abs_self _)) hx)
    (onSet_mono hy (half_mem _ hdx))) (add_mem (push_mem _ (hp _ (le_abs_self R)) hx)
    (onSet_mono hy (half_mem _ hdx)))

/-- Injectivity of suspension on relative singular homology of open sets. -/
theorem desuspend (hX : IsOpen X) (hY : IsOpen Y) (hyx : Y ⊆ X) (hr : 0 < R)
    {x : Chain E (n+1)} (hx : x ∈ onSet (n+1) X) (hdx : boundary n x ∈ onSet n Y)
    (h : BoundsRel (susp X) (susp Y) (suspend R (n+1) x)) :
    BoundsRel X Y x := by
  have hu : push (level 0) (n+1) x - boundary (n+1) (half R (n+1) x)
      ∈ onSet (n+1) (above Y) := by
    rw [half_identity]
    exact add_mem (push_mem _ (fun _ _ => Or.inl hr) hx)
      (onSet_mono (fun _ h => Or.inr h) (half_mem _ hdx))
  have hv : push (level 0) (n+1) x - boundary (n+1) (half (-R) (n+1) x)
      ∈ onSet (n+1) (below Y) := by
    rw [half_identity]
    exact add_mem (push_mem _ (fun _ _ => Or.inl (neg_neg_of_pos hr)) hx)
      (onSet_mono (fun _ h => Or.inr h) (half_mem _ hdx))
  rw [← above_union_below,← above_union_below] at h
  have he := cut_filling (above_open hX) (below_open hX) (above_open hY) (below_open hY)
    (fun _ h => Or.imp_right (@hyx _) h) (fun _ h => Or.imp_right (@hyx _) h)
    (onSet_mono (fun _ h => Or.inr h) (half_mem R hx))
    (onSet_mono (fun _ h => Or.inr h) (half_mem (-R) hx)) hu hv h
  rw [above_inter_below,above_inter_below] at he
  exact project_bounds he

end
end WildKnot.Singular
