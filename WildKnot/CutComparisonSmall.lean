module

public import WildKnot.CutComparisonDisk

@[expose] public section

/-!
# Narrow singular chains

In the singular model one can work directly with all simplices of bounded
angular width. Binary subdivision for open covers is enough. Compactness on
the finitely many parametrizing simplices promotes it to arbitrary control
of angular width. The correction at the original boundary preserves a given
width bound and works modulo the side.
-/

open Set Filter Topology

namespace WildKnot.Cut
noncomputable section
variable {Z : Type*} {η : ℝ} {n : ℕ}

def Narrow (η : ℝ) (A : Set (ℝ × Z)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x.1 - y.1 ≤ η

namespace Supported
variable (D : Supported (ℝ × Z))

/-- Finite sums of chains each contained in some angular strip. -/
def fine (n : ℕ) (η : ℝ) : AddSubgroup (D.C n) :=
  ⨆ A : {U : Set (ℝ × Z) // Narrow η U}, D.onSet n A.val

variable {D}

theorem fine_of_support {A : Set (ℝ × Z)} (ha : Narrow η A)
    {x : D.C n} (h : x ∈ D.onSet n A) : x ∈ D.fine n η :=
  AddSubgroup.mem_iSup_of_mem ⟨A,ha⟩ h

theorem fine_induction {G : Type*} [AddCommGroup G]
    (T : D.C n →+ G) (U : AddSubgroup G)
    (map : ∀ (A : Set (ℝ × Z)), Narrow η A → ∀ x ∈ D.onSet n A, T x ∈ U)
    {x : D.C n} (hx : x ∈ D.fine n η) : T x ∈ U := by
  have e : D.fine n η ≤ U.comap T :=
    iSup_le (fun A y hy => map A.val A.property y hy)
  exact e hx

theorem fine_boundary {x : D.C (n+1)} (h : x ∈ D.fine (n+1) η) :
    D.d n x ∈ D.fine n η :=
  fine_induction _ _ (fun A hA y hy => fine_of_support hA (D.boundary n A y hy)) h

namespace Subdivision
variable [TopologicalSpace Z] (P : D.Subdivision)

theorem fine_H {x : D.C n} (h : x ∈ D.fine n η) :
    P.H n x ∈ D.fine (n+1) η :=
  fine_induction _ _ (fun A hA y hy => fine_of_support hA (P.support n A y hy)) h

theorem fine_subdivide {x : D.C (n+1)} (hx : x ∈ D.fine (n+1) η) :
    P.subdivide (n+1) x ∈ D.fine (n+1) η := by
  have h : D.d (n+1) (P.H (n+1) x) + P.H n (D.d n x) ∈ D.fine (n+1) η :=
    add_mem (fine_boundary (P.fine_H hx)) (P.fine_H (fine_boundary hx))
  rw [P.homotopy] at h
  simpa using sub_mem hx h

theorem preserves {A : Set (ℝ × Z)} {x : D.C (n+1)} (hx : x ∈ D.onSet (n+1) A) :
    P.subdivide (n+1) x ∈ D.onSet (n+1) A := by
  have h : D.d (n+1) (P.H (n+1) x) + P.H n (D.d n x) ∈ D.onSet (n+1) A :=
    add_mem (D.boundary _ _ _ (P.support _ _ _ hx)) (P.support _ _ _ (D.boundary _ _ _ hx))
  rw [P.homotopy] at h
  simpa using sub_mem hx h

theorem chain (x : D.C (n+2)) :
    D.d (n+1) (P.subdivide (n+2) x) = P.subdivide (n+1) (D.d (n+1) x) := by
  have h := P.homotopy n (D.d (n+1) x)
  rw [D.sq, map_zero, add_zero, P.correction] at h
  exact sub_right_inj.mp h

theorem iterate_fine {x : D.C (n+1)} (hx : x ∈ D.fine (n+1) η) (k : ℕ) :
    (P.subdivide (n+1))^[k] x ∈ D.fine (n+1) η := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact P.fine_subdivide ih

def Good (η : ℝ) (n : ℕ) (V : Set (ℝ × Z)) : Prop :=
  ∀ x ∈ D.onSet (n+1) V, ∃ k : ℕ, (P.subdivide (n+1))^[k] x ∈ D.fine (n+1) η

theorem good_narrow {V : Set (ℝ × Z)} (hV : Narrow η V) : P.Good η n V :=
  fun _ h => ⟨0,fine_of_support hV h⟩

theorem good_union {V W : Set (ℝ × Z)} (hv : IsOpen V) (hw : IsOpen W)
    (hV : P.Good η n V) (hW : P.Good η n W) : P.Good η n (V ∪ W) := by
  intro x hx
  obtain ⟨k,hk⟩ := P.shrink (n+1) V W hv hw _ hx
  obtain ⟨v,vV,w,wW,he⟩ := AddSubgroup.mem_sup.mp hk
  obtain ⟨i,hi⟩ := hV v vV
  obtain ⟨j,hj⟩ := hW w wW
  refine ⟨(i+j)+k,?_⟩
  rw [Function.iterate_add_apply,← he,iterate_map_add]
  apply add_mem
  · rw [add_comm i j,Function.iterate_add_apply]
    exact P.iterate_fine hi j
  · rw [Function.iterate_add_apply]
    exact P.iterate_fine hj i

theorem fine_finite_cover {I : Type*} (V : I → Set (ℝ × Z))
    (hv : ∀ i, IsOpen (V i)) (hw : ∀ i, Narrow η (V i)) {s : Finset I}
    (hs : s.Nonempty) : P.Good η n (⋃ i ∈ s, V i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert i s _ ih =>
    rw [Finset.set_biUnion_insert]
    rcases s.eq_empty_or_nonempty with h | h
    · simpa [h] using (P.good_narrow (n := n) (hw i))
    · exact P.good_union (hv i) (isOpen_biUnion fun j _ => hv j) (P.good_narrow (hw i)) (ih h)

/-- If the relative boundary is already fine, correct a subdivision on that
boundary. No bound on the required number of subdivisions is used. -/
theorem relative_fine {A T : Set (ℝ × Z)}
    (k : ℕ) (x : D.C (n+1)) (y : D.C (n+2))
    (hx : x ∈ D.onSet (n+1) A) (hf : x ∈ D.fine (n+1) η)
    (hy : y ∈ D.onSet (n+2) A)
    (hz : x - D.d (n+1) y ∈ D.onSet (n+1) T)
    (hk : (P.subdivide (n+2))^[k] y ∈ D.fine (n+2) η) :
    ∃ z ∈ D.onSet (n+2) A, z ∈ D.fine (n+2) η ∧ x - D.d (n+1) z ∈ D.onSet (n+1) T := by
  induction k generalizing x y with
  | zero => exact ⟨y,hy,hk,hz⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hk
    have hs := P.preserves hz
    rw [map_sub,← P.chain] at hs
    obtain ⟨z,hz',hsmall,he⟩ := ih _ _ (P.preserves hx) (P.fine_subdivide hf)
      (P.preserves hy) hs hk
    have hd := D.boundary _ _ _ hz
    rw [map_sub,D.sq,sub_zero] at hd
    refine ⟨P.H _ x + z, add_mem (P.support _ _ _ hx) hz',
      add_mem (P.fine_H hf) hsmall, ?_⟩
    have eq := P.homotopy n x
    rw [map_add, show x - (D.d (n+1) (P.H (n+1) x) + D.d (n+1) z) =
        P.H n (D.d n x) + (P.subdivide (n+1) x - D.d (n+1) z) by
          rw [eq_sub_of_add_eq eq]
          abel]
    exact add_mem (P.support _ _ _ hd) he

end Subdivision
end Supported

open Singular Standard NNReal

/-- The ordinary barycentric simplex as a compact subset of the orthant. -/
def slice (n : ℕ) : Set (Orthant n) := {u | ∑ i, u i = 1}

theorem compact_slice (n : ℕ) : IsCompact (slice n) := by
  apply (isCompact_Icc (a := (0 : Orthant n)) (b := 1)).of_isClosed_subset
  · exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  intro u hu
  refine ⟨fun _ => zero_le,fun i => ?_⟩
  exact (Finset.single_le_sum (f := u) (fun _ _ => zero_le) (Finset.mem_univ i)).trans
    (le_of_eq hu)

/-- The heights occurring in a finite singular chain are compact. -/
def heights (x : Chain (ℝ × ℂ) n) : Set ℝ :=
  ⋃ σ ∈ x.support, (Prod.fst ∘ σ.val) '' slice n

theorem compact_heights (x : Chain (ℝ × ℂ) n) : IsCompact (heights x) :=
  x.support.finite_toSet.isCompact_biUnion fun σ _ =>
    (compact_slice n).image (continuous_fst.comp σ.cont)

/-- Binary subdivision plus compactness gives arbitrary angular control. -/
theorem refine_angular (P : diskChains.Subdivision) (hη : 0 < η)
    {A : Set (ℝ × Disk)} {x : diskChains.C (n+1)}
    (hx : x ∈ diskChains.onSet (n+1) A) :
    ∃ k : ℕ, (P.subdivide (n+1))^[k] x ∈ diskChains.fine (n+1) η := by
  classical
  let V (t : ℝ) := Ioo (t-η/2) (t+η/2)
  have hv : ∀ t, IsOpen (V t) := fun _ => isOpen_Ioo
  obtain ⟨s,hs⟩ := (compact_heights x).elim_finite_subcover V hv
    (fun t _ => mem_iUnion.mpr ⟨t,show t-η/2 < t ∧ t < t+η/2 by constructor <;> linarith⟩)
  let W (t : ℝ) : Set (ℝ × Disk) := Prod.fst ⁻¹' V t
  have hw (t) : Narrow η (W t) := by
    intro p (hp : p.1 ∈ Ioo (t-η/2) (t+η/2)) q (hq : q.1 ∈ Ioo (t-η/2) (t+η/2))
    linarith [hp.2,hq.1]
  apply P.fine_finite_cover W (fun t => (hv t).preimage continuous_fst) hw (Finset.insert_nonempty 0 s) x
  change x ∈ onSet _ (diskIncl '' A) at hx
  intro σ hσ u hu
  obtain ⟨p,_,hp⟩ := hx σ hσ u hu
  refine ⟨p, ?_,hp⟩
  have hm : p.1 ∈ heights x := by
    apply mem_iUnion₂.mpr
    exact ⟨σ,hσ,u,hu,congrArg Prod.fst hp.symm⟩
  obtain ⟨t,ht,hv'⟩ := mem_iUnion₂.mp (hs hm)
  exact mem_iUnion₂.mpr ⟨t,Finset.mem_insert_of_mem ht,hv'⟩

/-- The relative geometric cut gives an ordinary singular filling whose every
simplex still satisfies the original angular width bound. -/
theorem narrow_fill (P : diskChains.Subdivision) {L : Line Disk η}
    (single : SingleLine L n) (b : ℝ)
    {x : diskChains.C (n+1)}
    (hx : x ∈ diskChains.onSet (n+1) (L.complement (b+2*η)))
    (hf : x ∈ diskChains.fine (n+1) η)
    (hz : diskChains.d n x ∈ diskChains.onSet n (side rim (b+2*η))) :
    ∃ y ∈ diskChains.onSet (n+2) (L.complement b), y ∈ diskChains.fine (n+2) η ∧
      x - diskChains.d (n+1) y ∈ diskChains.onSet (n+1) (side rim b) := by
  have h := L.relative_cut b P n inter_subset_left (side_mono rim (show b ≤ b+2*η by linarith [L.positive]))
    (upper_acyclic _ _) (upper_acyclic _ _) (single b)
  obtain ⟨y,hy,he⟩ := h x hx hz
  obtain ⟨k,hk⟩ := refine_angular P L.positive hy
  have hsub : L.complement (b+2*η) ⊆ L.complement b :=
    fun _ h => ⟨(L.avoid b h.1).1,h.2⟩
  exact P.relative_fine k x y (diskChains.mono _ hsub hx) hf hy he hk

end
end WildKnot.Cut
