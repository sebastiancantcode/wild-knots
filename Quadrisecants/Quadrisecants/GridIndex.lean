import Quadrisecants.GridValue
import Quadrisecants.GridStable

/-!
# The conserved integer index of a planar diagram

The value on the entire fiber is computed on one rectangle. Preconnectedness
is only used to transport this one integer from a reference fiber.
-/

namespace Quadrisecants
open Set Family Face Filter Trace
open scoped Topology
noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

theorem Trace.LocalIndex.surjective (I : LocalIndex f) : Function.Surjective f := by
  intro y
  by_contra hn
  have e : piece f y univ = piece f y ∅ := by
    ext a
    exact (hn ⟨a,a.property⟩).elim
  have h := I.congr y _ _ IndexValid.univ IndexValid.empty e
  rw [I.total,I.empty] at h
  exact I.nonzero h

namespace Grid.Diagram

variable (D : Diagram f) {y : Y} {V : Set X}

theorem count_stable (h : IndexValid f y V) :
    ∀ᶠ z in 𝓝 y, D.count z V = D.count y V := by
  obtain ⟨n,hn,w,hw⟩ := (D.available h).exists
  have ho := (D.proper.isClosedMap _ (isClosed_frontier (s := V))).isOpen_compl
  have hy : y ∉ f '' frontier V := by
    rintro ⟨a,ha,e⟩
    exact disjoint_left.mp h.2 e ha
  filter_upwards [ho.mem_nhds hy, Marks.near hw D.proper D.proj h, D.value_near hw] with z hz hwz he
  have hv : IndexValid f z V :=
    ⟨h.1,disjoint_left.mpr fun a ha h' => hz ⟨a,h',ha⟩⟩
  rw [D.count_eq hv hn hwz, D.count_eq h hn hw, he]

theorem full (y : Y) : D.count y univ =
    circulation (phaseOf (D.d y)) D.R.l D.R.r (-D.R.t) D.R.t := by
  have hw : D.marked y univ 1 (fun _ _ => 1) := by
    intro i hi j hj a ha hp
    simp [flag]
  rw [D.count_eq IndexValid.univ Nat.one_pos hw]
  simp only [value, pair, Finset.sum_range_one, one_mul, field, Edges.curl, data,
    Nat.zero_add, node_zero, node_last _ _ Nat.one_pos, circulation]

theorem full_turn (y : Y) :
    (D.count y univ : ℝ) * (2 * Real.pi) =
      turn (phaseOf (D.d y)) D.R.l D.R.r (-D.R.t) D.R.t := by
  have hw : D.marked y univ 1 (fun _ _ => 1) := by
    intro i hi j hj a ha hp
    simp [flag]
  have hb := D.horizontal_edge hw (i := 0) Nat.one_pos (j := 0) (.inl rfl)
  have ht := D.horizontal_edge hw (i := 0) Nat.one_pos (j := 1) (.inr (.inl rfl))
  have hl := D.vertical_edge hw (i := 0) (.inl rfl) (j := 0) Nat.one_pos
  have hr := D.vertical_edge hw (i := 1) (.inr (.inl rfl)) (j := 0) Nat.one_pos
  simp only [x,t,Nat.zero_add,node_zero,node_last _ _ Nat.one_pos] at hb ht hl hr
  rw [D.full]
  exact circulation_eq D.R.lr.le (neg_le_self D.R.ht.le) hb ht hl hr

theorem full_nonzero (h : Index (D.d y) D.R) : D.count y univ ≠ 0 := by
  obtain ⟨m,hm,e⟩ := h.wind
  intro he
  have heq := (D.full_turn y).trans e
  rw [he,Int.cast_zero,zero_mul] at heq
  exact (mul_ne_zero (Int.cast_ne_zero.mpr hm) Real.two_pi_pos.ne') heq.symm

theorem constant [PreconnectedSpace Y] (a b : Y) : D.count a univ = D.count b univ := by
  have hc : IsLocallyConstant (fun z => D.count z univ) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr (fun _ => D.count_stable IndexValid.univ)
  exact hc.apply_eq_of_preconnectedSpace a b

def localIndex {m : ℤ} (hm : m ≠ 0) (he : ∀ y, D.count y univ = m) :
    LocalIndex f where
  count := D.count
  m := m
  nonzero := hm
  empty := D.count_empty
  total := he
  congr _ _ _ := D.count_congr
  add _ _ _ := D.count_add
  stable _ _ := D.count_stable

end Grid.Diagram
end
end Quadrisecants
