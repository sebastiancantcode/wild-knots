import Quadrisecants.GridSpace
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.LocallyConstant.Basic

/-! A value on cubes that agrees across every face through a point
is independent of the incident cube, even at edges and vertices.
The same value therefore persists throughout a neighborhood. -/
namespace Quadrisecants.LiftedSplit.Grid
open Set Metric Filter Topology Axis
noncomputable section

variable {n : ℕ} {x : Space} {p q : Cube}

theorem cells_inside {K U : Set Space} (hk : IsCompact K) (ou : IsOpen U) (sub : K ⊆ U) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p, (cell n p ∩ K).Nonempty → cell n p ⊆ U := by
  obtain ⟨N,hN⟩ := cell_fine hk ou isOpen_empty (sub.trans subset_union_left)
  refine ⟨N,fun n hn p hp => (hN n hn p hp).resolve_right ?_⟩
  obtain ⟨x,hx,_⟩ := hp
  exact fun h => h hx

theorem incident_step (hp : x ∈ cell n p) (hq : x ∈ cell n q) (i : Fin 3) :
    coord p i = coord q i ∨ coord p i - 1 = coord q i ∨ coord q i - 1 = coord p i := by
  obtain ⟨a,b⟩ := mem_cell.mp hp i
  obtain ⟨c,d⟩ := mem_cell.mp hq i
  have up : coord p i ≤ coord q i + 1 := by exact_mod_cast a.trans d
  have dn : coord q i ≤ coord p i + 1 := by exact_mod_cast c.trans b
  omega

theorem incident_splice (hp : x ∈ cell n p) (hq : x ∈ cell n q) :
    x ∈ cell n (q.1,p.2.1,p.2.2) ∧ x ∈ cell n (q.1,q.2.1,p.2.2) := by
  constructor
  · apply mem_cell.mpr
    intro i
    fin_cases i
    · exact mem_cell.mp hq 0
    · exact mem_cell.mp hp 1
    · exact mem_cell.mp hp 2
  · apply mem_cell.mpr
    intro i
    fin_cases i
    · exact mem_cell.mp hq 0
    · exact mem_cell.mp hq 1
    · exact mem_cell.mp hp 2

variable {M : Type*} {v : Cube → M}

theorem incident_eq (h : ∀ f : Face, x ∈ cell n f.2 ∩ cell n (below f) →
    v f.2 = v (below f)) (hp : x ∈ cell n p) (hq : x ∈ cell n q) : v p = v q := by
  obtain ⟨a,b,c⟩ := p
  obtain ⟨i,j,k⟩ := q
  obtain ⟨h₁,h₂⟩ := incident_splice hp hq
  change x ∈ cell n (i,b,c) at h₁
  change x ∈ cell n (i,j,c) at h₂
  calc
    v (a,b,c) = v (i,b,c) := by
      have e : a = i ∨ a - 1 = i ∨ i - 1 = a := incident_step hp hq 0
      rcases e with rfl|rfl|rfl
      · rfl
      · exact h (Axis.x,a,b,c) ⟨hp,h₁⟩
      · exact (h (Axis.x,i,b,c) ⟨h₁,hp⟩).symm
    _ = v (i,j,c) := by
      have e : b = j ∨ b - 1 = j ∨ j - 1 = b := incident_step hp hq 1
      rcases e with rfl|rfl|rfl
      · rfl
      · exact h (Axis.y,i,b,c) ⟨h₁,h₂⟩
      · exact (h (Axis.y,i,j,c) ⟨h₂,h₁⟩).symm
    _ = v (i,j,k) := by
      have e : c = k ∨ c - 1 = k ∨ k - 1 = c := incident_step hp hq 2
      rcases e with rfl|rfl|rfl
      · rfl
      · exact h (Axis.z,i,j,c) ⟨h₂,hq⟩
      · exact (h (Axis.z,i,j,k) ⟨hq,h₂⟩).symm

theorem eventually_incident (n : ℕ) (x : Space) :
    ∀ᶠ y in 𝓝 x, ∀ p, y ∈ cell n p → x ∈ cell n p := by
  let T := {p : Cube | (cell n p ∩ closedBall x 1).Nonempty} ∩ {p | x ∉ cell n p}
  have ft : T.Finite := (cells_finite (isCompact_closedBall x 1) n).subset inter_subset_left
  have op := (ft.isClosed_biUnion (fun p _ => (cell_compact n p).isClosed)).isOpen_compl
  have hx : x ∈ (⋃ p ∈ T, cell n p)ᶜ := by
    intro h
    obtain ⟨p,hp,hx⟩ := mem_iUnion₂.mp h
    exact hp.2 hx
  filter_upwards [op.mem_nhds hx,ball_mem_nhds x zero_lt_one] with y hy hd
  intro p hp
  by_contra hn
  exact hy (mem_iUnion₂.mpr ⟨p,⟨⟨y,hp,ball_subset_closedBall hd⟩,hn⟩,hp⟩)

theorem compact_cell_cover {K U : Set Space} (hk : IsCompact K) (ou : IsOpen U)
    (sub : K ⊆ U) : ∃ N : ℕ, ∀ n ≥ N, ∃ F : Finset Cube,
      K ⊆ interior (⋃ p ∈ F, cell n p) ∧ ⋃ p ∈ F, cell n p ⊆ U := by
  classical
  obtain ⟨N,hN⟩ := cells_inside hk ou sub
  refine ⟨N,fun n hn => ⟨(cells_finite hk n).toFinset,?_,?_⟩⟩
  · intro x hx
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [eventually_incident n x] with y hy
    have h := mem_locate n y
    exact mem_iUnion₂.mpr ⟨_,(cells_finite hk n).mem_toFinset.mpr ⟨x,hy _ h,hx⟩,h⟩
  · exact iUnion₂_subset fun p hp => hN n hn p ((cells_finite hk n).mem_toFinset.mp hp)

theorem eventually_eq_cube (h : ∀ f : Face, x ∈ cell n f.2 ∩ cell n (below f) →
    v f.2 = v (below f)) (hp : x ∈ cell n p) :
    ∀ᶠ y in 𝓝 x, v (locate n y) = v p := by
  filter_upwards [eventually_incident n x] with y hy
  exact incident_eq h (hy _ (mem_locate n y)) hp

theorem locally_constant_cubes {K : Set Space}
    (h : ∀ f : Face, (K ∩ (cell n f.2 ∩ cell n (below f))).Nonempty →
      v f.2 = v (below f)) : IsLocallyConstant (fun x : K => v (locate n x)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  exact (continuous_subtype_val.tendsto x).eventually
    (eventually_eq_cube (fun f hx => h f ⟨x,x.property,hx⟩) (mem_locate n x))

theorem cubes_eq_of_preconnected {K : Set Space}
    (h : ∀ f : Face, (K ∩ (cell n f.2 ∩ cell n (below f))).Nonempty →
      v f.2 = v (below f)) (pc : IsPreconnected K)
    (hp : (cell n p ∩ K).Nonempty) (hq : (cell n q ∩ K).Nonempty) : v p = v q := by
  obtain ⟨x,hxp,hx⟩ := hp
  obtain ⟨y,hyq,hy⟩ := hq
  let _ := isPreconnected_iff_preconnectedSpace.mp pc
  exact (incident_eq (fun f hz => h f ⟨x,hx,hz⟩) hxp (mem_locate n x)).trans
    (((locally_constant_cubes h).apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨y,hy⟩).trans
      (incident_eq (fun f hz => h f ⟨y,hy,hz⟩) (mem_locate n y) hyq))

end
end Quadrisecants.LiftedSplit.Grid
