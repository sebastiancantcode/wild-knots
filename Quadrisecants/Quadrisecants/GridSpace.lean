import Quadrisecants.LiftedSplitGrid
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Closed dyadic cubes in the sup metric. Their side lengths bound
their diameters, so every fine enough grid respects any prescribed open
cover on the cubes meeting a compact target. -/
namespace Quadrisecants.LiftedSplit.Grid
open Set Metric
noncomputable section

abbrev Space := Fin 3 → ℝ

def coord (p : Cube) : Fin 3 → ℤ := ![p.1,p.2.1,p.2.2]

def fromCoord (v : Fin 3 → ℤ) : Cube := (v 0,v 1,v 2)

@[simp] theorem coord_fromCoord (v : Fin 3 → ℤ) : coord (fromCoord v) = v := by
  funext i
  fin_cases i <;> rfl

@[simp] theorem fromCoord_coord (p : Cube) : fromCoord (coord p) = p := rfl

theorem coord_injective : Function.Injective coord :=
  Function.LeftInverse.injective fromCoord_coord

def cell (n : ℕ) (p : Cube) : Set Space :=
  Icc (fun i => (coord p i : ℝ) / 2^n) (fun i => ((coord p i : ℝ) + 1) / 2^n)

theorem mem_cell {n : ℕ} {p : Cube} {x : Space} :
    x ∈ cell n p ↔ ∀ i, (coord p i : ℝ) ≤ x i * 2^n ∧ x i * 2^n ≤ (coord p i : ℝ) + 1 := by
  have h : (0:ℝ) < 2^n := by positivity
  exact ⟨fun hx i => ⟨(div_le_iff₀ h).mp (hx.1 i),(le_div_iff₀ h).mp (hx.2 i)⟩,
    fun hx => ⟨fun i => (div_le_iff₀ h).mpr (hx i).1,fun i => (le_div_iff₀ h).mpr (hx i).2⟩⟩

def locate (n : ℕ) (x : Space) := fromCoord (fun i => ⌊x i * 2^n⌋)

theorem mem_locate (n : ℕ) (x : Space) : x ∈ cell n (locate n x) := by
  rw [mem_cell,locate,coord_fromCoord]
  exact fun i => ⟨Int.floor_le _,(Int.lt_floor_add_one _).le⟩

theorem cell_cover (n : ℕ) (x : Space) : ∃ p, x ∈ cell n p :=
  ⟨_,mem_locate n x⟩

theorem cell_union (n : ℕ) : ⋃ p, cell n p = univ :=
  eq_univ_of_forall fun x => mem_iUnion.mpr (cell_cover n x)

theorem cell_compact (n : ℕ) (p : Cube) : IsCompact (cell n p) := isCompact_Icc
theorem cell_convex (n : ℕ) (p : Cube) : Convex ℝ (cell n p) := convex_Icc _ _
theorem cell_nonempty (n : ℕ) (p : Cube) : (cell n p).Nonempty :=
  nonempty_Icc.mpr fun i => div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (by positivity : (0:ℝ) ≤ 2^n)

theorem cell_dist {n : ℕ} {p : Cube} {x y : Space}
    (hx : x ∈ cell n p) (hy : y ∈ cell n p) : dist x y ≤ 1 / 2^n := by
  apply dist_pi_le_iff'.mpr
  intro i
  rw [Real.dist_eq,abs_sub_le_iff]
  have h := hx.2 i
  have h' := hy.2 i
  dsimp only at h h'
  rw [add_div] at h h'
  constructor <;> linarith [hx.1 i,hy.1 i]

theorem cells_subordinate {K : Set Space} {ι : Sort*} {U : ι → Set Space}
    (hk : IsCompact K) (op : ∀ i, IsOpen (U i)) (sub : K ⊆ ⋃ i, U i) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p, (cell n p ∩ K).Nonempty → ∃ i, cell n p ⊆ U i := by
  obtain ⟨d,hd,hc⟩ := lebesgue_number_lemma_of_metric hk op sub
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one hd (by norm_num : (1:ℝ) / 2 < 1)
  refine ⟨N,?_⟩
  rintro n hn p ⟨x,hx,hk⟩
  obtain ⟨i,hi⟩ := hc x hk
  refine ⟨i,fun y hy => hi (mem_ball.mpr ((cell_dist hy hx).trans_lt ?_))⟩
  have h := (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hn).trans_lt hN
  simpa only [div_pow,one_pow] using h

theorem cell_fine {K U V : Set Space} (hk : IsCompact K)
    (ou : IsOpen U) (ov : IsOpen V) (sub : K ⊆ U ∪ V) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p, (cell n p ∩ K).Nonempty → cell n p ⊆ U ∨ cell n p ⊆ V := by
  let W : Bool → Set Space := fun b => if b then U else V
  have op (b) : IsOpen (W b) := by cases b <;> first | exact ou | exact ov
  have cov : K ⊆ ⋃ i, W i := by
    intro x hx
    rcases sub hx with h|h
    · exact mem_iUnion.mpr ⟨true,h⟩
    · exact mem_iUnion.mpr ⟨false,h⟩
  obtain ⟨N,hN⟩ := cells_subordinate hk op cov
  refine ⟨N,fun n hn p hp => ?_⟩
  obtain ⟨b,hb⟩ := hN n hn p hp
  cases b
  · exact Or.inr hb
  · exact Or.inl hb

theorem cells_finite {K : Set Space} (hk : IsCompact K) (n : ℕ) :
    {p : Cube | (cell n p ∩ K).Nonempty}.Finite := by
  choose a ha using fun i : Fin 3 => (hk.image (continuous_apply i)).bddBelow
  choose b hb using fun i : Fin 3 => (hk.image (continuous_apply i)).bddAbove
  let L (i : Fin 3) := ⌊a i * (2:ℝ)^n - 1⌋
  let R (i : Fin 3) := ⌊b i * (2:ℝ)^n⌋
  refine (finite_Icc (fromCoord L) (fromCoord R)).subset ?_
  rintro p ⟨x,hx,hk⟩
  have lo (i : Fin 3) : L i ≤ coord p i := by
    apply Int.floor_le_iff.mpr
    have h : a i ≤ x i := ha i (mem_image_of_mem _ hk)
    have d := mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ 2^n)
    linarith [(mem_cell.mp hx i).2]
  have hi (i : Fin 3) : coord p i ≤ R i := by
    apply Int.le_floor.mpr
    have h : x i ≤ b i := hb i (mem_image_of_mem _ hk)
    exact (mem_cell.mp hx i).1.trans (mul_le_mul_of_nonneg_right h (by positivity))
  exact ⟨⟨lo 0,lo 1,lo 2⟩,hi 0,hi 1,hi 2⟩

end
end Quadrisecants.LiftedSplit.Grid
