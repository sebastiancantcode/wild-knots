import Quadrisecants.Steps
import Quadrisecants.Spacing
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Vertical slices of the adaptive strip

At a fixed interior abscissa each successive rung is strictly higher.
The open triangle between two consecutive rungs avoids every row and
rung, and different open triangles are disjoint.
-/

noncomputable section
namespace Quadrisecants.Zipper

open Set

variable {δ : ℕ → ℝ} (G : Spacing.Grid δ) (Z : Rows G.w)

def along (a b t : ℝ) : ℝ := (1 - t) * a + t * b

def level (i k : ℕ) (t : ℝ) : ℝ :=
  along (((Z i).a k : ℝ) / G.w i) (((Z i).b k : ℝ) / G.w (i + 1)) t

def region (q : Face G.w) : Set (ℝ × ℝ) :=
  {x | ∃ t ∈ Ioo (0 : ℝ) 1,
    x.1 = along (G.s q.val.1) (G.s (q.val.1 + 1)) t ∧
    level G Z q.val.1 q.val.2 t < x.2 ∧ x.2 < level G Z q.val.1 (q.val.2 + 1) t}

variable {a b t u : ℝ} {i j k l : ℕ} {p q : Face G.w} {x : ℝ × ℝ}

@[simp] theorem along_zero (a b : ℝ) : along a b 0 = a := by simp [along]

@[simp] theorem along_one (a b : ℝ) : along a b 1 = b := by simp [along]

theorem along_eq (a b t : ℝ) : along a b t = a + t * (b - a) := by
  rw [along, sub_mul, one_mul, mul_sub, sub_add_eq_add_sub, add_sub_assoc]

theorem along_strict (hab : a < b) : StrictMono (along a b) := by
  intro t u h
  rw [along_eq, along_eq]
  exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_right h (sub_pos.mpr hab))

theorem along_mem (hab : a < b) (ht : t ∈ Ioo (0 : ℝ) 1) : along a b t ∈ Ioo a b :=
  ⟨by simpa using along_strict hab ht.1, by simpa using along_strict hab ht.2⟩

theorem row_mem (i : ℕ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    along (G.s i) (G.s (i + 1)) t ∈ Ioo (G.s i) (G.s (i + 1)) :=
  along_mem (G.strict (Nat.lt_succ_self i)) ht

/-- Interior abscissas determine both the strip and the parameter in it. -/
theorem along_unique (ht : t ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1)
    (he : along (G.s i) (G.s (i + 1)) t = along (G.s j) (G.s (j + 1)) u) :
    i = j ∧ t = u := by
  have hi := row_mem G i ht
  have hj := row_mem G j hu
  rw [he] at hi
  have hij : i = j := le_antisymm
    (Nat.le_of_lt_succ (G.strict.lt_iff_lt.mp (hi.1.trans hj.2)))
    (Nat.le_of_lt_succ (G.strict.lt_iff_lt.mp (hj.1.trans hi.2)))
  subst j
  exact ⟨rfl, (along_strict (G.strict (Nat.lt_succ_self i))).injective he⟩

theorem along_ne_row (i j : ℕ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    along (G.s i) (G.s (i + 1)) t ≠ G.s j := by
  intro he
  have h := row_mem G i ht
  rw [he] at h
  exact (G.strict.lt_iff_lt.mp h.1).not_ge (Nat.le_of_lt_succ (G.strict.lt_iff_lt.mp h.2))

/-- Both interpolation weights are positive. At least one of the two
endpoint indices increases strictly, by the path's index sum. -/
theorem level_strict (ht : t ∈ Ioo (0 : ℝ) 1) (hkl : k < l)
    (hl : l ≤ G.w i + G.w (i + 1)) : level G Z i k t < level G Z i l t := by
  have scaled {s : ℝ} (hs : 0 < s) (j : ℕ) :
      StrictMono (fun d : ℕ => s * ((d : ℝ) / G.w j)) := by
    intro d e h
    exact mul_lt_mul_of_pos_left
      ((div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr (G.pos j))).mpr (Nat.cast_lt.mpr h)) hs
  have hL := scaled (sub_pos.mpr ht.2) i
  have hR := scaled ht.1 (i + 1)
  obtain ⟨ha, hb⟩ := (Z i).mono hkl.le hl
  rcases ha.lt_or_eq with ha | ha
  · exact add_lt_add_of_lt_of_le (hL ha) (hR.monotone hb)
  have hk' := (Z i).sum k (hkl.le.trans hl)
  have hl' := (Z i).sum l hl
  have h : (Z i).b k < (Z i).b l := by omega
  exact add_lt_add_of_le_of_lt (hL.monotone ha.le) (hR h)

theorem level_mono (ht : t ∈ Ioo (0 : ℝ) 1) (hkl : k ≤ l)
    (hl : l ≤ G.w i + G.w (i + 1)) : level G Z i k t ≤ level G Z i l t := by
  rcases hkl.eq_or_lt with rfl | h
  · exact le_rfl
  exact (level_strict G Z ht h hl).le

theorem level_unique (ht : t ∈ Ioo (0 : ℝ) 1) (hk : k ≤ G.w i + G.w (i + 1))
    (hl : l ≤ G.w i + G.w (i + 1)) (he : level G Z i k t = level G Z i l t) : k = l := by
  rcases lt_trichotomy k l with h | h | h
  · exact ((level_strict G Z ht h hl).ne he).elim
  · exact h
  · exact ((level_strict G Z ht h hk).ne he.symm).elim

/-- An interior point of a rung recovers the two indices and its parameter. -/
theorem rung_unique (ht : t ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1)
    (hk : k ≤ G.w i + G.w (i + 1)) (hl : l ≤ G.w j + G.w (j + 1))
    (he : (along (G.s i) (G.s (i + 1)) t, level G Z i k t) =
      (along (G.s j) (G.s (j + 1)) u, level G Z j l u)) :
    i = j ∧ k = l ∧ t = u := by
  obtain ⟨hx, hy⟩ := Prod.mk.inj he
  obtain ⟨rfl, rfl⟩ := along_unique G ht hu hx
  exact ⟨rfl, level_unique G Z ht hk hl hy, rfl⟩

theorem region_ne_row (hx : x ∈ region G Z q) (i : ℕ) : x.1 ≠ G.s i := by
  obtain ⟨t, ht, he, _⟩ := hx
  exact he.trans_ne (along_ne_row G _ i ht)

theorem region_ne_rung (hx : x ∈ region G Z q) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hk : k ≤ G.w i + G.w (i + 1)) :
    x ≠ (along (G.s i) (G.s (i + 1)) t, level G Z i k t) := by
  intro he
  subst x
  obtain ⟨u, hu, hx, hlo, hhi⟩ := hx
  obtain ⟨rfl, rfl⟩ := along_unique G ht hu hx
  rcases le_or_gt k q.val.2 with h | h
  · exact hlo.not_ge (level_mono G Z ht h q.property.le)
  · exact hhi.not_ge (level_mono G Z ht h hk)

theorem region_unique (hp : x ∈ region G Z p) (hq : x ∈ region G Z q) : p = q := by
  rcases p with ⟨⟨i, k⟩, hk⟩
  rcases q with ⟨⟨j, l⟩, hl⟩
  obtain ⟨t, ht, hp, h₁, h₂⟩ := hp
  obtain ⟨u, hu, hq, h₃, h₄⟩ := hq
  have he : along (G.s i) (G.s (i + 1)) t = along (G.s j) (G.s (j + 1)) u :=
    hp.symm.trans hq
  obtain ⟨rfl, rfl⟩ := along_unique G ht hu he
  rcases lt_trichotomy k l with h | h | h
  · exact ((h₃.trans h₂).not_ge (level_mono G Z ht h hl.le)).elim
  · subst l
    rfl
  · exact ((h₁.trans h₄).not_ge (level_mono G Z ht h hk.le)).elim

theorem region_disjoint : Pairwise (fun p q : Face G.w => Disjoint (region G Z p) (region G Z q)) :=
  fun _ _ hne => disjoint_left.mpr (fun _ hp hq => hne (region_unique G Z hp hq))

theorem level_zero (i : ℕ) (t : ℝ) : level G Z i 0 t = 0 := by
  simp [level, along, (Z i).a0, (Z i).b0]

theorem level_last (i : ℕ) (t : ℝ) : level G Z i (G.w i + G.w (i + 1)) t = 1 := by
  have hw (j) : (G.w j : ℝ) ≠ 0 := (Nat.cast_pos.mpr (G.pos j)).ne'
  rw [level, (Z i).alast, (Z i).blast, div_self (hw _), div_self (hw _)]
  simp [along]

theorem region_bounds (hx : x ∈ region G Z q) :
    x.1 ∈ Ioo (G.s q.val.1) (G.s (q.val.1 + 1)) ∧ x.2 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨t, ht, he, hlo, hhi⟩ := hx
  have hl := level_mono G Z ht (Nat.zero_le _) q.property.le
  have hu := level_mono G Z ht (Nat.succ_le_of_lt q.property) le_rfl
  rw [level_zero] at hl
  rw [level_last] at hu
  exact ⟨he.symm ▸ row_mem G q.val.1 ht, hl.trans_lt hlo, hhi.trans_le hu⟩

theorem region_nonempty (q : Face G.w) : (region G Z q).Nonempty := by
  obtain ⟨t, ht⟩ := nonempty_Ioo.mpr (zero_lt_one : (0 : ℝ) < 1)
  have h := level_strict G Z ht (Nat.lt_succ_self _) (Nat.succ_le_of_lt q.property)
  obtain ⟨v, hv, hv'⟩ := exists_between h
  exact ⟨(along (G.s q.val.1) (G.s (q.val.1 + 1)) t, v), t, ht, rfl, hv, hv'⟩

theorem continuous_along (a b : ℝ) : Continuous (along a b) :=
  ((continuous_const.sub continuous_id).mul continuous_const).add
    (continuous_id.mul continuous_const)

theorem continuous_level (i k : ℕ) : Continuous (level G Z i k) := continuous_along _ _

/-- The parameter is a continuous affine function of the abscissa.
Consequently the two strict level inequalities describe an open set. -/
theorem isOpen_region (q : Face G.w) : IsOpen (region G Z q) := by
  let i := q.val.1
  let k := q.val.2
  let τ := fun x : ℝ × ℝ => (x.1 - G.s i) / (G.s (i + 1) - G.s i)
  have hd := (sub_pos.mpr (G.strict (Nat.lt_succ_self i))).ne'
  have ht : Continuous τ := (continuous_fst.sub continuous_const).div_const _
  have he : region G Z q = τ ⁻¹' Ioo 0 1 ∩
      ({x | level G Z i k (τ x) < x.2} ∩ {x | x.2 < level G Z i (k + 1) (τ x)}) := by
    ext x
    constructor
    · rintro ⟨t, ht', hx, hlo, hhi⟩
      have heq : τ x = t := by
        change x.1 = along (G.s i) (G.s (i + 1)) t at hx
        unfold τ
        rw [hx, along_eq, add_sub_cancel_left, mul_div_cancel_right₀ _ hd]
      subst t
      exact ⟨ht', hlo, hhi⟩
    · rintro ⟨ht', hlo, hhi⟩
      refine ⟨τ x, ht', ?_, hlo, hhi⟩
      change x.1 = along (G.s i) (G.s (i + 1)) ((x.1 - G.s i) / (G.s (i + 1) - G.s i))
      rw [along_eq, div_mul_cancel₀ _ hd, add_sub_cancel]
  rw [he]
  exact (isOpen_Ioo.preimage ht).inter
    ((isOpen_lt ((continuous_level G Z i k).comp ht) continuous_snd).inter
      (isOpen_lt continuous_snd ((continuous_level G Z i (k + 1)).comp ht)))

end Quadrisecants.Zipper
