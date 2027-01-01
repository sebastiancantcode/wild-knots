import Quadrisecants.Windows
import Quadrisecants.FoldTails

/-!
# Opening one entire fold in a chart

Use an amplitude proportional to the distance to the tip coordinate.
One arc on the horizontal axis and the sidedness of two small incoming
pieces suffice. The rest of the projected curve is unconstrained, even
arbitrarily close to these three pieces.
-/

noncomputable section
namespace Quadrisecants.Tip

open Set Realize OpeningData Windows Fold FoldTails
open Obstruction Families

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {h : ℝ → E} {V : Set (ℝ × ℝ)} {l u r c : ℝ}

/-- A horizontal angular arc with two small approaches on opposite sides. -/
structure Horizontal (h : ℝ → E) (l u r : ℝ) where
  φ : Coord → Coord → E
  chart : Cone.Chart φ
  a : ℝ
  b : ℝ
  left : a < l
  right : r < b
  cont : ContinuousOn h (Icc a b)
  line : ∀ t ∈ Icc l u, ∃ x : Coord, |(x : ℝ)| < 1 ∧ h t = φ x Sided.zero
  up : ∀ t ∈ Ico a l, ∀ x y, h t = φ x y → 0 < (y : ℝ)
  down : ∀ t ∈ Ioc r b, ∀ x y, h t = φ x y → (y : ℝ) < 0

namespace Horizontal

variable (D : Horizontal h l u r)

omit [InnerProductSpace ℝ E] in
theorem coords {x y z w : Coord} (he : D.φ x y = D.φ z w) :
    x = z ∧ y = w := Prod.mk.inj (show (x,y) = (z,w) from D.chart.injective he)

omit [InnerProductSpace ℝ E] in
theorem on_arc (him : h '' Icc l u = h '' Icc u r)
    {t} (ht : t ∈ Icc l r) :
    ∃ x : Coord, |(x : ℝ)| < 1 ∧ h t = D.φ x Sided.zero := by
  rcases le_total t u with hm|hm
  · exact D.line t ⟨ht.1,hm⟩
  · have hv : h t ∈ h '' Icc l u := by
      rw [him]
      exact mem_image_of_mem h ⟨hm,ht.2⟩
    obtain ⟨s,hs,he⟩ := hv
    rw [← he]
    exact D.line s hs

omit [InnerProductSpace ℝ E] in
include D in
/-- No side label has to be continuous across the tip. -/
theorem window (hf : IsFold V l u r) (hinj : InjOn h (Icc l u))
    (him : h '' Icc l u = h '' Icc u r) : Nonempty (Window h V) := by
  have hu : u ∈ Icc l u := ⟨hf.left_lt.le,le_refl u⟩
  obtain ⟨z,_,hz⟩ := D.line u hu
  refine ⟨{
    φ := D.φ
    chart := D.chart
    K := Icc D.a D.b
    compact := isCompact_Icc
    cont := D.cont
    mask := Mask.tip z
    I := Ioo D.a u
    J := Ioo u D.b
    oi := isOpen_Ioo
    oj := isOpen_Ioo
    sep := disjoint_left.mpr fun _ hl hr => lt_asymm hl.2 hr.1
    left := fun _ ht => ⟨ht.1.le,(ht.2.trans (hf.right_lt.trans D.right)).le⟩
    right := fun _ ht => ⟨((D.left.trans hf.left_lt).trans ht.1).le,ht.2.le⟩
    up := ?_
    down := ?_
    axis := ?_
    contacts := ?_ }⟩
  · intro t ht x y he
    rcases lt_or_ge t l with h|h
    · exact (D.up t ⟨ht.1.le,h⟩ x y he).le
    obtain ⟨w,_,hw⟩ := D.line t ⟨h,ht.2.le⟩
    rw [(D.coords (he.symm.trans hw)).2]
    exact le_rfl
  · intro t ht x y he
    rcases lt_or_ge r t with h|h
    · exact (D.down t ⟨h,ht.2.le⟩ x y he).le
    obtain ⟨w,_,hw⟩ := D.on_arc him (t := t) ⟨(hf.left_lt.trans ht.1).le,h⟩
    rw [(D.coords (he.symm.trans hw)).2]
    exact le_rfl
  · intro t ht x he
    have hl : l ≤ t := le_of_not_gt fun hl =>
      (lt_irrefl (0 : ℝ)) (D.up t ⟨ht.1,hl⟩ x Sided.zero he)
    have hr : t ≤ r := le_of_not_gt fun hr =>
      (lt_irrefl (0 : ℝ)) (D.down t ⟨hr,ht.2⟩ x Sided.zero he)
    obtain ⟨w,hw,hw'⟩ := D.on_arc him (t := t) ⟨hl,hr⟩
    refine ⟨(D.coords (he.symm.trans hw')).1.symm ▸ hw,?_⟩
    intro ha
    have hne : x ≠ z := Mask.tip_pos.mp ha
    have hv : h t ∈ h '' Icc l u := by
      rcases le_total t u with hh|hh
      · exact mem_image_of_mem _ ⟨hl,hh⟩
      rw [him]
      exact mem_image_of_mem _ ⟨hh,hr⟩
    obtain ⟨s,hs,hs'⟩ := hv
    have hsu : s ≠ u := by
      rintro rfl
      exact hne (D.coords (he.symm.trans (hs'.symm.trans hz))).1
    have hm : s ∈ Prod.fst '' V := by rw [hf.fst_image]; exact ⟨hs.1,hs.2.lt_of_ne hsu⟩
    obtain ⟨q,hq,hq'⟩ := hm
    exact ⟨q,hq,(congrArg h hq').trans hs'⟩
  · intro q hq
    obtain ⟨hs,ht⟩ := coordinates hf hq
    obtain ⟨x,_,hx⟩ := D.line _ ⟨hs.1,hs.2.le⟩
    refine ⟨⟨D.left.trans_le hs.1,hs.2⟩,⟨ht.1,ht.2.trans_lt D.right⟩,
      x,Mask.tip_pos.mpr ?_,hx⟩
    rintro rfl
    exact hs.2.ne (hinj ⟨hs.1,hs.2.le⟩ hu (hx.trans hz.symm))

end Horizontal

end Quadrisecants.Tip
