import Quadrisecants.Traversal
import Quadrisecants.Gate
import Quadrisecants.Marking
import Quadrisecants.Zipper
import Quadrisecants.LiftSets

/-!
# A simple arc between two prescribed approaches

Given closed lifts of the obstacles in the strip, construct the
separator. The open part avoids the finite end as well as both rails.
No triangulation or graph is needed as input.
-/
namespace Quadrisecants.Slit
open Set Zipper Crossings

variable {X : Type*} [MetricSpace X] {φ : Plane → X} {p : X}
variable {A B : Set X} {a b : ℝ} (H : Chart φ p) (L : Lift A B φ a b)

def front : Set Plane := {0} ×ˢ Icc 0 1

omit [MetricSpace X] in
theorem sizes (ha : 0 < a) (hb : b < 1) {d : ℝ} (had : a < d) (hdb : d < b) :
    ∃ (f : Plane → ℝ) (δ : ℕ → ℝ), (∀ x ∈ L.left, f x < 0) ∧
      (∀ x ∈ L.right, 0 < f x) ∧ (∀ y ∈ Icc (0 : ℝ) 1, f (0,y) = y - d) ∧
      (∀ n, 0 < δ n) ∧ StripArc.Clear L.left L.right band f δ := by
  have hl : ∀ x ∈ L.left ∩ front, x.2 < d := by
    rintro ⟨s,t⟩ ⟨h,(hs : s ∈ ({0} : Set ℝ)),ht⟩
    obtain rfl := mem_singleton_iff.mp hs
    rcases (L.front t ht).1.mp h with rfl | rfl
    · exact ha.trans had
    · exact had
  have hr : ∀ x ∈ L.right ∩ front, d < x.2 := by
    rintro ⟨s,t⟩ ⟨h,(hs : s ∈ ({0} : Set ℝ)),ht⟩
    obtain rfl := mem_singleton_iff.mp hs
    rcases (L.front t ht).2.mp h with rfl | rfl
    · exact hdb
    · exact hdb.trans hb
  obtain ⟨f,δ,_,hn,hp,hf,hδ,hc⟩ := StripArc.choose_sizes (t := Prod.snd)
    L.closedL L.closedR L.disj (E := front) (isCompact_singleton.prod isCompact_Icc)
    continuous_snd.continuousOn hl hr (K := band)
    (fun _ => isCompact_Icc.prod isCompact_Icc)
  exact ⟨f,δ,hn,hp,fun y hy => hf (0,y) ⟨rfl,hy⟩,hδ,hc⟩

include H L in
/-- The point on the finite end is strictly between the two entrances.
Every later point before the limit comes from the open strip. -/
theorem between (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ t ∈ Ioo a b, ∃ g : ℝ → X, ContinuousOn g (Icc 0 1) ∧ InjOn g (Icc 0 1) ∧
      g 0 = φ (0,t) ∧ g 1 = p ∧
      ∀ r ∈ Ioo (0 : ℝ) 1, g r ∉ A ∪ B ∧
        ∃ x ∈ Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1, φ x = g r := by
  obtain ⟨d,had,hdb⟩ := exists_between hab
  obtain ⟨f,δ,hn,hp,hf,hδ,hc⟩ := sizes L ha hb had hdb
  obtain ⟨G⟩ := Spacing.exists_grid δ hδ
  let Z := rows G.pos
  obtain ⟨C,hcol⟩ := marking G f d
    (fun x hx => hn _ (L.railL x hx)) (fun x hx => hp _ (L.railR x hx)) hf
  let o := origin (mesh Z C)
  have al := (L.front a ⟨ha.le, (hab.trans hb).le⟩).1.mpr (Or.inr rfl)
  have br := (L.front b ⟨(ha.trans hab).le,hb.le⟩).2.mpr (Or.inl rfl)
  obtain ⟨t,ht,he⟩ := start_between G Z C had hdb hcol hf (by
    intro q hq
    have h := (fine G Z C H hcol).mixed_clear hc (u := o) (k := q) hq
    exact ⟨fun h' => disjoint_left.mp h.1 h' al,fun h' => disjoint_left.mp h.2 h' br⟩)
  obtain ⟨g,hg,hi,h₀,h₁,htr⟩ := Chords.arc (layout G Z C H)
  change g 0 = φ (mid G Z C o) at h₀
  refine ⟨t,ht,g,hg,hi,h₀.trans (congrArg φ he),h₁,?_⟩
  intro r hr
  obtain ⟨u,v,h,s,hs,eg⟩ := htr (show r ∈ Ico (0 : ℝ) 1 from ⟨hr.1.le,hr.2⟩)
  change φ (chord G Z C u v s) = g r at eg
  have hx := chord_strip G Z C u v hs
  obtain ⟨q,hu,hv⟩ := h.2
  have hclear := (fine G Z C H hcol).mixed_clear hc (u := u) (k := q) hu
  have hcell := chord_cell G Z C (u := u) (v := v) hu hv hs
  refine ⟨eg ▸ L.avoids _ hx (fun hh =>
    hh.elim (disjoint_left.mp hclear.1 hcell) (disjoint_left.mp hclear.2 hcell)),_,
    ⟨lt_of_le_of_ne (show 0 ≤ (chord G Z C u v s).1 from hx.1) ?_,hx.2⟩,eg⟩
  intro e
  have eq := chord_front G Z C h hs e.symm
  exact hr.1.ne (hi (left_mem_Icc.mpr zero_le_one) ⟨hr.1.le,hr.2.le⟩
    (h₀.trans ((congrArg φ eq.symm).trans eg)))

end Quadrisecants.Slit
