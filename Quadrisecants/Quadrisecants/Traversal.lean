import Quadrisecants.Centers
import Quadrisecants.Interior
import Quadrisecants.BoundedRows
import Quadrisecants.Chords
import Quadrisecants.StripArc

/-!
# From the adaptive mesh to a simple arc

Each open chord lies in the open triangle determined by its two
endpoints. A uniformly shrinking image of the strip makes the drawing
locally finite off the added limit point.
-/

noncomputable section
namespace Quadrisecants.Zipper

open Set Crossings

theorem corners {u v f : Set Node} (hu : u.ncard = 2) (hv : v.ncard = 2)
    (hf : f.ncard = 3) (hne : u ≠ v) (hs : u ⊆ f) (ht : v ⊆ f) :
    ∃ a b c : Node, a ≠ b ∧ a ≠ c ∧ u = {a,b} ∧ v = {a,c} ∧ ({a,b,c} : Set Node) = f := by
  have ff := finite_of_ncard_ne_zero (s := f) (by rw [hf]; decide)
  have ns : ¬ v ⊆ u := fun h =>
    hne (eq_of_subset_of_ncard_le h (by omega) (ff.subset hs)).symm
  obtain ⟨c,hc,hn⟩ := not_subset.mp ns
  have eq : insert c u = f := by
    apply eq_of_subset_of_ncard_le (insert_subset_iff.mpr ⟨ht hc, hs⟩) _ ff
    rw [ncard_insert_of_notMem hn (ff.subset hs),hu,hf]
  obtain ⟨a,b,hab,eu⟩ := ncard_eq_two.mp hu
  subst u
  obtain ⟨x,y,hxy,ev⟩ := ncard_eq_two.mp hv
  subst v
  rw [← eq] at ht
  simp only [mem_insert_iff,mem_singleton_iff,pair_subset_iff] at hn ht hc
  rw [← eq]
  have h : ({x,y} : Set Node) = {a,c} ∨ ({x,y} : Set Node) = {b,c} := by
    simp only [pair_eq_pair_iff]
    grind
  rcases h with h|h
  · exact ⟨a,b,c,hab,by grind,rfl,h,by ext; simp; tauto⟩
  exact ⟨b,a,c,hab.symm,by grind,pair_comm _ _,h,by ext; simp; tauto⟩

variable {δ : ℕ → ℝ} (G : Spacing.Grid δ) (Z : Rows G.w) (C : Rails G.w)
variable {u v : Vert (mesh Z C)} {q : Face G.w}

abbrev chord (u v : Vert (mesh Z C)) : ℝ →ᵃ[ℝ] Plane :=
  AffineMap.lineMap (mid G Z C u) (mid G Z C v)

theorem open_chord (hne : u ≠ v) (hu : u.val ⊆ face Z q) (hv : v.val ⊆ face Z q)
    (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : chord G Z C u v s ∈ region G Z q := by
  obtain ⟨a,b,c,hab,hac,eu,ev,eq⟩ := corners u.property.1.ncard v.property.1.ncard
    (triangle Z q) (fun e => hne (Subtype.ext e)) hu hv
  unfold chord mid
  obtain ⟨r,t,w,hr,ht,hw,h,e⟩ := center_lineMap (pos G) hab hac hs
  rw [eu,ev,e]
  exact interior_mem G Z q a b c eq hr ht hw h

theorem chord_cell (hu : u.val ⊆ face Z q) (hv : v.val ⊆ face Z q)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : chord G Z C u v s ∈ cell G Z q :=
  (convex_convexHull ℝ _).lineMap_mem (mid_cell G Z C u q hu) (mid_cell G Z C v q hv) hs

theorem chord_strip (u v : Vert (mesh Z C)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    chord G Z C u v s ∈ strip :=
  ((convex_Ici _).prod (convex_Ioo _ _)).lineMap_mem
    (mid_strip G Z C u) (mid_strip G Z C v) hs

theorem chord_front (h : R (mesh Z C) u v) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (he : (chord G Z C u v s).1 = 0) :
    chord G Z C u v s = mid G Z C (origin (mesh Z C)) := by
  rcases hs.1.eq_or_lt with h₀|h₀
  · subst s
    rw [chord,AffineMap.lineMap_apply_zero] at he ⊢
    exact congrArg _ (mid_front G Z C u he)
  rcases hs.2.eq_or_lt with h₁|h₁
  · subst s
    rw [chord,AffineMap.lineMap_apply_one] at he ⊢
    exact congrArg _ (mid_front G Z C v he)
  obtain ⟨hne,k,hu,hv⟩ := h
  exact (region_ne_row G Z (open_chord G Z C hne hu hv s ⟨h₀,h₁⟩)
    0 (he.trans G.start.symm)).elim

variable {X : Type*} [MetricSpace X] {p : X} {φ : Plane → X}

structure Chart (φ : Plane → X) (p : X) : Prop where
  cont : ContinuousOn φ strip
  inj : InjOn φ strip
  avoids : ∀ x ∈ strip, φ x ≠ p
  tail : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ x ∈ strip, (N : ℝ) ≤ x.1 → dist p (φ x) < ε

variable (H : Chart φ p)

def layout : Chords.Layout (mesh Z C) p where
  mid := mid G Z C
  mid_inj := mid_inj G Z C
  region := region G Z
  disjoint := region_disjoint G Z
  off_mid := off_mid G Z C
  inside := fun hn hu hv => open_chord G Z C hn hu hv
  S := strip
  φ := φ
  cont := H.cont
  inj := H.inj
  avoids := H.avoids
  segment := fun {u v} _ _ hs => chord_strip G Z C u v hs
  far ε hε := by
    obtain ⟨n,hn⟩ := H.tail ε hε
    refine (bounded G Z C n).subset ?_
    rintro u ⟨v,⟨_,q,hu,hv⟩,s,hs,he⟩
    refine ⟨q,hu,le_of_not_gt fun h => he.not_gt ?_⟩
    exact hn _ (chord_strip G Z C u v hs)
      (h.le.trans (cell_fst G Z q (chord_cell G Z C hu hv hs)).1)

def fine {f : Plane → ℝ} (hc : ∀ i, C.col i = true ↔ f (pos G i) < 0) :
    StripArc.Fine (mesh Z C) (Chords.drawing (layout G Z C H)) φ band f δ where
  pos := pos G
  color := hc
  cell := cell G Z
  vertex := vertex G Z
  size q := ⟨_,size G Z q⟩
  inside := by
    rintro u v _ q hu hv _ ⟨s,hs,rfl⟩
    exact ⟨_,chord_cell G Z C hu hv hs,rfl⟩

end Quadrisecants.Zipper
