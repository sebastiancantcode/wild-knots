module

public import WildKnot.TubeLiftPatternWallData

@[expose] public section

/-!
# Restriction of projected wall labels

On a planar strip where all coordinates are continuous, each half-open
wall has the expected germ provided we avoid its upper edge. Restricting
these germs commutes with taking the product along a list of walls.
-/

namespace WildKnot.Clasp.Wall
open Topology Filter Fox
noncomputable section

def Step.Gap (s : Step) (x y z : ℝ) : Prop :=
  y = s.fixed → s.lo ≤ x → x ≤ s.hi → z ≠ s.ht x

def lookup (v : Bool → Link) (dx dy : ℝ) (a : Bool) : Link :=
  if dy ≠ 0 then 1 else if dx < 0 then v false else if 0 < dx then v true else v a

variable {A : Type} [TopologicalSpace A] {p : A} {x y z : A → ℝ}

theorem near_cmp (hx : ContinuousAt x p) (a : ℝ) :
    ∀ᶠ q in 𝓝 p, (x p < a → x q < a) ∧ (a < x p → a < x q) := by
  rcases lt_trichotomy (x p) a with h | rfl | h
  · filter_upwards [hx.tendsto.eventually (gt_mem_nhds h)] with q hq
    exact ⟨fun _ => hq,fun he => False.elim (h.not_gt he)⟩
  · simp
  · filter_upwards [hx.tendsto.eventually (lt_mem_nhds h)] with q hq
    exact ⟨fun he => False.elim (h.not_gt he),fun _ => hq⟩

theorem Step.regular (s : Step) (hx : ContinuousAt x p) (hy : ContinuousAt y p)
    (hz : ContinuousAt z p) (hh : Continuous s.ht) (h : s.Gap (x p) (y p) (z p)) :
    ∀ᶠ q in 𝓝 p, ∀ a, s.jump (x q) (y q) (z q) a =
      lookup (s.jump (x p) (y p) (z p)) (x q - x p) (y q - y p) a := by
  have hc : ContinuousAt (fun q => z q - s.ht (x q)) p :=
    hz.sub (hh.continuousAt.comp hx)
  filter_upwards [near_cmp hx s.lo,near_cmp hx s.hi,near_cmp hy s.fixed,
    near_cmp hc 0] with q hlo hhi hf hhq
  simp only [sub_neg,sub_pos] at hhq
  unfold Gap at h
  intro a
  simp only [lookup,jump,sub_ne_zero,sub_neg,sub_pos]
  cases a <;> simp only [Bool.false_eq_true,↓reduceIte] <;> split_ifs <;> grind

theorem lookup_mul (v w : Bool → Link) (dx dy : ℝ) (a : Bool) :
    lookup (fun b => v b * w b) dx dy a = lookup v dx dy a * lookup w dx dy a := by
  unfold lookup
  split_ifs <;> simp

theorem jumps_regular (l : List Step) (hx : ContinuousAt x p) (hy : ContinuousAt y p)
    (hz : ContinuousAt z p) (h : ∀ s ∈ l, Continuous s.ht ∧ s.Gap (x p) (y p) (z p)) :
    ∀ᶠ q in 𝓝 p, ∀ a, jumps l (x q) (y q) (z q) a =
      lookup (jumps l (x p) (y p) (z p)) (x q - x p) (y q - y p) a := by
  induction l with
  | nil =>
    apply Eventually.of_forall
    intro q a
    simp [jumps,lookup]
  | cons s l ih =>
    have hs := h s (List.mem_cons_self)
    filter_upwards [s.regular hx hy hz hs.1 hs.2,ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]
      with q hq hq'
    intro a
    have m (u v w : ℝ) : jumps (s::l) u v w = fun b =>
        s.jump u v w b * jumps l u v w b := by funext b; simp [jumps]
    rw [m,m,lookup_mul]
    exact congrArg₂ (· * ·) (hq a) (hq' a)

theorem lookup_false (v : Bool → Link) (dx dy : ℝ) :
    lookup v dx dy false = if dy ≠ 0 then 1 else if dx ≤ 0 then v false else v true := by
  unfold lookup
  split_ifs <;> grind

theorem lookup_true (v : Bool → Link) (dx dy : ℝ) :
    lookup v dx dy true = if dy ≠ 0 then 1 else if dx < 0 then v false else v true := by
  unfold lookup
  split_ifs <;> rfl

theorem raw_regular (hx : ContinuousAt x p) (hy : ContinuousAt y p) (hz : ContinuousAt z p)
    (h : ∀ s ∈ horizontal, Continuous s.ht ∧ s.Gap (x p) (y p) (z p))
    (v : ∀ s ∈ vertical, Continuous s.ht ∧ s.Gap (y p) (x p) (z p)) :
    ∀ᶠ q in 𝓝 p, raw (x q) (y q) (z q) =
      (raw (x p) (y p) (z p)).restrict (x q - x p) (y q - y p) := by
  filter_upwards [jumps_regular horizontal hx hy hz h,jumps_regular vertical hy hx hz v] with q hh hv
  simp only [raw,Code.restrict,hh false,hh true,hv false,hv true,lookup_false,lookup_true]

end
end WildKnot.Clasp.Wall
