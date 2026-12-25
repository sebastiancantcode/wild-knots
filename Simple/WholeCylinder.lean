module

public import WildKnot.GraphInclusion

@[expose] public section
/-!
# Vanishing on the entire punctured cylinder

On the whole cylinder the one-line calculation applies directly to
absolute cycles. In degree zero a small correction on the outer rim
removes the augmentation. The vertical prism returns that correction
after applying the difference of deck translations. No auxiliary
subspace of the punctured cylinder is needed.
-/

open Set
namespace WildKnot.Cut.GraphBridge
noncomputable section
open Standard Singular
open Orbit (E Space)
open GraphExcision (T vertical)

variable {η b : ℝ} {n r : ℕ} {L : Data η}

namespace Whole

/-- For the augmented complex a relative cycle modulo the empty set can
still have nonzero augmentation. Cone its boundary to a single rim point. -/
theorem cylinder {d : ℝ} (hd : 0 ≤ d) (hd' : d < 1)
    (hy : ∀ u, ‖(L.line.curve u).2.val‖ ≤ d)
    {x : Chain E (n+1)}
    (hx : x ∈ diskChains.onSet (n+1) (L.line.complement (b+2*η)))
    (hz : boundary n x ∈ diskChains.onSet n ∅) :
    ∃ p ∈ diskChains.onSet (n+2) (L.line.complement b),
      x - T (n+1) x - boundary (n+1) p ∈ diskChains.onSet (n+1) ∅ := by
  have hside (a : ℝ) : side rim a ⊆ L.line.complement a := by
    rintro p hp
    refine ⟨hp.1,?_⟩
    rintro ⟨u,rfl⟩
    exact (hy u).not_gt (hd'.trans_eq (show ‖(L.line.curve u).2.val‖ = 1 from hp.2).symm)
  let z : Space := (b + 2*η + 1,⟨1,by simp⟩)
  have hZ : z ∈ side rim (b+2*η) :=
    ⟨lt_add_one (b + 2*η),show ‖(1:ℂ)‖ = 1 from norm_one⟩
  let s := cone (diskIncl z) n (boundary n x)
  have hs : s ∈ diskChains.onSet (n+1) (side rim (b+2*η)) := by
    have hm : diskIncl '' (∅ : Set Space) ⊆ {diskIncl z} := by simp
    have ht := cone_mem (onSet_mono hm hz) (convex_singleton _) (mem_singleton _)
    exact onSet_mono (singleton_subset_iff.mpr (mem_image_of_mem _ hZ)) ht
  have hc : boundary n (x - s) = 0 := by
    rw [sub_eq_of_eq_add (contraction (diskIncl z) x).symm,Singular.square]
  obtain ⟨(p : Chain E (n+2)),hp,he⟩ := GraphExcision.cylinder L.period hd hd' hy
    (b := b) (sub_mem hx (diskChains.mono _ (hside _) hs)) hc
  have hlow : b ≤ b + 2*η := by linarith [L.line.positive]
  have hpr : prism vertical (n+1) s ∈ diskChains.onSet (n+2) (side rim b) := by
    apply prism_mem _ _ (show s ∈ onSet (n+1) (diskIncl '' side rim (b+2*η)) from hs)
    rintro t ht _ ⟨y,hm,rfl⟩
    exact ⟨(y.1+t,y.2),⟨lt_add_of_lt_of_nonneg (hlow.trans_lt hm.1) ht.1,hm.2⟩,rfl⟩
  refine ⟨p - prism vertical (n+1) s,sub_mem hp (diskChains.mono _ (hside b) hpr),?_⟩
  have hi : atTime vertical 0 = ContinuousMap.id E := by
    apply ContinuousMap.ext
    intro y
    change (y.1 + 0,y.2) = y
    rw [add_zero]
  have e := prism_identity vertical s
  rw [hi,push_id] at e
  change boundary (n+1) (prism vertical (n+1) s) + prism vertical n (boundary n s) =
    T (n+1) s - s at e
  have ha := sub_eq_zero.mp (show boundary n x - boundary n s = 0 by
    rw [← map_sub,hc])
  have eq : x - T (n+1) x - boundary (n+1) (p - prism vertical (n+1) s) =
      -prism vertical n (boundary n x) := by
    rw [map_sub,he,map_sub,eq_sub_of_add_eq e,ha]
    abel
  rw [eq]
  apply neg_mem
  apply prism_mem _ _ (show boundary n x ∈ onSet n (diskIncl '' (∅ : Set Space)) from hz)
  simp

theorem exact_cut (h : L.H = univ)
    (rad : ∃ d : ℝ, 0 ≤ d ∧ d < 1 ∧ ∀ u, ‖(L.line.curve u).2.val‖ ≤ d)
    {x : Deck.Chain (Index L.full (n+1))}
    (hx : ∀ p ∈ x.support, (r : ℝ) * (b + 2*η) < Deck.ht r (weight r) p)
    (hz : (matrix L.full r n).act x = 0) :
    ∃ y, (matrix L.full r (n+1)).act y = x - Deck.translate 1 x ∧
      Deck.High r (weight r) ((r:ℝ) * b) y := by
  obtain ⟨d,hd,hd',hy⟩ := rad
  have ha := absolute_on_cut hx
  have hc := cycle_mod_graph hx hz
  have hu : L.full.H = univ := h
  have hg : L.full.G = ∅ := rfl
  rw [hu,inter_univ] at ha
  rw [hg,inter_empty] at hc
  obtain ⟨(p : Chain E (n+2)),hp,he⟩ := cylinder (L := L.full) hd hd' hy ha hc
  let z := x - Deck.translate 1 x
  have ez : absolute L.full (n+1) z = absolute L.full (n+1) x -
      T (n+1) (absolute L.full (n+1) x) := by
    unfold z
    rw [map_sub,absolute_T]
  have hm : L.full.line.complement (b + 2*η) ⊆ L.full.line.complement b :=
    fun _ h => ⟨lt_trans (show b < b + 2*η by linarith [L.line.positive]) h.1,h.2⟩
  have hz' : absolute L.full (n+1) z ∈ diskChains.onSet (n+1)
      (L.full.line.complement b ∩ L.full.H) := by
    rw [hu,inter_univ,ez]
    exact GraphExcision.diff_mem (GraphExcision.complement_move L.full.period _)
      (diskChains.mono _ hm ha)
  have hp' : p ∈ diskChains.onSet (n+2) (L.full.line.complement b ∩ L.full.H) := by
    rw [hu,inter_univ]
    exact hp
  obtain ⟨k,hk⟩ := subdivide_clean hp'
  rw [← ez] at he
  obtain ⟨q,hq,hf,hq'⟩ := clean_relative k _ _ hz' (clean_abs z) hp' he hk
  have he' := read_graph (L := L.full) hq'
  rw [map_sub,read_abs,sub_eq_zero] at he'
  exact ⟨read L.full (n+2) q,(act_read hf).trans he'.symm,high_read hq⟩

theorem cut (hr : 0 < r) (hcost : (r:ℝ)*η ≤ 1/32) (h : L.H = univ)
    (rad : ∃ d : ℝ, 0 ≤ d ∧ d < 1 ∧ ∀ u, ‖(L.line.curve u).2.val‖ ≤ d) :
    Deck.GraphCut (matrix L.full r (n+1)) (matrix L.full r n) := by
  intro a x hz hx
  let b := a/(r:ℝ) - 2*η
  have hr' : (r:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have he : (r:ℝ) * (b + 2*η) = a := by
    rw [show b + 2*η = a/(r:ℝ) by unfold b; ring, mul_div_cancel₀ _ hr']
  obtain ⟨y,hy,hw⟩ := exact_cut h rad (b := b) (by rw [he]; exact hx) hz
  exact ⟨y,hy,hw.weaken (by linarith)⟩

theorem powerCuts (hr : 0 < r) (hcost : (r:ℝ)*η ≤ 1/32) (h : L.H = univ)
    (rad : ∃ d : ℝ, 0 ≤ d ∧ d < 1 ∧ ∀ u, ‖(L.line.curve u).2.val‖ ≤ d) :
    (skeleton L.full r).PowerCuts := by
  refine ⟨?_,cut hr hcost h rad (n := 1),cut hr hcost h rad (n := 2)⟩
  intro a x _ hx
  exact cut hr hcost h rad (n := 0) a x (Subsingleton.elim _ _) hx

end Whole

/-- The completed first homology vanishes on the entire punctured solid torus. -/
theorem whole_vanish (hr : 0 < r) (hcost : (r:ℝ)*η ≤ 1/32) (h : L.H = univ)
    (rad : ∃ d : ℝ, 0 ≤ d ∧ d < 1 ∧ ∀ u, ‖(L.line.curve u).2.val‖ ≤ d) :
    Subsingleton (punctured L r).H₁ :=
  (punctured L r).vanishing.mpr ((Whole.powerCuts hr hcost h rad).acyclic hr).2.1

end
end WildKnot.Cut.GraphBridge
