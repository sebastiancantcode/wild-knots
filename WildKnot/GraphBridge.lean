module

public import WildKnot.GraphBridgeMatrix
public import WildKnot.GraphExcision
public import WildKnot.GraphPowerTwist
public import WildKnot.GraphRetract

@[expose] public section

/-!
# From retraction before puncturing to the relative graph cut

In the placed model there is no need to assume compact-support duality.
Excision gives an ordinary singular filling of the difference with the
positive translate. We subdivide the filling inside the same support,
correct its boundary, and return it to deck coordinates. This gives the
three cut hypotheses for the homotopy of the cubed translation difference.
-/

open Set
namespace WildKnot.Cut.GraphBridge
noncomputable section
open Standard Singular
open Orbit (E Space shift shift_add)
open GraphExcision (T T_gen)

variable {η δ : ℝ} {n r : ℕ} {L : Data η}

/-- All homology assumptions here concern H modulo G *before* removing
the line. The geometric loss δ allows a small height change in a retraction. -/
structure Data.Neighborhood (L : Data η) (δ : ℝ) : Prop where
  radius : ∃ d : ℝ, 0 ≤ d ∧ d < 1 ∧ ∀ u, ‖(L.line.curve u).2.val‖ ≤ d
  inside : range L.line.curve ⊆ interior L.H
  subset : L.G ⊆ L.H
  avoids : L.G ⊆ (range L.line.curve)ᶜ
  fill : ∀ n : ℕ, n ≤ 2 → ∀ a : ℝ,
    diskChains.Kills n (upper (a+δ) ∩ L.H) (upper (a+δ) ∩ L.G)
      (upper a ∩ L.H) (upper a ∩ L.G)

theorem absolute_T (x : Deck.Chain (Index L n)) :
    absolute L n (Deck.translate 1 x) = T n (absolute L n x) := by
  have h : (absolute L n).comp (Deck.translate 1) = (T n).comp (absolute L n) := by
    apply Deck.linear_ext
    intro i k
    rw [LinearMap.comp_apply,LinearMap.comp_apply,Deck.translate_e,
      abs_e,abs_e,T_gen,shift_add]
  exact DFunLike.congr_fun h x

/-- The original cycle need only be narrow. The excision theorem returns
an unrestricted filling, corrected here to preserve the relative boundary. -/
theorem exact_cut (B : L.Neighborhood δ) (hδ : 0 ≤ δ) (hn : n ≤ 2)
    {b : ℝ} {x : Deck.Chain (Index L (n+1))}
    (hx : ∀ p ∈ x.support, (r : ℝ) * (b + 2*η + δ) < Deck.ht r (weight r) p)
    (hz : (matrix L r n).act x = 0) :
    ∃ y, (matrix L r (n+1)).act y = x - Deck.translate 1 x ∧
      Deck.High r (weight r) ((r:ℝ) * b) y := by
  obtain ⟨d,hd,hd',hy⟩ := B.radius
  have hgap : b + 2*η ≤ b + 2*η + δ := le_add_of_nonneg_right hδ
  have ha := absolute_on_cut hx
  have hc := cycle_mod_graph hx hz
  obtain ⟨(p : Chain E (n+2)),hp,hs⟩ :=
    GraphExcision.graph_cut_slack hgap L.period hd hd' hy
      (L.stableH 1) (L.stableG 1) B.inside B.subset B.avoids (B.fill n hn _) ha hc
  let z := x - Deck.translate 1 x
  have ez : absolute L (n+1) z = absolute L (n+1) x - T (n+1) (absolute L (n+1) x) := by
    unfold z
    rw [map_sub,absolute_T]
  have hm : L.line.complement (b + 2*η + δ) ∩ L.H ⊆ L.line.complement b ∩ L.H :=
    fun _ h => ⟨⟨lt_trans (show b < b + 2*η + δ by linarith [L.line.positive]) h.1.1,
      h.1.2⟩,h.2⟩
  have hz' : absolute L (n+1) z ∈ diskChains.onSet (n+1) (L.line.complement b ∩ L.H) := by
    rw [ez]
    exact GraphExcision.diff_mem (A := L.line.complement b ∩ L.H)
      (fun _ h => ⟨GraphExcision.complement_move L.period _ h.1,L.stableH 1 h.2⟩)
      (diskChains.mono _ hm ha)
  obtain ⟨k,hk⟩ := subdivide_clean hp
  rw [← ez] at hs
  obtain ⟨q,hq,hf,he⟩ := clean_relative k _ _ hz' (clean_abs z) hp hs hk
  have h := read_graph (L := L) (diskChains.mono _ inter_subset_right he)
  rw [map_sub,read_abs,sub_eq_zero] at h
  exact ⟨read L (n+2) q,(act_read hf).trans h.symm,high_read hq⟩

theorem cut (hr : 0 < r) (hδ : 0 ≤ δ) (hcost : (r:ℝ) * (2*η+δ) ≤ 3/32)
    (B : L.Neighborhood δ) (hn : n ≤ 2) :
    Deck.GraphCut (matrix L r (n+1)) (matrix L r n) := by
  intro a x hz hx
  let b := a/(r:ℝ) - (2*η + δ)
  have hr' : (r:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have he : (r:ℝ) * (b + 2*η + δ) = a := by
    rw [show b + 2*η + δ = a/(r:ℝ) by unfold b; ring, mul_div_cancel₀ _ hr']
  obtain ⟨y,hy,hw⟩ := exact_cut B hδ hn (b := b) (by rw [he]; exact hx) hz
  exact ⟨y,hy,hw.weaken (by linarith)⟩

theorem cut_zero (hr : 0 < r) (hδ : 0 ≤ δ) (hcost : (r:ℝ) * (2*η+δ) ≤ 3/32)
    (B : L.Neighborhood δ) :
    Deck.GraphCut (matrix L r 1) (Deck.zero r (weight r) Deck.emptyWeight 0) := by
  intro a x _ hx
  exact cut hr hδ hcost B (n := 0) (by decide) a x (Subsingleton.elim _ _) hx

/-- No hypothesis on the homology of H minus the line. -/
theorem powerCuts (hr : 0 < r) (hδ : 0 ≤ δ) (hcost : (r:ℝ) * (2*η+δ) ≤ 3/32)
    (B : L.Neighborhood δ) : (skeleton L r).PowerCuts :=
  ⟨cut_zero hr hδ hcost B,cut hr hδ hcost B (n := 1) (by decide),
    cut hr hδ hcost B (n := 2) (by decide)⟩

/-- A homotopy in the unpunctured pair supplies all required fillings. -/
theorem of_retract (R : GraphRetract L.H L.G δ)
    (hR : ∃ d : ℝ, 0 ≤ d ∧ d < 1 ∧ ∀ u, ‖(L.line.curve u).2.val‖ ≤ d)
    (hi : range L.line.curve ⊆ interior L.H)
    (hg : L.G ⊆ (range L.line.curve)ᶜ) : L.Neighborhood δ :=
  ⟨hR,hi,R.subset,hg,fun n _ a => R.kills_loss n a⟩

/-- The twisted completed narrow relative chains of (H minus Γ, G)
are acyclic through geometric degree two. Only geometric hypotheses appear. -/
theorem acyclic_of_retract (hr : 0 < r) (hδ : 0 ≤ δ)
    (hcost : (r : ℝ) * (2*η+δ) ≤ 3/32)
    (R : GraphRetract L.H L.G δ)
    (hR : ∃ d : ℝ, 0 ≤ d ∧ d < 1 ∧ ∀ u, ‖(L.line.curve u).2.val‖ ≤ d)
    (hi : range L.line.curve ⊆ interior L.H)
    (hg : L.G ⊆ (range L.line.curve)ᶜ) :
    Function.Surjective (skeleton L r).cells.d₁.linear ∧
    Function.Exact (skeleton L r).cells.d₂.linear (skeleton L r).cells.d₁.linear ∧
    Function.Exact ((skeleton L r).d₃.down.twist (skeleton L r).k₃).linear
      (skeleton L r).cells.d₂.linear :=
  (powerCuts hr hδ hcost (of_retract R hR hi hg)).acyclic hr

end
end WildKnot.Cut.GraphBridge
