module

public import Product.BridgeUniv
public import WildKnot.GraphKernel

@[expose] public section
variable {WZ : Type} [NormedAddCommGroup WZ] [NormedSpace ℝ WZ]
set_option linter.unusedSectionVars false
/-!
# Inclusion of a slice into the track complement

Ordinary rational relative fillings above a slightly lower cut suffice.
We subdivide the filling while correcting its prescribed boundary, then
use the finite cut criterion directly on the three relative matrices.
-/

namespace WildKnot
open Set Chains
noncomputable section

private theorem MV.Short.track_onto_zero
    {A B C : MV.Chain} {F : MV.Map A B} {G : MV.Map B C}
    (h : MV.Short F G) (hC : Function.Surjective C.d₁) :
    Function.Surjective F.induced₀ := by
  intro z
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range B.d₁) z
  obtain ⟨y,hy⟩ := hC (G.f₀ x)
  obtain ⟨w,rfl⟩ := h.surj₁ y
  have hz : G.f₀ (x - B.d₁ w) = 0 := by rw [map_sub,← G.comm₁,hy,sub_self]
  obtain ⟨u,hu⟩ := (h.exact₀ _).mp hz
  refine ⟨Submodule.Quotient.mk u,?_⟩
  rw [F.induced₀_mk,Submodule.Quotient.eq,hu]
  exact ⟨-w,by rw [map_neg]; abel⟩


namespace ProductTrack
open Singular
variable {η : ℝ} {r n : ℕ} {L : Data (WZ := WZ) η}

/-- An ordinary filling of relative cycles after lowering the cut by η. -/
def Fill (L : Data (WZ := WZ) η) : Prop :=
  ∀ n : ℕ, n ≤ 2 → ∀ b : ℝ, ∀ x : Chain (E WZ) (n+1),
    x ∈ onSet (n+1) (upper (b+η) ∩ L.H) →
    boundary n x ∈ onSet n (upper (b+η) ∩ L.G) →
    BoundsRel (upper b ∩ L.H) (upper b ∩ L.G) x

theorem onSet_iff {A : Set (E WZ)} {x : Chain (E WZ) n} :
    x ∈ (diskChains (WZ := WZ)).onSet n A ↔ x ∈ onSet n A := by
  change x ∈ onSet n ((diskIncl (WZ := WZ)) '' A) ↔ _
  rw [show (diskIncl (WZ := WZ)) '' A = A from Set.image_id _]

theorem exact_cut (B : Fill L) (hn : n ≤ 2)
    {b : ℝ} {x : Deck.Chain (Index L (n+1))}
    (hx : ∀ p ∈ x.support, (r : ℝ) * (b + η) < Deck.ht r (weight r) p)
    (hz : (matrix L r n).act x = 0) :
    ∃ y, (matrix L r (n+1)).act y = x ∧
      Deck.High r (weight r) ((r:ℝ) * b) y := by
  have ha := absolute_on_cut hx
  have hc := cycle_mod_graph hx hz
  obtain ⟨p,hp,hs⟩ := B n hn b _ (onSet_iff.mp ha) (onSet_iff.mp hc)
  have hm : upper (b+η) ∩ L.H ⊆ upper b ∩ L.H :=
    fun _ h => ⟨lt_trans (lt_add_of_pos_right b L.hη) h.1,h.2⟩
  have hz' := (diskChains (WZ := WZ)).mono _ hm ha
  obtain ⟨k,hk⟩ := subdivide_clean (L := L) (onSet_iff.mpr hp)
  obtain ⟨q,hq,hf,he⟩ := clean_relative k _ _ hz' (clean_abs x)
    (onSet_iff.mpr hp) (onSet_iff.mpr hs) hk
  have h := read_graph (L := L) ((diskChains (WZ := WZ)).mono _ inter_subset_right he)
  rw [map_sub,read_abs,sub_eq_zero] at h
  exact ⟨read L (n+2) q,(act_read hf).trans h.symm,high_read hq⟩

/-- The only analytic restriction is a uniform weight bound for the cut. -/
structure Thin (L : Data (WZ := WZ) η) (r : ℕ) : Prop where
  pos : 0 < r
  cost : (r : ℝ) * η ≤ 3/32
  fill : Fill L

theorem Thin.cut (T : Thin L r) (hn : n ≤ 2) :
    Deck.Cut (matrix L r (n+1)) (matrix L r n) := by
  intro a x hz hx
  let b := a/(r:ℝ) - η
  have hr' : (r:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr T.pos.ne'
  have he : (r:ℝ) * (b + η) = a := by
    rw [show b + η = a/(r:ℝ) by unfold b; ring, mul_div_cancel₀ _ hr']
  obtain ⟨y,hy,hw⟩ := exact_cut T.fill hn (b := b) (by rw [he]; exact hx) hz
  exact ⟨y,hy,hw.weaken (by linarith [T.cost])⟩

theorem Thin.cuts (T : Thin L r) : (skeleton L r).Cuts := by
  refine ⟨?_,T.cut (n := 1) (by decide),T.cut (n := 2) (by decide)⟩
  intro a x _ hx
  exact T.cut (n := 0) (by decide) a x (Subsingleton.elim _ _) hx

/-- Inclusion of the supported part is the kernel of projection. -/
private theorem exact_part (S : Set (Index L.full n))
    (hs : ∀ i : Index L.full n, InGraph L i.val ↔ i ∈ S) :
    Function.Exact (supported (weight r) S).subtype (drop L r n).proj := by
  intro x
  rw [supported_iff]
  constructor
  · intro hx
    exact ⟨⟨x,fun i hi => by_contra fun h => hi ((hs i).mp (hx i h))⟩,rfl⟩
  · rintro ⟨y,rfl⟩ i hi
    exact (hs i).mpr (by_contra fun h => hi (y.property i h))

theorem Thin.supported_comparison (T : Thin L r)
    (P : (skeleton L.full r).cells.Part)
    (h₂ : ∀ i : Index L.full 3, InGraph L i.val ↔ i ∈ P.S₂)
    (h₁ : ∀ i : Index L.full 2, InGraph L i.val ↔ i ∈ P.S₁)
    (h₀ : ∀ i : Index L.full 1, InGraph L i.val ↔ i ∈ P.S₀) :
    Function.Bijective (intoPunctured P).induced ∧
      Function.Surjective (intoPunctured P).induced₀ := by
  have hs : MV.Short (intoPunctured P) (quotientMap L r) :=
    { inj₀ := Subtype.val_injective
      inj₁ := Subtype.val_injective
      inj₂ := Subtype.val_injective
      exact₀ := exact_part P.S₀ h₀
      exact₁ := exact_part P.S₁ h₁
      exact₂ := exact_part P.S₂ h₂
      surj₀ := (drop L r 1).surj
      surj₁ := (drop L r 2).surj
      surj₂ := (drop L r 3).surj }
  obtain ⟨hzero,hone,htwo⟩ := T.cuts.acyclic
  refine ⟨hs.bijective_left hone ?_,hs.track_onto_zero hzero⟩
  intro x hx
  obtain ⟨y,rfl⟩ := (htwo x).mp hx
  obtain ⟨z,rfl⟩ := (drop L r 4).surj y
  exact ⟨((skeleton L.full r).d₃.down.twist (skeleton L.full r).k₃).linear z,
    (skeleton L.full r).relative_square₃ z,(drop_commute (n := 3) z).symm⟩

end ProductTrack
end
end WildKnot
