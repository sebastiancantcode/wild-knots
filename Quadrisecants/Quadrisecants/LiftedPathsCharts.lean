import Quadrisecants.LiftedPathsSheets
import Quadrisecants.PeriodCharts

/-!
# The source refinement over every target chart

Split each preimage by the side and the label at the starting point
of the target chart's preferred path. The starting label is locally
constant, even when the two open sides have disconnected intersection.
-/

namespace Quadrisecants.LiftedPaths.Routes
open CategoryTheory Trace Projective AffinePeriod Set Path.Homotopic.Quotient
open scoped Topology
noncomputable section

variable {X Y ι Γ : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {o : Y} {U : ι → Set Y} [Group Γ] {F : BasedFrame o U} {k : ι}
  {φ : FundamentalGroup Y o →* Γ} {f : X → Y} {hf : Continuous f} (r : Routes F k φ hf)

local notation "Idx" => (Bool × ι × Γ)

def chart (a : Idx) : Set X :=
  {x | x ∈ r.side a.1 ∧ f x ∈ U a.2.1 ∧
    φ (F.change k a.2.1 (f x)) * a.2.2 = r.h a.1 x}

theorem chart_cover (i : ι) (x : X) (hx : f x ∈ U i) :
    ∃ a : Idx, a.2.1 = i ∧ x ∈ r.chart a := by
  obtain ⟨s, hs⟩ := r.cover x
  exact ⟨(s, i, (φ (F.change k i (f x)))⁻¹ * r.h s x), rfl, hs, hx, mul_inv_cancel_left _ _⟩

theorem leg_word (F : BasedFrame o U) (k i : ι) (y : Y) :
    F.word (F.r i y) k k = F.change k i y := by
  rw [BasedFrame.change, BasedFrame.word, BasedFrame.word, F.based, refl_trans, trans_refl]

theorem chart_open [LocallyPathConnectedSpace X] (op : ∀ i, IsOpen (U i))
    (a : Idx) : IsOpen (r.chart a) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  let V := r.side a.1 ∩ f ⁻¹' (U a.2.1)
  have hv : IsOpen V := (r.op _).inter ((op _).preimage hf)
  apply Filter.mem_of_superset (pathComponentIn_mem_nhds (hv.mem_nhds
    (show x ∈ V from ⟨hx.1, hx.2.1⟩)))
  rintro y ⟨p, hp⟩
  have hy : y ∈ V := p.target ▸ hp 1
  refine ⟨hy.1, hy.2, ?_⟩
  have h := r.along a.1 p (fun t => (hp t).1)
  rw [← hx.2.2, ← mul_assoc, ← map_mul, ← leg_word, ← F.word_trans,
    F.along a.2.1 (p.map hf) (fun t => (hp t).2), leg_word] at h
  exact h

def leg (a : Idx) (x : X) (hx : x ∈ r.chart a) :
    (⟨o, a.2.2⟩ : Point F k φ) ⟶ r.point a.1 x :=
  ⟨F.r a.2.1 (f x), by
    change φ (F.word (F.r a.2.1 (f x)) k k) * a.2.2 = r.h a.1 x
    rw [leg_word]
    exact hx.2.2⟩

theorem leg_along (a : Idx) {x y : X} (p : Path x y)
    (hx : x ∈ r.chart a) (hy : y ∈ r.chart a) (hp : ∀ t, p t ∈ r.chart a) :
    r.leg a x hx ≫ r.move a.1 p (fun t => (hp t).1) = r.leg a y hy :=
  LiftedPaths.ext _ _ (F.along a.2.1 (p.map hf) (fun t => (hp t).2.1))

theorem coordinate (a : Idx) (x : X) (ha : x ∈ r.chart a) :
    (r.h a.1 x)⁻¹ * φ (F.change k a.2.1 (f x)) = a.2.2⁻¹ := by
  rw [← ha.2.2, mul_inv_rev, inv_mul_cancel_right]

variable {R E M : Type*} [Ring R] [AddCommGroup E] [Module R E] [Module ℚ E]
  [AddCommGroup M] [Module R M] [Module ℚ M] (L : Γ →* R) (q : E →ₗ[R] M)
  {u : FundamentalGroup Y o → M} (hu : Crossed (L.comp φ) u)

theorem sheet_linear (s t : Bool) (x : X) (v : E) :
    (r.sheets L q hu).linear s t x v = L ((r.h s x)⁻¹ * r.h t x) • v := by
  cases s <;> cases t
  · rw [inv_mul_cancel, map_one, one_smul]; rfl
  · change L (r.label x)⁻¹ • v = _
    rw [label, mul_inv_rev, inv_inv]
  · rfl
  · rw [inv_mul_cancel, map_one, one_smul]; rfl

theorem sheet_target (s t : Bool) (x : X) (v : M) :
    (r.sheets L q hu).target s t x v = L ((r.h s x)⁻¹ * r.h t x) • v := by
  cases s <;> cases t
  · rw [inv_mul_cancel, map_one, one_smul]; rfl
  · change L (r.label x)⁻¹ • (v + -0) = _
    rw [neg_zero, add_zero, label, mul_inv_rev, inv_inv]
  · exact add_zero _
  · rw [inv_mul_cancel, map_one, one_smul]; rfl

theorem chart_linear (a b : Idx) (x : X) (ha : x ∈ r.chart a) (hb : x ∈ r.chart b)
    (v : E) :
    (r.sheets L q hu).linear a.1 b.1 x (act L E b.2.2⁻¹ v) =
      act L E a.2.2⁻¹ (F.linear (L.comp φ) E a.2.1 b.2.1 (f x) v) := by
  rw [r.sheet_linear]
  change L _ • L b.2.2⁻¹ • v = L a.2.2⁻¹ • L (φ (F.change a.2.1 b.2.1 (f x))) • v
  rw [← mul_smul, ← mul_smul, ← map_mul, ← map_mul, mul_assoc,
    ← hb.2.2, mul_inv_cancel_right, ← F.change_mul k a.2.1 b.2.1,
    map_mul φ, ← mul_assoc, r.coordinate a x ha]

theorem chart_origin (a b : Idx) (x : X) (ha : x ∈ r.chart a) (hb : x ∈ r.chart b) :
    (r.sheets L q hu).target a.1 b.1 x (0 + (transport F k φ L hu).shift (r.leg b x hb)) =
      0 + (transport F k φ L hu).shift (r.leg a x ha) +
        act L M a.2.2⁻¹ (F.offset u a.2.1 b.2.1 (f x)) := by
  rw [r.sheet_target, zero_add, zero_add]
  change L _ • L (r.h b.1 x)⁻¹ • u (F.word (F.r b.2.1 (f x)) k k) =
    L (r.h a.1 x)⁻¹ • u (F.word (F.r a.2.1 (f x)) k k) +
      L a.2.2⁻¹ • u (F.change a.2.1 b.2.1 (f x))
  rw [leg_word, leg_word, ← mul_smul, ← map_mul, mul_inv_cancel_right,
    ← F.change_mul k a.2.1 b.2.1, hu, smul_add, ← mul_smul,
    MonoidHom.comp_apply, ← map_mul, r.coordinate a x ha]

/-- The full two-sheet chart input for the gluing and transfer theorem.
Only the original target frame, the coefficient data and routes occur. -/
def charts [LocallyPathConnectedSpace X] (op : ∀ i, IsOpen (U i)) :
    Charts (action F k φ L q hu) f U (F.linear (L.comp φ) E) (F.offset u) where
  B := r.sheets L q hu
  κ := Idx
  τ a := a.2.1
  V := r.chart
  opens := r.chart_open op
  sub _ _ h := h.2.1
  cover := r.chart_cover
  s a := a.1
  side _ _ h := h.1
  center a := ⟨o, a.2.2⟩
  leg := r.leg
  along := r.leg_along
  L a := act L E a.2.2⁻¹
  N a := act L M a.2.2⁻¹
  compat a v := q.map_smul (L a.2.2⁻¹) v
  linear := r.chart_linear L q hu
  m _ := 0
  origin := r.chart_origin L q hu

end
end Quadrisecants.LiftedPaths.Routes
