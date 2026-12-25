module

public import WildKnot.GraphLabelMap

@[expose] public section

/-!
# The small simplices of a placed graph model

Both smallness tests are intrinsic to the two angle coordinates
downstairs. Projection of a normalized lift is bijective onto these
labels, including degenerate simplices and all of their faces.
-/

namespace WildKnot.Cut.GraphBridge.LabelMap
open Set Topology Standard TubeLift Singular Singular.PathModel
open Orbit (E Space shift shift_val floorHeight)
noncomputable section

variable {η : ℝ} {n : ℕ} {L : Data η} {X : Type} [TopologicalSpace X]
  {p : C(X,Energy.Target)} (F : LabelMap L X p)

def small (η : ℝ) (p : C(X,Energy.Target)) (U : Set X) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, dist (p x).1 (p y).1 ≤ η ∧ dist (p x).2 (p y).2 < 1/3

theorem small_mono {U V : Set X} (h : U ⊆ V) (hv : small η p V) : small η p U :=
  fun x hx y hy => hv x (h hx) y (h hy)

theorem small_near (h : 0 < η) (p : C(X,Energy.Target)) (x : X) :
    ∃ U ∈ 𝓝 x, small η p U := by
  let a := min (η/2) (1/6)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨p ⁻¹' Metric.ball (p x) a,p.continuous.continuousAt (Metric.ball_mem_nhds _ ha),?_⟩
  intro y hy z hz
  have h₁ : dist (p y) (p x) < a := hy
  have h₂ : dist (p x) (p z) < a := by rw [dist_comm]; exact hz
  have h₃ := (dist_triangle (p y) (p x) (p z)).trans_lt (add_lt_add h₁ h₂)
  rw [Prod.dist_eq,max_lt_iff] at h₃
  constructor
  · linarith [show a ≤ η/2 from min_le_left _ _]
  · linarith [show a ≤ 1/6 from min_le_right _ _]

theorem small_base (i : Index L.full (n+1)) : small η p (range (F.base i)) := by
  rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
  constructor
  · rw [dist_eq_norm,← Window.diff_norm,← F.displacement]
    exact abs_sub_le_iff.mpr
      ⟨i.property.1.width _ u.property _ v.property, i.property.1.width _ v.property _ u.property⟩
  · rw [F.phase_base,F.phase_base]
    exact i.property.1.small _ u.property _ v.property

/-- A simplex in a small patch admits a lift of width at most η. -/
theorem lifts (he : η < 1/4) (φ : S X (n+1)) (h : small η p (range φ)) :
    ∃ f : C(Δ (n+1), ℝ), (∀ u, (f u : Angle) = (p (φ u)).1) ∧
      ∀ u v, f u - f v ≤ η := by
  let a := (p (φ (vertex n))).1
  let z (u : Δ (n+1)) := (p (φ u)).1 - a
  have hz (u : Δ (n+1)) : ‖z u‖ ≤ η := by
    unfold z a
    rw [← dist_eq_norm]
    exact (h _ (mem_range_self _) _ (mem_range_self _)).1
  have hc : Continuous fun u => Window.diff (z u) :=
    continuous_iff_continuousAt.mpr fun u =>
      (Window.diff_cont (show ‖z u‖ < 1/2 by linarith [hz u])).comp_of_eq
        ((p.continuous.comp φ.continuous).fst.sub continuous_const).continuousAt rfl
  let f : C(Δ (n+1),ℝ) := ⟨fun u => Window.diff (z u) + Window.diff a,hc.add continuous_const⟩
  have hf (u : Δ (n+1)) : (f u : Angle) = (p (φ u)).1 := by
    change ((Window.diff (z u) + Window.diff a : ℝ) : Angle) = _
    rw [AddCircle.coe_add,Window.diff_coe,Window.diff_coe]
    exact sub_add_cancel _ _
  refine ⟨f,hf,?_⟩
  intro u v
  have hb (w : Δ (n+1)) : |Window.diff (z w)| ≤ η := by rw [Window.diff_norm]; exact hz _
  have ht : |f u - f v| ≤ |(1:ℝ)| /2 := by
    change |Window.diff (z u) + Window.diff a - (Window.diff (z v) + Window.diff a)| ≤ _
    rw [abs_one,abs_le]
    constructor <;> linarith [abs_le.mp (hb u),abs_le.mp (hb v)]
  apply (le_abs_self _).trans
  rw [← (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr ht,AddCircle.coe_sub,hf,hf,← dist_eq_norm]
  exact (h _ (mem_range_self _) _ (mem_range_self _)).1

theorem base_encode {σ : Simplex E (n+1)} (hg : Good L.full σ)
    (φ : S X (n+1)) (hx : ∀ u : Δ (n+1), (p (φ u)).1 = ((σ.val u.val).1 : Angle))
    (hy : ∀ u : Δ (n+1), (F.place (φ u)).2.val = (σ.val u.val).2) :
    F.base (encode hg (not_full _)).1 = φ := by
  let j := (encode hg (not_full _)).1
  apply ContinuousMap.ext
  intro u
  have eq : j.val.val u.val = ((σ.val u.val).1 + ((-⌊floorHeight σ⌋ : ℤ):ℝ),(σ.val u.val).2) :=
    shift_val _ _ u.property
  apply F.emb.injective
  apply Prod.ext
  · rw [← F.height,← F.height]
    change (p (F.base j u)).1 = _
    rw [F.height_base,eq,hx]
    simp
  · apply Subtype.ext
    change (F.place (F.base j u)).2.val = (F.place (φ u)).2.val
    rw [F.place_snd,eq,hy]

theorem small_iff (φ : S X (n+1)) :
    small η p (range φ) ↔ φ ∈ range F.base := by
  refine ⟨fun h => ?_,by rintro ⟨i,rfl⟩; exact F.small_base i⟩
  obtain ⟨f,hf,hw⟩ := lifts F.bound φ h
  let y (u : Δ (n+1)) : Space := (f u, (F.place (φ u)).2)
  have hd (u) : down (y u) = F.place (φ u) := Prod.ext ((hf u).trans (F.height _)) rfl
  have hy (u) : y u ∈ L.H \ range L.line.curve :=
    (F.over _).mpr ⟨_,(hd u).symm⟩
  let z : S E (n+1) := ⟨fun u => diskIncl (y u),
    f.continuous.prodMk (continuous_subtypeVal.comp (F.place.continuous.comp φ.continuous).snd)⟩
  let σ : Simplex E (n+1) := ordinary.symm z
  have he (u : Δ (n+1)) : σ.val u.val = diskIncl (y u) :=
    DFunLike.congr_fun (ordinary.apply_symm_apply z) u
  have hg : Good L.full σ := by
    constructor
    · intro u hu
      exact ⟨_,hy ⟨u,hu⟩,(he ⟨u,hu⟩).symm⟩
    · intro u hu v hv
      rw [show σ.val u = _ from he ⟨u,hu⟩,show σ.val v = _ from he ⟨v,hv⟩]
      exact hw _ _
    · intro u hu v hv
      change dist (L.phase (σ.val u)) (L.phase (σ.val v)) < _
      rw [show σ.val u = _ from he ⟨u,hu⟩,show σ.val v = _ from he ⟨v,hv⟩,
        ← F.phase _ _ (hd _),← F.phase _ _ (hd _)]
      exact (h _ (mem_range_self _) _ (mem_range_self _)).2
  exact ⟨_,F.base_encode hg φ (fun u => by rw [he]; exact (hf u).symm) (fun u => by rw [he]; rfl)⟩

def labels : Labels L X p where
  base := F.base
  injective _ := F.injective
  phase _ := F.phase_base
  height _ := F.height_base
  face _ := F.face_base
  small := small η p
  small_iff _ := F.small_iff
  mono := small_mono
  near := small_near L.line.positive p

end
end WildKnot.Cut.GraphBridge.LabelMap
