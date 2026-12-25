module

public import WildKnot.GraphLabels

@[expose] public section

/-!
# Normalized singular labels for an embedded chart

Given an actual embedding in the solid torus, the narrow simplices of
the lifted complement have intrinsic downstairs labels. The lift of a
small simplex is recovered using a single short branch at its first
vertex and normalized at its minimum height.
-/

namespace WildKnot.Cut.GraphBridge
open Set Topology Standard TubeLift Singular Singular.PathModel
open Orbit (E Space shift shift_val floorHeight)
noncomputable section

variable {η : ℝ} {n : ℕ} {L : Data η} {X : Type} [TopologicalSpace X]
  {p : C(X,Energy.Target)}

structure LabelMap (L : Data η) (X : Type) [TopologicalSpace X] (p : C(X,Energy.Target)) where
  place : C(X,Solid)
  emb : IsEmbedding place
  over : ∀ y : Space, y ∈ L.H \ range L.line.curve ↔ down y ∈ range place
  phase : ∀ y x, down y = place x → (p x).2 = L.phase (diskIncl y)
  height : ∀ x, (p x).1 = (place x).1
  bound : η < 1/4

namespace LabelMap
variable (F : LabelMap L X p)

def point (i : Index L.full (n+1)) (u : Δ (n+1)) : Space :=
  ⟨(i.val.val u.val).1, (i.val.val u.val).2,by
    obtain ⟨y,_,hy⟩ := i.property.1.inside u.val u.property
    rw [← hy]
    exact y.2.property⟩

theorem point_disk (i : Index L.full (n+1)) (u : Δ (n+1)) :
    diskIncl (point i u) = i.val.val u.val := rfl

theorem point_down (i : Index L.full (n+1)) (u : Δ (n+1)) :
    down (point i u) ∈ range F.place := by
  apply (F.over _).mp
  obtain ⟨y,hy,h⟩ := i.property.1.inside u.val u.property
  rw [← diskIncl.injective (h.trans (point_disk i u).symm)]
  exact hy

def base (i : Index L.full (n+1)) : S X (n+1) where
  toFun u := (F.point_down i u).choose
  continuous_toFun := by
    apply F.emb.continuous_iff.mpr
    have hc := (ordinary i.val).continuous
    have hd : Continuous (point i) := hc.fst.prodMk (hc.snd.subtype_mk _)
    have he : Continuous (down (Z := Disk)) :=
      ((AddCircle.continuous_mk' _).comp continuous_fst).prodMk continuous_snd
    exact (he.comp hd).congr (fun u => (F.point_down i u).choose_spec.symm)

theorem place_base (i : Index L.full (n+1)) (u : Δ (n+1)) :
    F.place (F.base i u) = down (point i u) := (F.point_down i u).choose_spec

theorem phase_base (i : Index L.full (n+1)) (u : Δ (n+1)) :
    (p (F.base i u)).2 = L.phase (i.val.val u.val) := F.phase _ _ (F.place_base i u).symm

theorem height_base (i : Index L.full (n+1)) (u : Δ (n+1)) :
    (p (F.base i u)).1 = ((i.val.val u.val).1 : Angle) := by
  rw [F.height,F.place_base]; rfl

theorem place_snd (i : Index L.full (n+1)) (u : Δ (n+1)) :
    (F.place (F.base i u)).2.val = (i.val.val u.val).2 := by
  rw [F.place_base]; rfl

theorem face_base (i : Index L.full (n+2)) (k : Fin (n+2)) :
    F.base (side i k) = PathModel.face (F.base i) k := by
  apply ContinuousMap.ext
  intro u
  apply F.emb.injective
  change F.place (F.base (side i k) u) = F.place (F.base i (faceMap k u))
  rw [F.place_base,F.place_base]
  have e := congrArg (fun s : Simplex E (n+1) => s.val u.val) (side_shift i k)
  change (shift _ _).val u.val = (i.val.face k).val u.val at e
  rw [shift_val _ _ u.property] at e
  change _ = i.val.val (faceMap k u).val at e
  apply Prod.ext
  · change (((side i k).val.val u.val).1 : Angle) = ((i.val.val (faceMap k u).val).1 : Angle)
    rw [← e]
    simp
  · apply Subtype.ext
    have hs := congrArg Prod.snd e
    exact hs

/-- Equality downstairs determines each height difference within the simplex. -/
theorem displacement (i : Index L.full (n+1)) (u v : Δ (n+1)) :
    (i.val.val u.val).1 - (i.val.val v.val).1 =
      Window.diff ((p (F.base i u)).1 - (p (F.base i v)).1) := by
  let a := (i.val.val u.val).1 - (i.val.val v.val).1
  let w := (p (F.base i u)).1 - (p (F.base i v)).1
  have eq : (a : Angle) = w := by
    unfold a w
    rw [F.height_base,F.height_base, AddCircle.coe_sub]
  have h : |a| ≤ η := by
    unfold a
    apply abs_sub_le_iff.mpr
    exact ⟨i.property.1.width _ u.property _ v.property, i.property.1.width _ v.property _ u.property⟩
  have hb : |Window.diff w| ≤ η := by
    rw [Window.diff_norm,← eq,(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
      (by rw [abs_one]; linarith [F.bound])]
    exact h
  have inside (b : ℝ) (hc : |b| ≤ η) : b ∈ Ico (-1/2 : ℝ) (-1/2 + 1) := by
    rw [abs_le] at hc
    constructor <;> linarith [F.bound]
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p:= (1:ℝ)) (inside _ h) (inside _ hb)).mp
    (eq.trans (Window.diff_coe w).symm)

theorem injective : Function.Injective (F.base (n:=n)) := by
  intro i j he
  let v := vertex n
  have h0 : ((i.val.val v.val).1 : Angle) = ((j.val.val v.val).1 : Angle) := by
    rw [← F.height_base i,← F.height_base j,he]
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff 1).mp
    (show (((i.val.val v.val).1 - (j.val.val v.val).1 : ℝ) : Angle) = 0 by
      rw [AddCircle.coe_sub,h0,sub_self])
  rw [zsmul_eq_mul,mul_one] at hk
  have hs : i.val = shift k j.val := by
    apply ordinary.injective
    apply ContinuousMap.ext
    intro u
    change i.val.val u.val = (shift k j.val).val u.val
    rw [shift_val _ _ u.property]
    apply Prod.ext
    · have hm := F.displacement i u v
      rw [he,← F.displacement j] at hm
      change _ = (j.val.val u.val).1 + (k:ℝ)
      linarith
    · exact (F.place_snd i u).symm.trans (by rw [he,F.place_snd])
  have hk' : k = 0 := by
    have h := i.property.2.2
    rw [hs,floorHeight_shift _ j.property.2.1,Int.floor_add_intCast,j.property.2.2,zero_add] at h
    exact h
  apply Subtype.ext
  simpa only [hk',Orbit.shift_zero] using hs

end LabelMap
end
end WildKnot.Cut.GraphBridge
