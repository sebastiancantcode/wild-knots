module

public import Product.Bridge
public import WildKnot.GraphLabelSubset

@[expose] public section
variable {WZ : Type} [NormedAddCommGroup WZ] [NormedSpace ℝ WZ]
set_option linter.unusedSectionVars false


/-!
# Downstairs labels for the narrow orbit complex

The labels retain a normalized lift of every small singular simplex.
This description is independent of path choices for local coefficients.
-/

namespace WildKnot.ProductTrack
noncomputable section
open Set Topology WildKnot.Singular.PathModel
variable {η : ℝ} {n : ℕ} {L : Data (WZ := WZ) η}

theorem not_full (σ : Singular.Simplex (E WZ) (n+1)) : ¬ InGraph L.full σ := by
  intro h
  obtain ⟨p,hp,_⟩ := h (vertex n).val (vertex n).property
  exact hp.elim

def sidePair (i : Index L.full (n+2)) (k : Fin (n+2)) : Index L.full (n+1) × ℤ :=
  encode (i.property.1.face k) (not_full _)

def side (i : Index L.full (n+2)) (k : Fin (n+2)) : Index L.full (n+1) :=
  (sidePair i k).1

theorem side_shift (i : Index L.full (n+2)) (k : Fin (n+2)) :
    Orbit.shift (sidePair i k).2 (side i k).val = i.val.face k :=
  decode_encode _ _

structure Labels (L : Data (WZ := WZ) η) (X : Type) [TopologicalSpace X] (p : C(X,Energy.Target)) where
  base {n : ℕ} : Index L.full (n+1) → S X (n+1)
  injective : ∀ n, Function.Injective (base (n:=n))
  phase : ∀ n i u, (p (base (n:=n) i u)).2 = L.phase (i.val.val u.val)
  height : ∀ n i u, (p (base (n:=n) i u)).1 = ((i.val.val u.val).1 : Angle)
  face : ∀ n i k, base (side (n:=n) i k) = WildKnot.Singular.PathModel.face (base i) k
  small : Set X → Prop
  small_iff : ∀ n (φ : S X (n+1)), small (Set.range φ) ↔ φ ∈ Set.range base
  mono : ∀ {S T}, S ⊆ T → small T → small S
  near : ∀ x : X, ∃ U ∈ 𝓝 x, small U

end
end WildKnot.ProductTrack


/-!
# Normalized singular labels for an embedded chart

Given an actual embedding in the solid torus, the narrow simplices of
the lifted complement have intrinsic downstairs labels. The lift of a
small simplex is recovered using a single short branch at its first
vertex and normalized at its minimum height.
-/

namespace WildKnot.ProductTrack
open Set Topology Standard TubeLift Singular Singular.PathModel
open Orbit (shift shift_val floorHeight)
noncomputable section

variable {η : ℝ} {n : ℕ} {L : Data (WZ := WZ) η} {X : Type} [TopologicalSpace X]
  {p : C(X,Energy.Target)}

structure LabelMap (L : Data (WZ := WZ) η) (X : Type) [TopologicalSpace X] (p : C(X,Energy.Target)) where
  place : C(X,Angle × (Base WZ))
  emb : IsEmbedding place
  over : ∀ y : (E WZ), y ∈ L.H ↔ down y ∈ range place
  phase : ∀ y x, down y = place x → (p x).2 = L.phase ((diskIncl (WZ := WZ)) y)
  height : ∀ x, (p x).1 = (place x).1
  bound : η < 1/4

namespace LabelMap
variable (F : LabelMap L X p)

def point (i : Index L.full (n+1)) (u : Δ (n+1)) : (E WZ) :=
  i.val.val u.val

theorem point_disk (i : Index L.full (n+1)) (u : Δ (n+1)) :
    (diskIncl (WZ := WZ)) (point i u) = i.val.val u.val := rfl

theorem point_down (i : Index L.full (n+1)) (u : Δ (n+1)) :
    down (point i u) ∈ range F.place := by
  apply (F.over _).mp
  obtain ⟨y,hy,h⟩ := i.property.1.inside u.val u.property
  rw [← (diskIncl (WZ := WZ)).injective (h.trans (point_disk i u).symm)]
  exact hy

def base (i : Index L.full (n+1)) : S X (n+1) where
  toFun u := (F.point_down i u).choose
  continuous_toFun := by
    apply F.emb.continuous_iff.mpr
    have hc := (ordinary i.val).continuous
    have hd : Continuous (point i) := hc
    have he : Continuous (down (WZ := WZ)) :=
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
    (F.place (F.base i u)).2 = (i.val.val u.val).2 := by
  rw [F.place_base]; rfl

theorem face_base (i : Index L.full (n+2)) (k : Fin (n+2)) :
    F.base (side i k) = PathModel.face (F.base i) k := by
  apply ContinuousMap.ext
  intro u
  apply F.emb.injective
  change F.place (F.base (side i k) u) = F.place (F.base i (faceMap k u))
  rw [F.place_base,F.place_base]
  have e := congrArg (fun s : Simplex (E WZ) (n+1) => s.val u.val) (side_shift i k)
  change (shift _ _).val u.val = (i.val.face k).val u.val at e
  rw [shift_val _ _ u.property] at e
  change _ = i.val.val (faceMap k u).val at e
  apply Prod.ext
  · change (((side i k).val.val u.val).1 : Angle) = ((i.val.val (faceMap k u).val).1 : Angle)
    rw [← e]
    simp
  · have hs := congrArg Prod.snd e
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
end WildKnot.ProductTrack


/-!
# The small simplices of the track complement

Both smallness tests are intrinsic to the two angle coordinates
downstairs. Projection of a normalized lift is bijective onto these
labels, including degenerate simplices and all of their faces.
-/

namespace WildKnot.ProductTrack.LabelMap
open Set Topology Standard TubeLift Singular Singular.PathModel
open Orbit (shift shift_val floorHeight)
noncomputable section

variable {η : ℝ} {n : ℕ} {L : Data (WZ := WZ) η} {X : Type} [TopologicalSpace X]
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

theorem base_encode {σ : Simplex (E WZ) (n+1)} (hg : Good L.full σ)
    (φ : S X (n+1)) (hx : ∀ u : Δ (n+1), (p (φ u)).1 = ((σ.val u.val).1 : Angle))
    (hy : ∀ u : Δ (n+1), (F.place (φ u)).2 = (σ.val u.val).2) :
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
  · change (F.place (F.base j u)).2 = (F.place (φ u)).2
    rw [F.place_snd,eq,hy]

theorem small_iff (φ : S X (n+1)) :
    small η p (range φ) ↔ φ ∈ range F.base := by
  refine ⟨fun h => ?_,by rintro ⟨i,rfl⟩; exact F.small_base i⟩
  obtain ⟨f,hf,hw⟩ := lifts F.bound φ h
  let y (u : Δ (n+1)) : (E WZ) := (f u, (F.place (φ u)).2)
  have hd (u) : down (y u) = F.place (φ u) := Prod.ext ((hf u).trans (F.height _)) rfl
  have hy (u) : y u ∈ L.H :=
    (F.over _).mpr ⟨_,(hd u).symm⟩
  let z : S (E WZ) (n+1) := ⟨fun u => (diskIncl (WZ := WZ)) (y u),
    f.continuous.prodMk (F.place.continuous.comp φ.continuous).snd⟩
  let σ : Simplex (E WZ) (n+1) := ordinary.symm z
  have he (u : Δ (n+1)) : σ.val u.val = (diskIncl (WZ := WZ)) (y u) :=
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
  near := small_near L.hη p

end
end WildKnot.ProductTrack.LabelMap


/-!
# Matching the two frames of a lifted simplex

A lifted simplex has a real longitude already. Its meridional coordinate
also has a canonical short lift about the branch at the chosen sample.
We compare both with the route lifts at the first vertex. The two
integral offsets give the Laurent multiplier for changing frames.
-/

namespace WildKnot.ProductTrack.Labels
noncomputable section
open Set WildKnot.Singular.PathModel
open WildKnot.Singular (faceMap)
open PathBar (angleRoutes real_lift concat_lift)
open unitInterval

namespace Meridian
open Energy (Target)
def height (x : Target) : ℝ :=
  (real_lift ContinuousMap.snd (angleRoutes.go x) (u := 0) (by simp)).choose

theorem route (x : Target) : ∃ a : Path (0:ℝ) (height x), ∀ t, (a t : Angle) =
    (angleRoutes.go x t).2 :=
  (real_lift ContinuousMap.snd (angleRoutes.go x) (u := 0) (by simp)).choose_spec

theorem height_coe (x : Target) : (height x : Angle) = x.2 := by
  obtain ⟨a,ha⟩ := route x
  simpa using ha 1

def turns {x y : Target} (a : Path x y) : ℤ :=
  Standard.winding ContinuousMap.snd (angleRoutes.close a)

/-- Closing an arbitrary path by the two chosen routes measures precisely
the endpoint discrepancy of the real lift starting at the chosen height. -/
theorem endpoint {x y : Target} (e : Path x y) {z : ℝ} (a : Path (height x) z)
    (ha : ∀ t, (a t : Angle) = (e t).2) :
    z = height y + (turns e : ℝ) := by
  obtain ⟨u,hu⟩ := route x
  obtain ⟨v,hv⟩ := route y
  have hz : (z : Angle) = y.2 := by simpa using ha 1
  let c : Path z (z - height y) :=
    { toFun := fun t => v.symm t + (z - height y)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have hc (t : I) : (c t : Angle) = ((angleRoutes.go y).symm t).2 := by
    change ((v (unitInterval.symm t) + (z - height y) : ℝ) : Angle) =
      (angleRoutes.go y (unitInterval.symm t)).2
    rw [AddCircle.coe_add,AddCircle.coe_sub,hz,height_coe,sub_self,add_zero,hv]
  have he : angleRoutes.close e =
      Standard.loopClass (((angleRoutes.go x).trans e).trans (angleRoutes.go y).symm) := by
    unfold Standard.loopClass
    rw [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm]
    rfl
  let f : C(Target,Angle) := ContinuousMap.snd
  have hl := concat_lift f
    (concat_lift f (p := angleRoutes.go x) (q := e) (a := u) (d := a) hu ha)
    (q := (angleRoutes.go y).symm) (d := c) hc
  unfold turns
  rw [he,Standard.winding_lift _ _ ((u.trans a).trans c).toContinuousMap hl]
  change z = height y + (((u.trans a).trans c) 1 - ((u.trans a).trans c) 0)
  rw [Path.target,Path.source]
  abel

end Meridian

variable {η : ℝ} {X : Type} [TopologicalSpace X] {L : Data (WZ := WZ) η}
    {p : C(X,Energy.Target)} (A : Labels L X p) {n : ℕ}

theorem integer_of_coe {a b : ℝ} (he : (a : Angle) = (b : Angle)) :
    a = b + (⌊a-b⌋ : ℤ) := by
  have hd : ((a-b : ℝ) : Angle) = 0 := by rw [AddCircle.coe_sub,he,sub_self]
  obtain ⟨m,hm⟩ := (AddCircle.coe_eq_zero_iff 1).mp hd
  have h : a-b = (m:ℝ) := by simpa [zsmul_eq_mul] using hm.symm
  rw [h,Int.floor_intCast]
  linarith

def wide (i : Index L.full (n+1)) : C(Δ (n+1), ℝ) :=
  ⟨fun u => (i.val.val u.val).1,(i.val.cont.comp continuous_subtypeVal).fst⟩

def short (i : Index L.full (n+1)) : C(Δ (n+1), ℝ) :=
  let q := ContinuousMap.snd.comp (p.comp (A.base i))
  ⟨fun u => Orbit.representative (angle i) + Window.diff (q u - angle i),
    continuous_const.add (continuous_iff_continuousAt.mpr fun u =>
      (Window.diff_cont (by
        rw [← dist_eq_norm]
        change dist (p (A.base i u)).2 (L.phase (i.val.val (pick i))) < _
        rw [A.phase]
        exact (i.property.1.small _ u.property _ (pick_mem i)).trans (by norm_num))).comp_of_eq
      (q.continuous.continuousAt.sub continuousAt_const) rfl)⟩

theorem short_lift (i : Index L.full (n+1)) (u : Δ (n+1)) :
    (A.short i u : Angle) = (p (A.base i u)).2 := by
  change ((Orbit.representative (angle i) + Window.diff ((p (A.base i u)).2 - angle i) : ℝ) :
    Angle) = _
  rw [AddCircle.coe_add,Orbit.representative_coe,Window.diff_coe,add_sub_cancel]

theorem diff_rep (a b : Angle) (h : dist a b < 1/3) :
    Orbit.representative a + Window.diff (b-a) =
    Orbit.representative b + (Orbit.transport a b : ℝ) := by
  have hm := integer_of_coe (a := Orbit.representative a + Window.diff (b-a))
    (b := Orbit.representative b) (by
      rw [AddCircle.coe_add,Orbit.representative_coe,Orbit.representative_coe,
        Window.diff_coe,add_sub_cancel])
  generalize ⌊Orbit.representative a + Window.diff (b-a) - Orbit.representative b⌋ = k at hm
  have h₁ : |Window.diff (b-a)| < 1/3 := by rwa [Window.diff_norm,← dist_eq_norm,dist_comm]
  have h₂ := (Orbit.error_eq_dist a b).trans_lt h
  rw [abs_lt] at h₁ h₂
  have hl : (-1:ℤ) < k - Orbit.transport a b := by
    exact_mod_cast (show (-1:ℝ) < (k : ℝ) - Orbit.transport a b by linarith)
  have hu : k - Orbit.transport a b < (1:ℤ) := by
    exact_mod_cast (show (k : ℝ) - Orbit.transport a b < 1 by linarith)
  rwa [show Orbit.transport a b = k by omega]

theorem short_eq (i : Index L.full (n+1)) (u : Δ (n+1)) :
    A.short i u = Orbit.representative (p (A.base i u)).2 +
      (Orbit.transport (angle i) (p (A.base i u)).2 : ℝ) := by
  apply diff_rep
  change dist (angle i) (p (A.base i u)).2 < 1/3
  rw [A.phase]
  exact i.property.1.small _ (pick_mem i) _ u.property

theorem wide_face (i : Index L.full (n+2)) (k : Fin (n+2)) (u : Δ (n+1)) :
    wide i (faceMap k u) = wide (side i k) u + ((sidePair i k).2 : ℝ) := by
  have h := congrArg (fun (phi : Singular.Simplex (E WZ) (n+1)) => phi.val u.val) (side_shift i k)
  rw [Orbit.shift_val _ _ u.property] at h
  exact congrArg Prod.fst h.symm

theorem base_face (i : Index L.full (n+2)) (k : Fin (n+2)) (u : Δ (n+1)) :
    A.base i (faceMap k u) = A.base (side i k) u :=
  (ContinuousMap.congr_fun (A.face _ i k) u).symm

theorem phase_close (i : Index L.full (n+1)) (u : Δ (n+1)) :
    dist (angle i) (p (A.base i u)).2 < 1/3 := by
  rw [A.phase]
  exact i.property.1.small _ (pick_mem i) _ u.property

theorem short_face (i : Index L.full (n+2)) (k : Fin (n+2)) (u : Δ (n+1)) :
    A.short i (faceMap k u) = A.short (side i k) u + (twist i (side i k) : ℝ) := by
  have h : dist (angle i) (angle (side i k)) < 1/3 := by
    have h := A.phase_close i (faceMap k ⟨_,pick_mem (side i k)⟩)
    rw [A.base_face,A.phase] at h
    exact h
  have h' := A.phase_close i (faceMap k u)
  rw [A.base_face] at h'
  rw [A.short_eq,A.short_eq,A.base_face,← Orbit.cocycle h (A.phase_close (side i k) u) h',
    Int.cast_add]
  unfold twist
  abel

def sheet (i : Index L.full (n+1)) : ℤ :=
  ⌊wide i (vertex n) - Energy.height (p (A.base i (vertex n)))⌋

def meridian (i : Index L.full (n+1)) : ℤ :=
  ⌊A.short i (vertex n) - Meridian.height (p (A.base i (vertex n)))⌋

theorem sheet_eq (i : Index L.full (n+1)) :
    wide i (vertex n) = Energy.height (p (A.base i (vertex n))) + (A.sheet i : ℝ) :=
  integer_of_coe ((A.height _ i _).symm.trans (Energy.height_coe _).symm)

theorem meridian_eq (i : Index L.full (n+1)) :
    A.short i (vertex n) = Meridian.height (p (A.base i (vertex n))) + (A.meridian i : ℝ) :=
  integer_of_coe ((A.short_lift i _).trans (Meridian.height_coe _).symm)

def factor (r : ℕ) (i : Index L.full (n+1)) : Coeff :=
  MV.multiplier r (A.meridian i) (A.sheet i)

end
end WildKnot.ProductTrack.Labels


/-!
# The change of frame preserves incidences and the filtration

Longitude offsets are measured in deck units. Meridional offsets use the
unique short branch of the phase on a small simplex. Both addition laws
apply to each individual face, including repeated face labels.
-/

namespace WildKnot.ProductTrack.Labels
noncomputable section
open Set WildKnot.Singular.PathModel
open WildKnot.Singular (faceMap)
open PathBar (angleRoutes)
variable {η : ℝ} {X : Type} [TopologicalSpace X] {L : Data (WZ := WZ) η}
    {p : C(X,Energy.Target)} (A : Labels L X p) {n : ℕ}

def segmentImage (i : Index L.full (n+1)) (u : Δ (n+1)) :=
  (segment (vertex n) u).map (p.comp (A.base i)).continuous

theorem wide_shift (i : Index L.full (n+1)) (u : Δ (n+1)) :
    wide i u - (A.sheet i : ℝ) = Energy.height (p (A.base i u)) +
      (Energy.turns (A.segmentImage i u) : ℝ) := by
  let γ := segment (vertex n) u
  let a : Path (Energy.height (p (A.base i (vertex n)))) (wide i u - (A.sheet i : ℝ)) := {
    toFun t := wide i (γ t) - (A.sheet i : ℝ)
    continuous_toFun := ((wide i).continuous.comp γ.continuous).sub continuous_const
    source' := by rw [Path.source,A.sheet_eq,add_sub_cancel_right]
    target' := by rw [Path.target] }
  apply Energy.endpoint (A.segmentImage i u) a
  intro t
  change ((wide i (γ t) - (A.sheet i : ℝ) : ℝ) : Angle) = (p (A.base i (γ t))).1
  rw [AddCircle.coe_sub,A.height]
  simp [wide]

theorem short_shift (i : Index L.full (n+1)) (u : Δ (n+1)) :
    A.short i u - (A.meridian i : ℝ) = Meridian.height (p (A.base i u)) +
      (Meridian.turns (A.segmentImage i u) : ℝ) := by
  let γ := segment (vertex n) u
  let a : Path (Meridian.height (p (A.base i (vertex n)))) (A.short i u - (A.meridian i : ℝ)) := {
    toFun t := A.short i (γ t) - (A.meridian i : ℝ)
    continuous_toFun := ((A.short i).continuous.comp γ.continuous).sub continuous_const
    source' := by rw [Path.source,A.meridian_eq,add_sub_cancel_right]
    target' := by rw [Path.target] }
  apply Meridian.endpoint (A.segmentImage i u) a
  intro t
  change ((A.short i (γ t) - (A.meridian i : ℝ) : ℝ) : Angle) = (p (A.base i (γ t))).2
  simp [A.short_lift]

theorem deck_factor (i : Index L.full (n+2)) (k : Fin (n+2)) :
    A.sheet i + Energy.turns (A.segmentImage i (faceMap k (vertex n))) =
      A.sheet (side i k) + (sidePair i k).2 := by
  have h := A.wide_shift i (faceMap k (vertex n))
  rw [wide_face,A.sheet_eq,A.base_face] at h
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_add,Int.cast_add]
  linarith

theorem twist_factor (i : Index L.full (n+2)) (k : Fin (n+2)) :
    A.meridian i + Meridian.turns (A.segmentImage i (faceMap k (vertex n))) =
      A.meridian (side i k) + twist i (side i k) := by
  have h := A.short_shift i (faceMap k (vertex n))
  rw [A.short_face,A.meridian_eq,A.base_face] at h
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_add,Int.cast_add]
  linarith

theorem incidence_factor (r : ℕ) (i : Index L.full (n+2)) (k : Fin (n+2)) :
    A.factor r i * Energy.character r
      (route angleRoutes (p.comp (A.base i)) (faceMap k (vertex n))) =
      A.factor r (side i k) * MV.multiplier r (twist i (side i k)) (sidePair i k).2 := by
  change MV.multiplier r _ _ * MV.multiplier r
      (Meridian.turns (A.segmentImage i (faceMap k (vertex n))))
      (Energy.turns (A.segmentImage i (faceMap k (vertex n)))) =
      MV.multiplier r _ _ * _
  rw [← MV.multiplier_add,← MV.multiplier_add,A.deck_factor,A.twist_factor]

theorem profile_value (P : Energy.Adaptive.Profile p n)
    (i : Index L.full (n+1)) (u : Δ (n+1)) :
    wide i u = P.L (A.base i) u + (A.sheet i : ℝ) := by
  rw [Energy.Adaptive.shift]
  exact sub_eq_iff_eq_add.mp (A.wide_shift i u)

theorem profile_min (P : Energy.Adaptive.Profile p n) (i : Index L.full (n+1)) :
    Orbit.floorHeight i.val = P.lo (A.base i) + (A.sheet i : ℝ) := by
  have hm := least i.property.2.1
  obtain ⟨u,hu,hmin⟩ := hm.1
  obtain ⟨v,hv⟩ := P.attain (A.base i)
  apply le_antisymm
  · rw [hv,← A.profile_value]
    exact hm.2 ⟨v.val,v.property,rfl⟩
  · rw [← hmin]
    change _ ≤ wide i ⟨u,hu⟩
    rw [A.profile_value P]
    exact add_le_add_left (P.le _ _) _

def zeroProfile (p : C(X,Energy.Target)) : Energy.Adaptive.Profile p 0 where
  L φ := ContinuousMap.const _ (Energy.height (p (point φ)))
  lo φ := Energy.height (p (point φ))
  lifts φ u := by rw [unique_vertex u]; exact Energy.height_coe _
  start _ := rfl
  le _ _ := le_rfl
  attain _ := ⟨vertex 0,rfl⟩

theorem weight_factor (P : Energy.Adaptive.Profile p n) (r : ℕ)
    (i : Index L.full (n+1)) :
    P.lo (A.base i) * r + ((A.factor r i).order : ℝ) = weight r i := by
  rw [factor,MV.multiplier_order,Int.cast_mul,Int.cast_natCast,weight,A.profile_min P]
  ring

end
end WildKnot.ProductTrack.Labels

namespace WildKnot.ProductTrack
noncomputable section
open Singular
variable {η : ℝ} {n : ℕ} {L : Data (WZ := WZ) η}
def projected (r : ℕ) (j : Index L n) : Chain (E WZ) n →+ Coeff where
  toFun x := (Deck.project r (weight r) (read L n x)).val j
  map_zero' := by simp
  map_add' _ _ := by simp
end
end WildKnot.ProductTrack


/-!
# Matrix comparison including degenerate faces

The angular covering matrix followed by the frame change agrees with
the twisted path boundary. Comparison is made before summing over
faces, so it is unaffected by identifications among faces.
-/

namespace WildKnot.ProductTrack.Labels
noncomputable section
open Set WildKnot.Singular.PathModel
open WildKnot.Singular (faceMap)
open PathBar (angleRoutes)
open Chains
variable {η : ℝ} {X : Type} [TopologicalSpace X] {L : Data (WZ := WZ) η}
    {p : C(X,Energy.Target)} (A : Labels L X p) {n : ℕ} (r : ℕ)

theorem one_face (i : Index L.full (n+2)) (k : Fin (n+2))
    (j : Index L.full (n+1)) :
    A.factor r i *
      (Pullback.act p angleRoutes (Energy.character r) (Singular.Param.faceIn k)
        (Pullback.basis (A.base i))) (A.base j) =
    A.factor r j * (projected r j (Singular.gen (i.val.face k)) * t ^ twist i j) := by
  classical
  rw [Pullback.act_face,← A.face,Finsupp.smul_apply,smul_eq_mul]
  change _ = A.factor r j *
    ((Deck.project r (weight r) (read L.full _ (Singular.gen (i.val.face k)))).val j *
      t ^ twist i j)
  rw [read_gen,atom_good (i.property.1.face k) (not_full _)]
  change _ = A.factor r j *
      ((Deck.project r (weight r) (Deck.e (side i k) (sidePair i k).2)).val j * t ^ twist i j)
  rw [Deck.project_e,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,Deck.unit_val]
  by_cases h : j = side i k
  · subst j
    simp only [Pullback.basis,Finsupp.single_eq_same,ite_true,mul_one]
    rw [A.incidence_factor,MV.multiplier,mul_comm (t ^ _)]
  · simp only [Pullback.basis,Finsupp.single_eq_of_ne ((A.injective n).ne h),h,ite_false,
      mul_zero,zero_mul]

theorem all_faces (i : Index L.full (n+2)) (j : Index L.full (n+1)) :
    A.factor r i *
      (Pullback.d p angleRoutes (Energy.character r) n (Pullback.basis (A.base i))) (A.base j) =
    A.factor r j * ((matrix L.full r (n+1)).down.twist twist).entry i j := by
  change _ = A.factor r j *
    (projected r j (Singular.boundary (n+1) (Singular.gen i.val)) * t ^ twist i j)
  rw [Pullback.d_apply,Finsupp.finsetSum_apply,Singular.boundary_gen,map_sum,Finset.sum_mul,
    Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finsupp.smul_apply,map_rat_smul,smul_mul_assoc,mul_smul_comm,mul_smul_comm,A.one_face]

theorem dom_equiv {I J : Type} (e : I ≃ J) (x : I →₀ Coeff) (i : I) :
    (Finsupp.domLCongr e : (I →₀ Coeff) ≃ₗ[Coeff] (J →₀ Coeff)) x (e i) = x i := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,Finsupp.add_apply,Finsupp.add_apply,hx,hy]
  | single j a => simp [Finsupp.single_apply]

theorem vertices (i : Index L.full 2) (j : Index L.full 1) :
    A.factor r i * (Energy.cells p r).d₁.entry (edge (A.base i)) (point (X:=X) (A.base j)) =
    A.factor r j * (skeleton L.full r).cells.d₁.entry i j := by
  have h := A.all_faces r i j
  rw [← dom_equiv point,← show Pullback.verts = Finsupp.domLCongr (point (X:=X)) from rfl,
    Pullback.d₁_comm,Pullback.arrows_basis] at h
  exact h

theorem edges (i : Index L.full 3) (j : Index L.full 2) :
    A.factor r i * (Energy.cells p r).d₂.entry (simplex (A.base i)) (edge (A.base j)) =
    A.factor r j * (skeleton L.full r).cells.d₂.entry i j := by
  have h := A.all_faces r i j
  rw [← dom_equiv edge,← show Pullback.arrows = Finsupp.domLCongr (edge (X:=X)) from rfl,
    Pullback.d₂_comm,Pullback.triangles_basis] at h
  exact h

theorem face_exists {i : Index L.full (n+2)} {j : Index L.full (n+1)}
    (h : ((matrix L.full r (n+1)).down.twist twist).entry i j ≠ 0) :
    ∃ k, j = side i k := by
  have hu : (Deck.project r (weight r)
      (read L.full (n+1) (Singular.boundary (n+1) (Singular.gen i.val)))).val j ≠ 0 :=
    left_ne_zero_of_mul h
  obtain ⟨d,hd⟩ := Orbit.projected_support hu
  obtain ⟨k,hk⟩ := Orbit.face_of_support (read_support hd)
  refine ⟨k,?_⟩
  have he : decode (j,d) = decode (sidePair i k) := hk.symm.trans (side_shift i k).symm
  have h' : (j,d) = sidePair i k := (representatives L.full (n+1)).injective (Subtype.ext he)
  exact congrArg Prod.fst h'

include A in
theorem below {i : Index L.full (n+2)} {j : Index L.full (n+1)}
    (h : ((matrix L.full r (n+1)).down.twist twist).entry i j ≠ 0) :
    range (A.base j) ⊆ range (A.base i) := by
  obtain ⟨k,rfl⟩ := face_exists r h
  rw [A.face]
  rintro _ ⟨u,rfl⟩
  exact ⟨faceMap k u,rfl⟩

end
end WildKnot.ProductTrack.Labels


/-!
# Refinement from arbitrary singular maps to the narrow labels

For every subset of the original space, relative neighborhoods are
obtained by intersecting a small neighborhood with this subset.
Consequently the same adaptive subdivision applies to either end of the
track and to the whole track, with no openness restriction.
-/

namespace WildKnot.ProductTrack.Labels
open Set Topology Energy PathBar Chains
noncomputable section

variable {η : ℝ} {n : ℕ} {L : Data (WZ := WZ) η} {X : Type} [TopologicalSpace X]
  {p : C(X,Energy.Target)} (A : Labels L X p) (r : ℕ) (U : Set X)

def narrow : (cells p r).Part where
  S₀ := U
  S₁ := {e : Arrow X | range e.p ⊆ U ∧ A.small (range e.p)}
  S₂ := {f : C(Δ,X) | range f ⊆ U ∧ A.small (range f)}
  face₂ f hf e h := ⟨(faces p r f e h).1.trans hf.1,A.mono (faces p r f e h).1 hf.2⟩
  face₁ e he x h := he.1 (endpoints p r e x h).1

def family : Adaptive.Family X where
  U := U
  J := {V : Set X // V ⊆ U ∧ A.small V}
  V := Subtype.val
  sub i := i.property.1
  cover x _ := by
    obtain ⟨V,hv,hs⟩ := A.near x
    exact ⟨⟨U ∩ V,inter_subset_left,A.mono inter_subset_right hs⟩,
      inter_mem_nhdsWithin _ hv⟩

theorem small_family (V : Set X) : V ⊆ U ∧ A.small V ↔ (A.family U).Small V := by
  constructor
  · exact fun h => ⟨⟨V,h⟩,Subset.rfl⟩
  · rintro ⟨i,h⟩
    exact ⟨h.trans i.property.1,A.mono h i.property.2⟩

def refinement : (A.narrow r U).Refinement (Energy.part p r U) :=
  (A.family U).refinement p r _ _ (fun _ h => h)
    (fun _ => A.small_family _ _) (fun _ => A.small_family _ _)
    (fun _ => Iff.rfl) (fun _ => Iff.rfl)

def narrowEquiv : (A.narrow r U).H₁ ≃ₗ[Coeff] (Energy.part p r U).H₁ :=
  (A.refinement r U).equiv

def narrowEquiv₀ :
    (A.narrow r U).complex.H₀ ≃ₗ[Coeff] (Energy.part p r U).complex.H₀ :=
  (A.refinement r U).equiv₀ (fun _ h => h)

/-- Finite cycles admit finite narrow representatives of the same class. -/
theorem finite_narrow (z : (Energy.part p r U).complex.C₁)
    (hz : (Energy.part p r U).complex.d₁ z = 0)
    (hf : z.val ∈ finSupp (cells p r).w₁) :
    ∃ (y : (A.narrow r U).complex.C₁) (hy : (A.narrow r U).complex.d₁ y = 0),
      y.val ∈ finSupp (cells p r).w₁ ∧
      A.narrowEquiv r U ((A.narrow r U).complex.cls y hy) =
        (Energy.part p r U).complex.cls z hz := by
  let B := A.refinement r U
  let y : (A.narrow r U).complex.C₁ :=
    ⟨B.P.linear z.val,B.P.maps_supported B.small₁ z.property⟩
  have h := B.moved z.val z.property
  have hy : (A.narrow r U).complex.d₁ y = 0 := by
    have hz' : (cells p r).d₁.linear z.val = 0 := congrArg Subtype.val hz
    have he := congrArg (cells p r).d₁.linear h
    rw [map_add,Cells.square,zero_add,hz'] at he
    exact Subtype.ext he
  refine ⟨y,hy,B.P.maps_finSupp hf,?_⟩
  change B.inclusion.induced _ = _
  rw [MV.Map.induced_cls,eq_comm,MV.Chain.cls_eq]
  exact ⟨⟨B.K.linear z.val,B.K.maps_supported B.stays z.property⟩,
    Subtype.ext (eq_sub_of_add_eq h)⟩

end
end WildKnot.ProductTrack.Labels


/-!
# Comparison of the orbit complex with the path complex on each subspace

Restriction to any subspace is defined using simplex images. Its completed
homology identifies with the unrestricted path homology of the same piece
by the bounded diagonal comparison and adaptive subdivision.
-/

namespace WildKnot.ProductTrack.Labels
noncomputable section
open Set WildKnot.Singular.PathModel Chains
variable {η : ℝ} {X : Type} [TopologicalSpace X] {L : Data (WZ := WZ) η}
    {p : C(X,Energy.Target)} (A : Labels L X p) (r : ℕ) (U : Set X)

def part : (skeleton L.full r).cells.Part where
  S₂ := {i | range (A.base (n:=2) i) ⊆ U}
  S₁ := {i | range (A.base (n:=1) i) ⊆ U}
  S₀ := {i | range (A.base (n:=0) i) ⊆ U}
  face₂ i hi j h := (A.below r (n:=1) (i:=i) (j:=j) h).trans hi
  face₁ i hi j h := (A.below r (n:=0) (i:=i) (j:=j) h).trans hi

variable {n : ℕ} {α : Type} (e : S X (n+1) ≃ α) (B : Set α)
    (he : ∀ φ, e φ ∈ B ↔ range φ ⊆ U ∧ A.small (range φ))

include he in
def matched : {i : Index L.full (n+1) | range (A.base i) ⊆ U} ≃ B :=
  Equiv.ofBijective
    (fun i => ⟨e (A.base i.val),(he _).mpr ⟨i.property,(A.small_iff n _).mpr
      ⟨i.val,rfl⟩⟩⟩) (by
    constructor
    · intro i j h
      exact Subtype.ext (A.injective n (e.injective (congrArg Subtype.val h)))
    · rintro ⟨y,hy⟩
      obtain ⟨φ,rfl⟩ := e.surjective y
      obtain ⟨hu,hs⟩ := (he _).mp hy
      obtain ⟨i,rfl⟩ := (A.small_iff n _).mp hs
      exact ⟨⟨i,hu⟩,rfl⟩)

include he in
def frame (P : Energy.Adaptive.Profile p n) (w : α → ℝ) (hw : ∀ φ,w (e φ)=P.lo φ*r) :
    Chains.Gauge (weight r) w {i : Index L.full (n+1) | range (A.base i) ⊆ U} B where
  index := A.matched U e B he
  factor i := A.factor r i.val
  nonzero _ := MV.multiplier_ne _ _ _
  loss := 0
  bound i := by
    change |w (e (A.base i.val)) + ((A.factor r i.val).order : ℝ) - weight r i.val| ≤ 0
    rw [hw,A.weight_factor,sub_self,abs_zero]

theorem point_iff (φ : S X 1) : point φ ∈ U ↔ range φ ⊆ U ∧ A.small (range φ) := by
  have h : range φ = {point φ} := by
    ext x
    constructor
    · rintro ⟨u,rfl⟩
      rw [unique_vertex u]
      rfl
    · rintro rfl
      exact ⟨vertex 0,rfl⟩
  obtain ⟨V,hv,hs⟩ := A.near (point φ)
  rw [h,singleton_subset_iff]
  exact ⟨fun hu => ⟨hu,A.mono (singleton_subset_iff.mpr (mem_of_mem_nhds hv)) hs⟩,And.left⟩

def gauge : (A.part r U).Gauge (A.narrow r U) where
  g₂ := A.frame r U (n:=2) simplex (A.narrow r U).S₂ (fun φ => by
      rw [← simplex_range]; rfl) (Energy.Adaptive.sheet p) (Energy.wt₂ p r) (fun _ => rfl)
  g₁ := A.frame r U (n:=1) edge (A.narrow r U).S₁ (fun φ => by
      rw [← edge_range]; rfl) (Energy.Adaptive.line p) (Energy.wt₁ p r) (fun _ => rfl)
  g₀ := A.frame r U (n:=0) point U (A.point_iff U) (zeroProfile p) (Energy.wt₀ p r) (fun _ => rfl)
  compat₂ i j := A.edges r i.val j.val
  compat₁ i j := A.vertices r i.val j.val

def partEquiv : (A.part r U).H₁ ≃ₗ[Coeff] (Energy.part p r U).H₁ :=
  (A.gauge r U).equiv.trans (A.narrowEquiv r U)

def partEquiv₀ : (A.part r U).complex.H₀ ≃ₗ[Coeff] (Energy.part p r U).complex.H₀ :=
  (A.gauge r U).equiv₀.trans (A.narrowEquiv₀ r U)

end
end WildKnot.ProductTrack.Labels
