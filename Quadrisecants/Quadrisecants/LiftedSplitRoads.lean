import Quadrisecants.LiftedSplitRule
import Quadrisecants.VanKampenRoads

/-!
# Continuous group labels by closing paths at a basepoint

The two path systems are chosen to agree on the overlap. Inverting
their readings converts from the path convention in FundamentalGroup
to the left-to-right convention for edge words.
-/

namespace Quadrisecants.LiftedSplit.Grid.Twist
open Set VanKampen unitInterval
noncomputable section

variable {U W : Set Space} {x : U} {H : Type*} [Group H]

theorem compatible_roads (sub : U ⊆ W) (cu : IsPathConnected U) (cw : IsPathConnected W)
    (x : U) : ∃ (R : Roads x) (T : Roads (ContinuousMap.inclusion sub x)),
      ∀ z, (R.r z).map (ContinuousMap.inclusion sub).continuous =
        T.r (ContinuousMap.inclusion sub z) := by
  classical
  let _ : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp cu
  let _ : PathConnectedSpace W := isPathConnected_iff_pathConnectedSpace.mp cw
  let inc := ContinuousMap.inclusion sub
  let r : ∀ z, Path x z := fun z => if h : z = x then (Path.refl x).cast rfl h
    else PathConnectedSpace.somePath x z
  have e : r x = Path.refl x := by simp [r]
  let t : ∀ z : W, Path (inc x) z := fun z =>
    if h : z.val ∈ U then (r ⟨z.val,h⟩).map inc.continuous
    else PathConnectedSpace.somePath (inc x) z
  have same (z : U) : (r z).map inc.continuous = t (inc z) := by
    unfold t
    erw [dite_eq_left (show (inc z).val ∈ U from z.property)]
    rfl
  refine ⟨⟨r,e⟩, ⟨t, ?_⟩, same⟩
  change t (inc x) = _
  rw [← same, e]
  rfl

def restrict (p : C(I, Space)) (h : ∀ a, p a ∈ U) : C(I,U) :=
  ⟨fun a => ⟨p a,h a⟩, p.continuous.subtype_mk _⟩

variable (R : Roads x) (e : FundamentalGroup U x →* H)

open Classical in
def read (p : C(I,Space)) : H :=
  if h : ∀ a, p a ∈ U then (R.read e (restrict p h))⁻¹ else 1

theorem read_lift {p : C(I,Space)} (q : C(I,U)) (h : ∀ a, (q a).val = p a) :
    read R e p = (R.read e q)⁻¹ := by
  have mem (a) : p a ∈ U := (h a) ▸ (q a).property
  rw [read, dite_eq_left mem, show restrict p mem = q from
    ContinuousMap.ext fun a => Subtype.ext (h a).symm]

theorem read_split {a b : Space} (r : Path a b) (hr : range r ⊆ U) (i j k : I) :
    read R e (r.subpath i j).toContinuousMap * read R e (r.subpath j k).toContinuousMap =
      read R e (r.subpath i k).toContinuousMap := by
  let q : Path (⟨a,hr ⟨0,r.source⟩⟩ : U) ⟨b,hr ⟨1,r.target⟩⟩ :=
    ⟨restrict r.toContinuousMap (fun a => hr (mem_range_self a)),
      Subtype.ext r.source, Subtype.ext r.target⟩
  have lift (u v : I) : read R e (r.subpath u v).toContinuousMap =
      (R.read e (q.subpath u v).toContinuousMap)⁻¹ :=
    read_lift R e _ (fun _ => rfl)
  rw [lift, lift, lift, R.read_path, R.read_path, R.read_path,
    ← mul_inv_rev, ← map_mul, ← R.word_trans, Path.Homotopic.mk_subpath_trans_mk_subpath]

theorem read_convex (D : Set Space) (cv : Convex ℝ D) (sub : D ⊆ U) :
    ∃ d : Space → H, ∀ p : C(I,Space), (∀ i, p i ∈ D) →
      read R e p = (d (p 0))⁻¹ * d (p 1) := by
  classical
  rcases D.eq_empty_or_nonempty with h|h
  · subst D
    exact ⟨fun _ => 1, fun _ hp => (hp 0).elim⟩
  let _ := cv.contractibleSpace h
  obtain ⟨d,hd⟩ := R.exact e (ContinuousMap.inclusion sub)
  refine ⟨fun a => if h : a ∈ D then (d ⟨a,h⟩)⁻¹ else 1, ?_⟩
  intro p hp
  let q := restrict p hp
  let g := (ContinuousMap.inclusion sub).comp q
  have hq : R.read e g * d (q 0) = d (q 1) := hd q (fun _ => mem_univ _)
  rw [read_lift R e g (fun _ => rfl)]
  simp only [dite_eq_left (hp 0), dite_eq_left (hp 1), inv_inv]
  change _ = d (q 0) * (d (q 1))⁻¹
  rw [← hq, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]

def fromRoads : Rule U H where
  read := read R e
  split := read_split R e
  convex := read_convex R e

theorem read_loop (p : Path x x) :
    (fromRoads R e).read (p.map continuous_subtype_val).toContinuousMap =
      (e (FundamentalGroup.fromPath (.mk p)))⁻¹ :=
  (read_lift R e p.toContinuousMap (fun _ => rfl)).trans (congrArg Inv.inv (R.read_loop e p))

end
end Quadrisecants.LiftedSplit.Grid.Twist
