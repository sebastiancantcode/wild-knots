import Quadrisecants.VanKampenPrimitive
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Extending a path rule using the interval and the square

A local rule has primitives on the simply connected parameter domains
that map to either side of the cover. Gluing on the interval defines
the value of an arbitrary path. Gluing on the square proves homotopy
invariance. The ambient space needs no local connectivity hypothesis.
-/

namespace Quadrisecants.VanKampen
open Set Metric unitInterval
open scoped Topology
noncomputable section

variable {X G : Type*} [TopologicalSpace X] [Group G] {A B : Set X}
    {w : C(I, X) → G}

local instance contractI : ContractibleSpace I :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, le_rfl, zero_le_one⟩

private def Basis (Y : Type) [TopologicalSpace Y] : Prop :=
  ∀ y : Y, ∀ s ∈ 𝓝 y, ∃ u : Set Y, y ∈ u ∧ IsOpen u ∧ ContractibleSpace u ∧ u ⊆ s

private theorem basisI : Basis I := by
  intro y s hs
  obtain ⟨r, hr, le⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨ball y r, mem_ball_self hr, isOpen_ball, ?_, le⟩
  apply (Topology.IsEmbedding.subtypeVal.homeomorphImage (ball y r)).contractibleSpace_iff.mpr
  rw [Subtype.image_ball]
  exact ((convex_ball y.val r).inter (convex_Icc 0 1)).contractibleSpace
    ⟨y.val, mem_ball_self hr, y.property⟩

local instance localI : LocallyPathConnectedSpace I where
  path_connected_basis x := by
    rw [Filter.hasBasis_self]
    intro s hs
    obtain ⟨u, hu, op, con, le⟩ := basisI x s hs
    exact ⟨u, op.mem_nhds hu, isPathConnected_iff_pathConnectedSpace.mpr inferInstance, le⟩

private theorem basisSq : Basis (I × I) := by
  rintro ⟨x,y⟩ s hs
  obtain ⟨u, hu, v, hv, sub⟩ := mem_nhds_prod_iff.mp hs
  obtain ⟨a, ha, oa, ca, ea⟩ := basisI x u hu
  obtain ⟨b, hb, ob, cb, eb⟩ := basisI y v hv
  exact ⟨a ×ˢ b, ⟨ha, hb⟩, oa.prod ob, (Homeomorph.Set.prod a b).contractibleSpace,
    (Set.prod_mono ea eb).trans sub⟩

/-- A path rule is only constrained on paths carried by one side. -/
structure LocalRule (A B : Set X) (w : C(I, X) → G) : Prop where
  cover : interior A ∪ interior B = univ
  exact : ∀ {Y : Type} [TopologicalSpace Y] [SimplyConnectedSpace Y] (f : C(Y, X)),
    (∀ y, f y ∈ A) ∨ (∀ y, f y ∈ B) → ∃ d, ExactOn w f d univ

namespace LocalRule

variable (H : LocalRule A B w)

include H in
private theorem exists_primitive {Y : Type} [TopologicalSpace Y] [LocallyPathConnectedSpace Y]
    [SimplyConnectedSpace Y] (basis : Basis Y) (f : C(Y, X)) :
    ∃ d, Primitive w f d := by
  classical
  have loc (y : Y) : ∃ s : Set Y, ∃ v : Y → G, y ∈ s ∧ IsOpen s ∧ ExactOn w f v s := by
    have sides : f y ∈ interior A ∪ interior B := H.cover.symm ▸ mem_univ (f y)
    have inside : ∃ s ∈ 𝓝 y, (∀ z ∈ s, f z ∈ A) ∨ (∀ z ∈ s, f z ∈ B) := by
      rcases sides with h | h
      · exact ⟨f ⁻¹' A, f.continuous.continuousAt.preimage_mem_nhds
          (mem_interior_iff_mem_nhds.mp h), .inl fun _ hz => hz⟩
      · exact ⟨f ⁻¹' B, f.continuous.continuousAt.preimage_mem_nhds
          (mem_interior_iff_mem_nhds.mp h), .inr fun _ hz => hz⟩
    obtain ⟨s, hs, sub⟩ := inside
    obtain ⟨u, hy, op, con, le⟩ := basis y s hs
    let F := f.comp (ContinuousMap.subtypeVal u)
    obtain ⟨d, hd⟩ := H.exact F (sub.imp (fun h z => h _ (le z.property))
      (fun h z => h _ (le z.property)))
    refine ⟨u, fun z => if h : z ∈ u then d ⟨z,h⟩ else 1, hy, op, ?_⟩
    intro p hp
    simp only [dite_eq_left (hp 0), dite_eq_left (hp 1)]
    exact hd ⟨fun t => ⟨p t, hp t⟩, p.continuous.subtype_mk _⟩ (fun _ => mem_univ _)
  choose U v hy op ex using loc
  exact primitive_of_cover op (fun y => ⟨y, hy y⟩) ex

def value (p : C(I, X)) : G :=
  let d := (H.exists_primitive basisI p).choose
  d 1 * (d 0)⁻¹

theorem value_eq {p : C(I, X)} {d : I → G} (h : Primitive w p d) :
    H.value p = d 1 * (d 0)⁻¹ :=
  (H.exists_primitive basisI p).choose_spec.increment h 0 1

theorem value_small (p : C(I, X)) (hs : (∀ t, p t ∈ A) ∨ (∀ t, p t ∈ B)) :
    H.value p = w p := by
  obtain ⟨d, hd⟩ := H.exact p hs
  have e : w p * d 0 = d 1 := hd (ContinuousMap.id I) (fun _ => mem_univ _)
  rw [H.value_eq (d := d) (fun _ => ⟨univ, Filter.univ_mem, hd⟩), ← e, mul_inv_cancel_right]

theorem value_const (x : X) : H.value (.const I x) = 1 := by
  obtain ⟨d, hd⟩ := H.exists_primitive basisI (.const I x)
  exact (H.value_eq (hd.comp (.const I (0:I)))).trans (mul_inv_cancel _)

theorem value_homotopic {x y : X} {p q : Path x y} (hp : p.Homotopic q) :
    H.value p.toContinuousMap = H.value q.toContinuousMap := by
  obtain ⟨F⟩ := hp
  let f : C(I × I, X) := ⟨F, F.continuous⟩
  obtain ⟨d, hd⟩ := H.exists_primitive basisSq f
  have edge (u : C(I, I × I)) {g : C(I, X)} (e : ∀ t, F (u t) = g t) :
      H.value g = d (u 1) * (d (u 0))⁻¹ := by
    rw [← (show f.comp u = g from ContinuousMap.ext e)]
    exact H.value_eq (hd.comp u)
  have a : d (1,0) = d (0,0) := by
    apply mul_inv_eq_one.mp
    exact (edge ⟨fun t => (t,0), by fun_prop⟩ (g := .const I x) F.source).symm.trans
      (H.value_const x)
  have b : d (1,1) = d (0,1) := by
    apply mul_inv_eq_one.mp
    exact (edge ⟨fun t => (t,1), by fun_prop⟩ (g := .const I y) F.target).symm.trans
      (H.value_const y)
  have left : H.value p.toContinuousMap = d (0,1) * (d (0,0))⁻¹ :=
    edge ⟨fun t => (0,t), by fun_prop⟩ (fun t => F.map_zero_left t)
  have right : H.value q.toContinuousMap = d (1,1) * (d (1,0))⁻¹ :=
    edge ⟨fun t => (1,t), by fun_prop⟩ (fun t => F.map_one_left t)
  rw [left,right,a,b]


private def first : C(I, I) where
  toFun t := ⟨t.val / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩
  continuous_toFun := by fun_prop

private def second : C(I, I) where
  toFun t := ⟨(t.val + 1) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩
  continuous_toFun := by fun_prop

private theorem first_eq {x y z : X} (p : Path x y) (q : Path y z) :
    (p.trans q).toContinuousMap.comp first = p.toContinuousMap := by
  ext t
  change p.trans q (first t) = p t
  have h : (first t).val ≤ 1/2 := by change t.val / 2 ≤ 1/2; linarith [t.property.2]
  rw [Path.trans_apply, dite_eq_left h]
  exact congrArg p (Subtype.ext (show 2 * (t.val / 2) = t.val by ring))

private theorem second_eq {x y z : X} (p : Path x y) (q : Path y z) :
    (p.trans q).toContinuousMap.comp second = q.toContinuousMap := by
  ext t
  change p.trans q (second t) = q t
  rw [Path.trans_apply]
  split
  · rename_i h
    have ht : t = 0 := Subtype.ext (show t.val = 0 by
      change (t.val + 1) / 2 ≤ 1/2 at h
      linarith [t.property.1])
    subst t
    rw [q.source]
    refine Eq.trans ?_ p.target
    exact congrArg p (Subtype.ext (show 2 * (((0:ℝ) + 1) / 2) = 1 by norm_num))
  · exact congrArg q (Subtype.ext (show 2 * ((t.val + 1) / 2) - 1 = t.val by ring))

theorem value_trans {x y z : X} (p : Path x y) (q : Path y z) :
    H.value (p.trans q).toContinuousMap = H.value q.toContinuousMap * H.value p.toContinuousMap := by
  obtain ⟨d, hd⟩ := H.exists_primitive basisI (p.trans q).toContinuousMap
  have l := H.value_eq (hd.comp first)
  have r := H.value_eq (hd.comp second)
  rw [first_eq] at l
  rw [second_eq] at r
  have a : first 0 = 0 := Subtype.ext (by change (0:ℝ) / 2 = 0; norm_num)
  have b : second 1 = 1 := Subtype.ext (by change ((1:ℝ) + 1) / 2 = 1; norm_num)
  have c : first 1 = second 0 := Subtype.ext (by change (1:ℝ) / 2 = (0 + 1) / 2; norm_num)
  rw [H.value_eq hd, l, r]
  simp only [Function.comp_apply, a, b, c, mul_assoc, inv_mul_cancel_left]

/-- The path convention puts the path traversed first on the right. -/
def desc (x : X) : FundamentalGroup X x →* G where
  toFun g := Quotient.lift (fun p : Path x x => H.value p.toContinuousMap)
    (fun _ _ h => H.value_homotopic h) (FundamentalGroup.toPath g)
  map_one' := H.value_const x
  map_mul' := by
    rintro ⟨g⟩ ⟨h⟩
    induction g using Path.Homotopic.Quotient.ind with | mk p =>
    induction h using Path.Homotopic.Quotient.ind with | mk q =>
    exact H.value_trans q p

theorem desc_mk {x : X} (p : Path x x) :
    H.desc x (FundamentalGroup.fromPath (.mk p)) = H.value p.toContinuousMap := rfl

end LocalRule
end
end Quadrisecants.VanKampen
