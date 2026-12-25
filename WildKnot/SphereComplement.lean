module

public import WildKnot.SphereChart
public import WildKnot.SphereMissing
public import WildKnot.EuclideanAvoid

@[expose] public section

/-!
# The complement of an embedded circle in the three-sphere

A point off the circle provides a Euclidean chart. The open Euclidean
complement contains infinitely many points, so we can take a second
chart whose pole also avoids the two points to be joined.
-/

namespace WildKnot.SphereKnot
open Set Topology SphereChart
noncomputable section

local notation "S" => (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 : Type)
local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- Inverse stereographic projection with the puncture forgotten. -/
def includeAt (p : S) : C(E,S) :=
  ⟨fun y => ((chart p).symm y).val, continuous_subtypeVal.comp (chart p).symm.continuous⟩

theorem includeAt_embedding (p : S) : IsEmbedding (includeAt p) :=
  IsEmbedding.subtypeVal.comp (chart p).symm.isEmbedding

theorem includeAt_ne (p : S) (y : E) : includeAt p y ≠ p :=
  ((chart p).symm y).property

@[simp] theorem includeAt_chart (p : S) (y : {x : S // x ≠ p}) :
    includeAt p (chart p y) = y.val :=
  congrArg Subtype.val ((chart p).symm_apply_apply y)

variable {f : C(Circle,S)}

/-- In any chart containing the entire curve, the preimage of the
complement is path connected. -/
theorem preimage_complement (hf : IsEmbedding f) {p : S} (hp : p ∉ range f) :
    IsPathConnected (includeAt p ⁻¹' (range f)ᶜ) := by
  have h (z : Circle) : f z ≠ p := fun e => hp ⟨z,e⟩
  let g : C(Circle,E) := ⟨fun z => chart p ⟨f z,h z⟩,
    (chart p).continuous.comp (f.continuous.subtype_mk h)⟩
  have hg (z : Circle) : includeAt p (g z) = f z := includeAt_chart p ⟨_,h z⟩
  have inj : Function.Injective g := by
    intro x y e
    apply hf.injective
    exact (hg x).symm.trans ((congrArg (includeAt p) e).trans (hg y))
  have he : includeAt p ⁻¹' range f = range g := by
    ext y
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨z,(includeAt_embedding p).injective ((hg z).trans hz)⟩
    · rintro ⟨z,rfl⟩
      exact ⟨z,(hg z).symm⟩
  rw [preimage_compl,he]
  exact EuclideanAvoid.complement g (g.continuous.isClosedEmbedding inj).isEmbedding

/-- Every topologically embedded circle in the unit three-sphere has
path-connected complement. -/
theorem complement (f : C(Circle,S)) (hf : IsEmbedding f) :
    IsPathConnected (range f)ᶜ := by
  obtain ⟨p,hp⟩ := SphereMissing.exists_point chart f hf
  refine isPathConnected_iff.mpr ⟨⟨p,hp⟩,?_⟩
  intro x hx y hy
  obtain ⟨a,ha⟩ := (preimage_complement hf hp).nonempty
  have ho := (isCompact_range f.continuous).isClosed.isOpen_compl.preimage
    (includeAt p).continuous
  have inf := infinite_of_mem_nhds a (ho.mem_nhds ha)
  obtain ⟨b,hb,hb'⟩ := inf.exists_notMem_finite
    ((finite_singleton y).insert x |>.preimage (includeAt_embedding p).injective.injOn)
  let q := includeAt p b
  have hq : q ∉ range f := hb
  have hqx : x ≠ q := fun e => hb' (Or.inl e.symm)
  have hqy : y ≠ q := fun e => hb' (Or.inr e.symm)
  have him := (preimage_complement hf hq).image (includeAt q).continuous
  have mem (z : S) (hz : z ∈ (range f)ᶜ) (hn : z ≠ q) :
      z ∈ includeAt q '' (includeAt q ⁻¹' (range f)ᶜ) := by
    refine ⟨chart q ⟨z,hn⟩,?_,includeAt_chart _ _⟩
    rw [mem_preimage,includeAt_chart]
    exact hz
  exact (him.joinedIn x (mem x hx hqx) y (mem y hy hqy)).mono (image_preimage_subset _ _)

end
end WildKnot.SphereKnot
