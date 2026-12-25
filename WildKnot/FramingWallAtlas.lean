module

public import WildKnot.FramingWall
public import WildKnot.Holonomy

@[expose] public section

/-!
# An atlas for planar wall data

At nearby points, changing the origin of the grid changes the quadrant
label by left multiplication by a constant. Use the interior of the set
of such points as the chart domain. Then transition functions are locally
constant even across the walls.
-/

namespace WildKnot.Clasp.Wall.GRID

open Topology Filter
noncomputable section

variable {X G : Type} [TopologicalSpace X] [Group G] (R : GRID X G)

def label (x y : X) : G := (R.code x).gauge (R.delta x y).1 (R.delta x y).2

def Stable (x y : X) : Prop :=
  ∀ᶠ z in 𝓝 y, R.label x z = R.label x y * (R.label y y)⁻¹ * R.label y z

theorem nearby (x : X) : ∀ᶠ y in 𝓝 x, R.Stable x y := by
  filter_upwards [R.regular x,R.add x] with y he ha
  have ht : Tendsto (fun z => R.delta x y + R.delta y z) (𝓝 y) (𝓝 (R.delta x y)) := by
    simpa only [R.zero,Prod.mk_zero_zero,add_zero] using
      (tendsto_const_nhds (x := R.delta x y)).add (R.cont y).tendsto
  have hg := Code.local_eq (R.ok x) (R.delta x y).1 (R.delta x y).2
  unfold Stable
  filter_upwards [ha,ht.eventually hg] with z hz hw
  unfold label
  rw [hz,he,R.zero]
  simpa only [Prod.fst_add,Prod.snd_add,add_sub_cancel_left] using hw

def domain (x : X) : Set X := interior {y | R.Stable x y}

theorem mem_domain (x : X) : x ∈ R.domain x := mem_interior_iff_mem_nhds.mpr (R.nearby x)

theorem transition (i j x : X) (hi : x ∈ R.domain i) (hj : x ∈ R.domain j) :
    ∀ᶠ y in 𝓝 x, R.label i y * (R.label j y)⁻¹ = R.label i x * (R.label j x)⁻¹ := by
  have h₁ : R.Stable i x := show x ∈ {y | R.Stable i y} from interior_subset hi
  have h₂ : R.Stable j x := show x ∈ {y | R.Stable j y} from interior_subset hj
  filter_upwards [h₁,h₂] with y hy ky
  rw [hy,ky,mul_inv_rev,mul_inv_rev,inv_inv]
  simp [mul_assoc]

def atlas : Holonomy.Atlas X G X where
  U := R.domain
  f := R.label
  isOpen _ := isOpen_interior
  cover x := ⟨x,R.mem_domain x⟩
  transition := R.transition

theorem mem_atlas (x : X) : x ∈ R.atlas.U x := R.mem_domain x

theorem atlas_label (x y : X) :
    R.atlas.f x y = (R.code x).gauge (R.delta x y).1 (R.delta x y).2 := rfl

end
end WildKnot.Clasp.Wall.GRID
