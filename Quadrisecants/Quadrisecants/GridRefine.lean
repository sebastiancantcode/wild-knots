import Quadrisecants.LiftedSplitGrid

/-!
# Refining the integral cubic lattice

On bisecting all three axes, the eight children inherit the same
coefficient. Their internal faces cancel.
-/

namespace Quadrisecants.LiftedSplit.Grid
open Axis Set
open scoped Classical
noncomputable section

def parent (p : Cube) : Cube := (p.1 / 2, p.2.1 / 2, p.2.2 / 2)

def corner (p : Cube) : Cube := (2*p.1,2*p.2.1,2*p.2.2)

def children (p : Cube) : Finset Cube :=
  Finset.Icc (2*p.1) (2*p.1+1) ×ˢ
    Finset.Icc (2*p.2.1) (2*p.2.1+1) ×ˢ Finset.Icc (2*p.2.2) (2*p.2.2+1)

theorem mem_children (p q : Cube) : p ∈ children q ↔ parent p = q := by
  obtain ⟨i,j,k⟩ := p
  obtain ⟨a,b,c⟩ := q
  simp only [children, parent, Finset.mem_product, Finset.mem_Icc, Prod.mk.injEq]
  omega

def coarse (f : Face) : Face := (f.1, parent f.2)

def external (f : Face) : Prop := parent (below f) = below (coarse f)

theorem internal {f : Face} (h : ¬ external f) : parent (below f) = parent f.2 := by
  obtain ⟨a,i,j,k⟩ := f
  cases a <;> simp [external, coarse, below, parent] at h ⊢ <;> omega

theorem parent_corner (p : Cube) : parent (corner p) = p := by
  obtain ⟨i,j,k⟩ := p
  simp [corner, parent]

def refineCube : (Cube →₀ ℤ) →ₗ[ℤ] Cube →₀ ℤ where
  toFun v := Finsupp.ofSupportFinite (fun p => v (parent p)) (by
    apply (v.support.biUnion children).finite_toSet.subset
    intro p hp
    exact Finset.mem_biUnion.mpr
      ⟨parent p, Finsupp.mem_support_iff.mpr hp, (mem_children ..).mpr rfl⟩)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

theorem refineCube_apply (v : Cube →₀ ℤ) (p : Cube) : refineCube v p = v (parent p) := rfl

def refineFace : (Face →₀ ℤ) →ₗ[ℤ] Face →₀ ℤ where
  toFun v := Finsupp.ofSupportFinite (fun f => if external f then v (coarse f) else 0) (by
    let family (f : Face) := (children f.2).image (fun p => (f.1,p))
    apply (v.support.biUnion family).finite_toSet.subset
    intro f hf
    have h : v (coarse f) ≠ 0 := by
      intro e
      apply hf
      simp [e]
    exact Finset.mem_biUnion.mpr
      ⟨coarse f,Finsupp.mem_support_iff.mpr h,Finset.mem_image.mpr
        ⟨f.2,(mem_children ..).mpr rfl,rfl⟩⟩)
  map_add' a b := by
    ext f
    change (if external f then a (coarse f) + b (coarse f) else 0) =
      (if external f then a (coarse f) else 0) + (if external f then b (coarse f) else 0)
    split <;> simp
  map_smul' c v := by
    ext f
    change (if external f then c • v (coarse f) else 0) =
      c • (if external f then v (coarse f) else 0)
    split <;> simp

theorem refineFace_apply (v : Face →₀ ℤ) (f : Face) :
    refineFace v f = if external f then v (coarse f) else 0 := rfl

theorem boundary_refineCube (v : Cube →₀ ℤ) :
    boundaryOver ℤ (refineCube v) = refineFace (boundaryOver ℤ v) := by
  ext f
  rw [refineFace_apply]
  change v (parent f.2) - v (parent (below f)) =
    if external f then v (parent f.2) - v (below (coarse f)) else 0
  split
  · rename_i h
    rw [show parent (below f) = below (coarse f) from h]
  · rename_i h
    rw [internal h, sub_self]

end
end Quadrisecants.LiftedSplit.Grid
