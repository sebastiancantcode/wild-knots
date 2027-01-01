import Quadrisecants.LiftedSplitModel
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! Vanishing of the second homology of a cyclic cover and its spine.
Deleting the lower x-face of each included cube removes the entire
kernel of the square boundary. -/
namespace Quadrisecants.Indicate
open Set Finsupp SupportDrop LiftedSplit.Chains LiftedSplit.Grid LiftedSplit.Grid.Twist
noncomputable section

theorem cyclic_indicable : LocallyIndicable (Multiplicative ℤ) := by
  intro H _ hn
  obtain ⟨e⟩ := LinearOrderedCommGroup.isCyclic_iff_nonempty_equiv_int.mp
    (inferInstance : IsCyclic H)
  exact ⟨e.toMulEquiv.toMonoidHom,e.surjective⟩

variable (T : Region) [Finite T.cubes]
  (conn : ConnectedOutside (faces T) (cubes T))

include conn in
theorem cyclic_exact (τ : Edge → Multiplicative ℤ) (sq : ∀ f ∈ T.faces, Square τ f) :
    (faceMap τ T).ker ≤ (cubeMap τ T).range := by
  apply twisted_exact cyclic_indicable _ _ (faces T) (cubes T)
    (complex τ T (flat_of_squares sq)) (cycles τ T) (incidence τ T) _ conn
  intro c f
  rw [cubeMap_single]
  exact shell_unit τ _ _

def spine : Set Face := {f ∈ T.faces | f.1 = Axis.x → f.2 ∉ T.cubes}

def rimMap (F : Set Face) : (F →₀ ℚ) →ₗ[ℚ] Edge →₀ ℚ :=
  (faceBoundaryOver ℚ).comp (lmapDomain ℚ ℚ Subtype.val)

include conn in
theorem spine_injective : Function.Injective (rimMap (spine T)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  let i : ↥(spine T) ↪ Face := ⟨Subtype.val,Subtype.val_injective⟩
  let j : ↥(spine T) → T.faces := fun f => ⟨f.val,f.property.1⟩
  have cl : Closed (mapDomain i w) := (faceBoundaryOver_eq_zero_iff ℚ _).mp hw
  obtain ⟨v,hv⟩ := fill_over ℚ cl
  have hv' : boundaryOver ℚ v = mapDomain (faces T) (mapDomain j w) := by
    rw [mapDomain_comp.symm]
    exact hv
  obtain ⟨z,hz⟩ := filling_supported conn.escapes (mapDomain j w) v hv'
  have zero : v = 0 := by
    by_contra ne
    obtain ⟨p,hp,least⟩ := Finset.exists_min_image v.support Prod.fst
      (support_nonempty_iff.mpr ne)
    have pc : p ∈ T.cubes := by
      have h := mem_support_iff.mp hp
      rw [← hz] at h
      obtain ⟨c,e⟩ := mem_range_of_mapDomain_ne_zero h
      exact e ▸ c.property
    have hlow : v (below (Axis.x,p)) = 0 := by
      apply notMem_support_iff.mp
      intro h
      have bad : p.1 ≤ p.1 - 1 := least _ h
      omega
    have nz : mapDomain i w (Axis.x,p) ≠ 0 := by
      rw [← hv]
      change v p - v (below (Axis.x,p)) ≠ 0
      rw [hlow,sub_zero]
      exact mem_support_iff.mp hp
    obtain ⟨f,ef⟩ := mem_range_of_mapDomain_ne_zero nz
    have h : (Axis.x,p) ∈ spine T := ef ▸ f.property
    exact h.2 rfl pc
  rw [zero,map_zero] at hv
  apply mapDomain_injective i.injective
  rw [mapDomain_zero,hv]

end
end Quadrisecants.Indicate
