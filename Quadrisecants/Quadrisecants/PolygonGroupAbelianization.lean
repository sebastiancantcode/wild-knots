import Quadrisecants.PolygonGroupHurewicz

/-! Explicit natural isomorphism between the abelianized fundamental
group and integral polygonal homology in degree one. -/

namespace Quadrisecants.PolygonGroup
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U V : Set E}
  (op : IsOpen U) (x : U)

def abelianLoop :
    Group.Abelianization (FundamentalGroup U x) →* Multiplicative ((model E).groups.H U) :=
  Group.Abelianization.lift (MonoidHom.mk' (fun g => Multiplicative.ofAdd (loop op x g))
    (fun g h => congrArg Multiplicative.ofAdd (loop_mul op x g h)))

@[simp] theorem abelianLoop_of (g : FundamentalGroup U x) :
    abelianLoop op x (Group.Abelianization.of g) = Multiplicative.ofAdd (loop op x g) := rfl

theorem abelianLoop_injective : Function.Injective (abelianLoop op x) := by
  intro g h eq
  apply mul_inv_eq_one.mp
  have e : abelianLoop op x (g * h⁻¹) = 1 := by rw [map_mul, map_inv, eq, mul_inv_cancel]
  obtain ⟨u,hu⟩ := Group.Abelianization.surjective_of _ (g * h⁻¹)
  rw [← hu] at e ⊢
  exact loop_kernel op x u (congrArg Multiplicative.toAdd e)

def abelianEquiv (pc : IsPathConnected U) :
    Group.Abelianization (FundamentalGroup U x) ≃* Multiplicative ((model E).groups.H U) :=
  MulEquiv.ofBijective (abelianLoop op x)
    ⟨abelianLoop_injective op x, fun z => by
      obtain ⟨g,hg⟩ := loop_onto op x pc z.toAdd
      exact ⟨Group.Abelianization.of g, congrArg Multiplicative.ofAdd hg⟩⟩

@[simp] theorem abelianEquiv_of (pc : IsPathConnected U) (g : FundamentalGroup U x) :
    (abelianEquiv op x pc (Group.Abelianization.of g)).toAdd = loop op x g := rfl

theorem abelianEquiv_natural (pc : IsPathConnected U) (ov : IsOpen V) (pv : IsPathConnected V)
    (i : U ⊆ V) (g : Group.Abelianization (FundamentalGroup U x)) :
    (model E).groups.map i (abelianEquiv op x pc g).toAdd =
      (abelianEquiv ov (ContinuousMap.inclusion i x) pv
        (Group.Abelianization.map (FundamentalGroup.map (ContinuousMap.inclusion i) x) g)).toAdd := by
  obtain ⟨g,rfl⟩ := Group.Abelianization.surjective_of _ g
  rw [Group.Abelianization.map_of, abelianEquiv_of, abelianEquiv_of]
  exact loop_natural op x ov i g

end
end Quadrisecants.PolygonGroup
