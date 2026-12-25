module

public import WildKnot.CutComparisonPathSmall

@[expose] public section

/-!
# Singular homology of small pullback chains

Ordinary finite cycles and null homologies may be represented using simplices
as small as desired. No choice of paths on the total space is required.
-/

namespace WildKnot.Singular.PathModel.Pullback
noncomputable section
open Set Filter Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {k m n : ℕ}
  (π : C(Y,X)) (R : PathBar.Routes x₀) (χ : PathBar.Loops x₀ →* Coeff) (F : Cover Y)

theorem narrow_zero (x : T Y 0) : x ∈ narrow F 0 := by
  intro z _
  obtain ⟨U,hU,hu⟩ := F.neighborhoods (z (vertex 0)) (mem_univ _)
  rw [nhdsWithin_univ] at hu
  refine ⟨U,hU,?_⟩
  rintro _ ⟨t,rfl⟩
  rw [unique_vertex t]
  exact mem_of_mem_nhds hu

theorem narrow_filling₀_aux (k : ℕ) (x : T Y 1)
    (hk : (sd π R χ 1)^[k] x ∈ narrow F 1) :
    ∃ y ∈ narrow F 1, d π R χ 0 y = d π R χ 0 x := by
  induction k generalizing x with
  | zero => exact ⟨x,hk,rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hk
    obtain ⟨y,hy,he⟩ := ih _ hk
    refine ⟨hom π R χ 0 (d π R χ 0 x) + y,
      add_mem (hom_narrow π R χ (narrow_zero F _)) hy,?_⟩
    rw [map_add,d_hom_zero,he,d_sd,sub_add_cancel]

theorem narrow_filling₀ (x : T Y 1) :
    ∃ y ∈ narrow F 1, d π R χ 0 y = d π R χ 0 x := by
  obtain ⟨k,hk⟩ := (eventually_narrow π R χ F x).exists
  exact narrow_filling₀_aux π R χ F k x hk

theorem narrow_filling₁_aux (k : ℕ) (x : T Y 2)
    (hx : d π R χ 1 x ∈ narrow F 1) (hk : (sd π R χ 2)^[k] x ∈ narrow F 2) :
    ∃ y ∈ narrow F 2, d π R χ 1 y = d π R χ 1 x := by
  induction k generalizing x with
  | zero => exact ⟨x,hk,rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hk
    have hx' := sd_narrow π R χ hx
    rw [← d_sd] at hx'
    obtain ⟨y,hy,he⟩ := ih _ hx' hk
    refine ⟨hom π R χ 1 (d π R χ 1 x) + y,add_mem (hom_narrow π R χ hx) hy,?_⟩
    have hi := d_hom π R χ (d π R χ 1 x)
    rw [d_square,map_zero,add_zero] at hi
    rw [map_add,hi,he,d_sd,sub_add_cancel]

theorem narrow_filling₁ (x : T Y 2) (hx : d π R χ 1 x ∈ narrow F 1) :
    ∃ y ∈ narrow F 2, d π R χ 1 y = d π R χ 1 x := by
  obtain ⟨k,hk⟩ := (eventually_narrow π R χ F x).exists
  exact narrow_filling₁_aux π R χ F k x hx hk

theorem narrow_cycle_aux (k : ℕ) (x : T Y 1)
    (hx : d π R χ 0 x = 0) (hk : (sd π R χ 1)^[k] x ∈ narrow F 1) :
    ∃ y ∈ narrow F 1, d π R χ 0 y = 0 ∧ ∃ p, d π R χ 1 p = x - y := by
  induction k generalizing x with
  | zero => exact ⟨x,hk,hx,0,by simp⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hk
    have hx' : d π R χ 0 (sd π R χ 1 x) = 0 := by rw [d_sd,hx,map_zero]
    obtain ⟨y,hy,hd,p,he⟩ := ih _ hx' hk
    refine ⟨y,hy,hd,hom π R χ 1 x + p,?_⟩
    have hi := d_hom π R χ x
    rw [hx,map_zero,add_zero] at hi
    rw [map_add,hi,he,sub_add_sub_cancel]

theorem narrow_cycle (x : T Y 1) (hx : d π R χ 0 x = 0) :
    ∃ y ∈ narrow F 1, d π R χ 0 y = 0 ∧ ∃ p, d π R χ 1 p = x - y := by
  obtain ⟨k,hk⟩ := (eventually_narrow π R χ F x).exists
  exact narrow_cycle_aux π R χ F k x hx hk

/-- All vertices are small. The edge and triangle terms use only controlled
generators, with the same transport and boundary maps. -/
abbrev controlled : MV.Chain where
  C₀ := T Y 0
  C₁ := ↥(narrow F 1)
  C₂ := ↥(narrow F 2)
  d₁ := (d π R χ 0).comp (narrow F 1).subtype
  d₂ := (d π R χ 1).restrict (fun _ h => d_narrow π R χ h)
  sq x := by
    rw [LinearMap.comp_apply,Submodule.subtype_apply,LinearMap.restrict_apply]
    exact d_square π R χ x.val

def incl : MV.Map (controlled π R χ F) (complex π R χ) where
  f₀ := LinearMap.id
  f₁ := (narrow F 1).subtype
  f₂ := (narrow F 2).subtype
  comm₁ _ := rfl
  comm₂ _ := rfl

theorem controlled_range : LinearMap.range (controlled π R χ F).d₁ =
    LinearMap.range (complex π R χ).d₁ := by
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,rfl⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨y,hy,he⟩ := narrow_filling₀ π R χ F x
    exact ⟨⟨y,hy⟩,he⟩

def equiv₀ : (T Y 0 ⧸ LinearMap.range (controlled π R χ F).d₁) ≃ₗ[Coeff]
    (T Y 0 ⧸ LinearMap.range (complex π R χ).d₁) :=
  Submodule.quotEquivOfEq _ _ (controlled_range π R χ F)

theorem incl_bijective : Function.Bijective (incl π R χ F).induced := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨x,hx,rfl⟩ := (controlled π R χ F).represent z
    rw [MV.Map.induced_cls,MV.Chain.cls_zero] at hz
    obtain ⟨p,hp⟩ := hz
    change d π R χ 1 p = x.val at hp
    obtain ⟨q,hq,he⟩ := narrow_filling₁ π R χ F p (hp.symm ▸ x.property)
    exact ((controlled π R χ F).cls_zero hx).mpr ⟨⟨q,hq⟩,Subtype.ext (he.trans hp)⟩
  · intro z
    obtain ⟨x,hx,rfl⟩ := (complex π R χ).represent z
    obtain ⟨y,hy,hd,p,he⟩ := narrow_cycle π R χ F x hx
    have hd' : (controlled π R χ F).d₁ ⟨y,hy⟩ = 0 := hd
    refine ⟨(controlled π R χ F).cls ⟨y,hy⟩ hd',?_⟩
    rw [MV.Map.induced_cls,eq_comm,MV.Chain.cls_eq]
    exact ⟨p,he⟩

def equiv₁ : (controlled π R χ F).H₁ ≃ₗ[Coeff] (complex π R χ).H₁ :=
  LinearEquiv.ofBijective _ (incl_bijective π R χ F)

def singularEquiv : (controlled π R χ F).H₁ ≃ₗ[Coeff] (PathBar.Total.complex π R χ).H₁ :=
  (equiv₁ π R χ F).trans (pathEquiv π R χ)

end
end WildKnot.Singular.PathModel.Pullback
