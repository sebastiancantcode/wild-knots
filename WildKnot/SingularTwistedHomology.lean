module

public import WildKnot.SingularTwistedSmall

@[expose] public section

/-!
# Twisted homology on arbitrarily fine singular chains

For any finite sheet action and multiplicative character, controlled singular
chains compute the usual twisted H₀ and H₁. In degree one the identification
with the PathBar complex is the map induced by inclusion, followed by the
standard change of simplex coordinates.
-/

namespace WildKnot.Singular.PathModel
noncomputable section
open Set Filter Topology

variable {X : Type} [TopologicalSpace X] {x₀ : X} {r : ℕ}
  (R : PathBar.Routes x₀) (D : Fox.System (PathBar.Loops x₀) r) (F : Cover X)

theorem narrow_zero (x : T X r 0) : x ∈ narrow F r 0 := by
  intro z _
  obtain ⟨U,hU,hu⟩ := F.neighborhoods (z.2 (vertex 0)) (mem_univ _)
  rw [nhdsWithin_univ] at hu
  refine ⟨U,hU,?_⟩
  rintro _ ⟨t,rfl⟩
  rw [unique_vertex t]
  exact mem_of_mem_nhds hu

theorem narrow_filling₀_aux (k : ℕ) (x : T X r 1)
    (hk : (sd R D 1)^[k] x ∈ narrow F r 1) :
    ∃ y ∈ narrow F r 1, d R D 0 y = d R D 0 x := by
  induction k generalizing x with
  | zero => exact ⟨x,hk,rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hk
    obtain ⟨y,hy,he⟩ := ih _ hk
    refine ⟨hom R D 0 (d R D 0 x) + y,
      add_mem (hom_narrow R D (narrow_zero F _)) hy,?_⟩
    rw [map_add,d_hom_zero,he,d_sd,sub_add_cancel]

theorem narrow_filling₀ (x : T X r 1) :
    ∃ y ∈ narrow F r 1, d R D 0 y = d R D 0 x := by
  obtain ⟨k,hk⟩ := (eventually_narrow R D F x).exists
  exact narrow_filling₀_aux R D F k x hk

theorem narrow_filling₁_aux (k : ℕ) (x : T X r 2)
    (hx : d R D 1 x ∈ narrow F r 1) (hk : (sd R D 2)^[k] x ∈ narrow F r 2) :
    ∃ y ∈ narrow F r 2, d R D 1 y = d R D 1 x := by
  induction k generalizing x with
  | zero => exact ⟨x,hk,rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hk
    have hx' := sd_narrow R D hx
    rw [← d_sd] at hx'
    obtain ⟨y,hy,he⟩ := ih _ hx' hk
    refine ⟨hom R D 1 (d R D 1 x) + y,add_mem (hom_narrow R D hx) hy,?_⟩
    have hi := d_hom R D (d R D 1 x)
    rw [d_square,map_zero,add_zero] at hi
    rw [map_add,hi,he,d_sd,sub_add_cancel]

theorem narrow_filling₁ (x : T X r 2) (hx : d R D 1 x ∈ narrow F r 1) :
    ∃ y ∈ narrow F r 2, d R D 1 y = d R D 1 x := by
  obtain ⟨k,hk⟩ := (eventually_narrow R D F x).exists
  exact narrow_filling₁_aux R D F k x hx hk

theorem narrow_cycle_aux (k : ℕ) (x : T X r 1)
    (hx : d R D 0 x = 0) (hk : (sd R D 1)^[k] x ∈ narrow F r 1) :
    ∃ y ∈ narrow F r 1, d R D 0 y = 0 ∧ ∃ p, d R D 1 p = x - y := by
  induction k generalizing x with
  | zero => exact ⟨x,hk,hx,0,by simp⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hk
    have hx' : d R D 0 (sd R D 1 x) = 0 := by rw [d_sd,hx,map_zero]
    obtain ⟨y,hy,hd,p,he⟩ := ih _ hx' hk
    refine ⟨y,hy,hd,hom R D 1 x + p,?_⟩
    have hi := d_hom R D x
    rw [hx,map_zero,add_zero] at hi
    rw [map_add,hi,he,sub_add_sub_cancel]

theorem narrow_cycle (x : T X r 1) (hx : d R D 0 x = 0) :
    ∃ y ∈ narrow F r 1, d R D 0 y = 0 ∧ ∃ p, d R D 1 p = x - y := by
  obtain ⟨k,hk⟩ := (eventually_narrow R D F x).exists
  exact narrow_cycle_aux R D F k x hx hk

/-- All vertices are small. The edge and triangle terms use only controlled
generators, with the same transport and boundary maps. -/
abbrev controlled : MV.Chain where
  C₀ := T X r 0
  C₁ := ↥(narrow F r 1)
  C₂ := ↥(narrow F r 2)
  d₁ := (d R D 0).comp (narrow F r 1).subtype
  d₂ := (d R D 1).restrict (fun _ h => d_narrow R D h)
  sq x := by
    rw [LinearMap.comp_apply,Submodule.subtype_apply,LinearMap.restrict_apply]
    exact d_square R D x.val

def incl : MV.Map (controlled R D F) (complex R D) where
  f₀ := LinearMap.id
  f₁ := (narrow F r 1).subtype
  f₂ := (narrow F r 2).subtype
  comm₁ _ := rfl
  comm₂ _ := rfl

theorem controlled_range : LinearMap.range (controlled R D F).d₁ =
    LinearMap.range (complex R D).d₁ := by
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,rfl⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨y,hy,he⟩ := narrow_filling₀ R D F x
    exact ⟨⟨y,hy⟩,he⟩

def equiv₀ : (T X r 0 ⧸ LinearMap.range (controlled R D F).d₁) ≃ₗ[Coeff]
    (T X r 0 ⧸ LinearMap.range (complex R D).d₁) :=
  Submodule.quotEquivOfEq _ _ (controlled_range R D F)

theorem incl_bijective : Function.Bijective (incl R D F).induced := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨x,hx,rfl⟩ := (controlled R D F).represent z
    rw [MV.Map.induced_cls,MV.Chain.cls_zero] at hz
    obtain ⟨p,hp⟩ := hz
    change d R D 1 p = x.val at hp
    obtain ⟨q,hq,he⟩ := narrow_filling₁ R D F p (hp.symm ▸ x.property)
    exact ((controlled R D F).cls_zero hx).mpr ⟨⟨q,hq⟩,Subtype.ext (he.trans hp)⟩
  · intro z
    obtain ⟨x,hx,rfl⟩ := (complex R D).represent z
    obtain ⟨y,hy,hd,p,he⟩ := narrow_cycle R D F x hx
    have hd' : (controlled R D F).d₁ ⟨y,hy⟩ = 0 := hd
    refine ⟨(controlled R D F).cls ⟨y,hy⟩ hd',?_⟩
    rw [MV.Map.induced_cls,eq_comm,MV.Chain.cls_eq]
    exact ⟨p,he⟩

def equiv₁ : (controlled R D F).H₁ ≃ₗ[Coeff] (complex R D).H₁ :=
  LinearEquiv.ofBijective _ (incl_bijective R D F)

def singularEquiv : (controlled R D F).H₁ ≃ₗ[Coeff] (PathBar.Singular.complex R D).H₁ :=
  (equiv₁ R D F).trans (pathEquiv R D)

def barEquiv : (controlled R D F).H₁ ≃ₗ[Coeff] D.bar.H₁ :=
  (singularEquiv R D F).trans (PathBar.Singular.barEquiv R D)

end
end WildKnot.Singular.PathModel
