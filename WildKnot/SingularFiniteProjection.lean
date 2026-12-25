module

public import WildKnot.SingularFiniteImage

@[expose] public section

/-!
# First homology comparison by a bounded finite-range projection

A chain operator P on edges is enough. It need not be idempotent and need
not be a chain map. A cycle and its image must differ by a boundary, with
finite fillings for finite cycles. The inclusion of finite chains then
induces an equivalence in degree one.
-/

namespace WildKnot.Chains.Cells.Part
noncomputable section

variable {D : Cells} (V : D.Part)

/-- An operator reducing cycles to a fixed finite set of edges. -/
structure Reduction where
  project : space D.w₁ →ₗ[Coeff] space D.w₁
  bound : ∃ s : ℝ, ∀ x t, coordinates D.w₁ x ∈ filtration D.w₁ t →
    coordinates D.w₁ (project x) ∈ filtration D.w₁ (t+s)
  finite_range : ∃ E : Set D.I₁, E.Finite ∧ ∀ x, project x ∈ supported D.w₁ E
  cycle : ∀ x ∈ supported D.w₁ V.S₁, D.d₁.linear x = 0 →
    ∃ y ∈ supported D.w₂ V.S₂, D.d₂.linear y = x - project x ∧
      (x ∈ finSupp D.w₁ → y ∈ finSupp D.w₂)

namespace Reduction
variable {V} (P : V.Reduction)

theorem project_boundary {p : space D.w₂} (hp : p ∈ supported D.w₂ V.S₂) :
    ∃ q ∈ finiteChains D.w₂ V.S₂,
      P.project (D.d₂.linear q) = P.project (D.d₂.linear p) := by
  obtain ⟨s,hs⟩ := P.bound
  obtain ⟨E,hE,he⟩ := P.finite_range
  have hb (x : space D.w₂) (t : ℝ) (hx : coordinates D.w₂ x ∈ filtration D.w₂ t) :
      coordinates D.w₁ ((P.project.comp D.d₂.linear) x) ∈ filtration D.w₁ (t+s) := by
    apply hs
    rw [Operator.coordinates_linear]
    simpa using D.d₂.shift t _ hx
  exact finite_image (P.project.comp D.d₂.linear) hb hE (fun x => he _) hp

include P

/-- A finite cycle which bounds after completion already has a finite filling. -/
theorem finite_fill {x : space D.w₁} (hx : x ∈ finiteChains D.w₁ V.S₁)
    {p : space D.w₂} (hp : p ∈ supported D.w₂ V.S₂) (he : D.d₂.linear p = x) :
    ∃ y ∈ finiteChains D.w₂ V.S₂, D.d₂.linear y = x := by
  obtain ⟨q,hq,heq⟩ := P.project_boundary hp
  have hs := (supported D.w₁ V.S₁).sub_mem hx.2 (D.d₂.maps_supported V.face₂ hq.2)
  have hz : D.d₁.linear (x - D.d₂.linear q) = 0 := by
    rw [← he,map_sub,D.square,D.square,sub_self]
  obtain ⟨u,hu,heu,hfu⟩ := P.cycle _ hs hz
  have hf := hfu ((finSupp D.w₁).sub_mem hx.1 (D.d₂.maps_finSupp hq.1))
  rw [map_sub,heq,he,sub_self,sub_zero] at heu
  refine ⟨u+q,(finiteChains D.w₂ V.S₂).add_mem ⟨hf,hu⟩ hq,?_⟩
  rw [map_add,heu,sub_add_cancel]

theorem injective : Function.Injective V.includeFinite.induced := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨x,hx,rfl⟩ := V.finiteComplex.represent z
  rw [MV.Map.induced_cls,MV.Chain.cls_zero] at hz
  obtain ⟨p,hp⟩ := hz
  have he : D.d₂.linear p.val = x.val := congrArg Subtype.val hp
  obtain ⟨y,hy,h⟩ := P.finite_fill x.property p.property he
  exact (V.finiteComplex.cls_zero hx).mpr ⟨⟨y,hy⟩,Subtype.ext h⟩

theorem surjective : Function.Surjective V.includeFinite.induced := by
  intro z
  obtain ⟨x,hx,rfl⟩ := V.complex.represent z
  have hx' : D.d₁.linear x.val = 0 := congrArg Subtype.val hx
  obtain ⟨p,hp,he,_⟩ := P.cycle x.val x.property hx'
  obtain ⟨E,hE,hs⟩ := P.finite_range
  have hpx : P.project x.val ∈ supported D.w₁ V.S₁ := by
    rw [← sub_sub_cancel x.val (P.project x.val),← he]
    exact sub_mem x.property (D.d₂.maps_supported V.face₂ hp)
  let y : V.finiteComplex.C₁ :=
    ⟨P.project x.val,finite_of_supported hE (hs _),hpx⟩
  have hy : V.finiteComplex.d₁ y = 0 := by
    apply Subtype.ext
    change D.d₁.linear (P.project x.val) = 0
    rw [← sub_sub_cancel x.val (P.project x.val),← he,map_sub,D.square,hx',sub_zero]
  refine ⟨V.finiteComplex.cls y hy,?_⟩
  rw [MV.Map.induced_cls,eq_comm,MV.Chain.cls_eq]
  exact ⟨⟨p,hp⟩,Subtype.ext he⟩

def equiv (P : V.Reduction) : V.finiteComplex.H₁ ≃ₗ[Coeff] V.H₁ :=
  LinearEquiv.ofBijective _ ⟨P.injective,P.surjective⟩

end Reduction
end
end WildKnot.Chains.Cells.Part
