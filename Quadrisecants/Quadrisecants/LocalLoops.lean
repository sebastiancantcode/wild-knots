import Quadrisecants.BasedFrame

/-! The image of the inclusion on genuine based fundamental groups. -/

namespace Quadrisecants.Trace
open Set
noncomputable section

variable {Y : Type*} [TopologicalSpace Y] {o : Y} {W : Set Y}

def loopImage (h : o ∈ W) : Subgroup (FundamentalGroup Y o) :=
  (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥W,Y)) ⟨o,h⟩).range

theorem loopImage_iff (h : o ∈ W) (g : FundamentalGroup Y o) :
    g ∈ loopImage h ↔
      ∃ p : Path o o, (∀ t, p t ∈ W) ∧ Path.Homotopic.Quotient.mk p = FundamentalGroup.toPath g := by
  let f : C(↥W,Y) := ⟨Subtype.val, continuous_subtype_val⟩
  let a : W := ⟨o,h⟩
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath u)
    refine ⟨p.map f.continuous,fun t => (p t).property,?_⟩
    exact (Path.Homotopic.Quotient.mk_map p f).trans
      (congrArg (fun v => Path.Homotopic.Quotient.map v f) hp)
  · rintro ⟨p,hp,e⟩
    let q : Path a a :=
      { toFun := fun t => ⟨p t,hp t⟩
        continuous_toFun := p.continuous.subtype_mk _
        source' := Subtype.ext p.source
        target' := Subtype.ext p.target }
    refine ⟨FundamentalGroup.fromPath (.mk q),?_⟩
    exact congrArg (fun t => FundamentalGroup.fromPath t) e

theorem loopImage_mono {V : Set Y} (h : o ∈ W) (s : W ⊆ V) :
    loopImage h ≤ loopImage (s h) := by
  intro g hg
  obtain ⟨p,hp,e⟩ := (loopImage_iff h g).mp hg
  exact (loopImage_iff (s h) g).mpr ⟨p,fun t => s (hp t),e⟩

end
end Quadrisecants.Trace
