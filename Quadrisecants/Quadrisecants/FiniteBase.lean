import Quadrisecants.EndCollarContainment
import Quadrisecants.VanKampenCollarBasepoint

/-! Invariance of finite containment under basepoint changes. -/
namespace Quadrisecants.EndCollar.Contained
open Set FundamentalGroup Trace
noncomputable section

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem of_one {f : C(X,Y)} [PathConnectedSpace X] (x : X)
    (h : ∃ H : Subgroup (FundamentalGroup Y (f x)), H.FG ∧
      (FundamentalGroup.map f x).range ≤ H) : Contained f := by
  intro y
  obtain ⟨H,fg,sub⟩ := h
  let p := PathConnectedSpace.somePath x y
  let e := fundamentalGroupMulEquivOfPath (p.map f.continuous)
  refine ⟨H.map e.toMonoidHom,by infer_instance,?_⟩
  rintro _ ⟨u,rfl⟩
  obtain ⟨v,rfl⟩ := (fundamentalGroupMulEquivOfPath p).surjective u
  exact ⟨_, sub ⟨v,rfl⟩,VanKampen.map_conj f p v⟩

theorem of_onto {f : C(Y,Z)} [PathConnectedSpace Y] (g : C(X,Y)) (x : X)
    (onto : Function.Surjective (FundamentalGroup.map g x)) (h : Contained (f.comp g)) :
    Contained f := by
  apply of_one (g x)
  obtain ⟨H,fg,sub⟩ := h x
  refine ⟨H,fg,?_⟩
  rintro _ ⟨u,rfl⟩
  obtain ⟨v,rfl⟩ := onto u
  exact sub ⟨v,fundamental_comp g f x v⟩

end
end Quadrisecants.EndCollar.Contained
