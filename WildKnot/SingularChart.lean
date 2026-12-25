module

public import WildKnot.PathBarHomotopy

@[expose] public section

/-!
# Local twisted contractions in simply connected charts

Each vertex has an edge to a chosen center. An edge and the two center
paths bound a single singular triangle in the chart. The signs of these
columns are fixed, independent of the sheet or the Laurent character.
-/

namespace WildKnot.PathBar.Total
noncomputable section
open Set

variable {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X] {U : Set Y}
  {b : X} (p : C(Y,X)) (R : Routes b) (χ : Loops b →* Coeff)

def inside (U : Set Y) : Set (Arrow Y) := {a | range a.p ⊆ U}

theorem start_mem {a : Arrow Y} (ha : a ∈ inside U) : a.start ∈ U :=
  ha ⟨0,a.p.source⟩

theorem finish_mem {a : Arrow Y} (ha : a ∈ inside U) : a.finish ∈ U :=
  ha ⟨1,a.p.target⟩

def restrictArrow (a : inside U) :
    Path (⟨a.val.start,start_mem a.property⟩ : U) ⟨a.val.finish,finish_mem a.property⟩ where
  toFun t := ⟨a.val.p t,a.property (mem_range_self t)⟩
  continuous_toFun := Continuous.subtype_mk a.val.p.continuous _
  source' := Subtype.ext a.val.p.source
  target' := Subtype.ext a.val.p.target

/-- A local choice of center and connecting paths within a chart. -/
structure Chart (U : Set Y) where
  center : U
  path : ∀ x : U, Path x center
  fill : ∀ a : inside U, ((restrictArrow a).trans
    (path ⟨a.val.finish,finish_mem a.property⟩)).Homotopy
    (path ⟨a.val.start,start_mem a.property⟩)

namespace Chart

def ofSimplyConnected (U : Set Y) [SimplyConnectedSpace U] : Chart U where
  center := Classical.arbitrary U
  path x := PathConnectedSpace.somePath x _
  fill _ := (SimplyConnectedSpace.paths_homotopic _ _).some

variable (C : Chart U)

def fromPoint (x : U) : Arrow Y :=
  ⟨x.val,C.center.val,(C.path x).map continuous_subtypeVal⟩

theorem fromPoint_inside (x : U) : C.fromPoint x ∈ inside U := by
  rintro _ ⟨t,rfl⟩
  exact (C.path x t).property

def face (a : inside U) : Face U :=
  ⟨_,_,_,restrictArrow a,C.path _,C.path _,C.fill a⟩

def cone (a : inside U) : C(Δ,Y) :=
  ⟨fun t => (Triangle.singular (C.face a) t).val,
    continuous_subtypeVal.comp (Triangle.singular (C.face a)).continuous⟩

theorem cone_inside (a : inside U) : range (C.cone a) ⊆ U := by
  rintro _ ⟨t,rfl⟩
  exact (Triangle.singular (C.face a) t).property

theorem first (a : inside U) (t : unitInterval) : Triangle.p (C.cone a) t = a.val.p t :=
  congrArg Subtype.val (Triangle.on₀₁ (C.face a) t)

theorem second (a : inside U) (t : unitInterval) :
    Triangle.q (C.cone a) t = (C.fromPoint ⟨a.val.finish,finish_mem a.property⟩).p t :=
  congrArg Subtype.val (Triangle.on₁₂ (C.face a) t)

theorem diagonal (a : inside U) (t : unitInterval) :
    Triangle.u (C.cone a) t = (C.fromPoint ⟨a.val.start,start_mem a.property⟩).p t :=
  congrArg Subtype.val (Triangle.on₀₂ (C.face a) t)

theorem cone_boundary (a : inside U) :
    faceBd p R χ (simplex (C.cone a)) =
      transport p R χ a.val.p • Finsupp.single (C.fromPoint ⟨a.val.finish,finish_mem a.property⟩) 1 -
      Finsupp.single (C.fromPoint ⟨a.val.start,start_mem a.property⟩) 1 +
      Finsupp.single a.val 1 := by
  rw [faceBd_simplex,(path_eq p R χ (C.first a)).1,(path_eq p R χ (C.first a)).2,
    (path_eq p R χ (C.second a)).1,(path_eq p R χ (C.diagonal a)).1]
  rfl

end Chart
end
end WildKnot.PathBar.Total
