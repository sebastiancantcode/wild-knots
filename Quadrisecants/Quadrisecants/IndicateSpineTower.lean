import Quadrisecants.IndicateTower
import Quadrisecants.IndicatePivot
import Quadrisecants.IndicateGrid

/-! Start a tower with the square system obtained by deleting one pivot
per cube. This leaves the same presented group. The second homology
vanishes at every finite height, also after restricting the squares. -/
namespace Quadrisecants.Indicate
open Finsupp LiftedSplit.Grid LiftedSplit.Grid.Twist SupportDrop
noncomputable section

abbrev model (F : Set Face) : Squares where
  E := Edge
  F := F
  a f := (f.val.1.prev,f.val.2)
  b f := (f.val.1.next,tip (f.val.1.prev,f.val.2))
  c f := (f.val.1.next,f.val.2)
  d f := (f.val.1.prev,tip (f.val.1.next,f.val.2))

theorem model_boundary (F : Set Face) : (model F).boundary = rimMap F := by
  apply lhom_ext
  rintro ⟨⟨a,p⟩,h⟩ r
  rw [Squares.boundary,linearCombination_single,rimMap,LinearMap.comp_apply,
    lmapDomain_apply,mapDomain_single,faceBoundaryOver_single]
  simp only [model,smul_sub,smul_single,smul_eq_mul,mul_one]

inductive Tower (S : Squares) : Squares → Prop
  | base : Tower S S
  | part {T : Squares} {I : Type} : Tower S T → (i : I ↪ T.F) → Tower S (T.restrict i)
  | cyclic {T : Squares} : Tower S T → (τ : T.E → Multiplicative ℤ) → Tower S (T.cover τ)

theorem Tower.independent {S D : Squares} (t : Tower S D) (h : S.Independent) :
    D.Independent := by
  induction t with
  | base => exact h
  | part _ i ih => exact ih.restrict i
  | cyclic _ τ ih => exact ih.cyclic τ

theorem spine_tower (T : Region) [Finite T.cubes] (conn : ConnectedOutside (faces T) (cubes T))
    {D : Squares} (t : Tower (model (spine T)) D) : Function.Injective D.boundary := by
  apply t.independent
  rw [Squares.Independent, model_boundary]
  exact spine_injective T conn

/-- Every edge cycle supported on the designated edges bounds on the
designated faces. The vertex boundary is shared by the two subcomplexes. -/
def Squares.Fills (S : Squares) {V : Type} (d : (S.E →₀ ℚ) →ₗ[ℚ] V →₀ ℚ)
    (E : Set S.E) (F : Set S.F) : Prop :=
  ∀ z ∈ Finsupp.supported ℚ ℚ E, d z = 0 →
    ∃ w ∈ Finsupp.supported ℚ ℚ F, S.boundary w = z

/-- Uniqueness of fillings gives first-homology vanishing on an
intersection, including intersections of deck translates. -/
theorem Squares.Independent.inter {S : Squares} (h : S.Independent) {V : Type}
    {d : (S.E →₀ ℚ) →ₗ[ℚ] V →₀ ℚ} {E E' : Set S.E} {F F' : Set S.F}
    (a : S.Fills d E F) (b : S.Fills d E' F') : S.Fills d (E ∩ E') (F ∩ F') := by
  intro z hz hd
  rw [Finsupp.supported_inter] at hz
  obtain ⟨v,hv,ev⟩ := a z hz.1 hd
  obtain ⟨w,hw,ew⟩ := b z hz.2 hd
  have eq := h (ev.trans ew.symm)
  subst w
  exact ⟨v,by rw [Finsupp.supported_inter]; exact ⟨hv,hw⟩,ev⟩

theorem criterion_of_spines (h : ∀ (T : Region) [Finite T.cubes] [Finite T.faces],
    ConnectedOutside (faces T) (cubes T) → LocallyIndicable (Q (spine T))) : GridCriterion :=
  fun T _ _ conn => spine_indicable T (h T conn)

end
end Quadrisecants.Indicate
