import Quadrisecants.IndicateCofinal
import Quadrisecants.IndicateRound
import Quadrisecants.GridExhausts

/-! A reduction to the edge groups of finite cubical regions. The region
includes every closed square and cube contained in the compact set, so
missing cubes are connected by moves through missing faces. -/
namespace Quadrisecants.Indicate
open Set SupportDrop LiftedSplit.Grid LiftedSplit.Grid.Twist
noncomputable section

variable {K U : Set Space}

theorem finite_faces (ck : IsCompact K) (n : ℕ) : Finite (region n K).faces := by
  let _ : Finite Axis := Finite.of_injective _ Axis.index_injective
  have h : (region n K).faces.Finite := by
    apply ((finite_univ (α := Axis)).prod (cells_finite ck n)).subset
    intro f hf
    obtain ⟨x,hx⟩ := faceCell_nonempty n f
    exact ⟨mem_univ _,x,faceCell_cell n f hx,hf hx⟩
  exact h

/-- The finite regions required by the reduction. The presentation uses
all grid edges, with only finitely many square relators. -/
def GridCriterion : Prop :=
  ∀ (T : Region) [Finite T.cubes] [Finite T.faces],
    ConnectedOutside (faces T) (cubes T) → LocallyIndicable (Q T.faces)

theorem of_grid (ind : GridCriterion) (ex : Exhausts U) (pc : IsPathConnected U)
    (o : U) : LocallyIndicable (FundamentalGroup U o) := by
  apply Lifts.indicable
  intro ι fin p R fr sub
  obtain ⟨D,cd,du,b,q,hq,kr⟩ := compact_presentation o p R fr sub
  obtain ⟨K,ck,conn,ku,dk⟩ := ex D cd du
  obtain ⟨n,close⟩ := exists_close cd dk
  obtain ⟨j,hj⟩ := close.factors ku du pc (atPt b)
  let _ := finite_region ck n
  let _ := finite_faces ck n
  refine ⟨Q (region n K).faces,inferInstance,ind _ (connected_region conn n),
    (close.toGrid (atPt b)).comp q,j,?_,?_⟩
  · rw [← MonoidHom.comp_assoc,hj]
    exact hq
  · intro r hr
    change close.toGrid (atPt b) (q r) = 1
    rw [MonoidHom.mem_ker.mp (kr hr),map_one]

theorem of_bounded (ind : GridCriterion) {B : Set Space} (op : IsOpen U) (sub : U ⊆ B)
    (cb : IsCompact B) (conn : IsConnected Uᶜ) (pc : IsPathConnected U) (o : U) :
    LocallyIndicable (FundamentalGroup U o) :=
  of_grid ind (exhausts_of_bounded op sub cb conn) pc o

end
end Quadrisecants.Indicate
