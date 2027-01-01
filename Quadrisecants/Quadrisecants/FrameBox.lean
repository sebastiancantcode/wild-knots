import Mathlib.Tactic.FinCases
import Quadrisecants.FrameSurface

/-! Cancellation on the six faces of a rectangular box.
The axes of the three positive faces are taken in cyclic order. -/
namespace Quadrisecants.Spin
open Set Face
noncomputable section

structure Span where
  l : ℝ
  r : ℝ
  ord : l ≤ r

def Span.interval (a : Span) := Icc a.l a.r
def Span.times (a b : Span) : Tile := ⟨a.l,a.r,b.l,b.r,a.ord,b.ord⟩

abbrev Space := (ℝ × ℝ) × ℝ

namespace Box
variable (x y z : Span)

def solid : Set Space := (x.interval ×ˢ y.interval) ×ˢ z.interval
def wall : Surface Space (Fin 6) where
  tile := ![y.times z,y.times z,z.times x,z.times x,x.times y,x.times y]
  map := ![fun p => ((x.r,p.1),p.2),fun p => ((x.l,p.1),p.2),
    fun p => ((p.2,y.r),p.1),fun p => ((p.2,y.l),p.1),
    fun p => ((p.1,p.2),z.r),fun p => ((p.1,p.2),z.l)]
  coeff := ![1,-1,1,-1,1,-1]

theorem closed : (wall x y z).Closed := by
  intro φ
  simp [Fin.sum_univ_succ,wall,Span.times,turn]
  ring

theorem maps (i : Fin 6) : MapsTo ((wall x y z).map i) ((wall x y z).tile i).carrier
    (solid x y z) := by
  intro p hp
  fin_cases i
  · exact ⟨⟨right_mem_Icc.mpr x.ord,hp.1⟩,hp.2⟩
  · exact ⟨⟨left_mem_Icc.mpr x.ord,hp.1⟩,hp.2⟩
  · exact ⟨⟨hp.2,right_mem_Icc.mpr y.ord⟩,hp.1⟩
  · exact ⟨⟨hp.2,left_mem_Icc.mpr y.ord⟩,hp.1⟩
  · exact ⟨hp,right_mem_Icc.mpr z.ord⟩
  · exact ⟨hp,left_mem_Icc.mpr z.ord⟩

theorem cont (i : Fin 6) : Continuous ((wall x y z).map i) := by
  fin_cases i <;> simp [wall] <;> (refine ⟨⟨?_,?_⟩,?_⟩ <;> fun_prop)

theorem compact : IsCompact (solid x y z) :=
  (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc

theorem contractible : ContractibleSpace (solid x y z) := by
  have c : Convex ℝ (solid x y z) := ((convex_Icc _ _).prod (convex_Icc _ _)).prod (convex_Icc _ _)
  exact c.contractibleSpace ⟨((x.l,y.l),z.l),⟨left_mem_Icc.mpr x.ord,
    left_mem_Icc.mpr y.ord⟩,left_mem_Icc.mpr z.ord⟩

/-- A cube disjoint from the singular fiber contributes zero, for
arbitrary choices of face frames and compatible edge vectors. -/
theorem zero {v : Space → Point} (cv : ContinuousOn v (solid x y z))
    (hn : ∀ p ∈ solid x y z, v p ≠ 0) (A : (wall x y z).Data v) : A.sum = 0 := by
  obtain ⟨w,hw⟩ := field_exists (compact x y z) (contractible x y z) cv hn
  exact (closed x y z).zero A w (fun i => hw.comp (cont x y z i) (maps x y z i))

end Box
end
end Quadrisecants.Spin
