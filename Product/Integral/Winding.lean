module

public import Product.Integral.Motion
public import Product.Integral.Cocycle
public import Simple.Labels

@[expose] public section

/-!
# The winding cocycle and its extension to an isotopy track

Fix a lift of each point of the circle. The discrepancy at the two
ends of any lifted edge computes its integral winding. For the faces of
a singular triangle, the three lifts may be taken from a single lift of
the triangle, so the discrepancies telescope.
-/

namespace WildKnot.Integral
open Set Topology unitInterval
open WildKnot.Singular (Simplex faceMap)
open WildKnot.Singular.PathModel (interval triangle face_triangle₀ face_triangle₁ face_triangle₂)
open WildKnot.PathBar.Triangle (e₀₁ e₀₂ e₁₂)
open WildKnot.Track.Labels
noncomputable section

def baseLift (a : Angle) : ℝ := Meridian.height (0,a)

theorem baseLift_coe (a : Angle) : (baseLift a : Angle) = a :=
  Meridian.height_coe (0,a)

def mark (a : C(I,Angle)) : Path ((0:Angle),a 0) (0,a 1) where
  toFun t := (0,a t)
  continuous_toFun := continuous_const.prodMk a.continuous
  source' := rfl
  target' := rfl

private theorem discrepancy (a : C(I,Angle)) (L : C(I,ℝ))
    (h : ∀ t, (L t : Angle) = a t) :
    (Meridian.turns (mark a) : ℝ) =
      (L 1 - baseLift (L 1 : Angle)) - (L 0 - baseLift (L 0 : Angle)) := by
  let p : Path (baseLift (a 0)) (L 1 - L 0 + baseLift (a 0)) :=
    { toFun t := L t - L 0 + baseLift (a 0)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := rfl }
  have hp (t : I) : (p t : Angle) = (mark a t).2 := by
    change ((L t - L 0 + baseLift (a 0) : ℝ) : Angle) = a t
    rw [AddCircle.coe_add,AddCircle.coe_sub,h,h,baseLift_coe,sub_add_cancel]
  have he := Meridian.endpoint (mark a) p hp
  change L 1 - L 0 + baseLift (a 0) =
    baseLift (a 1) + (Meridian.turns (mark a) : ℝ) at he
  rw [h 1,h 0]
  linarith

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : Set E}

def readEdge (m : C(↥Y,Angle)) (ξ : Simplex E 2) (hs : ξ.Within Y) : C(I,Angle) where
  toFun t := m ⟨ξ.val (interval t).val,hs _ (interval t).property⟩
  continuous_toFun := m.continuous.comp ((ξ.cont.comp
    (continuous_subtypeVal.comp interval.continuous)).subtype_mk _)

/-- Evaluation outside Y is immaterial, and is set to zero on generators there. -/
def windingCochain (m : C(↥Y,Angle)) : Chain E 2 →ₗ[ℤ] ℤ := by
  classical
  exact Finsupp.linearCombination ℤ fun ξ : Simplex E 2 =>
    if hs : ξ.Within Y then Meridian.turns (mark (readEdge m ξ hs)) else 0

theorem winding_edge (m : C(↥Y,Angle)) (ξ : Simplex E 2) (hs : ξ.Within Y)
    (L : C(I,ℝ)) (h : ∀ t, (L t : Angle) =
      m ⟨ξ.val (interval t).val,hs _ (interval t).property⟩) :
    (windingCochain m (gen ξ) : ℝ) =
      (L 1 - baseLift (L 1 : Angle)) - (L 0 - baseLift (L 0 : Angle)) := by
  classical
  have he : windingCochain m (gen ξ) = Meridian.turns (mark (readEdge m ξ hs)) := by
    simp [windingCochain,gen,hs]
  rw [he]
  exact discrepancy _ L h

private theorem winding_triangle (m : C(↥Y,Angle)) (ξ : Simplex E 3) (hs : ξ.Within Y) :
    windingCochain m (boundary 2 (gen ξ)) = 0 := by
  let a : C(PathBar.Δ,Angle) :=
    ⟨fun z => m ⟨ξ.val (triangle z).val,hs _ (triangle z).property⟩,
      m.continuous.comp ((ξ.cont.comp
        (continuous_subtypeVal.comp triangle.continuous)).subtype_mk _)⟩
  obtain ⟨L,hL,_⟩ := PathBar.triangle_lift a _ (baseLift_coe (a (e₀₁ 0)))
  have side (i : Fin 3) (e : C(I,PathBar.Δ))
      (he : ∀ t, faceMap i (interval t) = triangle (e t)) :
      (windingCochain m (gen (ξ.face i)) : ℝ) =
        (L (e 1) - baseLift (L (e 1) : Angle)) - (L (e 0) - baseLift (L (e 0) : Angle)) := by
    refine winding_edge m _ (hs.face i) (L.comp e) ?_
    intro t
    refine (hL (e t)).trans (congrArg m (Subtype.ext ?_))
    exact congrArg (fun u => ξ.val u.val) (he t).symm
  have eq : boundary 2 (gen ξ) = gen (ξ.face 0) - gen (ξ.face 1) + gen (ξ.face 2) := by
    rw [boundary_gen,Fin.sum_univ_three]
    norm_num
    abel
  rw [eq,map_add,map_sub]
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_add,Int.cast_sub,Int.cast_zero,side 0 e₁₂ face_triangle₀,
    side 1 e₀₂ face_triangle₁,side 2 e₀₁ face_triangle₂,
    show e₁₂ 1 = e₀₂ 1 from rfl,show e₁₂ 0 = e₀₁ 1 from rfl,
    show e₀₂ 0 = e₀₁ 0 from rfl]
  abel

theorem winding_cocycle (m : C(↥Y,Angle)) (x : Chain E 3) (hx : x ∈ onSet 3 Y) :
    windingCochain m (boundary 2 x) = 0 := by
  exact (Submodule.mem_bot ℤ).mp (gen_induction ⊥ ((windingCochain m).comp (boundary 2))
    (fun ξ hξ => (Submodule.mem_bot ℤ).mpr (winding_triangle m ξ hξ)) hx)

variable {N Z : Type} [TopologicalSpace N] [CompactSpace N] [T2Space N]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- Extend a winding cocycle on the initial collar to the entire track
complement, preserving its value on each singular edge in the collar. -/
theorem extend_winding (f : C(I,C(N,Z))) (h : ∀ t, IsEmbedding (f t))
    (m : C(↥(collar f),Angle)) :
    ∃ c : Chain (ℝ × Z) 2 →ₗ[ℤ] ℤ,
      (∀ x ∈ onSet 3 (track f), c (boundary 2 x) = 0) ∧
      ∀ (ξ : Simplex (ℝ × Z) 2) (hs : ξ.Within (collar f)) (L : C(I,ℝ)),
        (∀ t, (L t : Angle) = m ⟨ξ.val (interval t).val,hs _ (interval t).property⟩) →
        (c (gen ξ) : ℝ) =
          (L 1 - baseLift (L 1 : Angle)) - (L 0 - baseLift (L 0 : Angle)) := by
  have hv : ∀ n, RelativeVanish n (track f) (collar f) :=
    fun n _ hx hd => track_relative f h n hx hd
  obtain ⟨c,hc,he⟩ := extend_cocycle hv _ (winding_cocycle m)
  refine ⟨c,hc,fun ξ hs L hL => ?_⟩
  rw [he _ (gen_mem hs)]
  exact winding_edge m ξ hs L hL

end
end WildKnot.Integral
