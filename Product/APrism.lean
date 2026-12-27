module

public import WildKnot.FramingCompressionMap

@[expose] public section

/-! A homotopy preserving the angular phase extends the ordinary prism
identity to completed chains. The first phase controls the filtration,
so the second phase need not be preserved. -/

namespace WildKnot.Energy.Compression
open PathBar PathBar.Total Chains Chains.AngularChange unitInterval
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (p : C(X,Target)) (i : C(Y,X)) (r : ℕ)

def back := Retraction.backward p angleRoutes (character r) i

def back₀ := extendOperator (wt₀ (p.comp i) r) (wt₀ p r) (back p i r).f₀ (by
  intro x y h
  have g : Good (wt₀ (p.comp i) r x) (wt₀ p r) (fun _ => True) ((back p i r).f₀ (vertex x)) := by
    change Good _ _ _ (Weighted.onVertices i (fun _ => 1) (vertex x))
    rw [Weighted.vertex_formula,one_smul]
    exact Good.single trivial le_rfl
  exact (g y h).2)

def back₁ := extendOperator (wt₁ (p.comp i) r) (wt₁ p r) (back p i r).f₁ (by
  intro a b h
  have g : Good (wt₁ (p.comp i) r a) (wt₁ p r) (fun _ => True) ((back p i r).f₁ (arrow a.p)) := by
    change Good _ _ _ (Weighted.onArrows i (fun _ => 1) (arrow a.p))
    rw [Weighted.arrow_formula,one_smul]
    exact Good.single trivial le_rfl
  exact (g b h).2)

def back₂ := extendOperator (wt₂ (p.comp i) r) (wt₂ p r) (back p i r).f₂ (by
  intro a b h
  have g : Good (wt₂ (p.comp i) r a) (wt₂ p r) (fun _ => True) ((back p i r).f₂ (simplex a)) := by
    change Good _ _ _ (Weighted.onFaces i (fun _ => 1) (simplex a))
    rw [Weighted.face_formula,one_smul]
    exact Good.single trivial le_rfl
  exact (g b h).2)

def completedBack : MV.Map (cells (p.comp i) r).all.complex (cells p r).all.complex where
  f₀ := Shift.allMap (back₀ p i r)
  f₁ := Shift.allMap (back₁ p i r)
  f₂ := Shift.allMap (back₂ p i r)
  comm₁ x := by
    refine Subtype.ext (Shift.square (back₁ p i r) (back₀ p i r)
      (cells (p.comp i) r).d₁ (cells p r).d₁ ?_ x)
    intro a
    unfold back₁ back₀ cells
    simp only [extendCells]
    erw [extendOperator_pack,extendOperator_pack,extendOperator_pack,extendOperator_pack]
    exact congrArg (pack (wt₀ p r)) ((back p i r).comm₁ _)
  comm₂ x := by
    refine Subtype.ext (Shift.square (back₂ p i r) (back₁ p i r)
      (cells (p.comp i) r).d₂ (cells p r).d₂ ?_ x)
    intro a
    unfold back₂ back₁ cells
    simp only [extendCells]
    erw [extendOperator_pack,extendOperator_pack,extendOperator_pack,extendOperator_pack]
    exact congrArg (pack (wt₁ p r)) ((back p i r).comm₂ _)

variable {i} {f : C(X,Y)} (H : (ContinuousMap.id X).Homotopy (i.comp f))
  (flat : ∀ t x, (p (H (t,x))).1 = (p x).1)

include flat in
theorem zeroGain (x : X) : (0 : ℝ) ≤ offset p H x := by
  rw [offset_eq p H x (0 : C(I,ℝ)) rfl (fun t => by rw [flat,sub_self]; simp)]
  exact le_rfl

include flat in
theorem track_min (x : X) : height (p x) ≤ edgeMin p (H.evalAt x) := by
  let d : C(I,ℝ) := ⟨fun t => lift p (H.evalAt x) t - height (p x), by fun_prop⟩
  have hd (t) : (d t : Angle) = 0 := by
    change ((lift p (H.evalAt x) t - height (p x) : ℝ) : Angle) = 0
    rw [AddCircle.coe_sub,lifts,height_coe]
    exact sub_eq_zero.mpr (flat t x)
  obtain ⟨_,h⟩ := period_exists d hd
  obtain ⟨t,ht⟩ := min_attained (lift p (H.evalAt x)).toContinuousMap
  have he := (h t).trans (h 0).symm
  change lift p (H.evalAt x) t - height (p x) =
    lift p (H.evalAt x) 0 - height (p x) at he
  rw [Path.source] at he
  have he := he.trans (sub_self (height (p x)))
  exact (ht.trans (sub_eq_zero.mp he)).symm.le

theorem triangle_min_bound {x y : X} (a : Path x y)
    (b : C(Δ,X)) (per : C(Δ,I)) (hb : b (Triangle.e₀₁ 0) = x)
    (hs : per (Triangle.e₀₁ 0) = 0) (he : ∀ z, (p (b z)).1 = (p (a (per z))).1) :
    edgeMin p a ≤ floor p b := by
  let : ConnectedSpace Δ := Triangle.onto.connectedSpace Triangle.collapse.continuous
  let d : C(Δ,ℝ) := ⟨fun z => plane p b z - lift p a (per z), by fun_prop⟩
  have hd (z) : (d z : Angle) = 0 := by
    change ((plane p b z - lift p a (per z) : ℝ) : Angle) = 0
    rw [AddCircle.coe_sub,plane_lift,lifts,he,sub_self]
  obtain ⟨_,h⟩ := period_exists d hd
  let z := (triangle_min (plane p b)).choose
  have hh := (h z).trans (h (Triangle.e₀₁ 0)).symm
  change plane p b z - lift p a (per z) =
    plane p b (Triangle.e₀₁ 0) - lift p a (per (Triangle.e₀₁ 0)) at hh
  rw [plane_source,hb,hs,Path.source,sub_self] at hh
  exact (edge_le p a (per z)).trans_eq (sub_eq_zero.mp hh).symm

def prism₀ := extendOperator (wt₀ p r) (wt₁ p r) (Prism.h₀ H) (by
  intro x a h
  have g : Good (wt₀ p r x) (wt₁ p r) (fun _ => True) (Prism.h₀ H (vertex x)) := by
    rw [Prism.h₀_vertex,← zero_sub]
    exact Good.sub (by simp [Good]) (Good.single trivial
      (mul_le_mul_of_nonneg_right (track_min p H flat x) (Nat.cast_nonneg r)))
  exact (g a h).2)

def prism₁ := extendOperator (wt₁ p r) (wt₂ p r) (Prism.h₁ H) (by
  intro a b h
  have g : Good (wt₁ p r a) (wt₂ p r) (fun _ => True) (Prism.h₁ H (arrow a.p)) := by
    rw [Prism.h₁_arrow]
    refine Good.sub (Good.single trivial ?_) (Good.single trivial ?_)
    · exact mul_le_mul_of_nonneg_right (triangle_min_bound p a.p (Prism.lower H a.p)
        ⟨_,Prism.fst_cont⟩ ((Prism.lower_p H a.p 0).trans a.p.source) rfl
        (fun z => flat _ _)) (Nat.cast_nonneg r)
    · exact mul_le_mul_of_nonneg_right (triangle_min_bound p a.p (Prism.upper H a.p)
        ⟨_,Prism.snd_cont⟩ ((Prism.upper_p H a.p 0).trans (H.evalAt _).source) rfl
        (fun z => flat _ _)) (Nat.cast_nonneg r)
  exact (g b h).2)


/-- A compression stationary in angle embeds completed homology. -/
def into : MV.Into (cells p r).all.complex (cells (p.comp i) r).all.complex where
  forward := completed p H (zeroGain p H flat) r
  backward := completedBack p i r
  homotopy := {
    h₀ := Shift.allMap (prism₀ p r H flat)
    h₁ := Shift.allMap (prism₁ p r H flat)
    eq₀ := by
      intro x
      let A := vertices p H (zeroGain p H flat) r
      let B := back₀ p i r
      let C := prism₀ p r H flat
      let D : Operator (wt₁ p r) (wt₀ p r) 0 := (cells p r).d₁
      let G := B.linear.comp A.linear + D.linear.comp C.linear
      refine Subtype.ext (agree_on_support LinearMap.id G (a := 0) (b := 0) ?_ ?_ ?_ x.val x.property)
      · intro y t hy
        rw [add_zero]
        exact hy
      · intro y t hy
        simp only [G,LinearMap.add_apply,LinearMap.comp_apply,map_add,Operator.coordinates_linear]
        apply (filtration _ _).add_mem
        · simpa only [zero_mul,add_zero] using B.shift _ _ (A.shift _ _ hy)
        · simpa only [add_zero] using D.shift _ _ (C.shift _ _ hy)
      · intro y _
        rw [← pack_single]
        simp only [G,A,B,C,D,vertices,back₀,prism₀,cells,extendCells,LinearMap.add_apply,
          LinearMap.comp_apply,LinearMap.id_apply]
        erw [Shift.on_pack,extendOperator_pack,extendOperator_pack,extendOperator_pack,← map_add]
        exact congrArg (pack (wt₀ p r))
          (Retraction.retract₀ p angleRoutes (character r) i f H _)
    eq₁ := by
      intro x
      let A := arrows p H (zeroGain p H flat) r
      let B := back₁ p i r
      let C := prism₁ p r H flat
      let D : Operator (wt₂ p r) (wt₁ p r) 0 := (cells p r).d₂
      let E : Operator (wt₁ p r) (wt₀ p r) 0 := (cells p r).d₁
      let F := prism₀ p r H flat
      let G := B.linear.comp A.linear + D.linear.comp C.linear + F.linear.comp E.linear
      refine Subtype.ext (agree_on_support LinearMap.id G (a := 0) (b := 0) ?_ ?_ ?_ x.val x.property)
      · intro y t hy
        rw [add_zero]
        exact hy
      · intro y t hy
        simp only [G,LinearMap.add_apply,LinearMap.comp_apply,map_add,Operator.coordinates_linear]
        apply (filtration _ _).add_mem
        · apply (filtration _ _).add_mem
          · simpa only [zero_mul,add_zero] using B.shift _ _ (A.shift _ _ hy)
          · simpa only [add_zero] using D.shift _ _ (C.shift _ _ hy)
        · simpa only [add_zero] using F.shift _ _ (E.shift _ _ hy)
      · intro y _
        rw [← pack_single]
        simp only [G,A,B,C,D,E,F,arrows,back₁,prism₁,prism₀,cells,extendCells,
          LinearMap.add_apply,LinearMap.comp_apply,LinearMap.id_apply]
        erw [Shift.on_pack,extendOperator_pack,extendOperator_pack,extendOperator_pack,
          extendOperator_pack,extendOperator_pack,← map_add,← map_add]
        exact congrArg (pack (wt₁ p r))
          (Retraction.retract₁ p angleRoutes (character r) i f H _) }

end
end WildKnot.Energy.Compression
