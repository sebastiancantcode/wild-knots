module

public import WildKnot.FramingCompressionMap

@[expose] public section

/-!
# Functoriality for maps preserving the two phases

A map preserving both phases acts on the completed complex without any
loss of filtration. A bounded homotopy of the ordinary maps in degree one
suffices to identify the maps on completed first homology.
-/

namespace WildKnot.Multiplicity
open PathBar PathBar.Total Energy Energy.Compression Chains Set
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (p : C(Y,Target)) (r : ℕ) (f : C(X,Y))

private theorem compatible :
    Weighted.Compatible (p.comp f) angleRoutes (character r) p angleRoutes (character r)
      f (fun _ => 1) := by
  intro x y a
  rw [one_mul,mul_one]
  rfl

def on₁ := extendOperator (wt₁ (p.comp f) r) (wt₁ p r) (Weighted.onArrows f (fun _ => 1))
  (by
    rintro ⟨x,y,e⟩
    change ∀ j, Weighted.onArrows f (fun _ => 1) (arrow e) j ≠ 0 →
      _ ≤ _ + ((Weighted.onArrows f (fun _ => 1) (arrow e) j).order : ℝ)
    rw [Weighted.arrow_formula,one_smul]
    exact fun j h => (Good.single (w := wt₁ p r) (P := fun _ => True)
      (i := ⟨_,_,e.map f.continuous⟩) trivial le_rfl j h).2)

def on₀ := extendOperator (wt₀ (p.comp f) r) (wt₀ p r) (Weighted.onVertices f (fun _ => 1))
  (by
    intro x
    change ∀ j, Weighted.onVertices f (fun _ => 1) (vertex x) j ≠ 0 →
      _ ≤ _ + ((Weighted.onVertices f (fun _ => 1) (vertex x) j).order : ℝ)
    rw [Weighted.vertex_formula,one_smul]
    exact fun j h => (Good.single (w := wt₀ p r) (P := fun _ => True)
      (i := f x) trivial le_rfl j h).2)

def on₂ := extendOperator (wt₂ (p.comp f) r) (wt₂ p r) (Weighted.onFaces f (fun _ => 1))
  (by
    intro a
    change ∀ j, Weighted.onFaces f (fun _ => 1) (simplex a) j ≠ 0 →
      _ ≤ _ + ((Weighted.onFaces f (fun _ => 1) (simplex a) j).order : ℝ)
    rw [Weighted.face_formula,one_smul]
    exact fun j h => (Good.single (w := wt₂ p r) (P := fun _ => True)
      (i := f.comp a) trivial le_rfl j h).2)

def push : MV.Map (cells (p.comp f) r).all.complex (cells p r).all.complex where
  f₀ := Shift.allMap (on₀ p r f)
  f₁ := Shift.allMap (on₁ p r f)
  f₂ := Shift.allMap (on₂ p r f)
  comm₁ x := by
    refine Subtype.ext (Shift.square (on₁ p r f) (on₀ p r f)
      (cells (p.comp f) r).d₁ (cells p r).d₁ ?_ x)
    intro a
    unfold on₁ on₀ cells
    simp only [extendCells]
    erw [extendOperator_pack,extendOperator_pack,extendOperator_pack,extendOperator_pack]
    exact congrArg (pack (wt₀ p r)) (Weighted.comm₁ (compatible p r f) _)
  comm₂ x := by
    refine Subtype.ext (Shift.square (on₂ p r f) (on₁ p r f)
      (cells (p.comp f) r).d₂ (cells p r).d₂ ?_ x)
    intro a
    unfold on₁ on₂ cells
    simp only [extendCells]
    erw [extendOperator_pack,extendOperator_pack,extendOperator_pack,extendOperator_pack]
    exact congrArg (pack (wt₁ p r)) (Weighted.comm₂ (compatible p r f) _)

theorem on₁_arrow {x y : X} (e : Path x y) :
    (on₁ p r f).linear (pack (wt₁ (p.comp f) r) (arrow e)) =
      pack (wt₁ p r) (arrow (e.map f.continuous)) := by
  unfold on₁
  rw [extendOperator_pack,Weighted.arrow_formula,one_smul]

theorem deform {D E : Cells} (A : MV.Map D.all.complex E.all.complex)
    (B : MV.Map E.all.complex D.all.complex)
    (V : Operator D.w₁ E.w₁ 0) (W : Operator E.w₁ D.w₁ 0)
    (ha : A.f₁ = Shift.allMap V) (hb : B.f₁ = Shift.allMap W)
    {s : ℝ} (H : Operator D.w₁ D.w₂ s) (K : Operator D.w₀ D.w₁ s)
    (he : ∀ i, atom D.w₁ i - W.linear (V.linear (atom D.w₁ i)) =
      D.d₂.linear (H.linear (atom D.w₁ i)) + K.linear (D.d₁.linear (atom D.w₁ i))) :
    Function.LeftInverse B.induced A.induced := by
  intro z
  obtain ⟨x,hx,rfl⟩ := D.all.complex.represent z
  rw [MV.Map.induced_cls,MV.Map.induced_cls]
  symm
  apply (D.all.complex.cls_eq _ _).mpr
  refine ⟨Shift.allMap H x, ?_⟩
  let L := LinearMap.id - W.linear.comp V.linear
  let R := D.d₂.linear.comp H.linear + K.linear.comp D.d₁.linear
  have h : L x.val = R x.val := by
    refine agree_on_support L R (a := 0) (b := s) ?_ ?_ (fun i _ => he i) x.val x.property
    · intro y t hy
      simp only [L,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,map_sub,
        Operator.coordinates_linear,add_zero]
      exact (filtration _ _).sub_mem hy (by simpa only [add_zero] using W.shift _ _ (V.shift _ _ hy))
    · intro y t hy
      simp only [R,LinearMap.add_apply,LinearMap.comp_apply,map_add,Operator.coordinates_linear]
      apply (filtration _ _).add_mem
      · simpa only [add_zero] using D.d₂.shift _ _ (H.shift _ _ hy)
      · simpa only [add_zero] using K.shift _ _ (D.d₁.shift _ _ hy)
  have h₀ : D.d₁.linear x.val = 0 := congrArg Subtype.val hx
  simp only [R,LinearMap.add_apply,LinearMap.comp_apply,h₀,map_zero,add_zero] at h
  rw [ha,hb]
  exact Subtype.ext h.symm

end
end WildKnot.Multiplicity
