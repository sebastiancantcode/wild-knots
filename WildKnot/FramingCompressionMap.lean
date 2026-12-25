module

public import WildKnot.FramingCompressionBounds
public import WildKnot.BoundedNerveCones

@[expose] public section

/-!
# Compression acts on completed chains

The uniform bound gives a chain map of completed complexes. Its square
with the two finite-chain inclusions commutes. Consequently injectivity
of the finite-chain inclusion on the intermediate space suffices on the
original space, by the ordinary prism identity.
-/

namespace WildKnot.Energy.Compression
open PathBar PathBar.Total Chains Set
noncomputable section

namespace Shift
variable {α β γ δ : Type}
  {u : α → ℝ} {v : β → ℝ} {w : γ → ℝ} {z : δ → ℝ}
  {s : ℝ}

def op (u : α → ℝ) (v : β → ℝ) (s : ℝ)
    (A : (α →₀ Coeff) →ₗ[Coeff] (β →₀ Coeff))
    (h : ∀ a b, A (Finsupp.single a 1) b ≠ 0 →
      u a + s ≤ v b + ((A (Finsupp.single a 1) b).order : ℝ)) :
    Operator u v s where
  entry a := A (Finsupp.single a 1)
  finite a := (A (Finsupp.single a 1)).hasFiniteSupport
  bound := h

theorem on_pack (A : (α →₀ Coeff) →ₗ[Coeff] (β →₀ Coeff))
    (h : ∀ a b, A (Finsupp.single a 1) b ≠ 0 →
      u a + s ≤ v b + ((A (Finsupp.single a 1) b).order : ℝ))
    (x : α →₀ Coeff) : (op u v s A h).linear (pack u x) = pack v (A x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | single i c =>
    rw [← Finsupp.smul_single_one,map_smul,map_smul,map_smul,map_smul,pack_single]
    exact congrArg (c • ·) (Subtype.ext (funext ((op u v s A h).column i)))

def allMap (A : Operator u v s) : supported u univ →ₗ[Coeff] supported v univ :=
  A.linear.restrict (fun _ _ _ h => (h trivial).elim)

theorem square (A : Operator u v s) (B : Operator w z s)
    (D : Operator u w 0) (E : Operator v z 0)
    (h : ∀ a, E.linear (A.linear (pack u (Finsupp.single a 1))) =
      B.linear (D.linear (pack u (Finsupp.single a 1)))) (x : supported u univ) :
    E.linear (A.linear x.val) = B.linear (D.linear x.val) := by
  refine agree_on_support (E.linear.comp A.linear) (B.linear.comp D.linear)
    (a := s) (b := s) ?_ ?_ (fun i _ => by rw [← pack_single]; exact h i) x.val x.property
  · intro y t hy
    simp only [LinearMap.comp_apply,Operator.coordinates_linear]
    simpa only [add_zero] using E.shift _ _ (A.shift _ _ hy)
  · intro y t hy
    simp only [LinearMap.comp_apply,Operator.coordinates_linear]
    simpa only [add_zero] using B.shift _ _ (D.shift _ _ hy)

end Shift

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p : C(X,Target)) {i : C(Y,X)} {f : C(X,Y)}
    (H : (ContinuousMap.id X).Homotopy (i.comp f))
    {L : ℝ} (hb : ∀ x, L ≤ offset p H x) (r : ℕ)

def vertices := Shift.op (wt₀ p r) (wt₀ (p.comp i) r) (L*r)
  (ordinary p H r).f₀ (bound₀ p H hb r)

def arrows := Shift.op (wt₁ p r) (wt₁ (p.comp i) r) (L*r)
  (ordinary p H r).f₁ (bound₁ p H hb r)

def triangles := Shift.op (wt₂ p r) (wt₂ (p.comp i) r) (L*r)
  (ordinary p H r).f₂ (bound₂ p H hb r)

def completed : MV.Map (cells p r).all.complex (cells (p.comp i) r).all.complex where
  f₀ := Shift.allMap (vertices p H hb r)
  f₁ := Shift.allMap (arrows p H hb r)
  f₂ := Shift.allMap (triangles p H hb r)
  comm₁ x := by
    refine Subtype.ext (Shift.square (arrows p H hb r) (vertices p H hb r)
      (cells p r).d₁ (cells (p.comp i) r).d₁ ?_ x)
    intro a
    unfold arrows vertices cells
    simp only [extendCells]
    erw [Shift.on_pack,extendOperator_pack,extendOperator_pack,Shift.on_pack]
    exact congrArg (pack (wt₀ (p.comp i) r)) ((ordinary p H r).comm₁ _)
  comm₂ x := by
    refine Subtype.ext (Shift.square (triangles p H hb r) (arrows p H hb r)
      (cells p r).d₂ (cells (p.comp i) r).d₂ ?_ x)
    intro a
    unfold triangles arrows cells
    simp only [extendCells]
    erw [Shift.on_pack,extendOperator_pack,extendOperator_pack,Shift.on_pack]
    exact congrArg (pack (wt₁ (p.comp i) r)) ((ordinary p H r).comm₂ _)

theorem commutes (z : (complex p angleRoutes (character r)).H₁) :
    (completed p H hb r).induced
      ((cells p r).all.includeFinite.induced (finiteEquiv p r z)) =
    (cells (p.comp i) r).all.includeFinite.induced
      (finiteEquiv (p.comp i) r ((ordinary p H r).induced z)) := by
  obtain ⟨x,hx,rfl⟩ := (complex p angleRoutes (character r)).represent z
  apply congrArg (Submodule.Quotient.mk (p := (cells (p.comp i) r).all.complex.boundaries))
  apply Subtype.ext
  apply Subtype.ext
  exact Shift.on_pack (ordinary p H r).f₁ (bound₁ p H hb r) x

include hb in
theorem transfer (h : Function.Injective (cells (p.comp i) r).all.includeFinite.induced) :
    Function.Injective (cells p r).all.includeFinite.induced := by
  intro x y e
  obtain ⟨x,rfl⟩ := (finiteEquiv p r).surjective x
  obtain ⟨y,rfl⟩ := (finiteEquiv p r).surjective y
  have ee := congrArg (completed p H hb r).induced e
  rw [commutes,commutes] at ee
  exact congrArg (finiteEquiv p r)
    ((Retraction.into p angleRoutes (character r) i f H).injective
      ((finiteEquiv (p.comp i) r).injective (h ee)))

end
end WildKnot.Energy.Compression
