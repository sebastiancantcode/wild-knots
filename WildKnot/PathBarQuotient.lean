module

public import WildKnot.FoxGroup

@[expose] public section

/-!
# Epimorphisms of groups and twisted first homology

Given an action on a finite set of sheets and a character of a quotient
group, pull both back to the original group. Surjectivity of the homomorphism
implies surjectivity of the induced map on bar homology in degree one. The
vertices are the same, so lifting the edges of a cycle gives another cycle.
-/

namespace WildKnot.Fox
noncomputable section

namespace Link

/-- The exponent sum of the arcs on one component descends to the group. -/
def exponent (b : Bool) : Link → ℤ :=
  Quotient.lift (count b) fun _ _ h => count_same b h

@[simp] theorem exponent_word (b : Bool) (u : Word) :
    exponent b (word u) = count b u := rfl

@[simp] theorem exponent_one (b : Bool) : exponent b 1 = 0 := rfl

@[simp] theorem exponent_mul (b : Bool) (x y : Link) :
    exponent b (x*y) = exponent b x + exponent b y :=
  Quotient.inductionOn₂ x y (count_append b)

@[simp] theorem exponent_inv (b : Bool) (x : Link) :
    exponent b x⁻¹ = -exponent b x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← exponent_mul,inv_mul_cancel,exponent_one]

def exponentHom (b : Bool) : Link →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (exponent b g)
  map_one' := rfl
  map_mul' g h := congrArg Multiplicative.ofAdd (exponent_mul b g h)

@[simp] theorem exponentHom_apply (b : Bool) (g : Link) :
    exponentHom b g = Multiplicative.ofAdd (exponent b g) := rfl

end Link

namespace System
variable {G H : Type} [Group G] [Group H] {r : ℕ} (D : System H r) (f : G →* H)

def pullback : System G r where
  act j g := D.act j (f g)
  act_id j := by rw [map_one,D.act_id]
  act_mul j g h := by rw [map_mul,D.act_mul]
  χ := D.χ.comp f

def sendEdges : Paths G r →ₗ[Coeff] Paths H r :=
  Finsupp.linearCombination Coeff fun p => path p.1 (f p.2)

@[simp] theorem sendEdges_path (j : Fin r) (g : G) :
    sendEdges f (path j g) = path j (f g) := by
  simp [sendEdges,path]

def sendFaces : Faces G r →ₗ[Coeff] Faces H r :=
  Finsupp.linearCombination Coeff fun p => Finsupp.single (p.1,f p.2.1,f p.2.2) 1

theorem commEdges (x : Paths G r) : D.d₁ (sendEdges f x) = (D.pullback f).d₁ x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h k => simp [h,k]
  | single p c =>
    rw [← Finsupp.smul_single_one]
    change D.d₁ (sendEdges f (c • path p.1 p.2)) =
      (D.pullback f).d₁ (c • path p.1 p.2)
    rw [map_smul,sendEdges_path,map_smul,d₁_path,map_smul,d₁_path]
    rfl

theorem commFaces (x : Faces G r) :
    D.d₂ (sendFaces f x) = sendEdges f ((D.pullback f).d₂ x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h k => simp [h,k]
  | single p c =>
    simp only [sendFaces,Finsupp.linearCombination_single,map_smul,d₂,triangle,
      map_sub,map_add,one_smul,sendEdges_path,map_mul]
    rfl

def sendBar : MV.Map (D.pullback f).bar D.bar where
  f₀ := LinearMap.id
  f₁ := sendEdges f
  f₂ := sendFaces f
  comm₁ := D.commEdges f
  comm₂ := D.commFaces f

theorem sendEdges_surjective (hf : Function.Surjective f) :
    Function.Surjective (sendEdges (r := r) f) := by
  intro x
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0,map_zero _⟩
  | add x y hx hy =>
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    exact ⟨u+v,map_add _ _ _⟩
  | single p c =>
    obtain ⟨j,h⟩ := p
    obtain ⟨g,rfl⟩ := hf h
    exact ⟨c • path j g,by rw [map_smul,sendEdges_path,path,Finsupp.smul_single_one]⟩

theorem sendBar_surjective (hf : Function.Surjective f) :
    Function.Surjective (D.sendBar f).induced := by
  intro z
  obtain ⟨x,hx,rfl⟩ := D.bar.represent z
  obtain ⟨y,rfl⟩ := sendEdges_surjective f hf x
  have hy : (D.pullback f).d₁ y = 0 := (D.commEdges f y).symm.trans hx
  exact ⟨(D.pullback f).bar.cls y hy,(D.sendBar f).induced_cls hy⟩

end System
end
end WildKnot.Fox
