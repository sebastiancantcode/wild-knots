module

public import WildKnot.PathBarCover
public import WildKnot.Detection

@[expose] public section

/-!
# Homotopy retractions with pulled-back coefficients

A homotopy from the identity to the composite of a retraction and a section
determines the coefficient correction on each vertex. The two triangles
in the prism over an edge prove compatibility of that correction and give
an explicit chain homotopy in degrees zero and one.
-/

namespace WildKnot.PathBar.Total
open unitInterval
noncomputable section

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {b : X} (p : C(Y,X)) (R : Routes b) (χ : Loops b →* Coeff)

def simplex (a : C(Δ,Y)) : C(Δ,Y) →₀ Coeff := Finsupp.single a 1

theorem faceBd_simplex (a : C(Δ,Y)) : faceBd p R χ (simplex a) =
    transport p R χ (Triangle.p a) • arrow (Triangle.q a) -
      arrow (Triangle.u a) + arrow (Triangle.p a) := by
  rw [faceBd,simplex,Finsupp.linearCombination_single,one_smul]

theorem path_eq {x y u v : Y} {a : Path x y} {d : Path u v}
    (h : ∀ t, a t = d t) : arrow a = arrow d ∧ transport p R χ a = transport p R χ d := by
  have h₀ : x = u := by simpa using h 0
  have h₁ : y = v := by simpa using h 1
  subst u v
  rw [Path.ext (funext h)]
  exact ⟨rfl,rfl⟩

namespace Prism

def fst (a : Δ) : I := ⟨a.val.1,a.property.1.trans a.property.2.1,a.property.2.2⟩

def snd (a : Δ) : I := ⟨a.val.2,a.property.1,a.property.2.1.trans a.property.2.2⟩

theorem fst_cont : Continuous fst := continuous_subtypeVal.fst.subtype_mk _

theorem snd_cont : Continuous snd := continuous_subtypeVal.snd.subtype_mk _

variable {f : C(Y,Y)} (H : (ContinuousMap.id Y).Homotopy f)
    {x y : Y} (a : Path x y)

def lower : C(Δ,Y) := ⟨fun d => H (snd d,a (fst d)),
  H.continuous.comp (snd_cont.prodMk (a.continuous.comp fst_cont))⟩

def upper : C(Δ,Y) := ⟨fun d => H (fst d,a (snd d)),
  H.continuous.comp (fst_cont.prodMk (a.continuous.comp snd_cont))⟩

theorem lower_p (t : I) : Triangle.p (lower H a) t = a t :=
  H.apply_zero _

theorem lower_q (t : I) : Triangle.q (lower H a) t = H.evalAt y t := by
  change H (t,a 1) = H (t,y)
  rw [a.target]

theorem upper_p (t : I) : Triangle.p (upper H a) t = H.evalAt x t := by
  change H (t,a 0) = H (t,x)
  rw [a.source]

theorem upper_q (t : I) : Triangle.q (upper H a) t = a.map f.continuous t :=
  H.apply_one _

theorem diagonal (t : I) : Triangle.u (lower H a) t = Triangle.u (upper H a) t := rfl

def weight (x : Y) := transport p R χ (H.evalAt x)

theorem natural :
    weight p R χ H x * transport p R χ (a.map f.continuous) =
      transport p R χ a * weight p R χ H y := by
  have hl := flat p R χ (lower H a)
  have hu := flat p R χ (upper H a)
  rw [(path_eq p R χ (lower_p H a)).2,(path_eq p R χ (lower_q H a)).2,
    (path_eq p R χ (diagonal H a)).2] at hl
  rw [(path_eq p R χ (upper_p H a)).2,(path_eq p R χ (upper_q H a)).2] at hu
  exact hu.symm.trans hl

def h₀ : (Y →₀ Coeff) →ₗ[Coeff] (Arrow Y →₀ Coeff) :=
  Finsupp.linearCombination Coeff fun x => -arrow (H.evalAt x)

def h₁ : (Arrow Y →₀ Coeff) →ₗ[Coeff] (C(Δ,Y) →₀ Coeff) :=
  Finsupp.linearCombination Coeff fun a => simplex (lower H a.p) - simplex (upper H a.p)

@[simp] theorem h₀_vertex (x : Y) : h₀ H (vertex x) = -arrow (H.evalAt x) := by
  rw [h₀,vertex,Finsupp.linearCombination_single,one_smul]

@[simp] theorem h₁_arrow : h₁ H (arrow a) =
    simplex (lower H a) - simplex (upper H a) := by
  rw [h₁,arrow,Finsupp.linearCombination_single,one_smul]

theorem prism :
    arrow a = weight p R χ H x • arrow (a.map f.continuous) +
      faceBd p R χ (h₁ H (arrow a)) + h₀ H (vertexBd p R χ (arrow a)) := by
  rw [h₁_arrow,map_sub,faceBd_simplex,faceBd_simplex,vertexBd_arrow,map_sub,map_smul,
    h₀_vertex,h₀_vertex,(path_eq p R χ (lower_p H a)).1,
    (path_eq p R χ (lower_p H a)).2,(path_eq p R χ (lower_q H a)).1,
    (path_eq p R χ (upper_p H a)).1,(path_eq p R χ (upper_p H a)).2,
    (path_eq p R χ (upper_q H a)).1,(path_eq p R χ (diagonal H a)).1,
    smul_neg,weight]
  abel

end Prism

namespace Weighted
variable {W : Type} [TopologicalSpace W] {c : W}
    (q : C(Z,W)) (S : Routes c) (ψ : Loops c →* Coeff)
    (f : C(Y,Z)) (w : Y → Coeff)

/-- Transport intertwines under the scalar change of coordinates w. -/
def Compatible : Prop :=
  ∀ {x y : Y} (a : Path x y), w x * transport q S ψ (a.map f.continuous) =
    transport p R χ a * w y

def onVertices : (Y →₀ Coeff) →ₗ[Coeff] (Z →₀ Coeff) :=
  Finsupp.linearCombination Coeff fun x => w x • vertex (f x)

def onArrows : (Arrow Y →₀ Coeff) →ₗ[Coeff] (Arrow Z →₀ Coeff) :=
  Finsupp.linearCombination Coeff fun a => w a.start • arrow (a.p.map f.continuous)

def onFaces : (C(Δ,Y) →₀ Coeff) →ₗ[Coeff] (C(Δ,Z) →₀ Coeff) :=
  Finsupp.linearCombination Coeff fun a => w (a (Triangle.e₀₁ 0)) • simplex (f.comp a)

@[simp] theorem vertex_formula (x : Y) :
    onVertices f w (vertex x) = w x • vertex (f x) := by
  rw [onVertices,vertex,Finsupp.linearCombination_single,one_smul]

@[simp] theorem arrow_formula {x y : Y} (a : Path x y) :
    onArrows f w (arrow a) = w x • arrow (a.map f.continuous) := by
  rw [onArrows,arrow,Finsupp.linearCombination_single,one_smul]

@[simp] theorem face_formula (a : C(Δ,Y)) :
    onFaces f w (simplex a) = w (a (Triangle.e₀₁ 0)) • simplex (f.comp a) := by
  rw [onFaces,simplex,Finsupp.linearCombination_single,one_smul]

variable {p R χ q S ψ f w}
variable (h : Compatible p R χ q S ψ f w)

include h in
theorem comm₁ (v : Arrow Y →₀ Coeff) :
    vertexBd q S ψ (onArrows f w v) = onVertices f w (vertexBd p R χ v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h k => simp [h,k]
  | single a t =>
    obtain ⟨x,y,a⟩ := a
    rw [← Finsupp.smul_single_one]
    change vertexBd q S ψ (onArrows f w (t • arrow a)) =
      onVertices f w (vertexBd p R χ (t • arrow a))
    simp only [map_smul,arrow_formula,vertexBd_arrow,map_sub,vertex_formula,
      smul_sub,smul_smul,mul_assoc,h a]

include h in
theorem comm₂ (v : C(Δ,Y) →₀ Coeff) :
    faceBd q S ψ (onFaces f w v) = onArrows f w (faceBd p R χ v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h k => simp [h,k]
  | single a t =>
    rw [← Finsupp.smul_single_one]
    change faceBd q S ψ (onFaces f w (t • simplex a)) =
      onArrows f w (faceBd p R χ (t • simplex a))
    rw [map_smul,map_smul,map_smul,map_smul,face_formula,map_smul,faceBd_simplex,
      faceBd_simplex,map_add,map_sub,map_smul,arrow_formula,arrow_formula,arrow_formula,
      smul_add,smul_sub,smul_smul,smul_smul]
    rw [← h (Triangle.p a)]
    rfl

def map (h : Compatible p R χ q S ψ f w) :
    MV.Map (complex p R χ) (complex q S ψ) where
  f₀ := onVertices f w
  f₁ := onArrows f w
  f₂ := onFaces f w
  comm₁ := comm₁ h
  comm₂ := comm₂ h

end Weighted

namespace Retraction
open Weighted Prism

variable (i : C(Z,Y)) (r : C(Y,Z))
    (H : (ContinuousMap.id Y).Homotopy (i.comp r))

def forward : MV.Map (complex p R χ) (complex (p.comp i) R χ) :=
  Weighted.map (f := r) (w := weight p R χ H) (by
    intro x y a
    exact natural p R χ H a)

def backward : MV.Map (complex (p.comp i) R χ) (complex p R χ) :=
  Weighted.map (f := i) (w := fun _ => 1) (by
    intro x y a
    rw [one_mul,mul_one]
    rfl)

theorem retract₀ (v : Y →₀ Coeff) :
    v = (backward p R χ i).f₀ ((forward p R χ i r H).f₀ v) +
      vertexBd p R χ (h₀ H v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add,map_add,map_add,map_add]
    exact (congrArg₂ (· + ·) ha hb).trans (add_add_add_comm _ _ _ _)
  | single x t =>
    rw [← Finsupp.smul_single_one]
    change t • vertex x = onVertices i (fun _ => 1)
      (onVertices r (weight p R χ H) (t • vertex x)) + vertexBd p R χ (h₀ H (t • vertex x))
    rw [map_smul,map_smul,map_smul,map_smul,← smul_add,vertex_formula,
      map_smul,vertex_formula,one_smul,h₀_vertex,map_neg,vertexBd_arrow,weight]
    change t • vertex x =
      t • (transport p R χ (H.evalAt x) • vertex (i (r x)) +
        -(transport p R χ (H.evalAt x) • vertex (i (r x)) - vertex x))
    rw [neg_sub,add_sub_cancel]

theorem retract₁ (v : Arrow Y →₀ Coeff) :
    v = (backward p R χ i).f₁ ((forward p R χ i r H).f₁ v) +
      faceBd p R χ (h₁ H v) + h₀ H (vertexBd p R χ v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add]
    refine (congrArg₂ (· + ·) ha hb).trans ?_
    abel
  | single a t =>
    obtain ⟨x,y,a⟩ := a
    rw [← Finsupp.smul_single_one]
    change t • arrow a = onArrows i (fun _ => 1)
      (onArrows r (weight p R χ H) (t • arrow a)) + faceBd p R χ (h₁ H (t • arrow a)) +
      h₀ H (vertexBd p R χ (t • arrow a))
    rw [map_smul,map_smul,map_smul,map_smul,map_smul,map_smul,← smul_add,← smul_add,
      arrow_formula,map_smul,arrow_formula,one_smul]
    exact congrArg (t • ·) (prism p R χ H a)

def into : MV.Into (complex p R χ) (complex (p.comp i) R χ) where
  forward := forward p R χ i r H
  backward := backward p R χ i
  homotopy :=
    { h₀ := h₀ H
      h₁ := h₁ H
      eq₀ := retract₀ p R χ i r H
      eq₁ := retract₁ p R χ i r H }

end Retraction

/-- A homotopy equivalence from the geometric layer to the standard model
injects twisted singular homology of the model into that of the layer. -/
def into (e : ContinuousMap.HomotopyEquiv Z Y) :
    MV.Into (complex p R χ) (complex (p.comp e.toFun) R χ) :=
  Retraction.into p R χ e.toFun e.invFun e.right_inv.symm.some

end
end WildKnot.PathBar.Total
