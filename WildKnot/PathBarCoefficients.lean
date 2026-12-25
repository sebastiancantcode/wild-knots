module

public import WildKnot.PathBarHomotopy

@[expose] public section

/-!
# Changing coefficients using closed-loop holonomy

For two coefficient systems on the same space, agreement on every loop
supplies a diagonal change of frame. Choose one starting point on each
path component and compare the two transports along paths from it.
-/

namespace WildKnot
noncomputable section

namespace MV
variable {A B C : Chain}

def Map.thenMap (F : Map A B) (G : Map B C) : Map A C where
  f₀ := G.f₀.comp F.f₀
  f₁ := G.f₁.comp F.f₁
  f₂ := G.f₂.comp F.f₂
  comm₁ x := by simp [G.comm₁,F.comm₁]
  comm₂ x := by simp [G.comm₂,F.comm₂]

/-- Compose the homotopies witnessing injectivity in degree one. -/
def Into.trans (F : Into A B) (G : Into B C) : Into A C where
  forward := F.forward.thenMap G.forward
  backward := G.backward.thenMap F.backward
  homotopy :=
    { h₀ := F.homotopy.h₀ + F.backward.f₁.comp (G.homotopy.h₀.comp F.forward.f₀)
      h₁ := F.homotopy.h₁ + F.backward.f₂.comp (G.homotopy.h₁.comp F.forward.f₁)
      eq₀ := by
        intro x
        have h := congrArg F.backward.f₀ (G.homotopy.eq₀ (F.forward.f₀ x))
        rw [map_add,← F.backward.comm₁] at h
        refine (F.homotopy.eq₀ x).trans ?_
        simp only [Map.thenMap,LinearMap.comp_apply,LinearMap.add_apply,map_add,h]
        abel
      eq₁ := by
        intro x
        have h := congrArg F.backward.f₁ (G.homotopy.eq₁ (F.forward.f₁ x))
        rw [map_add,map_add,← F.backward.comm₂,F.forward.comm₁] at h
        refine (F.homotopy.eq₁ x).trans ?_
        simp only [Map.thenMap,LinearMap.comp_apply,LinearMap.add_apply,map_add,h]
        abel }

end MV

namespace PathBar
open Path.Homotopic.Quotient
variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
    {b : X} {c : W} (p : C(Y,X)) (R : Routes b) (χ : Loops b →* Coeff)

@[simp] theorem Routes.close_refl (x : X) : R.close (Path.refl x) = 1 := by
  rw [Routes.close,mk_refl,trans_refl,trans_symm]
  rfl

@[simp] theorem Routes.close_symm {x y : X} (a : Path x y) :
    R.close a.symm = (R.close a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← R.close_trans,R.close_eq (Path.Homotopic.symm_trans a),R.close_refl]

namespace Total
variable {x y z : Y}

theorem transport_nonzero (a : Path x y) : transport p R χ a ≠ 0 := by
  let g := R.close (a.map p.continuous)
  have h : χ g * χ g⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  exact left_ne_zero_of_mul (h ▸ one_ne_zero)

@[simp] theorem transport_trans (a : Path x y) (d : Path y z) :
    transport p R χ (a.trans d) = transport p R χ a * transport p R χ d := by
  rw [transport,Path.map_trans,R.close_trans,map_mul]
  rfl

@[simp] theorem transport_symm (a : Path x y) :
    transport p R χ a.symm = (transport p R χ a)⁻¹ := by
  rw [transport,← Path.map_symm,R.close_symm,MonoidHom.map_inv]
  rfl

def root (x : Y) : Y := (pathComponent.nonempty x).choose

theorem root_eq (a : Path x y) : root x = root y :=
  congrArg (fun S : {T : Set Y // T.Nonempty} => S.property.choose)
    (show (⟨_,pathComponent.nonempty x⟩ : {T : Set Y // T.Nonempty}) =
      ⟨_,pathComponent.nonempty y⟩ from Subtype.ext (pathComponent_congr ⟨a.symm⟩))

def spoke (x : Y) : Path (root x) x :=
  (show Joined x (root x) from (pathComponent.nonempty x).choose_spec).symm.somePath

variable (q : C(Y,W)) (S : Routes c) (ψ : Loops c →* Coeff)

def Agree : Prop :=
  ∀ (x : Y) (a : Path x x), transport p R χ a = transport q S ψ a

def factor (x : Y) := transport q S ψ (spoke x) / transport p R χ (spoke x)

theorem factor_cancel (x : Y) :
    factor p R χ q S ψ x * factor q S ψ p R χ x = 1 := by
  rw [factor,factor,div_mul_div_comm,mul_comm,div_self]
  exact mul_ne_zero (transport_nonzero _ _ _ _) (transport_nonzero _ _ _ _)

variable {p R χ q S ψ}

theorem Agree.symm (h : Agree p R χ q S ψ) : Agree q S ψ p R χ :=
  fun x a => (h x a).symm

theorem Agree.factor_formula (h : Agree p R χ q S ψ) (a : Path x y) :
    factor p R χ q S ψ x * transport q S ψ a =
      transport p R χ a * factor p R χ q S ψ y := by
  have aux {u v : Y} (he : u = v) (s : Path u x) (t : Path v y) :
      (transport q S ψ s / transport p R χ s) * transport q S ψ a =
      transport p R χ a * (transport q S ψ t / transport p R χ t) := by
    subst v
    have e := h u ((s.trans a).trans t.symm)
    rw [transport_trans,transport_trans,transport_symm,transport_trans,transport_trans,
      transport_symm] at e
    have hs := transport_nonzero p R χ s
    have ht := transport_nonzero p R χ t
    have hq := transport_nonzero q S ψ t
    field_simp at e ⊢
    linear_combination -e
  exact aux (root_eq a) (spoke x) (spoke y)

def Agree.map (h : Agree p R χ q S ψ) :
    MV.Map (complex p R χ) (complex q S ψ) :=
  Weighted.map (f := ContinuousMap.id Y) (w := factor p R χ q S ψ) (by
    intro x y a
    exact h.factor_formula a)

theorem Agree.inverse₀ (h : Agree p R χ q S ψ) (v : Y →₀ Coeff) :
    h.symm.map.f₀ (h.map.f₀ v) = v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h k => simp [h,k]
  | single x t =>
    rw [← Finsupp.smul_single_one]
    change Weighted.onVertices (ContinuousMap.id Y) (factor q S ψ p R χ)
      (Weighted.onVertices (ContinuousMap.id Y) (factor p R χ q S ψ) (t • vertex x)) =
      t • vertex x
    rw [map_smul,map_smul,Weighted.vertex_formula,map_smul,Weighted.vertex_formula]
    change t • (factor p R χ q S ψ x • (factor q S ψ p R χ x • vertex x)) = _
    rw [smul_smul (factor p R χ q S ψ x),factor_cancel,one_smul]

theorem Agree.inverse₁ (h : Agree p R χ q S ψ) (v : Arrow Y →₀ Coeff) :
    h.symm.map.f₁ (h.map.f₁ v) = v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h k => simp [h,k]
  | single a t =>
    obtain ⟨x,y,a⟩ := a
    rw [← Finsupp.smul_single_one]
    change Weighted.onArrows (ContinuousMap.id Y) (factor q S ψ p R χ)
      (Weighted.onArrows (ContinuousMap.id Y) (factor p R χ q S ψ) (t • arrow a)) =
      t • arrow a
    rw [map_smul,map_smul,Weighted.arrow_formula,map_smul,Weighted.arrow_formula]
    change t • (factor p R χ q S ψ x • (factor q S ψ p R χ x • arrow a)) = _
    rw [smul_smul (factor p R χ q S ψ x),factor_cancel,one_smul]

def Agree.into (h : Agree p R χ q S ψ) :
    MV.Into (complex p R χ) (complex q S ψ) where
  forward := h.map
  backward := h.symm.map
  homotopy :=
    { h₀ := 0
      h₁ := 0
      eq₀ := by
        intro x
        rw [LinearMap.zero_apply,map_zero,add_zero]
        exact (h.inverse₀ x).symm
      eq₁ := by
        intro x
        rw [LinearMap.zero_apply,LinearMap.zero_apply,map_zero,add_zero,add_zero]
        exact (h.inverse₁ x).symm }

variable {Z : Type} [TopologicalSpace Z] {l : C(Z,W)}

/-- The coefficient comparison needed for a layer is only an equality
of transported scalars around closed paths. -/
def into_of_agree (e : ContinuousMap.HomotopyEquiv Z Y)
    (h : Agree (p.comp e.toFun) R χ l S ψ) :
    MV.Into (complex p R χ) (complex l S ψ) :=
  (into p R χ e).trans h.into

end Total
end PathBar
end
end WildKnot
