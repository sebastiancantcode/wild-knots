module

public import WildKnot.RotationPath
public import WildKnot.PathBarTriangle

@[expose] public section

/-!
# Twisted singular acyclicity in degrees zero and one

The chain groups here use all paths and all continuous maps from the
closed two-dimensional simplex. The proof also gives a contraction for
the cut-surface interface. No local finiteness or cellular comparison
is needed for these ordinary finite singular chains.
-/

namespace WildKnot

noncomputable section

/-- An exact three-term complex ending in a surjection contracts in degrees
zero and one over a field. -/
def MV.Chain.contract (A : MV.Chain) (h₀ : Function.Surjective A.d₁)
    (h₁ : Subsingleton A.H₁) : Fox.System.Contracted A := by
  let s₀ := A.d₁.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h₀)
  let h := s₀.choose
  have he (x) : A.d₁ (h x) = x := DFunLike.congr_fun s₀.choose_spec x
  let d : A.C₂ →ₗ[Coeff] A.cycles := A.d₂.codRestrict A.cycles A.sq
  have hd : Function.Surjective d := by
    intro x
    obtain ⟨y,hy⟩ := (A.vanishing.mp h₁ x.val).mp x.property
    exact ⟨y,Subtype.ext hy⟩
  let s₁ := d.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hd)
  let p : A.C₁ →ₗ[Coeff] A.cycles := (LinearMap.id - h.comp A.d₁).codRestrict A.cycles
    (fun x => by
      change A.d₁ (x - h (A.d₁ x)) = 0
      rw [map_sub,he,sub_self])
  refine ⟨h,s₁.choose.comp p,he,fun x => ?_⟩
  have hl : A.d₂ (s₁.choose (p x)) = x - h (A.d₁ x) :=
    congrArg Subtype.val (DFunLike.congr_fun s₁.choose_spec (p x))
  rw [LinearMap.comp_apply,hl,sub_add_cancel]

namespace PathBar
variable {X : Type} [TopologicalSpace X] {b : X} {r : ℕ}
    (R : Routes b) (D : Fox.System (Loops b) r)

theorem cone_boundary (x : V X r) :
    d₁ R D (cone R x) = x - up₀ b (down₀ x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add,hx,hy]
    abel
  | single p c =>
    obtain ⟨j,x⟩ := p
    rw [← Finsupp.smul_single_one]
    change d₁ R D (cone R (c • point j x)) =
      c • point j x - up₀ b (down₀ (c • point j x))
    simp [D.act_id,smul_sub]

theorem d₁_onto (h : Function.Surjective D.d₁) : Function.Surjective (d₁ R D) := by
  intro x
  obtain ⟨y,hy⟩ := h (down₀ x)
  refine ⟨cone R x + up₁ y, ?_⟩
  have he : d₁ R D (up₁ y) = up₀ b (D.d₁ y) := (up R D).comm₁ y
  rw [map_add,cone_boundary,he,hy,sub_add_cancel]

/-- Apply the bar-complex contraction to the singular complex. -/
def singularContract (H : Fox.System.Contracted D.bar) :
    Fox.System.Contracted (Singular.complex R D) := by
  let : Subsingleton D.bar.H₁ := H.acyclic
  exact (Singular.complex R D).contract (d₁_onto R D H.onto)
    (Singular.barEquiv R D).injective.subsingleton

end PathBar

namespace Standard

variable (ρ : Circle ≃ₜ Circle) (r : ℕ) (b : Bool)

abbrev singular := PathBar.Singular.complex routes (oriented ρ r b)

def singularContract : Fox.System.Contracted (singular ρ r b) :=
  PathBar.singularContract routes _ (contract_oriented ρ r b)

theorem singular_vanish : Subsingleton (singular ρ r b).H₁ :=
  (singularContract ρ r b).acyclic

theorem singular_onto : Function.Surjective (singular ρ r b).d₁ :=
  (singularContract ρ r b).onto

/-- Comparison of a complement theory with ordinary singular chains on
the smooth standard endpoint, in both choices of meridian orientation. -/
def SingularComparison (X : WildKnot.System) : Prop :=
  ∀ (L : Curves), Topology.IsEmbedding L → Set.range L = Set.range roundCircle →
    ∀ ρ, AngularAxis.valid L (.vertical ρ) → ∀ r, 0 < r →
      ∃ b : Bool, Nonempty ((X L (.vertical ρ) r).H₁ ≃ₗ[Coeff] (singular ρ r b).H₁)

theorem SingularComparison.paths {X : WildKnot.System} (hc : SingularComparison X) :
    RoundComparison X := by
  intro L he hr p hp n hn
  obtain ⟨b,⟨e⟩⟩ := hc L he hr p hp n hn
  exact ⟨b,⟨e.trans (PathBar.Singular.pathEquiv routes (oriented p n b))⟩⟩

theorem SingularComparison.model {X : WildKnot.System} (hc : SingularComparison X)
    (h : Compatible X) : RoundModel h.axes := hc.paths.model h

end Standard
end
end WildKnot
