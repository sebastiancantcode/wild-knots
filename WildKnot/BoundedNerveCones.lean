module

public import WildKnot.BoundedNerve
public import WildKnot.SubcomplexGauge

@[expose] public section

/-!
# Local cone criteria on completed chains

The identities needed in the finite-cover estimate can be checked on
individual vertices and edges. Uniform filtration estimates extend them
to all chains. In particular a bounded family of connecting paths to one
vertex gives a zeroth-homology bound even when finite linear combinations
of vertices do not span the completed zero-chains.
-/

open Module

namespace WildKnot.Chains
noncomputable section

variable {ι κ : Type} {w : ι → ℝ} {v : κ → ℝ} {S : Set ι}

/-- A controlled identity on generators persists on the indicated support. -/
theorem agree_on_support (F G : space w →ₗ[Coeff] space v) {a b : ℝ}
    (hf : ∀ x t, coordinates w x ∈ filtration w t →
      coordinates v (F x) ∈ filtration v (t + a))
    (hg : ∀ x t, coordinates w x ∈ filtration w t →
      coordinates v (G x) ∈ filtration v (t + b))
    (he : ∀ i ∈ S, F (atom w i) = G (atom w i)) (x : space w) (hx : x ∈ supported w S) :
    F x = G x := by
  let lift (A : space w →ₗ[Coeff] space v) :=
    (A.comp (supported w S).subtype).codRestrict (supported v Set.univ)
      (fun _ _ hn => (hn trivial).elim)
  have ht : lift F ⟨x,hx⟩ = lift G ⟨x,hx⟩ := by
    refine Gauge.on_simplices (a := -a) (b := -b) ?_ ?_ ?_ _
    · intro y t hy
      rw [sub_neg_eq_add]
      exact hf y.val t hy
    · intro y t hy
      rw [sub_neg_eq_add]
      exact hg y.val t hy
    · intro i
      exact Subtype.ext (he i.val i.property)
  exact congrArg Subtype.val ht

namespace Cells.Part
variable {D : Cells} (V : D.Part) {s : ℝ}

theorem cone_identity (U : D.Part) (H : Operator D.w₁ D.w₂ s)
    (K : Operator D.w₀ D.w₁ s)
    (he : ∀ i ∈ U.S₁, D.d₂.linear (H.linear (atom D.w₁ i)) +
      K.linear (D.d₁.linear (atom D.w₁ i)) = atom D.w₁ i) :
    ∀ x ∈ supported D.w₁ U.S₁,
      D.d₂.linear (H.linear x) + K.linear (D.d₁.linear x) = x := by
  intro x hx
  let F := D.d₂.linear.comp H.linear + K.linear.comp D.d₁.linear
  have h : F x = x := by
    refine agree_on_support F LinearMap.id (a := s) (b := 0) ?_ ?_ he x hx
    · intro y t hy
      simp only [F,LinearMap.add_apply,LinearMap.comp_apply,map_add,Operator.coordinates_linear]
      apply (filtration _ _).add_mem
      · simpa only [add_zero] using D.d₂.shift _ _ (H.shift _ _ hy)
      · simpa only [add_zero] using K.shift _ _ (D.d₁.shift _ _ hy)
    · intro y t hy
      rw [add_zero]
      exact hy
  exact h

/-- A bounded chain contraction in degree one may land in a larger patch. -/
theorem boundsIn_of_cones (U : D.Part) (H : Operator D.w₁ D.w₂ s)
    (K : Operator D.w₀ D.w₁ s)
    (hs : ∀ i ∈ U.S₁, ∀ j, H.entry i j ≠ 0 → j ∈ V.S₂)
    (he : ∀ i ∈ U.S₁, D.d₂.linear (H.linear (atom D.w₁ i)) +
      K.linear (D.d₁.linear (atom D.w₁ i)) = atom D.w₁ i) :
    U.BoundsIn V := by
  intro x hx hz
  have h := cone_identity U H K he x hx
  exact ⟨H.linear x,H.maps_supported hs hx,by simpa only [hz,map_zero,add_zero] using h⟩

theorem reduced_vertex (E : Set D.I₀) (H : Operator D.w₀ D.w₁ s)
    (he : ∀ i ∈ V.S₀, ∀ j ∉ E,
      (D.d₁.linear (H.linear (atom D.w₀ i))).val j = (atom D.w₀ i).val j)
    (x : space D.w₀) (hx : x ∈ supported D.w₀ V.S₀) :
    x - D.d₁.linear (H.linear x) ∈ supported D.w₀ E := by
  let G := (supported D.w₀ Eᶜ).subtype.comp (keep D.w₀ Eᶜ)
  let F := G.comp (D.d₁.linear.comp H.linear)
  have hg (x : space D.w₀) (a : ℝ) (hx : coordinates D.w₀ x ∈ filtration D.w₀ a) :
      coordinates D.w₀ (G x) ∈ filtration D.w₀ (a + 0) := by
    rw [add_zero]
    exact keep_weight _ _ x hx
  have hf (x : space D.w₀) (a : ℝ) (hx : coordinates D.w₀ x ∈ filtration D.w₀ a) :
      coordinates D.w₀ (F x) ∈ filtration D.w₀ (a + s) := by
    have hb : coordinates D.w₀ (D.d₁.linear (H.linear x)) ∈ filtration D.w₀ (a+s) := by
      rw [D.d₁.coordinates_linear,H.coordinates_linear]
      simpa only [add_zero] using D.d₁.shift _ _ (H.shift a _ hx)
    have hm := hg _ _ hb
    rw [add_zero] at hm
    exact hm
  have heq (i : D.I₀) (hi : i ∈ V.S₀) : F (atom D.w₀ i) = G (atom D.w₀ i) := by
    apply Subtype.ext
    funext j
    change Eᶜ.indicator (D.d₁.linear (H.linear (atom D.w₀ i))).val j =
      Eᶜ.indicator (atom D.w₀ i).val j
    by_cases hj : j ∈ Eᶜ
    · rw [Set.indicator_of_mem hj,Set.indicator_of_mem hj,he i hi j hj]
    · rw [Set.indicator_of_notMem hj,Set.indicator_of_notMem hj]
  have ht := agree_on_support F G hf hg heq x hx
  intro j hj
  have hu := congrFun (congrArg Subtype.val ht) j
  change Eᶜ.indicator (D.d₁.linear (H.linear x)).val j =
    Eᶜ.indicator x.val j at hu
  rw [Set.indicator_of_mem (show j ∈ Eᶜ from hj),
    Set.indicator_of_mem (show j ∈ Eᶜ from hj)] at hu
  exact sub_eq_zero.mpr hu.symm

/-- If a bounded column operation moves every vertex to a linear combination
of a finite set of vertices modulo boundaries, those vertices generate
the zeroth homology of the completed complex. -/
theorem vertex_bound (E : Set D.I₀) (hE : E.Finite) (sub : E ⊆ V.S₀)
    (H : Operator D.w₀ D.w₁ s) (hs : ∀ i ∈ V.S₀, ∀ j, H.entry i j ≠ 0 → j ∈ V.S₁)
    (he : ∀ i ∈ V.S₀, ∀ j ∉ E,
      (D.d₁.linear (H.linear (atom D.w₀ i))).val j = (atom D.w₀ i).val j) :
    Module.Finite Coeff V.complex.H₀ ∧ finrank Coeff V.complex.H₀ ≤ E.ncard := by
  let q := (LinearMap.range V.complex.d₁).mkQ.comp
    (Submodule.inclusion (supported_mono D.w₀ sub))
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective (LinearMap.range V.complex.d₁) y
    let p : V.complex.C₁ := ⟨H.linear x.val,H.maps_supported hs x.property⟩
    have hv : (x - V.complex.d₁ p).val ∈ supported D.w₀ E :=
      V.reduced_vertex E H he x.val x.property
    refine ⟨⟨_,hv⟩,?_⟩
    change (LinearMap.range V.complex.d₁).mkQ (x - V.complex.d₁ p) = _
    have hz : (LinearMap.range V.complex.d₁).mkQ (V.complex.d₁ p) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨p,rfl⟩
    rw [map_sub,hz,sub_zero]
  have : Module.Finite Coeff (supported D.w₀ E) := supported_finite _ _ hE
  refine ⟨Module.Finite.of_surjective q hq, (LinearMap.finrank_le_finrank_of_surjective hq).trans_eq ?_⟩
  let : Fintype E := hE.fintype
  rw [(finiteEquiv _ _ hE).finrank_eq,finrank_pi,Set.fintypeCard_eq_ncard]

end Cells.Part
end
end WildKnot.Chains
