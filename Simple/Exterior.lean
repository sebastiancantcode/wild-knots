module

public import Simple.BoundRank
public import WildKnot.GraphPhaseSystem

@[expose] public section

/-!
# Choosing covers before either the exponent or the moving embedding

The exterior and overlap use two fixed covers. The overlap only needs
a bound on degree-zero homology, so it suffices to reach the inner
collar by paths with bounded angular change.
-/

namespace WildKnot.Energy
open Set Topology Chains Module
noncomputable section

/-- The cover has a common size for every choice of the second phase. -/
def ExteriorCost (X : Set Ambient) (q : AngularAxis) (g : C(Ambient,ℝ)) (N : ℕ) : Prop :=
  ∀ p : C(↥X,Target), (∀ x, (p x).1 = q.angle x.val + (g x.val : Angle)) →
    ∃ A : GoodCover p, A.cost = N

theorem GoodCover.exteriorCost {X : Set Ambient} {q : AngularAxis} {g : C(Ambient,ℝ)}
    {p : C(↥X,Target)} (A : GoodCover p)
    (hp : ∀ x, (p x).1 = q.angle x.val + (g x.val : Angle)) :
    ExteriorCost X q g A.cost :=
  fun p' hp' => A.same_cost p' (fun x => (hp' x).trans (hp x).symm)

theorem exterior_seam_bound {H Z : Set Ambient} {s : BallFamily} {q : AngularAxis}
    (hZ : IsClosed Z) (hzs : Z ⊆ s.inner) (hs : s.inner ⊆ H)
    (g : C(Ambient,ℝ)) {N : ℕ} (hN : ExteriorCost (s.inner \ Z) q g N)
    (rooms : ∀ x ∈ H, ∃ C ⊆ H, x ∈ C ∧ IsPathConnected C ∧ (C ∩ Z).Nonempty ∧
      (∀ y ∈ C, dist (q.angle y + (g y : Angle)) (q.angle x + (g x : Angle)) ≤ 1/8))
    (p : C(↥(H \ Z),Target)) (hp : ∀ x, (p x).1 = q.angle x.val + (g x.val : Angle)) (r : ℕ) :
    Module.Finite Coeff (cells p r).all.complex.H₀ ∧
      finrank Coeff (cells p r).all.complex.H₀ ≤ N := by
  have hi : s.inner \ Z ⊆ H \ Z := fun _ hx => ⟨hs hx.1,hx.2⟩
  obtain ⟨A,hA⟩ := hN (p.comp (ContinuousMap.inclusion hi)) (fun _ => hp _)
  obtain ⟨hf,hb⟩ := A.zero_bound r
  let e := inclusionEquiv₀ r p hi
  let : Module.Finite Coeff (part p r (Subtype.val ⁻¹' (s.inner \ Z))).complex.H₀ :=
    Module.Finite.equiv e
  have hs₀ : ∃ F : MV.Map (part p r (Subtype.val ⁻¹' (s.inner \ Z))).complex
      (cells p r).all.complex, Function.Surjective F.induced₀ := by
    apply surjective_zero_of_paths p r (L := 1)
    intro x
    obtain ⟨C,hC,hx,hc,hne,hd⟩ := rooms x.val x.property.1
    obtain ⟨y,hy,γ,hγ⟩ := joined_near_cut hc hZ s.isOpen hzs hne ⟨hx,x.property.2⟩
    let z : ↥(H \ Z) := ⟨y,hi hy⟩
    let a : Path x z := {
      toFun t := ⟨γ t,hC (hγ t).1,(hγ t).2⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
    refine ⟨z,hy,a,short_edge_loss p a ?_⟩
    intro t
    rw [hp,hp]
    exact hd _ (hγ t).1
  obtain ⟨F,hF⟩ := hs₀
  exact ⟨Module.Finite.of_surjective F.induced₀ hF,
    (LinearMap.finrank_le_finrank_of_surjective hF).trans
      (e.finrank_eq.symm.trans_le (hb.trans_eq hA))⟩

/-- A closed cut and two cover sizes, independent of the exponent. -/
structure ExteriorData (K : Curves) (q : AngularAxis) (g : C(Ambient,ℝ))
    (H : Set Ambient) where
  Z : Set Ambient
  closed : IsClosed Z
  around : range K ⊆ interior Z
  sub : Z ⊆ interior H
  E : ℕ
  S : ℕ
  ext : ExteriorCost (q.domain \ Z) q g E
  seam : ∀ (p : C(↥(H \ Z),Target)),
      (∀ x, (p x).1 = q.angle x.val + (g x.val : Angle)) → ∀ r : ℕ,
      Module.Finite Coeff (cells p r).all.complex.H₀ ∧
        finrank Coeff (cells p r).all.complex.H₀ ≤ S

theorem exists_exterior_data {K : Curves} {H : Set Ambient} {q : AngularAxis}
    (hi : range K ⊆ interior H)
    (hq : H ⊆ q.domain) (g : C(Ambient,ℝ)) {B : ℝ} (hb : ∀ x, ‖g x‖ ≤ B)
    (rooms : ∀ x ∈ H, ∃ C ⊆ H, x ∈ C ∧ IsPathConnected C ∧ (C ∩ range K).Nonempty ∧
      ∀ y ∈ C, dist (q.angle y + (g y : Angle)) (q.angle x + (g x : Angle)) ≤ 1/8) :
    Nonempty (ExteriorData K q g H) := by
  obtain ⟨s,hk,hs⟩ := BallFamily.refine isOpen_interior hi
  obtain ⟨Z,hZ,hkZ,hzs,⟨T⟩⟩ := ConvexCover.thick_neighborhood s.isOpen hk
  have hin : s.inner ⊆ interior H := s.inside.trans hs
  have hsH : s.inner ⊆ H := hin.trans interior_subset
  have hki := hkZ.trans interior_subset
  have hX : q.domain \ Z ⊆ domain K q := fun _ h => ⟨h.1,fun k => h.2 (hki k)⟩
  have hY : s.inner \ Z ⊆ domain K q := fun _ h => hX ⟨hq (hsH h.1),h.2⟩
  let p := corrected q g K 0
  obtain ⟨Q,hQ⟩ := ConvexCover.axis q
  obtain ⟨E⟩ := (hQ.inter T).adjusted g hb (p.comp (.inclusion hX)) (fun _ => rfl)
  obtain ⟨S⟩ := ((hQ.refine (ConvexCover.balls s) (hsH.trans hq)).inter T).adjusted
    g hb (p.comp (.inclusion hY)) (fun _ => rfl)
  refine ⟨⟨Z,hZ,hkZ,hzs.trans hin,E.cost,S.cost,E.exteriorCost (fun _ => rfl),?_⟩⟩
  refine exterior_seam_bound hZ hzs hsH g (S.exteriorCost (fun _ => rfl)) ?_
  intro x hx
  obtain ⟨C,hC,hx',hpath,⟨y,hy,hyk⟩,hsmall⟩ := rooms x hx
  exact ⟨C,hC,hx',hpath,⟨y,hy,hki hyk⟩,hsmall⟩

end
end WildKnot.Energy
