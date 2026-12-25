module

public import WildKnot.SingularCollar
public import WildKnot.CompactLine
public import WildKnot.CutComparisonDisk

@[expose] public section

/-!
# Reduction of the one-line calculation to natural Alexander duality

Compactify the open upper half-space to a three-sphere, and the terminal
ray of the embedded curve to a circle. Its inclusion in the compactified
inner cylinder is a homotopy equivalence. Naturality for Alexander duality
would therefore imply that the two complements have zero relative homology.

We isolate that general consequence of duality as `AlexanderNaturality`.
All other steps of the reduction, including passage to the closed unit
cylinder and the raised side wall, are proved here.
-/

open Set OnePoint Topology

namespace WildKnot.Cut
noncomputable section
open Standard Singular Line

/-- Complement of a compactum containing infinity, in Euclidean coordinates. -/
def outside {b : ℝ} {K : Type} (f : K → OnePoint (Exterior b)) : Set (ℝ × ℂ) :=
  place b '' {z | (z : OnePoint (Exterior b)) ∉ Set.range f}

/-- The required relative Alexander duality implication. The ambient space
is homeomorphic to the three-sphere by `Line.compactExterior`. The inclusion
of the two compacta is a homotopy equivalence, hence induces an isomorphism
on Čech cohomology. The conclusion is the corresponding relative vanishing
for the complementary pair, expressed on rational singular chains. -/
def AlexanderNaturality (n : ℕ) : Prop :=
  ∀ (b : ℝ) (K J : Type) [TopologicalSpace K] [TopologicalSpace J]
      [CompactSpace K] [CompactSpace J] [T2Space K] [T2Space J]
      (i : ContinuousMap.HomotopyEquiv K J) (j : C(J, OnePoint (Exterior b))),
    IsClosedEmbedding i → IsClosedEmbedding j → ∞ ∈ Set.range (j ∘ i) →
      RelativeVanish n (outside (j ∘ i)) (outside j)

namespace Line

variable {η : ℝ} (L : Line Disk η) (b : ℝ) {r : ℝ}

theorem image_side (a : ℝ) : diskIncl '' side rim a = Collar.wall a := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨hp.1,hp.2⟩
  · intro hx
    refine ⟨(x.1,⟨x.2,?_⟩),⟨hx.1,hx.2⟩,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hx.2.le

theorem image_V : diskIncl '' L.V b = Collar.disk b (diskIncl '' L.positiveRay b) := by
  rw [V,Set.image_sdiff diskIncl.injective,disk_upper]
  ext x
  simp only [mem_sdiff,mem_prod,mem_Ioi,Metric.mem_closedBall,dist_zero_right,
    Collar.disk,Collar.region,mem_ofPred_eq]
  tauto

theorem outside_shell : outside (compactExteriorInclusion b r) = Collar.shell b r := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨z.1.property,lt_of_not_ge (fun h => hz ?_)⟩
    refine ⟨↑((z.1,⟨z.2,?_⟩) : Inner b r),rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact h
  · intro hx
    refine ⟨(⟨x.1,hx.1⟩,x.2),?_,rfl⟩
    rintro ⟨y,hy⟩
    induction y using OnePoint.rec with
    | infty => simp at hy
    | coe y =>
      rw [compactExteriorInclusion_coe,OnePoint.coe_eq_coe] at hy
      have he : y.2.val = x.2 := congrArg Prod.snd hy
      have hm := y.2.property
      rw [Metric.mem_closedBall,dist_zero_right,he] at hm
      exact hx.2.not_ge hm

theorem outside_ray (h : L.Within b r) :
    outside (compactExteriorInclusion b r ∘ L.compactCore b h) =
      Collar.region b (diskIncl '' L.positiveRay b) := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨z.1.property,?_⟩
    rintro ⟨p,⟨u,hu,rfl⟩,he⟩
    have ha : L.height u = z.1.val := congrArg Prod.fst he
    have hu' : L.last b < u := by
      apply lt_of_le_of_ne hu
      rintro rfl
      exact (show b < z.1.val from z.1.property).ne ((L.last_eq b).symm.trans ha)
    apply hz
    refine ⟨↑(⟨u,hu'⟩ : ↥(Ioi (L.last b))),?_⟩
    rw [Function.comp_apply,compactCore_coe,compactExteriorInclusion_coe,OnePoint.coe_eq_coe]
    exact Prod.ext (Subtype.ext ha) (congrArg (Prod.snd : ℝ × ℂ → ℂ) he)
  · intro hx
    refine ⟨(⟨x.1,hx.1⟩,x.2),?_,rfl⟩
    rintro ⟨u,hu⟩
    induction u using OnePoint.rec with
    | infty => simp at hu
    | coe u =>
      rw [Function.comp_apply,compactCore_coe,compactExteriorInclusion_coe,
        OnePoint.coe_eq_coe] at hu
      apply hx.2
      exact ⟨L.curve u.val,⟨u.val,u.property.le,rfl⟩,congrArg (place b) hu⟩

theorem exterior_vanish {n : ℕ} (h : AlexanderNaturality n) (hr : L.Within b r) :
    RelativeVanish n (Collar.region b (diskIncl '' L.positiveRay b)) (Collar.shell b r) := by
  let := compactRay_t2 (L.last b)
  let := compactInner_t2 b r
  rw [← outside_shell,← L.outside_ray b hr]
  exact h b _ _ (L.compactEquiv b hr) (compactExteriorInclusion b r)
    (L.compactCore_emb b hr) (compactExteriorInclusion_emb b r) ⟨∞,rfl⟩

end Line

/-- Uniform control away from the side wall suffices for the one-line
comparison in every degree where the duality implication is available. -/
theorem singleLine_of_alexander_at {η : ℝ} {n : ℕ} (h : AlexanderNaturality n)
    (Y : Line Disk η) (d : ℝ) (hd : 0 ≤ d) (hd' : d < 1)
    (hy : ∀ u, ‖(Y.curve u).2.val‖ ≤ d) : SingleLine Y n := by
  intro b
  obtain ⟨c,hc,hc'⟩ := exists_between hd'
  obtain ⟨r,hr,hr'⟩ := exists_between hc'
  let D : Collar := ⟨c,r,2*η,hd.trans_lt hc,hr,hr',mul_nonneg (by norm_num) Y.positive.le⟩
  have hY : Y.Within b r := fun u => (hy u).trans (hc.trans hr).le
  have ha : ∀ y ∈ diskIncl '' Y.positiveRay b, b < y.1 → ‖y.2‖ ≤ D.c := by
    rintro _ ⟨_,⟨u,_,rfl⟩,rfl⟩ _
    exact (hy u).trans hc.le
  change RelativeVanish n (diskIncl '' Y.V b) (diskIncl '' side rim (b+2*η))
  rw [Y.image_V,Line.image_side]
  exact D.transfer ha (Y.exterior_vanish b h hY)

theorem singleLine_of_alexander {η : ℝ} (h : ∀ n ≤ 2, AlexanderNaturality n)
    (Y : Line Disk η) (d : ℝ) (hd : 0 ≤ d) (hd' : d < 1)
    (hy : ∀ u, ‖(Y.curve u).2.val‖ ≤ d) : ∀ n ≤ 2, SingleLine Y n :=
  fun n hn => singleLine_of_alexander_at (h n hn) Y d hd hd' hy

end
end WildKnot.Cut
