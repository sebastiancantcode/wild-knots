import Quadrisecants.AffinePath

/-!
# Transport for a transferred affine cocycle

The lifted translations satisfy the same affine law on paths as they
do on the chart overlaps. Projection commutes with transport, and the
transferred parallel origins determine fixed points for local loops.
-/

namespace Quadrisecants.Trace
open Set
noncomputable section

variable {Y ι M N : Type*} [TopologicalSpace Y] [AddCommGroup M] [Module ℚ M]
  [AddCommGroup N] [Module ℚ N] {U : ι → Set Y}
  {g : ι → ι → Y → (M →ₗ[ℚ] M)} {b : ι → ι → Y → M}
  {q : M →ₗ[ℚ] N} {d : ι → ι → Y → N} {x y : Y}

/-- Change coordinates from the `j`-origin to the `i`-origin. -/
def affineChange (g : ι → ι → Y → (M →ₗ[ℚ] M)) (b : ι → ι → Y → M)
    (i j : ι) (y : Y) (v : M) := b i j y + g i j y v

namespace System

variable (H : System U (fun i j y => ⇑(g i j y))) (L : Lifts id U g q d b)

include H L in
theorem affine : System U (affineChange g b) := by
  refine ⟨H.opens, H.cover, ?_, ?_, ?_⟩
  · intro i j v
    have hb : Parallel (U i ∩ U j) (b i j) := L.parallel i j
    unfold Parallel at hb
    exact hb.comp₂ (H.parallel i j v) (· + ·)
  · intro i y hi v
    have h : b i i y = b i i y + g i i y (b i i y) := L.cocycle i i i y hi hi hi
    rw [H.self i y hi] at h
    have hz : b i i y = 0 := add_left_cancel (h.symm.trans (add_zero _).symm)
    rw [affineChange, hz, zero_add, H.self i y hi]
  · intro i j k y hi hj hk v
    have h : b i k y = b i j y + g i j y (b j k y) := L.cocycle i j k y hi hj hk
    unfold affineChange
    rw [map_add, H.comp i j k y hi hj hk, h, add_assoc]

/-- A vector translated before the journey is translated afterwards by
the linear transport of the original displacement. -/
theorem transport_affine (p : Path.Homotopic.Quotient x y) {i j}
    (hi : x ∈ U i) (hj : y ∈ U j) (v w : M) :
    (H.affine L).transport p hi hj (v + w) =
      (H.affine L).transport p hi hj v + H.transport p hi hj w := by
  refine chart_induction H.opens H.cover
    (fun {_ _} p {_ _} a b => ∀ u t : M, (H.affine L).transport p a b (u + t) =
      (H.affine L).transport p a b u + H.transport p a b t) ?_ ?_ ?_ p hi hj v w
  · intro x i j a b u t
    rw [transport_refl, transport_refl, transport_refl, affineChange, affineChange, map_add,
      add_assoc]
  · intro x y r i a b h u t
    rw [transport_chart _ r a b h, transport_chart _ r a b h, transport_chart _ r a b h]
  · intro x y z r s i j k a b c hr hs u t
    rw [transport_trans _ r s a b c, transport_trans _ r s a b c, transport_trans _ r s a b c,
      hr, hs]

theorem transport_project {f : ι → ι → Y → (N →ₗ[ℚ] N)} (D : System U (affineChange f d))
    (eq : ∀ i j y, y ∈ U i → y ∈ U j → ∀ v, q (g i j y v) = f i j y (q v))
    (p : Path.Homotopic.Quotient x y) {i j} (hi : x ∈ U i) (hj : y ∈ U j) (v : M) :
    q ((H.affine L).transport p hi hj v) = D.transport p hi hj (q v) := by
  refine chart_induction H.opens H.cover
    (fun {_ _} p {_ _} a b => ∀ u : M, q ((H.affine L).transport p a b u) =
      D.transport p a b (q u)) ?_ ?_ ?_ p hi hj v
  · intro x i j a b u
    rw [transport_refl, transport_refl, affineChange, affineChange, map_add, eq j i x b a]
    exact congrArg (· + _) (L.projects j i x b a)
  · intro x y r i a b h u
    rw [transport_chart _ r a b h, transport_chart _ r a b h]
  · intro x y z r s i j k a b c hr hs u
    rw [transport_trans _ r s a b c, transport_trans _ r s a b c, hs, hr]

theorem transport_origin {W : Set Y} {s : ι → Y → M} (t : Origin id U g b W s)
    (p : Path x y) {i j} (hi : x ∈ U i) (hj : y ∈ U j) (hp : ∀ u, p u ∈ W) :
    (H.affine L).transport (.mk p) hi hj (s i x) = s j y := by
  refine chart_induction_on H.opens W
    (fun {x y} p {i j} a b => (H.affine L).transport p a b (s i x) = s j y)
    ?_ ?_ ?_ p hp (fun u => H.cover _) hi hj
  · intro x i j a b h
    rw [transport_refl]
    exact (t.compat j i x b a h).symm
  · intro x y r i a b h
    rw [transport_chart _ r a b (fun u => (h u).1)]
    have hc : IsLocallyConstant (fun z : ↥(U i ∩ W) => s i z.val) := t.parallel i
    have cr := r.continuous.subtype_mk h
    have e : s i (r 0) = s i (r 1) := (hc.comp_continuous cr).apply_eq_of_preconnectedSpace 0 1
    rwa [r.source, r.target] at e
  · intro x y z r s i j k a b c hr hs
    rw [transport_trans _ r s a b c, hr, hs]

end System
end
end Quadrisecants.Trace
