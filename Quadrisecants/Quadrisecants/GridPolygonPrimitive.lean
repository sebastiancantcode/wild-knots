import Quadrisecants.GridSpace
import Quadrisecants.VanKampenPrimitive
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-! Integrating a rule on short segments. On a convex region the local
primitives glue, so the resulting increments vanish on triangle boundaries.
No continuity of the primitive or of the rule is required. -/

namespace Quadrisecants.LiftedSplit.Grid.Polygon
open Set unitInterval VanKampen
open scoped Topology
noncomputable section

variable {G : Type*} [AddCommGroup G]

private def weight (D : Space → Space → G) (p : C(I, Space)) : Multiplicative G :=
  Multiplicative.ofAdd (D (p 0) (p 1))

private def incl (K : Set Space) : C(K, Space) := ⟨Subtype.val,continuous_subtype_val⟩

/-- Integrate the rule along a segment by choosing a primitive there. -/
def integrate (D : Space → Space → G) (x y : Space) : G := by
  classical
  exact if h : ∃ d, Primitive (weight D) (incl (segment ℝ x y)) d then
    (h.choose ⟨y,right_mem_segment ℝ x y⟩).toAdd -
      (h.choose ⟨x,left_mem_segment ℝ x y⟩).toAdd
  else 0

private theorem integrate_primitive (D : Space → Space → G) {K : Set Space}
    (cv : Convex ℝ K) {d : K → Multiplicative G} (hd : Primitive (weight D) (incl K) d)
    {x y : Space} (hx : x ∈ K) (hy : y ∈ K) :
    integrate D x y = (d ⟨y,hy⟩).toAdd - (d ⟨x,hx⟩).toAdd := by
  let p := ContinuousMap.inclusion (cv.segment_subset hx hy)
  have he : Primitive (weight D) (incl (segment ℝ x y)) (d ∘ p) := hd.comp p
  have h : ∃ d, Primitive (weight D) (incl (segment ℝ x y)) d := ⟨_,he⟩
  have hs : Convex ℝ (segment ℝ x y) := convex_segment x y
  let _ := hs.locallyPathConnectedSpace
  let _ := hs.contractibleSpace ⟨x,left_mem_segment ℝ x y⟩
  let _ : SimplyConnectedSpace (segment ℝ x y) := SimplyConnectedSpace.ofContractible _
  unfold integrate
  rw [dite_eq_left h, sub_eq_add_neg, sub_eq_add_neg]
  exact congrArg Multiplicative.toAdd (h.choose_spec.increment he
    ⟨x,left_mem_segment ℝ x y⟩ ⟨y,right_mem_segment ℝ x y⟩)

private theorem exact_potential (D : Space → Space → G) {K : Set Space}
    (v : Space → G) {s : Set K} (ev : ∀ x ∈ s, ∀ y ∈ s,
      D x.val y.val = v y.val - v x.val) :
    ExactOn (weight D) (incl K) (fun a => Multiplicative.ofAdd (v a.val)) s := by
  intro p hp
  change Multiplicative.ofAdd (D (p 0).val (p 1).val + v (p 0).val) =
    Multiplicative.ofAdd (v (p 1).val)
  rw [ev _ (hp 0) _ (hp 1),sub_add_cancel]

theorem integrate_eq (D : Space → Space → G) {K : Set Space} (cv : Convex ℝ K)
    (v : Space → G) (ev : ∀ x ∈ K, ∀ y ∈ K, D x y = v y - v x)
    {x y : Space} (hx : x ∈ K) (hy : y ∈ K) : integrate D x y = v y - v x := by
  have h : Primitive (weight D) (incl K) (fun a => Multiplicative.ofAdd (v a.val)) :=
    fun _ => ⟨univ,Filter.univ_mem,exact_potential D v (fun a _ b _ => ev _ a.2 _ b.2)⟩
  exact integrate_primitive D cv h hx hy

theorem integrate_triangle (D : Space → Space → G) {K : Set Space} (cv : Convex ℝ K)
    (ev : ∀ a ∈ K, ∃ v : Space → G, ∃ s ∈ 𝓝 a,
      ∀ x ∈ s, ∀ y ∈ s, D x y = v y - v x)
    {x y z : Space} (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) :
    integrate D x y + integrate D y z = integrate D x z := by
  let _ := cv.locallyPathConnectedSpace
  let _ := cv.contractibleSpace ⟨x,hx⟩
  let _ : SimplyConnectedSpace K := SimplyConnectedSpace.ofContractible _
  have loc (a : K) : ∃ s : Set K, ∃ v : K → Multiplicative G,
      a ∈ s ∧ IsOpen s ∧ ExactOn (weight D) (incl K) v s := by
    obtain ⟨v,t,ht,hv⟩ := ev a a.2
    obtain ⟨s,hs,op,ha⟩ := mem_nhds_iff.mp ht
    exact ⟨Subtype.val ⁻¹' s,_,ha,op.preimage continuous_subtype_val,
      exact_potential D v (fun b hb c hc => hv _ (hs hb) _ (hs hc))⟩
  choose s v ha op ex using loc
  obtain ⟨d,hd⟩ := primitive_of_cover op (fun a => ⟨a,ha a⟩) ex
  rw [integrate_primitive D cv hd hx hy,integrate_primitive D cv hd hy hz,
    integrate_primitive D cv hd hx hz,add_comm,sub_add_sub_cancel]

end
end Quadrisecants.LiftedSplit.Grid.Polygon
