import Quadrisecants.VanKampenPrimitive

/-! A global section of a locally constant system over a simply
connected base, expressed in locally constant coordinates. -/
namespace Quadrisecants.Trace.System
open Set Filter
open scoped Topology
noncomputable section

variable {X I M : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    [SimplyConnectedSpace X] {U : I → Set X} {c : I → I → X → M → M}

theorem parallel_section (h : System U c) (v : M) :
    ∃ d : I → X → M,
      (∀ i x, x ∈ U i → ∀ᶠ y in 𝓝 x, d i y = d i x) ∧
      ∀ i j x, x ∈ U i → x ∈ U j → d i x = c i j x (d j x) := by
  classical
  let o := Classical.arbitrary X
  obtain ⟨k,hk⟩ := h.cover o
  let r (x : X) := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath o x)
  let d (i : I) (x : X) := if e : x ∈ U i then h.transport (r x) hk e v else v
  have val (i : I) (x : X) (e : x ∈ U i) : d i x = h.transport (r x) hk e v :=
    dite_eq_left e
  refine ⟨d,?_,?_⟩
  · intro i x hx
    filter_upwards [pathComponentIn_mem_nhds ((h.opens i).mem_nhds hx)] with y hy
    have ey := pathComponentIn_subset hy
    obtain ⟨q,hq⟩ := hy
    have eq := h.transport_trans (r x) (.mk q) hk hx ey v
    rw [h.transport_chart q hx ey hq,Subsingleton.elim ((r x).trans (.mk q)) (r y)] at eq
    exact (val i y ey).trans (eq.trans (val i x hx).symm)
  · intro i j x hi hj
    have eq := h.transport_trans (r x) (.refl x) hk hj hi v
    rw [Path.Homotopic.Quotient.trans_refl,h.transport_refl] at eq
    rw [val i x hi,val j x hj,eq]

end
end Quadrisecants.Trace.System
