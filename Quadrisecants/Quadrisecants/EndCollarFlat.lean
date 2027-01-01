import Quadrisecants.EndCollarCylinder

/-!
# Finite containment at a flat point

Rotate the axis in a straightening chart by extending a linear
equivalence of two lines. The chart needs to agree with the line only
as a germ at the point.
-/

namespace Quadrisecants.EndCollar
open Set Filter AffineSubspace Wild
open scoped Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem axis_equiv (hd : Module.finrank ℝ E = 3) {w : E} (hw : w ≠ 0) :
    ∃ e : (ℂ × ℝ) ≃L[ℝ] E, e (0,1) = w := by
  let a : (ℂ × ℝ) ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_prod,Complex.finrank_real_complex,Module.finrank_self,hd])
  have ha : a (0,1) ≠ 0 := a.map_ne_zero_iff.mpr (by simp)
  let u := LinearEquiv.toSpanNonzeroSingleton ℝ E _ ha
  let v := LinearEquiv.toSpanNonzeroSingleton ℝ E _ hw
  obtain ⟨b,hb⟩ := Submodule.exists_linearEquiv_restrict_eq (u.symm.trans v)
  refine ⟨a.trans b.toContinuousLinearEquiv,?_⟩
  have h := hb (u 1)
  rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] at h
  simpa [u,v] using h.symm

theorem axis_chart (hd : Module.finrank ℝ E = 3) {a b x : E} (hab : a ≠ b)
    (hx : x ∈ line[ℝ, a, b]) :
    ∃ c : (ℂ × ℝ) ≃ₜ E, c (0,0) = x ∧ ∀ q, c q ∈ line[ℝ, a, b] ↔ q.1 = 0 := by
  obtain ⟨e,he⟩ := axis_equiv hd (sub_ne_zero.mpr hab.symm)
  let c := e.toHomeomorph.trans (Homeomorph.addRight x)
  refine ⟨c,show e 0 + x = x by rw [map_zero,zero_add],fun q => ?_⟩
  change e q + x ∈ line[ℝ, a, b] ↔ q.1 = 0
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hx ⊢
  obtain ⟨s,hs⟩ := hx
  rw [AffineMap.lineMap_apply_module'] at hs
  constructor
  · rintro ⟨t,ht⟩
    rw [AffineMap.lineMap_apply_module'] at ht
    have eq : (t - s) • ((0,1) : ℂ × ℝ) = q := by
      apply e.injective
      rw [map_smul,he,sub_smul]
      calc
        _ = (t • (b - a) + a) - (s • (b - a) + a) := by abel
        _ = e q := by rw [ht,hs,add_sub_cancel_right]
    rw [← eq,Prod.smul_fst,smul_zero]
  · intro h
    refine ⟨q.2 + s,?_⟩
    have eq : q.2 • ((0,1) : ℂ × ℝ) = q := by
      ext <;> simp [h]
    have heq : e q = q.2 • (b - a) := by
      calc
        _ = e (q.2 • ((0,1) : ℂ × ℝ)) := congrArg e eq.symm
        _ = _ := by rw [map_smul,he]
    rw [AffineMap.lineMap_apply_module',add_smul,add_assoc,hs,heq]

theorem normal_of_flat (hd : Module.finrank ℝ E = 3) {K : Set E} {p : E}
    (hp : p ∈ K) (flat : FlatAt K p) : NormalChart Kᶜ p univ := by
  obtain ⟨e,a,b,src,hab,germ⟩ := flat
  obtain ⟨c,hc,axis⟩ := axis_chart hd hab (germ.self_of_nhds.mp hp)
  have tar : c (0,0) ∈ e.target := hc.symm ▸ e.map_source src
  let f := c.toOpenPartialHomeomorph.trans e.symm
  have zero : f (0,0) = p := by
    change e.symm (c (0,0)) = p
    rw [hc,e.left_inv src]
  have dom : (0,0) ∈ f.source := ⟨trivial,tar⟩
  refine ⟨f,dom,zero,?_⟩
  have cont : ContinuousAt f (0,0) := f.continuousAt dom
  have near : Tendsto f (𝓝 (0,0)) (𝓝 p) := by rw [← zero]; exact cont
  filter_upwards [near.eventually germ,c.continuous.continuousAt.preimage_mem_nhds
    (e.open_target.mem_nhds tar)] with q hq ht
  change e.symm (c q) ∈ K ↔ e (e.symm (c q)) ∈ line[ℝ, a, b] at hq
  rw [e.right_inv ht,axis] at hq
  exact ⟨fun h => ⟨fun eq => h (hq.mpr eq),trivial⟩,fun h k => h.1 (hq.mp k)⟩

theorem finiteAt_of_flat (hd : Module.finrank ℝ E = 3) {K : Set E} {p : E}
    (hp : p ∈ K) (flat : FlatAt K p) : FiniteAt K p :=
  (normal_of_flat hd hp flat).finiteAt

end
end Quadrisecants.EndCollar
