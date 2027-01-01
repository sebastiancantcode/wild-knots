import Quadrisecants.AffinePath

/-!
# Local primitives of a group-valued path rule

On a simply connected parameter space, local primitives glue using the
covering with locally constant changes of coordinates. The primitive
itself takes values in a bare group and need not be continuous.
-/

namespace Quadrisecants.VanKampen
open Set Filter unitInterval Trace
open scoped Topology
noncomputable section

variable {X Y Z G : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [Group G] {w : C(I, X) → G} {f : C(Y, X)} {d e : Y → G}

/-- On a coordinate set, the rule on a path multiplies the initial value
of a primitive on the left to give the final value. -/
def ExactOn (w : C(I, X) → G) (f : C(Y, X)) (d : Y → G) (s : Set Y) : Prop :=
  ∀ p : C(I, Y), (∀ t, p t ∈ s) → w (f.comp p) * d (p 0) = d (p 1)

def Primitive (w : C(I, X) → G) (f : C(Y, X)) (d : Y → G) : Prop :=
  ∀ x, ∃ s ∈ 𝓝 x, ExactOn w f d s

theorem Primitive.comp (h : Primitive w f d) (p : C(Z, Y)) :
    Primitive w (f.comp p) (d ∘ p) := by
  intro z
  obtain ⟨s, hs, he⟩ := h (p z)
  exact ⟨p ⁻¹' s, p.continuous.continuousAt.preimage_mem_nhds hs,
    fun q hq => he (p.comp q) hq⟩

theorem ExactOn.change {s t : Set Y} (a : ExactOn w f d s) (b : ExactOn w f e t)
    {x y : Y} (h : JoinedIn (s ∩ t) x y) : (d y)⁻¹ * e y = (d x)⁻¹ * e x := by
  obtain ⟨p, hp⟩ := h
  have ha := a p.toContinuousMap (fun u => (hp u).1)
  have hb := b p.toContinuousMap (fun u => (hp u).2)
  simp only [Path.coe_toContinuousMap, p.source, p.target] at ha hb
  rw [← ha, ← hb, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem Primitive.increment [LocallyPathConnectedSpace Y] [PreconnectedSpace Y]
    (hd : Primitive w f d) (he : Primitive w f e) (x y : Y) :
    d y * (d x)⁻¹ = e y * (e x)⁻¹ := by
  have hl : IsLocallyConstant (fun z => (d z)⁻¹ * e z) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun a => ?_
    obtain ⟨s, hs, h⟩ := hd a
    obtain ⟨t, ht, k⟩ := he a
    filter_upwards [pathComponentIn_mem_nhds (inter_mem hs ht)] with b hb
    exact h.change k hb
  have a : (d x)⁻¹ * e x = (d y)⁻¹ * e y := hl.apply_eq_of_preconnectedSpace x y
  rw [eq_inv_mul_iff_mul_eq, ← mul_assoc] at a
  rw [← a, mul_assoc _ (e x), mul_inv_cancel, mul_one]

variable {ι : Type*} {U : ι → Set Y} {v : ι → Y → G}

private def change (v : ι → Y → G) (i j : ι) (y : Y) (g : G) :=
  ((v i y)⁻¹ * v j y) * g

private theorem system [LocallyPathConnectedSpace Y] (op : ∀ i, IsOpen (U i))
    (cov : ∀ y, ∃ i, y ∈ U i) (ex : ∀ i, ExactOn w f (v i) (U i)) :
    System U (change v) := by
  refine ⟨op, cov, ?_, ?_, ?_⟩
  · intro i j g
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun a => ?_
    have h := pathComponentIn_mem_nhds (((op i).inter (op j)).mem_nhds a.property)
    filter_upwards [(continuous_subtype_val.tendsto a).eventually h] with b hb
    exact congrArg (· * g) ((ex i).change (ex j) hb)
  · intro i y _ g
    simp [change]
  · intro i j k y _ _ _ g
    simp [change, mul_assoc]

/-- A global choice in the covering defined by the local primitives,
with the value in a chart converted back to the original coordinates. -/
theorem primitive_of_cover [LocallyPathConnectedSpace Y] [SimplyConnectedSpace Y]
    (op : ∀ i, IsOpen (U i)) (cov : ∀ y, ∃ i, y ∈ U i)
    (ex : ∀ i, ExactOn w f (v i) (U i)) : ∃ d, Primitive w f d := by
  let H := system op cov ex
  obtain ⟨k, hk⟩ := Classical.axiomOfChoice cov
  let o := Classical.arbitrary Y
  let r (y : Y) := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath o y)
  let d (y : Y) := v (k y) y * H.transport (r y) (hk o) (hk y) 1
  have val (y : Y) (i : ι) (hy : y ∈ U i) :
      d y = v i y * H.transport (r y) (hk o) hy 1 := by
    have h := H.transport_trans (r y) (.refl y) (hk o) hy (hk y) 1
    rw [Path.Homotopic.Quotient.trans_refl, H.transport_refl] at h
    unfold d
    rw [h]
    simp [change, mul_assoc]
  refine ⟨d, fun x => ⟨U (k x), (op _).mem_nhds (hk x), ?_⟩⟩
  intro p hp
  let q : Path (p 0) (p 1) := ⟨p, rfl, rfl⟩
  have t := H.transport_trans (r (p 0)) (.mk q) (hk o) (hp 0) (hp 1) 1
  rw [H.transport_chart q (hp 0) (hp 1) hp, Subsingleton.elim ((r (p 0)).trans (.mk q))
    (r (p 1))] at t
  rw [val _ _ (hp 0), val _ _ (hp 1), t, ← mul_assoc, ex _ p hp]

end
end Quadrisecants.VanKampen
