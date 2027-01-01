import Quadrisecants.Window
import Quadrisecants.PolarChart

/-! The two visits to a direction in one sphere chart. -/

namespace Quadrisecants.Face.Crossing

open Set Families EndsOfPairs Angular Family
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {γ : ℝ → E} {B : ℝ} (c : Crossing γ B)

def arc (γ : ℝ → E) (B : ℝ) : Set E :=
  (fun x => x - γ 0) '' (γ '' Icc (-B) B)

def region (g : ℝ → ℝ) : Set Base :=
  {i | i.1 ∈ Ioo c.a c.b ∧ g i.1 + i.2 ∈ Ioo c.u c.v}

theorem region_open {g : ℝ → ℝ} (cg : Continuous g) : IsOpen (c.region g) :=
  (isOpen_Ioo.preimage continuous_fst).inter
    (isOpen_Ioo.preimage ((cg.comp continuous_fst).add continuous_snd))

theorem chart : ∃ H : Family.Chart E, ∀ v, v ≠ c.pole → H.ψ (c.σ v) = (v : E) := by
  obtain ⟨ψ,cp,ip,hp,inv,_,_,op,_⟩ := c.plane.polar_chart
  exact ⟨⟨ψ,cp,ip,hp,op⟩,inv⟩

variable {H : Family.Chart E}

def visit (hB : 0 < B) (hc : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B))
    (inv : ∀ v, v ≠ c.pole → H.ψ (c.σ v) = (v : E))
    {D : Set Base} (f : Base → ℝ) (cf : Continuous f)
    (hf : ∀ i ∈ D, f i ∈ Icc c.a c.b ∪ Icc c.u c.v) :
    View H (arc γ B) D := by
  have dom (i) (h : i ∈ D) : f i ∈ domain B :=
    (hf i h).elim (fun z => c.left z) (fun z => c.right z)
  have mem (i) (h : i ∈ D) : f i ∈ Icc (-B) B := Ioo_subset_Icc_self (dom i h).1
  have val (i) (h : i ∈ D) : c.k (f i) ∈ c.k '' Icc c.a c.b ∪ c.k '' Icc c.u c.v :=
    (hf i h).imp (fun z => mem_image_of_mem _ z) (fun z => mem_image_of_mem _ z)
  refine ⟨fun i => γ (f i) - γ 0, fun i => c.σ (c.k (f i)),
    (hc.comp cf.continuousOn (fun i h => mem i h)).sub continuousOn_const,
    (c.plane.cont c.off).comp (c.ck.comp cf.continuousOn (fun i h => dom i h))
      (fun i h => val i h),
    fun i h => ⟨γ (f i),⟨f i,mem i h,rfl⟩,rfl⟩, ?_, ?_⟩
  · exact fun i h => radius_pos hi ⟨neg_nonpos.mpr hB.le,hB.le⟩ ⟨mem i h,(dom i h).2⟩
  · intro i h
    have ne : c.k (f i) ≠ c.pole := fun e => c.off (e ▸ val i h)
    exact (inv _ ne).trans (c.angle _ (dom i h))

end
end Quadrisecants.Face.Crossing

