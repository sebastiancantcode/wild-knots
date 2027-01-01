import Quadrisecants.Radius
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Topology.CompactOpen

/-!
# Moving a pair of antipodal points to fixed poles

For a unit direction d(r) the reflection perpendicular to d(r) - u takes
d(r) to u. Choose u opposite the direction at the centre of a small patch.
Postcompose with the reflection at the patch endpoint, so the change is
the identity there. Patching only uses the topology on continuous maps.
-/

namespace Quadrisecants.Turns

open Set Metric Filter
open scoped Topology InnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def mirror (w : E) : E ≃ₗᵢ[ℝ] E := (ℝ ∙ w)ᗮ.reflection

lemma swap {u v : E} (h : ‖u‖ = ‖v‖) : mirror (u - v) u = v :=
  Submodule.reflection_sub h

lemma cancel (w x : E) : mirror w (mirror w x) = x :=
  Submodule.reflection_reflection _ _

def Align (d : ℝ → E) (w : E) (t : ℝ) (f : C(E,E)) : Prop :=
  ∃ g : E ≃ₗᵢ[ℝ] E, (∀ x, f x = g x) ∧ g (d t) = w

private def patch (d : ℝ → E) (u : E) (b : ℝ) (f : C(E,E)) (s : ℝ) : C(E,E) where
  toFun x := f (mirror (d b - u) (mirror (d s - u) x))
  continuous_toFun := f.continuous.comp ((mirror _).continuous.comp (mirror _).continuous)

private lemma cont_patch {d : ℝ → E} {u : E} {a b : ℝ} (f : C(E,E))
    (hd : ContinuousOn d (Icc a b)) (hn : ∀ s ∈ Icc a b, d s ≠ u) :
    ContinuousOn (patch d u b f) (Icc a b) := by
  apply ContinuousMap.continuousOn_of_continuousOn_uncurry
  change ContinuousOn (fun p : ℝ × E =>
    f (mirror (d b - u) (mirror (d p.1 - u) p.2))) _
  apply f.continuous.comp_continuousOn
  apply (mirror (d b - u)).continuous.comp_continuousOn
  have hc : ContinuousOn (fun p : ℝ × E => d p.1 - u) (Icc a b ×ˢ univ) :=
    (hd.comp (s := Icc a b ×ˢ (univ : Set E)) continuous_fst.continuousOn (fun _ h => h.1)).sub continuousOn_const
  simp only [mirror, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  have hden : ∀ p ∈ Icc a b ×ˢ (univ : Set E), ‖d p.1 - u‖ ^ 2 ≠ 0 :=
    fun _ hp => pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hn _ hp.1)))
  have hsm := ((hc.inner (𝕜 := ℝ) continuous_snd.continuousOn).div (hc.norm.pow 2) hden).smul hc
  simp only [two_smul, RCLike.ofReal_real_eq_id, id_eq]
  exact ((hsm.add hsm).sub continuous_snd.continuousOn).neg

lemma local_align {d : ℝ → E} {B : ℝ} (hd : ContinuousOn d (Ioc 0 B))
    (hu : ∀ t ∈ Ioc 0 B, ‖d t‖ = 1) (w : E) : Radius.LocalLift (Align d w) B := by
  intro r hr
  let u := -d r
  have hnu : ‖u‖ = 1 := (norm_neg _).trans (hu r hr)
  have hne : d r ≠ u := by
    intro h
    have hz : (2 : ℝ) • d r = 0 := by
      rw [two_smul, show d r + d r = 0 from (congrArg (d r + ·) h).trans (add_neg_cancel _)]
    have hc := congrArg norm hz
    rw [norm_smul, hu r hr, norm_zero, mul_one] at hc
    exact (norm_ne_zero_iff.mpr (two_ne_zero : (2:ℝ) ≠ 0)) hc
  have hm : {s | d s ≠ u} ∈ 𝓝[Ioc 0 B] r :=
    (hd r hr).preimage_mem_nhdsWithin (isClosed_singleton.isOpen_compl.mem_nhds hne)
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhdsWithin_iff.mp hm
  refine ⟨δ,hδ,?_⟩
  intro a b ha hab hb hla hlb f hf
  have hsub : Icc a b ⊆ Ioc 0 B := fun _ h => ⟨ha.trans_le h.1,h.2.trans hb⟩
  have hdiff (s : ℝ) (h : s ∈ Icc a b) : d s ≠ u := by
    apply hs
    refine ⟨?_,hsub h⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  refine ⟨patch d u b f, ⟨cont_patch f (hd.mono hsub) hdiff, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨g,hg,hw⟩ := hf
    refine ⟨((mirror (d t - u)).trans (mirror (d b - u))).trans g,
      fun x => hg _,?_⟩
    have h₁ := swap ((hu t (hsub ht)).trans hnu.symm)
    have h₂ := swap ((hu b (hsub (right_mem_Icc.mpr hab))).trans hnu.symm)
    change g (mirror (d b - u) (mirror (d t - u) (d t))) = w
    have hz := (congrArg (mirror (d b - u)) h₂.symm).trans (cancel _ _)
    rw [h₁, hz, hw]
  · ext x
    exact congrArg f (cancel _ _)

/-- A continuously varying orthogonal change taking d(t) to w on the
entire half-open interval. Continuity is joint in radius and vector. -/
theorem moving_poles [LocallyCompactSpace E] {d : ℝ → E} {B : ℝ}
    (hB : 0 < B) (hd : ContinuousOn d (Ioc 0 B))
    (hu : ∀ t ∈ Ioc 0 B, ‖d t‖ = 1) {w : E} (hw : ‖w‖ = 1) :
    ∃ G : ℝ → E ≃ₗᵢ[ℝ] E,
      ContinuousOn (fun p : ℝ × E => G p.1 p.2) (Ioc 0 B ×ˢ univ) ∧
      ∀ t ∈ Ioc 0 B, G t (d t) = w := by
  let g := mirror (d B - w)
  let f : C(E,E) := ⟨g, g.continuous⟩
  have hi : Align d w B f := ⟨g,fun _ => rfl,swap ((hu B ⟨hB,le_rfl⟩).trans hw.symm)⟩
  obtain ⟨F,hF,hg,_⟩ := Radius.lift_punctured (local_align hd hu w) hB hi
  choose! G heq he using hg
  refine ⟨G, ?_, he⟩
  have hc : ContinuousOn (fun p : ℝ × E => F p.1 p.2) (Ioc 0 B ×ˢ univ) :=
    (hF.comp (s := Ioc 0 B ×ˢ (univ : Set E)) continuous_fst.continuousOn (fun _ h => h.1)).eval continuous_snd.continuousOn
  exact hc.congr fun p hp => (heq p.1 hp.1 p.2).symm

end

end Quadrisecants.Turns

