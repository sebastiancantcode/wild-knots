import Quadrisecants.FacePath
import Mathlib.Analysis.Normed.Module.Normalize

/-! A radial phase has no global argument on the twice-punctured sphere.
If it lifts off each of two closed obstacles meeting at the punctures,
the common complement must be disconnected. -/

namespace Quadrisecants.Jordan

open Set NormedSpace

variable {S : Type*} [TopologicalSpace S] {v w : S}

theorem no_radial_lift (hvw : v ≠ w) (e : ({w}ᶜ : Set S) ≃ₜ ℂ)
    (he : e ⟨v,hvw⟩ = 0) (σ : S → ℂ) (hs : ∀ x : S, ∀ hx : x ≠ w, σ x = e ⟨x,hx⟩)
    (f : S → ℝ) (hc : ContinuousOn f ({v,w}ᶜ : Set S))
    (hf : ∀ x ∈ ({v,w}ᶜ : Set S), Complex.exp (f x * Complex.I) = NormedSpace.normalize (σ x)) :
    False := by
  let p := fun t : ℝ => (e.symm (Circle.exp t : ℂ)).val
  have cp : Continuous p := by
    unfold p
    fun_prop
  have hp (t : ℝ) : σ (p t) = (Circle.exp t : ℂ) :=
    (hs _ (e.symm (Circle.exp t : ℂ)).property).trans (e.apply_symm_apply _)
  have hm (t : ℝ) : p t ∈ ({v,w}ᶜ : Set S) := by
    rintro (h|h)
    · have hz := hp t
      rw [h,hs _ hvw,he] at hz
      exact (Circle.exp t).coe_ne_zero hz.symm
    exact (e.symm (Circle.exp t : ℂ)).property h
  have hl (t : ℝ) : Complex.exp ((f ∘ p) t * Complex.I) = Complex.exp (t * Complex.I) := by
    rw [Function.comp_apply,hf _ (hm t),hp,normalize_eq_self_of_norm_eq_one (Circle.norm_coe _)]
    rfl
  have pos := mul_pos two_pos Real.pi_pos
  have eq := Face.path_unique (isPreconnected_Icc (a := (0:ℝ)) (b := 2 * Real.pi))
    (hc.comp cp.continuousOn (fun t _ => hm t)) continuousOn_id
    (fun t _ => hl t) 0 (left_mem_Icc.mpr pos.le) _ (right_mem_Icc.mpr pos.le)
  have loop : p (2 * Real.pi) = p 0 := by simp [p]
  simp only [Function.comp_apply,id_eq,loop] at eq
  exact pos.ne (sub_right_injective eq)

theorem split_of_lifts (hvw : v ≠ w) (e : ({w}ᶜ : Set S) ≃ₜ ℂ)
    (he : e ⟨v,hvw⟩ = 0) (σ : S → ℂ) (hs : ∀ x : S, ∀ hx : x ≠ w, σ x = e ⟨x,hx⟩)
    {A B : Set S} (ha : IsClosed A) (hb : IsClosed B) (hi : A ∩ B = {v,w})
    {f g : S → ℝ} (cf : ContinuousOn f Aᶜ)
    (hf : ∀ x ∈ Aᶜ, Complex.exp (f x * Complex.I) = NormedSpace.normalize (σ x))
    (cg : ContinuousOn g Bᶜ)
    (hg : ∀ x ∈ Bᶜ, Complex.exp (g x * Complex.I) = NormedSpace.normalize (σ x)) :
    ¬ IsPreconnected (A ∪ B)ᶜ := by
  classical
  intro hcon
  rw [compl_union] at hcon
  have shift : ∃ c : ℝ, Complex.exp (c * Complex.I) = 1 ∧
      ∀ x ∈ Aᶜ ∩ Bᶜ, f x - g x = c := by
    rcases (Aᶜ ∩ Bᶜ).eq_empty_or_nonempty with hem | ⟨z,hz⟩
    · exact ⟨0,by simp,by simp [hem]⟩
    have eq := (hf z hz.1).trans (hg z hz.2).symm
    refine ⟨f z - g z,?_,?_⟩
    · rw [Complex.ofReal_sub,sub_mul,Complex.exp_sub,eq,div_self (Complex.exp_ne_zero _)]
    exact fun x hx => Face.path_unique hcon (cf.mono inter_subset_left) (cg.mono inter_subset_right)
      (fun t ht => (hf _ ht.1).trans (hg _ ht.2).symm) x hx z hz
  obtain ⟨c,ec,agree⟩ := shift
  let F := fun x => if x ∈ Aᶜ then f x else g x + c
  have left (x) (hx : x ∈ Aᶜ) : F x = f x := ite_eq_left hx
  have right (x) (hx : x ∈ Bᶜ) : F x = g x + c := by
    by_cases hm : x ∈ Aᶜ
    · rw [left _ hm,← agree x ⟨hm,hx⟩,add_sub_cancel]
    exact ite_eq_right hm
  apply no_radial_lift hvw e he σ hs F
  · rw [← hi,compl_inter]
    exact (cf.congr left).union_of_isOpen ((cg.add continuousOn_const).congr right)
      ha.isOpen_compl hb.isOpen_compl
  · rw [← hi,compl_inter]
    rintro x (hx|hx)
    · rw [left _ hx,hf _ hx]
    rw [right _ hx,Complex.ofReal_add,add_mul,Complex.exp_add,hg _ hx,ec,mul_one]

end Quadrisecants.Jordan
