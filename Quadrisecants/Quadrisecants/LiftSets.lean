import Mathlib.Topology.Algebra.Ring.Real

/-!
# Closed lifts of the two approaches in the half-strip

Intersect the two inverse images with the closed strip and attach one
long side to each. Avoidance of the common endpoint separates the inverse
images, and avoidance of the slit keeps the added sides disjoint from them.
-/

namespace Quadrisecants.Slit

open Set

variable {X : Type*}

structure Lift (A B : Set X) (φ : ℝ × ℝ → X) (a b : ℝ) where
  left : Set (ℝ × ℝ)
  right : Set (ℝ × ℝ)
  closedL : IsClosed left
  closedR : IsClosed right
  disj : Disjoint left right
  railL : ∀ s : ℝ, 0 ≤ s → (s,0) ∈ left
  railR : ∀ s : ℝ, 0 ≤ s → (s,1) ∈ right
  front : ∀ t ∈ Icc (0 : ℝ) 1,
    ((0,t) ∈ left ↔ t = 0 ∨ t = a) ∧ ((0,t) ∈ right ↔ t = b ∨ t = 1)
  avoids : ∀ x ∈ Ici (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1, x ∉ left ∪ right → φ x ∉ A ∪ B

/-- Attach the lower rail to the earlier entrance and the upper rail
to the later entrance. -/
def liftSets [MetricSpace X] (A B : Set X) (p : X) (φ : ℝ × ℝ → X)
    (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∩ B ⊆ {p}) (hφ : Continuous φ)
    (hp : ∀ x ∈ Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1, φ x ≠ p)
    (hs : ∀ s : ℝ, 0 ≤ s → φ (s,0) ∉ A ∪ B ∧ φ (s,1) ∉ A ∪ B)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, (φ (0,t) ∈ A ↔ t = a) ∧ (φ (0,t) ∈ B ↔ t = b)) :
    Lift A B φ a b where
  left := (Ici 0 ×ˢ {0}) ∪ ((Ici 0 ×ˢ Icc 0 1) ∩ φ ⁻¹' A)
  right := ((Ici 0 ×ˢ Icc 0 1) ∩ φ ⁻¹' B) ∪ (Ici 0 ×ˢ {1})
  closedL := (isClosed_Ici.prod isClosed_singleton).union
    ((isClosed_Ici.prod isClosed_Icc).inter (hA.preimage hφ))
  closedR := ((isClosed_Ici.prod isClosed_Icc).inter (hB.preimage hφ)).union
    (isClosed_Ici.prod isClosed_singleton)
  disj := by
    apply disjoint_left.mpr
    rintro ⟨s,t⟩ (⟨h₀,ht⟩ | ⟨hx,hu⟩) (⟨_,hv⟩ | ⟨h₁,ht'⟩)
    · change t = 0 at ht
      subst t
      exact (hs s h₀).1 (.inr hv)
    · exact zero_ne_one ((show t = 0 from ht).symm.trans (show t = 1 from ht'))
    · exact hp _ hx (hAB ⟨hu,hv⟩)
    change t = 1 at ht'
    subst t
    exact (hs s h₁).2 (.inl hu)
  railL _ h := .inl ⟨h,rfl⟩
  railR _ h := .inr ⟨h,rfl⟩
  front := by
    intro t ht
    have h0 : (0 : ℝ) ∈ Ici (0 : ℝ) := le_refl (0 : ℝ)
    have ha' : a ∈ Icc (0 : ℝ) 1 := ⟨ha.le,(hab.trans hb).le⟩
    have hb' : b ∈ Icc (0 : ℝ) 1 := ⟨(ha.trans hab).le,hb.le⟩
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · rintro (h | h)
      · exact .inl h.2
      exact .inr ((hf t ht).1.mp h.2)
    · rintro (e | e) <;> subst t
      · exact .inl ⟨h0,rfl⟩
      exact .inr ⟨⟨h0,ha'⟩,(hf a ha').1.mpr rfl⟩
    · rintro (h | h)
      · exact .inl ((hf t ht).2.mp h.2)
      exact .inr h.2
    rintro (e | e) <;> subst t
    · exact .inl ⟨⟨h0,hb'⟩,(hf b hb').2.mpr rfl⟩
    exact .inr ⟨h0,rfl⟩
  avoids := by
    intro x hx hn h
    have hx' : x ∈ Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1 := ⟨hx.1,Ioo_subset_Icc_self hx.2⟩
    exact hn (h.imp (fun hA' => .inr ⟨hx',hA'⟩) (fun hB' => .inl ⟨hx',hB'⟩))

end Quadrisecants.Slit
