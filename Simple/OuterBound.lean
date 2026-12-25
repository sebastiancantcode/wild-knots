module

public import Simple.Exterior
public import WildKnot.Window

@[expose] public section

/-!
# Uniform estimates near a knot in a fixed tube

Vanishing of first homology in the punctured tube leaves just two terms
in the Mayer–Vietoris estimate. The covers controlling them are fixed
before the exponent and before the choice of nearby embedding.
-/

namespace WildKnot
open Set Topology Filter Energy Module
noncomputable section

namespace Energy.ExteriorData

variable {K L : Curves} {q : AngularAxis} {H : Set Ambient} {g : C(Ambient,ℝ)}
    (A : ExteriorData K q g H)

theorem rank_bound (hL : range L ⊆ A.Z) (hI : H \ range L ⊆ domain L q)
    (p : C(↥(domain L q),Target)) (hp : ∀ x, (p x).1 = q.angle x.val + (g x.val : Angle))
    (r : ℕ) (hs : Subsingleton (cells (p.comp (.inclusion hI)) r).all.H₁) :
    Module.Finite Coeff (cells p r).all.H₁ ∧ finrank Coeff (cells p r).all.H₁ ≤ A.E + A.S := by
  have hW : q.domain \ A.Z ⊆ domain L q := fun _ h => ⟨h.1,fun k => h.2 (hL k)⟩
  have hi : interior H \ range L ⊆ interior (H \ range L) :=
    interior_maximal (fun _ h => ⟨interior_subset h.1,h.2⟩)
      (isOpen_interior.sdiff (isCompact_range L.continuous).isClosed)
  have hcov : domain L q ⊆ interior (q.domain \ A.Z) ∪ interior (H \ range L) := by
    rw [(q.isOpen.sdiff A.closed).interior_eq]
    intro x hx
    by_cases h : x ∈ A.Z
    · exact Or.inr (hi ⟨A.sub h,hx.2⟩)
    · exact Or.inl ⟨hx.1,h⟩
  have heq : (q.domain \ A.Z) ∩ (H \ range L) = H \ A.Z := by
    ext x
    exact ⟨fun h => ⟨h.2.1,h.1.2⟩,fun h =>
      have hi' : x ∈ H \ range L := ⟨h.1,fun hk => h.2 (hL hk)⟩
      ⟨⟨(hI hi').1,h.2⟩,hi'⟩⟩
  have hover : ∀ V : Set Ambient, V = H \ A.Z → ∀ h : V ⊆ domain L q,
      Module.Finite Coeff (cells (p.comp (.inclusion h)) r).all.complex.H₀ ∧
      finrank Coeff (cells (p.comp (.inclusion h)) r).all.complex.H₀ ≤ A.S := by
    rintro V rfl h
    exact A.seam _ (fun x => hp (ContinuousMap.inclusion h x)) r
  obtain ⟨hfS,bS⟩ := hover _ heq (inter_subset_left.trans hW)
  obtain ⟨T,hT⟩ := A.ext (p.comp (.inclusion hW)) (fun _ => hp _)
  obtain ⟨hfW,bW⟩ := T.one_bound r
  have h := paste_bound p r hW hI hcov
  have hz : finrank Coeff (cells (p.comp (.inclusion hI)) r).all.H₁ = 0 :=
    Module.finrank_zero_of_subsingleton
  rw [hz,add_zero] at h
  exact ⟨pasteFinite p r hW hI hcov,h.trans (Nat.add_le_add (bW.trans_eq hT) bS)⟩

end Energy.ExteriorData

namespace Simple

/-- Uniform in the exponent. The eventual neighborhood of the core may
depend on the exponent, which is why we choose the numerical bound first. -/
theorem outerBound {W : Window} {H : Set (ℂ × ℝ)} {K : Curves} {q : AngularAxis}
    (hi : range K ⊆ interior H) (hq : H ⊆ q.domain)
    (g : C(ℂ × ℝ,ℝ)) {B : ℝ} (hb : ∀ x, ‖g x‖ ≤ B)
    (ha : ∀ x ∈ H, (W.place x).1 = q.angle x + (g x : Angle))
    (rooms : ∀ x ∈ H, ∃ C ⊆ H, x ∈ C ∧ IsPathConnected C ∧ (C ∩ range K).Nonempty ∧
      ∀ y ∈ C, dist (q.angle y + (g y : Angle)) (q.angle x + (g x : Angle)) ≤ 1/8)
    (fit : ∀ η > 0, W.Fits K η)
    (vanish : ∀ {L : Curves} {r : ℕ} {η : ℝ}, range L ⊆ interior H →
      W.Fits L η → IsEmbedding L → 0 < r → (r:ℝ)*η ≤ 1/32 →
      ∀ p : C(↥(H \ range L),Energy.Target), (∀ x, (p x).1 = (W.place x.val).1) →
        Subsingleton (Energy.cells p r).all.H₁) :
    ∃ N : ℕ, ∀ r : ℕ, 0 < r → ∀ᶠ L : Curves in 𝓝 K,
      IsEmbedding L → Module.Finite Coeff (Energy.system L q r).H₁ ∧
        finrank Coeff (Energy.system L q r).H₁ ≤ N := by
  obtain ⟨A⟩ := exists_exterior_data hi hq g hb rooms
  have hin : ∀ᶠ L : Curves in 𝓝 K, ∀ x ∈ (univ : Set Circle), L x ∈ interior A.Z := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro x _
    exact continuous_eval.continuousAt (x := (K,x)) |>.tendsto.eventually
      (isOpen_interior.eventually_mem (A.around (mem_range_self x)))
  refine ⟨A.E + A.S,fun r hr => ?_⟩
  let η : ℝ := 1 / (32 * (r : ℝ))
  have hη : 0 < η := by unfold η; positivity
  have cost : (r:ℝ) * η ≤ 1/32 := by
    unfold η
    field_simp
    exact le_rfl
  filter_upwards [hin,W.stable (fit η hη)] with L hL fl el
  have hZ : range L ⊆ A.Z :=
    range_subset_iff.mpr (fun x => interior_subset (hL x (mem_univ _)))
  have hI : H \ range L ⊆ Energy.domain L q := fun _ h => ⟨hq h.1,h.2⟩
  let p := corrected q g L 0
  have hp (x : ↥(H \ range L)) :
      ((p.comp (.inclusion hI)) x).1 = (W.place x.val).1 := (ha _ x.property.1).symm
  have hs := vanish (hZ.trans A.sub) fl el hr cost _ hp
  obtain ⟨hf,hrank⟩ := A.rank_bound hZ hI p (fun _ => rfl) r hs
  let e := correctedEquiv q g L 0 B hb r
  exact ⟨Module.Finite.equiv e,e.finrank_eq ▸ hrank⟩

end Simple
end
end WildKnot
