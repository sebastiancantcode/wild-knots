module

public import WildKnot.CutComparisonPathFaces

@[expose] public section

/-!
# Subordination of pullback chains to an open cover
-/

namespace WildKnot.Singular.PathModel.Pullback
noncomputable section
open Set Filter Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {k m n : ℕ}
  (π : C(Y,X)) (R : PathBar.Routes x₀) (χ : PathBar.Loops x₀ →* Coeff)

def narrow (F : Cover Y) (n : ℕ) : Submodule Coeff (T Y n) where
  carrier := {x | ∀ z ∈ x.support, ∃ U, F.allowed U ∧ range z ⊆ U}
  zero_mem' := by simp
  add_mem' := by
    classical
    intro x y hx hy z h
    exact (Finset.mem_union.mp (Finsupp.support_add h)).elim (hx z) (hy z)
  smul_mem' _ _ hx z h := hx z (Finsupp.support_smul h)

theorem act_support {p : Param (m+1) (n+1)} {x : T Y m} {z : S Y (n+1)}
    (h : z ∈ (act π R χ p x).support) :
    ∃ w ∈ x.support, z = w.comp (affine p) := by
  classical
  rw [act,Finsupp.linearCombination_apply] at h
  obtain ⟨w,hw,hz⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum h)
  have h' := Finsupp.support_smul (Finsupp.support_smul hz)
  exact ⟨w,hw,Finset.mem_singleton.mp (Finsupp.support_single_subset h')⟩

theorem realize_support {P : Affine.C (m+1) (n+1)} {x : T Y m} {z : S Y (n+1)}
    (h : z ∈ (realize π R χ P x).support) :
    ∃ w ∈ x.support, ∃ p ∈ P.support, z = w.comp (affine p) := by
  classical
  rw [realize,Finsupp.linearCombination_apply,Finsupp.sum,LinearMap.sum_apply] at h
  obtain ⟨p,hp,hz⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum h)
  rw [LinearMap.smul_apply] at hz
  obtain ⟨w,hw,he⟩ := act_support π R χ (Finsupp.support_smul hz)
  exact ⟨w,hw,p,hp,he⟩

theorem spread (x : T Y n) (k : ℕ) {z : S Y (n+1)}
    (h : z ∈ ((sd π R χ n)^[k] x).support) :
    ∃ w ∈ x.support, ∃ p : Param (n+1) (n+1), z = w.comp (affine p) ∧
      ∀ u v a, Couple u v a → Couple (p.val u) (p.val v) (ratio n ^ k * a) := by
  induction k generalizing z with
  | zero =>
    refine ⟨z,h,Param.identity _,rfl,?_⟩
    intro u v a huv
    simpa [Param.identity] using huv
  | succ k ih =>
    rw [Function.iterate_succ_apply',sd] at h
    obtain ⟨w,hw,p,hp,he⟩ := realize_support π R χ h
    obtain ⟨v,hv,q,he',hq⟩ := ih hw
    rw [he'] at he
    refine ⟨v,hv,q.comp p,he,fun u v a huv => ?_⟩
    rw [pow_succ,mul_assoc]
    exact hq _ _ _ (contract hp huv)

variable {F : Cover Y}

theorem realize_narrow (P : Affine.C (m+1) (n+1)) {x : T Y m} (hx : x ∈ narrow F m) :
    realize π R χ P x ∈ narrow F n := by
  intro z hz
  obtain ⟨w,hw,p,_,he⟩ := realize_support π R χ hz
  obtain ⟨U,hU,hu⟩ := hx w hw
  rw [he]
  exact ⟨U,hU,(range_comp_subset_range (affine p) w).trans hu⟩

theorem d_narrow {x : T Y (n+1)} (hx : x ∈ narrow F (n+1)) :
    d π R χ n x ∈ narrow F n := by
  have he := realize_d π R χ (Affine.whole (n+2)) x
  rw [Affine.whole,realize_e,act_identity,LinearMap.id_apply] at he
  rw [he]
  exact realize_narrow π R χ _ hx

theorem sd_narrow {x : T Y n} (hx : x ∈ narrow F n) :
    sd π R χ n x ∈ narrow F n :=
  realize_narrow π R χ _ hx

theorem hom_narrow {x : T Y n} (hx : x ∈ narrow F n) :
    hom π R χ n x ∈ narrow F (n+1) :=
  realize_narrow π R χ _ hx

theorem eventually_narrow (F : Cover Y) (x : T Y n) :
    ∀ᶠ k : ℕ in atTop, (sd π R χ n)^[k] x ∈ narrow F n := by
  have hs : ∀ᶠ k : ℕ in atTop, ∀ w ∈ x.support, ∀ p : Param (n+1) (n+1),
      (∀ u v : Δ (n+1), dist (affine p u) (affine p v) ≤ ratio n ^ k) →
        ∃ U, F.allowed U ∧ range (w.comp (affine p)) ⊆ U :=
    (eventually_all_finset _).mpr fun w _ => eventually_member F w
  filter_upwards [hs] with k hk
  intro z hz
  obtain ⟨w,hw,p,he,hp⟩ := spread π R χ x k hz
  rw [he]
  apply hk w hw p
  intro u v
  change dist (p.val u.val) (p.val v.val) ≤ _
  simpa using (hp _ _ _ (Couple.base u.property v.property)).dist_le

end
end WildKnot.Singular.PathModel.Pullback
