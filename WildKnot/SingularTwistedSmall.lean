module

public import WildKnot.SingularPathEquiv
public import WildKnot.SingularControl

@[expose] public section

/-!
# Controlled twisted singular chains

No data on coefficients enters the mesh estimate. Every term with nonzero
coefficient after subdivision is the pullback of an original simplex along
an affine parameter map satisfying the usual geometric contraction estimate.
-/

namespace WildKnot.Singular.PathModel
noncomputable section
open Set Filter Topology

variable {X : Type} [TopologicalSpace X] {x₀ : X} {r m n : ℕ}
  (R : PathBar.Routes x₀) (D : Fox.System (PathBar.Loops x₀) r)

abbrev Cover (X : Type) [TopologicalSpace X] := Control (univ : Set X)

def narrow (F : Cover X) (r n : ℕ) : Submodule Coeff (T X r n) where
  carrier := {x | ∀ z ∈ x.support, ∃ U, F.allowed U ∧ range z.2 ⊆ U}
  zero_mem' := by simp
  add_mem' := by
    classical
    intro x y hx hy z h
    exact (Finset.mem_union.mp (Finsupp.support_add h)).elim (hx z) (hy z)
  smul_mem' _ _ hx z h := hx z (Finsupp.support_smul h)

theorem act_support {p : Param (m+1) (n+1)} {x : T X r m} {z : Fin r × S X (n+1)}
    (h : z ∈ (act R D p x).support) :
    ∃ w ∈ x.support, z.2 = w.2.comp (affine p) := by
  classical
  rw [act,Finsupp.linearCombination_apply] at h
  obtain ⟨w,hw,hz⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum h)
  have h' := Finsupp.support_smul (Finsupp.support_smul hz)
  exact ⟨w,hw,congrArg Prod.snd (Finset.mem_singleton.mp (Finsupp.support_single_subset h'))⟩

theorem realize_support {P : Affine.C (m+1) (n+1)} {x : T X r m} {z : Fin r × S X (n+1)}
    (h : z ∈ (realize R D P x).support) :
    ∃ w ∈ x.support, ∃ p ∈ P.support, z.2 = w.2.comp (affine p) := by
  classical
  rw [realize,Finsupp.linearCombination_apply,Finsupp.sum,LinearMap.sum_apply] at h
  obtain ⟨p,hp,hz⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum h)
  rw [LinearMap.smul_apply] at hz
  obtain ⟨w,hw,he⟩ := act_support R D (Finsupp.support_smul hz)
  exact ⟨w,hw,p,hp,he⟩

theorem spread (x : T X r n) (k : ℕ) {z : Fin r × S X (n+1)}
    (h : z ∈ ((sd R D n)^[k] x).support) :
    ∃ w ∈ x.support, ∃ p : Param (n+1) (n+1), z.2 = w.2.comp (affine p) ∧
      ∀ u v a, Couple u v a → Couple (p.val u) (p.val v) (ratio n ^ k * a) := by
  induction k generalizing z with
  | zero =>
    refine ⟨z,h,Param.identity _,rfl,?_⟩
    intro u v a huv
    simpa [Param.identity] using huv
  | succ k ih =>
    rw [Function.iterate_succ_apply',sd] at h
    obtain ⟨w,hw,p,hp,he⟩ := realize_support R D h
    obtain ⟨v,hv,q,he',hq⟩ := ih hw
    rw [he'] at he
    refine ⟨v,hv,q.comp p,he,fun u v a huv => ?_⟩
    rw [pow_succ,mul_assoc]
    exact hq _ _ _ (contract hp huv)

variable {F : Cover X}

theorem realize_narrow (P : Affine.C (m+1) (n+1)) {x : T X r m} (hx : x ∈ narrow F r m) :
    realize R D P x ∈ narrow F r n := by
  intro z hz
  obtain ⟨w,hw,p,_,he⟩ := realize_support R D hz
  obtain ⟨U,hU,hu⟩ := hx w hw
  rw [he]
  exact ⟨U,hU,(range_comp_subset_range (affine p) w.2).trans hu⟩

theorem d_narrow {x : T X r (n+1)} (hx : x ∈ narrow F r (n+1)) :
    d R D n x ∈ narrow F r n := by
  have he := realize_d R D (Affine.whole (n+2)) x
  rw [Affine.whole,realize_e,act_identity,LinearMap.id_apply] at he
  rw [he]
  exact realize_narrow R D _ hx

theorem sd_narrow {x : T X r n} (hx : x ∈ narrow F r n) :
    sd R D n x ∈ narrow F r n :=
  realize_narrow R D _ hx

theorem hom_narrow {x : T X r n} (hx : x ∈ narrow F r n) :
    hom R D n x ∈ narrow F r (n+1) :=
  realize_narrow R D _ hx

theorem eventually_member (F : Cover X) (φ : S X (n+1)) :
    ∀ᶠ k : ℕ in atTop, ∀ p : Param (n+1) (n+1),
      (∀ u v : Δ (n+1), dist (affine p u) (affine p v) ≤ ratio n ^ k) →
        ∃ U, F.allowed U ∧ range (φ.comp (affine p)) ⊆ U := by
  let : CompactSpace (Δ (n+1)) := isCompact_iff_compactSpace.mp (slice_compact _)
  have hn (x : X) : ∃ U, F.allowed U ∧ x ∈ interior U := by
    obtain ⟨U,hU,hu⟩ := F.neighborhoods x (mem_univ x)
    rw [nhdsWithin_univ] at hu
    exact ⟨U,hU,mem_interior_iff_mem_nhds.mpr hu⟩
  choose U hU hu using hn
  have hc : univ ⊆ ⋃ x, φ ⁻¹' interior (U x) :=
    fun u _ => mem_iUnion.mpr ⟨φ u,hu (φ u)⟩
  obtain ⟨δ,hd,hl⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun _ => isOpen_interior.preimage φ.continuous) hc
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (ratio_nonneg n)
    (ratio_lt n)).eventually (gt_mem_nhds hd)] with k hk
  intro p hp
  obtain ⟨i,hi⟩ := hl (affine p (vertex n)) (mem_univ _)
  refine ⟨U i,hU i,?_⟩
  rintro _ ⟨u,rfl⟩
  exact interior_subset (hi ((hp u _).trans_lt hk))

theorem eventually_narrow (F : Cover X) (x : T X r n) :
    ∀ᶠ k : ℕ in atTop, (sd R D n)^[k] x ∈ narrow F r n := by
  have hs : ∀ᶠ k : ℕ in atTop, ∀ w ∈ x.support, ∀ p : Param (n+1) (n+1),
      (∀ u v : Δ (n+1), dist (affine p u) (affine p v) ≤ ratio n ^ k) →
        ∃ U, F.allowed U ∧ range (w.2.comp (affine p)) ⊆ U :=
    (eventually_all_finset _).mpr fun w _ => eventually_member F w.2
  filter_upwards [hs] with k hk
  intro z hz
  obtain ⟨w,hw,p,he,hp⟩ := spread R D x k hz
  rw [he]
  apply hk w hw p
  intro u v
  change dist (p.val u.val) (p.val v.val) ≤ _
  simpa using (hp _ _ _ (Couple.base u.property v.property)).dist_le

end
end WildKnot.Singular.PathModel
