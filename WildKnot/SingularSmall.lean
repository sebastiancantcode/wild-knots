module

public import WildKnot.SingularMesh

@[expose] public section

/-!
# Eventual smallness for open covers

Every simplex occurring with nonzero coefficient after k subdivisions comes
from one original simplex by a parameter map of diameter at most (n/(n+1))^k.
The Lebesgue number is chosen on the standard simplex, separately for each
member of the finite support.
-/

open Set Filter Topology

namespace WildKnot.Singular
noncomputable section

variable {m n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem subdivide_support {x : Chain E n} {τ : Simplex E n}
    (h : τ ∈ (subdivide n x).support) :
    ∃ σ ∈ x.support, ∃ p ∈ (Affine.sd n).support, σ.param p = τ := by
  classical
  rw [subdivide,op,Finsupp.linearCombination_apply] at h
  obtain ⟨σ,hσ,hτ⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum h)
  have h' : τ ∈ (realize σ n (Affine.sd n)).support := Finsupp.support_smul hτ
  rw [realize,Finsupp.lmapDomain_apply] at h'
  exact ⟨σ,hσ,Finset.mem_image.mp (Finsupp.mapDomain_support h')⟩

theorem spread (x : Chain E (n+1)) (k : ℕ) {τ : Simplex E (n+1)}
    (h : τ ∈ ((subdivide (n+1))^[k] x).support) :
    ∃ σ ∈ x.support, ∃ p : Param (n+1) (n+1), σ.param p = τ ∧
      ∀ u v a, Couple u v a → Couple (p.val u) (p.val v) (ratio n ^ k * a) := by
  induction k generalizing τ with
  | zero =>
    refine ⟨τ,h,Param.identity _,rfl,?_⟩
    intro u v a huv
    simpa [Param.identity] using huv
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at h
    obtain ⟨σ,hσ,p,hp,rfl⟩ := subdivide_support h
    obtain ⟨ρ,hρ,q,rfl,hq⟩ := ih hσ
    refine ⟨ρ,hρ,q.comp p,rfl,fun u v a huv => ?_⟩
    rw [pow_succ,mul_assoc]
    exact hq _ _ _ (contract hp huv)

theorem mesh (x : Chain E (n+1)) (k : ℕ) {τ : Simplex E (n+1)}
    (h : τ ∈ ((subdivide (n+1))^[k] x).support) :
    ∃ σ ∈ x.support, ∃ p : Param (n+1) (n+1), σ.param p = τ ∧
      ∀ u v, mass u = 1 → mass v = 1 → dist (p.val u) (p.val v) ≤ ratio n ^ k := by
  obtain ⟨σ,hσ,p,rfl,hp⟩ := spread x k h
  refine ⟨σ,hσ,p,rfl,fun u v hu hv => ?_⟩
  simpa using (hp _ _ _ (Couple.base hu hv)).dist_le

def slice (n : ℕ) : Set (Orthant n) := {u | mass u = 1}

theorem slice_compact (n : ℕ) : IsCompact (slice n) := by
  apply (isCompact_Icc (a := (0 : Orthant n)) (b := 1)).of_isClosed_subset
  · exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  · intro u hu
    have hs : mass u = 1 := hu
    refine ⟨fun _ => bot_le, fun i => ?_⟩
    exact (Finset.single_le_sum (f := u) (fun _ _ => bot_le) (Finset.mem_univ i)).trans hs.le

variable {X : Type*} [TopologicalSpace X] {e : X ↪ E} {ι : Type*}

/-- A bound in parameter space, independent of the particular reparametrization. -/
theorem eventually_within (he : IsEmbedding e) (U : ι → Set X) (hu : ∀ i, IsOpen (U i))
    (σ : Simplex E (n+1)) (hσ : σ.Within (e '' ⋃ i, U i)) :
    ∀ᶠ k : ℕ in atTop, ∀ p : Param (n+1) (n+1),
      (∀ u v, mass u = 1 → mass v = 1 → dist (p.val u) (p.val v) ≤ ratio n ^ k) →
        ∃ i, (σ.param p).Within (e '' U i) := by
  choose V hv hv' using fun i => he.isInducing.isOpen_iff.mp (hu i)
  have sub : slice (n+1) ⊆ ⋃ i, σ.val ⁻¹' V i := by
    intro u hu
    obtain ⟨x,hx,heq⟩ := hσ u hu
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    rw [← hv' i] at hi
    exact Set.mem_iUnion.mpr ⟨i,show σ.val u ∈ V i by rw [← heq]; exact hi⟩
  obtain ⟨δ,hd,hl⟩ := lebesgue_number_lemma_of_metric (slice_compact _)
    (fun i => (hv i).preimage σ.cont) sub
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (ratio_nonneg n)
    (ratio_lt n)).eventually (gt_mem_nhds hd)] with k hk
  intro p hp
  let c := Param.center n
  have hc : mass c = 1 := Param.center_sum _
  obtain ⟨i,hi⟩ := hl (p.val c) ((p.mass c).trans hc)
  refine ⟨i,fun u hu => ?_⟩
  have hz : σ.val (p.val u) ∈ V i := hi ((hp u c hu hc).trans_lt hk)
  obtain ⟨x,_,hx⟩ := hσ _ ((p.mass u).trans hu)
  refine ⟨x,?_,hx⟩
  rw [← hv' i, Set.mem_preimage,hx]
  exact hz

theorem eventually_small (he : IsEmbedding e) (U : ι → Set X) (hu : ∀ i, IsOpen (U i))
    (x : Chain E (n+1)) (hx : x ∈ onSet (n+1) (e '' ⋃ i, U i)) :
    ∀ᶠ k : ℕ in atTop, ∀ τ ∈ ((subdivide (n+1))^[k] x).support,
      ∃ i, τ.Within (e '' U i) := by
  have hs : ∀ᶠ k : ℕ in atTop, ∀ σ ∈ x.support, ∀ p : Param (n+1) (n+1),
      (∀ u v, mass u = 1 → mass v = 1 → dist (p.val u) (p.val v) ≤ ratio n ^ k) →
        ∃ i, (σ.param p).Within (e '' U i) :=
    (eventually_all_finset _).mpr fun σ h => eventually_within he U hu σ (hx σ h)
  filter_upwards [hs] with k hk
  intro τ h
  obtain ⟨σ,hσ,p,rfl,hp⟩ := mesh x k h
  exact hk σ hσ p hp

omit [TopologicalSpace X] in
theorem small_of_members {V W : Set X} {x : Chain E n}
    (h : ∀ σ ∈ x.support, σ.Within (e '' V) ∨ σ.Within (e '' W)) :
    x ∈ (model e).small n V W := by
  have he : x = ∑ σ ∈ x.support, x σ • gen σ := by
    simpa only [gen,Finsupp.smul_single_one,Finsupp.sum] using x.sum_single.symm
  rw [he]
  apply AddSubgroup.sum_mem
  intro σ hσ
  rcases h σ hσ with hV | hW
  · exact AddSubgroup.mem_sup_left ((onSet _ _).smul_mem _ (gen_mem hV))
  · exact AddSubgroup.mem_sup_right ((onSet _ _).smul_mem _ (gen_mem hW))

/-- A genuine subdivision with the smallness property used in the cut lemma. -/
def subdivision (he : IsEmbedding e) : (model e).Subdivision where
  subdivide n := (subdivide n).toAddMonoidHom
  H n := (H n).toAddMonoidHom
  homotopy _ _ := homotopy _
  support _ _ _ hx := op_mem _ hx
  shrink := by
    intro n V W hv hw x hx
    cases n with
    | zero =>
      refine ⟨0,small_of_members ?_⟩
      intro σ _
      left
      intro u hu
      simp at hu
    | succ n =>
      let U (i : Bool) := if i then V else W
      have ho : ∀ i, IsOpen (U i) := by rintro (_ | _); exact hw; exact hv
      have hU : ⋃ i, U i = V ∪ W := by
        ext x
        rw [Set.mem_iUnion]
        constructor
        · rintro ⟨_ | _,h⟩
          · exact Or.inr h
          · exact Or.inl h
        · rintro (h | h)
          · exact ⟨true,h⟩
          · exact ⟨false,h⟩
      rw [← hU] at hx
      obtain ⟨k,hk⟩ := (eventually_small he U ho x hx).exists
      refine ⟨k,small_of_members ?_⟩
      intro τ hτ
      obtain ⟨i,hi⟩ := hk τ hτ
      cases i
      · exact Or.inr hi
      · exact Or.inl hi

theorem diskIncl_embedding : IsEmbedding diskIncl :=
  IsEmbedding.id.prodMap IsEmbedding.subtypeVal

def diskSubdivision : (model diskIncl).Subdivision := subdivision diskIncl_embedding

end
end WildKnot.Singular
