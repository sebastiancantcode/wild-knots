module

public import WildKnot.PathAvoidSlices

@[expose] public section

/-!
# Local nonseparation by a wild circle

In a convex open set use one of two pencils of parallel planes through
the given pair of points. Preconnectedness then propagates the result
to every connected open subset of three-space.
-/

namespace WildKnot.PathAvoid
open Set Topology TopologicalSpace TauCeti Metric
noncomputable section

variable {K : Circle → ℂ × ℝ} {S : Set (ℂ × ℝ)} {a b : ℂ × ℝ}

private def vertical (t : ℝ) (p : ℂ) : ℂ × ℝ :=
  (t + p.re * Complex.I,p.im)

private def back (p : ℂ × ℝ) := (p.1.im : ℂ) + p.2 * Complex.I

private theorem vertical_closed (t : ℝ) : IsClosedEmbedding (vertical t) := by
  have h : Function.LeftInverse back (vertical t) := by
    intro p
    apply Complex.ext <;> simp [back,vertical]
  exact h.isClosedEmbedding (by unfold back; fun_prop) (by unfold vertical; fun_prop)

private theorem vertical_convex (hc : Convex ℝ S) (t : ℝ) :
    Convex ℝ (vertical t ⁻¹' S) := by
  intro x hx y hy u v hu hv he
  change vertical t (u • x + v • y) ∈ S
  have eq : vertical t (u • x + v • y) = u • vertical t x + v • vertical t y := by
    apply Prod.ext <;> try apply Complex.ext
    all_goals simp [vertical]
    linear_combination -t * he
  rw [eq]
  exact hc hx hy hu hv he

private def sloped (m t : ℝ) (p : ℂ) : ℂ × ℝ := (p,t + m * p.re)

private theorem sloped_closed (m t : ℝ) : IsClosedEmbedding (sloped m t) :=
  (show Function.LeftInverse Prod.fst (sloped m t) from fun _ => rfl).isClosedEmbedding
    continuous_fst (by unfold sloped; fun_prop)

private theorem sloped_convex (hc : Convex ℝ S) (m t : ℝ) :
    Convex ℝ (sloped m t ⁻¹' S) := by
  intro x hx y hy u v hu hv he
  change sloped m t (u • x + v • y) ∈ S
  have eq : sloped m t (u • x + v • y) = u • sloped m t x + v • sloped m t y := by
    refine Prod.ext rfl ?_
    simp [sloped]
    linear_combination -t * he
  rw [eq]
  exact hc hx hy hu hv he

theorem convex_join (hK : IsEmbedding K) (ho : IsOpen S) (hc : Convex ℝ S)
    (ha : a ∈ S \ range K) (hb : b ∈ S \ range K) : JoinedIn (S \ range K) a b := by
  by_cases h : a.1.re = b.1.re
  · refine parallel_join hK ho ha hb (fun x => x.1.re) (by fun_prop) vertical vertical_closed
      (by intro z; unfold vertical; fun_prop) (by simp [vertical])
      (vertical_convex hc) a.1.re (back a) (back b) ?_ ?_
    · ext <;> simp [vertical,back]
    · ext <;> simp [vertical,back,h]
  · let m := (a.2 - b.2) / (a.1.re - b.1.re)
    refine parallel_join hK ho ha hb (fun x => x.2 - m * x.1.re) (by fun_prop)
      (sloped m) (sloped_closed m) (by intro z; unfold sloped; fun_prop)
      (by simp [sloped]) (sloped_convex hc m)
      (a.2 - m * a.1.re) a.1 b.1 (by simp [sloped]) ?_
    refine Prod.ext rfl ?_
    change a.2 - m * a.1.re + m * b.1.re = b.2
    have he : m * (a.1.re - b.1.re) = a.2 - b.2 := div_mul_cancel₀ _ (sub_ne_zero.mpr h)
    linear_combination -he

theorem empty_interior (hK : IsEmbedding K) : interior (range K) = ∅ := by
  have hJ : IsJordanCurve (range K) := isJordanCurve_iff.mpr ⟨hK.toHomeomorph.symm⟩
  apply hJ.interior_eq_empty
  rw [← Module.finrank_eq_rank,Module.finrank_prod,Complex.finrank_real_complex]
  norm_num

theorem nonempty_delete (hK : IsEmbedding K) (ho : IsOpen S) (hne : S.Nonempty) :
    (S \ range K).Nonempty := by
  by_contra hn
  have hsub : S ⊆ range K := fun x hx => by_contra fun h => hn ⟨x,hx,h⟩
  have h := hne.mono (interior_maximal hsub ho)
  rw [empty_interior hK] at h
  exact h.ne_empty rfl

theorem joined_delete (hK : IsEmbedding K) (ho : IsOpen S) (hc : IsPreconnected S)
    (ha : a ∈ S \ range K) (hb : b ∈ S \ range K) : JoinedIn (S \ range K) a b := by
  let D := pathComponentIn (S \ range K) a
  have aux {x} (hx : x ∈ S) (hd : x ∈ closure D) :
      ∃ r > 0, ball x r \ range K ⊆ D := by
    obtain ⟨r,hr,hrS⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
    obtain ⟨y,hxy,hy⟩ := _root_.mem_closure_iff.mp hd _ isOpen_ball (mem_ball_self hr)
    have hqy : JoinedIn (S \ range K) a y := hy
    refine ⟨r,hr,fun z hz => ?_⟩
    have hy' : y ∈ ball x r \ range K := ⟨hxy,hqy.target_mem.2⟩
    exact hqy.trans ((convex_join hK isOpen_ball (convex_ball x r) hy' hz).mono
      (fun _ h => ⟨hrS h.1,h.2⟩))
  have nofr : Disjoint S (frontier (closure D)) := by
    apply disjoint_left.mpr
    intro x hx hf
    have hD : x ∈ closure D := by simpa only [closure_closure] using hf.1
    obtain ⟨r,hr,sub⟩ := aux hx hD
    apply hf.2
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset (ball_mem_nhds x hr)
    intro y hy
    apply _root_.mem_closure_iff.mpr
    intro U hu hyU
    obtain ⟨z,⟨hzU,hzB⟩,hzK⟩ := nonempty_delete hK (hu.inter isOpen_ball) ⟨y,hyU,hy⟩
    exact ⟨z,hzU,sub ⟨hzB,hzK⟩⟩
  have hD : S ⊆ closure D := hc.subset_of_disjoint_frontier nofr
    ⟨a,ha.1,subset_closure (mem_pathComponentIn_self ha)⟩
  obtain ⟨_,hr,sub⟩ := aux hb.1 (hD hb.1)
  exact sub ⟨mem_ball_self hr,hb.2⟩

theorem pathConnected_delete (hK : IsEmbedding K) (ho : IsOpen S) (hc : IsConnected S) :
    IsPathConnected (S \ range K) :=
  isPathConnected_iff.mpr ⟨nonempty_delete hK ho hc.nonempty,
    fun _ hx _ hy => joined_delete hK ho hc.isPreconnected hx hy⟩

theorem connected_delete (hK : IsEmbedding K) (ho : IsOpen S) (hc : IsConnected S) :
    IsConnected (S \ range K) :=
  (pathConnected_delete hK ho hc).isConnected

end
end WildKnot.PathAvoid
