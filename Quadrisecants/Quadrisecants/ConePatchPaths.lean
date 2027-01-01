import Quadrisecants.ConePatchSphere
import Quadrisecants.ArcTails

/-!
An embedded compact set of real parameters cannot disconnect an open
connected subset of Euclidean three-space. Nearby points can be joined
on the sphere for which they form a diameter. Density then lets us glue
these local paths without assuming any local regularity of the embedding.
-/
namespace Quadrisecants.Family
open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {T : Set ℝ} {k : ℝ → E} {O : Set E}

private theorem near_avoid (hd : Module.finrank ℝ E = 3) (hT : IsCompact T)
    (hc : ContinuousOn k T) (hi : InjOn k T) {z x y : E} {r : ℝ}
    (sub : ball z r ⊆ O) (hx : x ∈ O \ k '' T) (hy : y ∈ O \ k '' T)
    (hxd : dist x z < r / 3) (hyd : dist y z < r / 3) :
    JoinedIn (O \ k '' T) x y := by
  by_cases h : x = y
  · subst y
    exact JoinedIn.refl hx
  let m := midpoint ℝ x y
  let d := dist x y / 2
  have pos : 0 < d := half_pos (dist_pos.mpr h)
  have dx : dist x m = d := by
    unfold m d
    rw [dist_left_midpoint, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), inv_mul_eq_div]
  have dy : dist y m = d := (dist_left_midpoint_eq_dist_right_midpoint x y).symm.trans dx
  have hs : sphere m d ⊆ O := by
    intro a ha
    apply sub
    rw [mem_ball]
    have hxy := dist_triangle x z y
    rw [dist_comm z y] at hxy
    have dam := mem_sphere.mp ha
    have dax := dist_triangle a m x
    rw [dist_comm m x, dx] at dax
    have hd' : d = dist x y / 2 := rfl
    linarith only [dam,dax,dist_triangle a x z,hd',hxy,hxd,hyd]
  exact ((sphere_avoid hd hT hc hi m pos).joinedIn x ⟨mem_sphere.mpr dx,hx.2⟩
    y ⟨mem_sphere.mpr dy,hy.2⟩).mono (fun _ ha => ⟨hs ha.1,ha.2⟩)

theorem path_connected_sdiff (hd : Module.finrank ℝ E = 3) (hT : IsCompact T)
    (hc : ContinuousOn k T) (hi : InjOn k T) (op : IsOpen O)
    (cv : IsPreconnected O) (ne : O.Nonempty) : IsPathConnected (O \ k '' T) := by
  let S := O \ k '' T
  have dense : O ⊆ closure S := by
    intro z hz
    obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp op z hz
    apply Metric.mem_closure_iff.mpr
    intro ε he
    obtain ⟨d,hd',hd''⟩ := exists_between (lt_min hr he)
    obtain ⟨x,hx,hk⟩ := sphere_missing hd hT hc hi z hd'
    have dx := mem_sphere.mp hx
    exact ⟨x,⟨sub (mem_ball.mpr (dx.trans_lt (lt_min_iff.mp hd'').1)),hk⟩,
      (dist_comm z x).trans_lt (dx.trans_lt (lt_min_iff.mp hd'').2)⟩
  obtain ⟨z,hz⟩ := ne
  obtain ⟨x,hx,_⟩ := Metric.mem_closure_iff.mp (dense hz) 1 zero_lt_one
  refine ⟨x,hx,?_⟩
  intro y hy
  let A := pathComponentIn S x
  let B := S \ A
  by_contra h
  have cover : O ⊆ closure A ∪ closure B := by
    rw [← closure_union]
    refine dense.trans (closure_mono ?_)
    intro a ha
    by_cases H : a ∈ A
    · exact Or.inl H
    · exact Or.inr ⟨ha,H⟩
  obtain ⟨p,hp,ha,hb⟩ := isPreconnected_closed_iff.mp cv _ _
    isClosed_closure isClosed_closure cover ⟨x,hx.1,subset_closure (mem_pathComponentIn_self hx)⟩
    ⟨y,hy.1,subset_closure ⟨hy,h⟩⟩
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp op p hp
  have pos : 0 < r / 3 := by positivity
  obtain ⟨a,ja,da⟩ := Metric.mem_closure_iff.mp ha _ pos
  obtain ⟨b,⟨bs,nb⟩,db⟩ := Metric.mem_closure_iff.mp hb _ pos
  rw [dist_comm] at da db
  exact nb ((show JoinedIn S x a from ja).trans
    (near_avoid hd hT hc hi sub (pathComponentIn_subset ja) bs da db))

theorem ParamArc.path_connected {K : Set E} (A : ParamArc K) (hd : Module.finrank ℝ E = 3)
    (op : IsOpen O) (cv : IsPreconnected O) (ne : O.Nonempty) : IsPathConnected (O \ K) := by
  rw [← A.image]
  exact path_connected_sdiff hd isCompact_Icc A.cont A.inj op cv ne

end Quadrisecants.Family
