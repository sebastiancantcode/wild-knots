import Quadrisecants.EndCollarBall

/-!
# The parameter interval cut out by one chart ball

Each side of the marked point must cross the rim. These two crossings
exhaust its two poles. Connectedness then places the middle interval
inside the open ball and both tails outside the closed ball.
-/

namespace Quadrisecants.EndCollar.CutBall
open Set Metric
noncomputable section

variable {Y : Type*} [MetricSpace Y] {K : Set Y} {f : ℝ → Y} {a b p : ℝ}

theorem closure_hole (B : CutBall K) : closure B.hole = B.solid := by
  refine Subset.antisymm (closure_minimal B.hole_subset B.compact.isClosed) ?_
  have hc := B.e.continuousOn.mono B.src
  unfold solid
  rw [← closure_ball (0 : ℂ × ℝ) B.pos.ne'] at hc ⊢
  exact hc.image_closure

theorem two_poles (B : CutBall K) {x y z : Y} (hx : x ∈ B.rim ∩ K)
    (hy : y ∈ B.rim ∩ K) (hz : z ∈ B.rim ∩ K) (ne : x ≠ y) : z = x ∨ z = y := by
  obtain ⟨s,hs,rfl⟩ := B.pole hx.1 hx.2
  obtain ⟨t,ht,rfl⟩ := B.pole hy.1 hy.2
  obtain ⟨u,hu,rfl⟩ := B.pole hz.1 hz.2
  rcases abs_eq_abs.mp (hu.trans hs.symm) with eq | eq
  · exact Or.inl (by rw [eq])
  rcases abs_eq_abs.mp (hu.trans ht.symm) with eq' | eq'
  · exact Or.inr (by rw [eq'])
  exact (ne (by rw [neg_inj.mp (eq.symm.trans eq')])).elim

private theorem crossing (B : CutBall K) (hf : ContinuousOn f (Icc a b))
    {T : Set ℝ} (sub : T ⊆ Icc a b) (pc : IsPreconnected T)
    {u v : ℝ} (hu : u ∈ T) (hv : v ∈ T) (inside : f u ∈ B.solid)
    (outside : f v ∉ B.hole) : ∃ t ∈ T, f t ∈ B.rim := by
  have cov : f '' T ⊆ B.solid ∪ B.holeᶜ := by
    intro y _
    exact (em (y ∈ B.hole)).imp (fun h => B.hole_subset h) (fun h => h)
  obtain ⟨_,⟨t,ht,rfl⟩,hit⟩ := isPreconnected_closed_iff.mp
    (pc.image f (hf.mono sub)) B.solid B.holeᶜ B.compact.isClosed B.isOpen.isClosed_compl
    cov ⟨_,mem_image_of_mem _ hu,inside⟩ ⟨_,mem_image_of_mem _ hv,outside⟩
  exact ⟨t,ht,by rw [B.rim_eq]; exact hit⟩

theorem diameter (B : CutBall (f '' Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hi : InjOn f (Icc a b)) (hp : p ∈ Ioo a b) (he : B.center = f p)
    (ha : f a ∉ B.solid) (hb : f b ∉ B.solid) :
    ∃ c d, a < c ∧ c < p ∧ p < d ∧ d < b ∧
      B.solid ∩ f '' Icc a b = f '' Icc c d ∧ B.hole ∩ f '' Icc a b = f '' Ioo c d := by
  have center : f p ∈ B.hole := he ▸ B.center_mem
  have l : Icc a p ⊆ Icc a b := Icc_subset_Icc_right hp.2.le
  have r : Icc p b ⊆ Icc a b := Icc_subset_Icc_left hp.1.le
  obtain ⟨c,hc,rc⟩ := B.crossing hf l isPreconnected_Icc (right_mem_Icc.mpr hp.1.le)
    (left_mem_Icc.mpr hp.1.le) (B.hole_subset center) (fun h => ha (B.hole_subset h))
  obtain ⟨d,hd,rd⟩ := B.crossing hf r isPreconnected_Icc (left_mem_Icc.mpr hp.2.le)
    (right_mem_Icc.mpr hp.2.le) (B.hole_subset center) (fun h => hb (B.hole_subset h))
  have ac := hc.1.lt_of_ne (fun h => ha (h.symm ▸ B.rim_subset rc))
  have db := hd.2.lt_of_ne (fun h => hb (h ▸ B.rim_subset rd))
  have nc : f c ∉ B.hole := (B.rim_eq.subset rc).2
  have nd : f d ∉ B.hole := (B.rim_eq.subset rd).2
  have cp := hc.2.lt_of_ne (fun h => nc (h.symm ▸ center))
  have pd := hd.1.lt_of_ne (fun h => nd (h ▸ center))
  have cd := cp.trans pd
  have mid : Icc c d ⊆ Icc a b := Icc_subset_Icc ac.le db.le
  have poles {t : ℝ} (ht : t ∈ Icc a b) (h : f t ∈ B.rim) : t = c ∨ t = d := by
    have ne : f c ≠ f d := fun h => cd.ne (hi (l hc) (r hd) h)
    exact (B.two_poles ⟨rc,mem_image_of_mem _ (l hc)⟩ ⟨rd,mem_image_of_mem _ (r hd)⟩
      ⟨h,mem_image_of_mem _ ht⟩ ne).imp (hi ht (l hc)) (hi ht (r hd))
  have cut {t : ℝ} (ht : t ∈ Icc a b) (h : f t ∈ B.solid) : t ∈ Icc c d := by
    constructor
    · by_contra! lt
      have sub : Ico a c ⊆ Icc a b := fun _ h => ⟨h.1,(h.2.trans cp).le.trans hp.2.le⟩
      obtain ⟨u,hu,ru⟩ := B.crossing hf sub isPreconnected_Ico
        (show t ∈ Ico a c from ⟨ht.1,lt⟩) (left_mem_Ico.mpr ac) h
        (fun k => ha (B.hole_subset k))
      exact (poles (sub hu) ru).elim hu.2.ne (hu.2.trans cd).ne
    · by_contra! lt
      have sub : Ioc d b ⊆ Icc a b := fun _ h => ⟨(hp.1.trans pd).le.trans h.1.le,h.2⟩
      obtain ⟨u,hu,ru⟩ := B.crossing hf sub isPreconnected_Ioc
        (show t ∈ Ioc d b from ⟨lt,ht.2⟩) (right_mem_Ioc.mpr db) h
        (fun k => hb (B.hole_subset k))
      exact (poles (sub hu) ru).elim (cd.trans hu.1).ne' hu.1.ne'
  have open_mid {t : ℝ} (ht : t ∈ Ioo c d) : f t ∈ B.hole := by
    by_contra miss
    have sub : Ioo c d ⊆ Icc a b := Ioo_subset_Icc_self.trans mid
    obtain ⟨u,hu,ru⟩ := B.crossing hf sub isPreconnected_Ioo
      (show p ∈ Ioo c d from ⟨cp,pd⟩) ht (B.hole_subset center) miss
    exact (poles (sub hu) ru).elim hu.1.ne' hu.2.ne
  refine ⟨c,d,ac,cp,pd,db,Subset.antisymm ?_ ?_,Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨h,t,ht,rfl⟩
    exact mem_image_of_mem _ (cut ht h)
  · rintro _ ⟨t,ht,rfl⟩
    refine ⟨?_, mem_image_of_mem _ (mid ht)⟩
    rcases ht.1.eq_or_lt with e | h
    · exact e ▸ B.rim_subset rc
    rcases ht.2.eq_or_lt with e | k
    · exact e.symm ▸ B.rim_subset rd
    exact B.hole_subset (open_mid ⟨h,k⟩)
  · rintro _ ⟨h,t,ht,rfl⟩
    have hit := cut ht (B.hole_subset h)
    exact mem_image_of_mem _ (show t ∈ Ioo c d from
      ⟨hit.1.lt_of_ne (fun e => nc (e.symm ▸ h)),hit.2.lt_of_ne (fun e => nd (e ▸ h))⟩)
  · rintro _ ⟨t,ht,rfl⟩
    exact ⟨open_mid ht,mem_image_of_mem _ (mid (Ioo_subset_Icc_self ht))⟩

end
end Quadrisecants.EndCollar.CutBall
