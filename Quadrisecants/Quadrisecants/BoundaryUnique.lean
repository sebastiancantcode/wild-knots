import Quadrisecants.JordanSide
import Quadrisecants.LoopSplit
import Quadrisecants.ChordHalf

/-!
# Boundary uniqueness at a non-cut point

Two boundary lifts of a point give a chord whose image is a simple
closed curve. A side missing the obstacle forces a whole open part
of the boundary circle to map constantly to that point.
-/

namespace Quadrisecants.Jordan

open Set Metric

variable {S : Type*} [TopologicalSpace S] {P : Set S}
  {φ : ℂ → S} {x y : ℂ}

omit [TopologicalSpace S] in
theorem chord_inter (hx : x ∈ sphere 0 1) (hy : y ∈ sphere 0 1) (hne : x ≠ y)
    (he : φ x = φ y) (hd : Disjoint (φ '' ball 0 1) P) :
    φ '' segment ℝ x y ∩ P ⊆ {φ x} := by
  rw [segment_eq_image_lineMap]
  rintro z ⟨⟨_,⟨t,ht,rfl⟩,rfl⟩,hz⟩
  rcases ht.1.eq_or_lt with h|h
  · simp [← h]
  rcases ht.2.eq_or_lt with h'|h'
  · simp [h',he]
  have hi := openSegment_subset_ball_of_ne (sphere_subset_closedBall hx)
    (sphere_subset_closedBall hy) hne
    (lineMap_mem_openSegment ℝ x y ⟨h,h'⟩)
  exact (disjoint_left.mp hd (mem_image_of_mem _ hi) hz).elim

theorem boundary_collapse (hc : ContinuousOn φ (closedBall 0 1)) (hi : InjOn φ (ball 0 1))
    (hb : MapsTo φ (sphere 0 1) P) (hd : Disjoint (φ '' ball 0 1) P)
    (hx : x ∈ sphere 0 1) (hy : y ∈ sphere 0 1) (hne : x ≠ y) (he : φ x = φ y)
    {D : Set S} (hside : Side D (φ '' segment ℝ x y)) (hclear : Disjoint D P)
    (hit : ((φ '' ball 0 1) ∩ D).Nonempty) :
    ∃ W : Set ℂ, IsOpen W ∧ (W ∩ sphere 0 1).Nonempty ∧ φ '' (W ∩ sphere 0 1) ⊆ {φ x} := by
  obtain ⟨_,⟨t,ht,rfl⟩,hD⟩ := hit
  have nt : t ∉ segment ℝ x y := fun h => hside.outside hD (mem_image_of_mem _ h)
  obtain ⟨L,hL,conn,sub,W,hw,hn,bound⟩ := chord_half hx hy hne ⟨ht,nt⟩
  have sb : L ⊆ ball 0 1 := sub.trans sdiff_subset
  have sc : L ⊆ closedBall 0 1 := sb.trans ball_subset_closedBall
  have off : φ '' L ⊆ (φ '' segment ℝ x y)ᶜ := by
    rintro _ ⟨z,hz,rfl⟩ ⟨s,hs,eq⟩
    have hx' := sphere_subset_closedBall hx
    have hy' := sphere_subset_closedBall hy
    have hs' := (convex_closedBall _ _).segment_subset hx' hy' hs
    have hsb : s ∈ ball 0 1 := by
      by_contra h
      have hm : s ∈ sphere 0 1 := mem_sphere.mpr
        (le_antisymm (mem_closedBall.mp hs') (not_lt.mp (mt mem_ball.mpr h)))
      exact disjoint_left.mp hd ⟨z,sb hz,eq.symm⟩ (hb hm)
    exact (sub hz).2 (hi hsb (sb hz) eq ▸ hs)
  have inc := hside.contain (conn.image φ (hc.mono sc)) off ⟨_,⟨t,hL,rfl⟩,hD⟩
  have cl := (hc.mono (closure_minimal sc isClosed_closedBall)).image_closure
  refine ⟨W,hw,hn,?_⟩
  rintro _ ⟨s,hs,rfl⟩
  have hcl := closure_mono inc (cl (mem_image_of_mem φ (bound hs)))
  have hP := hb hs.2
  exact chord_inter hx hy hne he hd
    ⟨(hside.front hcl).resolve_left (fun h => disjoint_left.mp hclear h hP),hP⟩

/-- The same exclusion applies if some set missing the chord image
reconnects the two pieces of a cut obstacle. -/
theorem joined_fiber [CompactSpace S] [T2Space S]
    (charts : ∀ o : S, Nonempty (({o}ᶜ : Set S) ≃ₜ ℂ))
    (hc : ContinuousOn φ (closedBall 0 1)) (hi : InjOn φ (ball 0 1))
    (ho : IsOpen (φ '' ball 0 1))
    (hb : MapsTo φ (sphere 0 1) P) (hd : Disjoint (φ '' ball 0 1) P)
    (hl : ∀ W : Set ℂ, IsOpen W → (W ∩ sphere 0 1).Nonempty →
      (φ '' (W ∩ sphere 0 1)).Nontrivial)
    (cx : x ∈ sphere 0 1) (cy : y ∈ sphere 0 1)
    (eq : φ x = φ y) {L : Set S} (off : Disjoint L (φ '' segment ℝ x y))
    (hn : IsPreconnected ((P \ {φ x}) ∪ L)) : x = y := by
  by_contra ne
  obtain ⟨m,p,q,ip,iq,meet,cov,hm⟩ := loop_split hc hi cx cy ne eq
    (fun h => disjoint_left.mp hd h (hb cx))
  have hdiff : P \ (range p ∪ range q) = P \ {φ x} := by
    rw [cov]
    refine Subset.antisymm (sdiff_subset_sdiff_right (singleton_subset_iff.mpr
      (mem_image_of_mem _ (left_mem_segment ℝ x y)))) ?_
    exact fun _ h => ⟨h.1,fun e => h.2 (chord_inter cx cy ne eq hd ⟨e,h.1⟩)⟩
  have all : IsPreconnected ((P ∪ L) \ (range p ∪ range q)) := by
    have e : L \ φ '' segment ℝ x y = L :=
      Subset.antisymm sdiff_subset (fun _ h => ⟨h,disjoint_left.mp off h⟩)
    rw [union_sdiff_distrib,hdiff,cov,e]
    exact hn
  obtain ⟨D,hs,hdis⟩ := free_side charts p q ip iq meet all
  have hit := mem_closure_iff.mp (hs.approached (.inl p.target_mem_range)) _ ho hm
  rw [cov] at hs
  obtain ⟨W,hw,hne,sub⟩ := boundary_collapse hc hi hb hd cx cy ne eq hs (hdis.mono_right subset_union_left) hit
  obtain ⟨s,hs',t,ht,ne'⟩ := hl W hw hne
  exact ne' (subsingleton_singleton (sub hs') (sub ht))

/-- A disk map with no constant boundary interval has a unique preimage
over each non-cut point of the obstacle in its boundary. -/
theorem single_fiber [CompactSpace S] [T2Space S]
    (charts : ∀ o : S, Nonempty (({o}ᶜ : Set S) ≃ₜ ℂ))
    (hc : ContinuousOn φ (closedBall 0 1)) (hi : InjOn φ (ball 0 1))
    (ho : IsOpen (φ '' ball 0 1))
    (hb : MapsTo φ (sphere 0 1) P) (hd : Disjoint (φ '' ball 0 1) P)
    (hl : ∀ W : Set ℂ, IsOpen W → (W ∩ sphere 0 1).Nonempty →
      (φ '' (W ∩ sphere 0 1)).Nontrivial)
    {z : S} (hz : z ∈ P) (hn : IsPreconnected (P \ {z})) :
    (closedBall 0 1 ∩ φ ⁻¹' {z}).Subsingleton := by
  have edge (t) (ht : t ∈ closedBall 0 1) (he : φ t = z) : t ∈ sphere 0 1 := by
    have h : t ∉ ball 0 1 := fun h => disjoint_left.mp hd ⟨t,h,he⟩ hz
    exact mem_sphere.mpr (le_antisymm (mem_closedBall.mp ht) (not_lt.mp (mt mem_ball.mpr h)))
  rintro x ⟨hx,ex⟩ y ⟨hy,ey⟩
  change φ x = z at ex
  change φ y = z at ey
  have cx := edge x hx ex
  have cy := edge y hy ey
  have eq := ex.trans ey.symm
  exact joined_fiber charts hc hi ho hb hd hl cx cy eq (L := ∅) (disjoint_left.mpr fun _ h => h.elim)
    (by rwa [union_empty,ex])

end Quadrisecants.Jordan
