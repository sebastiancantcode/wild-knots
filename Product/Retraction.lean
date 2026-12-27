module

public import Product.Region

@[expose] public section
variable {WZ : Type} [NormedAddCommGroup WZ] [NormedSpace ℝ WZ]
set_option linter.unusedSectionVars false

/-!
# Pulling a filling in the thickened pair back to the lifted track

Clamp the two time collars to the ends. During this homotopy the clipped
time stays fixed. The height correction is the short angular difference,
extended continuously from the compact union of the chains involved.
-/

namespace WildKnot.ProductTrack
variable {N : Type} [TopologicalSpace N] [CompactSpace N] [T2Space N]
variable [FiniteDimensional ℝ WZ]
open Set Topology unitInterval Singular
noncomputable section

namespace Pull

def clamp (t : ℝ) := max (-1) (min 2 (t + min 0 t + max 0 (t-1)))
def slide (s t : ℝ) := t + s • (clamp t - t)

@[fun_prop] theorem clamp_cont : Continuous clamp := by unfold clamp; fun_prop
@[fun_prop] theorem slide_cont : Continuous (fun u : ℝ × ℝ => slide u.1 u.2) := by
  unfold slide
  fun_prop

theorem clamp_mem (t : ℝ) : clamp t ∈ Icc (-1:ℝ) 2 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem clamp_end {e : Bool} {t : ℝ} (h : collar e t) : clamp t = endpoint e := by
  cases e
  · change t < -1/2 at h
    change clamp t = -1
    rw [clamp,min_eq_right (show t ≤ 0 by linarith),
      max_eq_left (show t - 1 ≤ 0 by linarith)]
    exact max_eq_left (min_le_of_right_le (by linarith))
  · change 3/2 < t at h
    change clamp t = 2
    rw [clamp,min_eq_left (show 0 ≤ t by linarith),
      max_eq_right (show 0 ≤ t - 1 by linarith),
      min_eq_left (show 2 ≤ t + 0 + (t-1) by linarith)]
    norm_num

@[simp] theorem slide_zero (t : ℝ) : slide 0 t = t := by simp [slide]
@[simp] theorem slide_one (t : ℝ) : slide 1 t = clamp t := by simp [slide]

theorem slide_end (s : ℝ) (e : Bool) : slide s (endpoint e) = endpoint e := by
  have h : collar e (endpoint e) := by cases e <;> norm_num [collar,endpoint]
  simp [slide,clamp_end h]

theorem slide_mem {t s : ℝ} (ht : t ∈ Icc (-1:ℝ) 2) (hs : s ∈ Icc (0:ℝ) 1) :
    slide s t ∈ Icc (-1:ℝ) 2 :=
  (convex_Icc _ _).add_smul_sub_mem ht (clamp_mem t) hs

theorem clip_slide {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (t : ℝ) :
    clip (slide s t) = clip t := by
  by_cases ha : t ≤ 0
  · have ha' : clamp t ≤ 0 := by
      rw [clamp,min_eq_right ha,max_eq_left (show t - 1 ≤ 0 by linarith)]
      exact max_le (by norm_num) (min_le_of_right_le (by linarith))
    have h : slide s t ≤ 0 := (convex_Iic (0:ℝ)).add_smul_sub_mem ha ha' hs
    rw [clip,clip,projIcc_of_le_left _ h,projIcc_of_le_left _ ha]
  by_cases hb : 1 ≤ t
  · have hb' : 1 ≤ clamp t := by
      rw [clamp,min_eq_left (show 0 ≤ t by linarith),
        max_eq_right (show 0 ≤ t-1 by linarith)]
      exact le_max_of_le_right (le_min (by norm_num) (by linarith))
    have h : 1 ≤ slide s t := (convex_Ici (1:ℝ)).add_smul_sub_mem hb hb' hs
    rw [clip,clip,projIcc_of_right_le _ h,projIcc_of_right_le _ hb]
  have h : clamp t = t := by
    rw [clamp,min_eq_left (show 0 ≤ t by linarith),max_eq_left (show t-1 ≤ 0 by linarith),
      add_zero,add_zero,min_eq_right (show t ≤ 2 by linarith),
      max_eq_right (show -1 ≤ t by linarith)]
  simp [slide,h]

/-- Compactness of the carrier of a finite singular chain. -/
theorem compact_carrier {n : ℕ} {x : Chain (E WZ) n} {A : Set (E WZ)} (hx : x ∈ onSet n A) :
    ∃ K : Set (E WZ), IsCompact K ∧ K ⊆ A ∧ x ∈ onSet n K := by
  let sets := fun z : Simplex (E WZ) n => z.val '' Singular.slice n
  have hc : IsCompact (⋃ z ∈ (x.support : Set (Simplex (E WZ) n)), sets z) :=
    x.support.finite_toSet.isCompact_biUnion (fun z _ => (slice_compact n).image z.cont)
  refine ⟨_,hc,?_,?_⟩
  · refine iUnion₂_subset fun z hz => ?_
    rintro _ ⟨u,hu,rfl⟩
    exact hx z hz u hu
  · intro z hz u hu
    exact mem_iUnion₂.mpr ⟨z,hz,u,hu,rfl⟩

theorem inter_mem {n : ℕ} {x : Chain (E WZ) n} {A B : Set (E WZ)}
    (ha : x ∈ onSet n A) (hb : x ∈ onSet n B) : x ∈ onSet n (A ∩ B) :=
  fun z hz u hu => ⟨ha z hz u hu,hb z hz u hu⟩

variable {f : C(I,C(N,WZ))} {q : Charts.AngularAxis WZ} {e : Bool} {b η : ℝ}

def correct (q : Charts.AngularAxis WZ) (p : (E WZ)) := Window.diff (q.angle (point p.2) - (p.1 : Angle))

theorem correct_abs {p : (E WZ)} (h : p ∈ region f q b η) : |correct q p| < η := by
  rw [correct,Window.diff_norm,← dist_eq_norm,dist_comm]
  exact h.2.2.2

theorem correct_zero {p : (E WZ)} (h : p ∈ lifted f q) : correct q p = 0 := by
  rw [← abs_eq_zero,correct,Window.diff_norm,h.2,sub_self,norm_zero]

theorem correct_at (hs : η < 1/4) {p : (E WZ)} (h : p ∈ region f q b η) :
    ContinuousAt (correct q) p := by
  have hl : ‖q.angle (point p.2) - (p.1 : Angle)‖ < 1/2 := by
    rw [← Window.diff_norm]
    exact (correct_abs h).trans (by linarith)
  have ha : ContinuousAt (fun u : (E WZ) => q.angle (point u.2)) p :=
    (q.continuousAt h.2.2.1.1).comp_of_eq (point_cont.comp continuous_snd).continuousAt rfl
  have hb : ContinuousAt (fun u : (E WZ) => (u.1 : Angle)) p :=
    ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_fst).continuousAt
  exact (Window.diff_cont hl).comp_of_eq (ha.sub hb) rfl

theorem extend_correct {K : Set (E WZ)} (hs : η < 1/4) (hc : IsCompact K)
    (hk : K ⊆ region f q b η) : ∃ g : C((E WZ),ℝ), ∀ p ∈ K, g p = correct q p := by
  have h : ContinuousOn (correct q) K :=
    fun _ hp => (correct_at hs (hk hp)).continuousWithinAt
  obtain ⟨g,hg⟩ := ContinuousMap.exists_restrict_eq hc.isClosed ⟨_,h.domRestrict⟩
  exact ⟨g,fun p hp => DFunLike.congr_fun hg (⟨p,hp⟩ : K)⟩

theorem lifted_region (hp : 0 < η) :
    upper b ∩ lifted f q ⊆ region f q b η := by
  rintro p ⟨hb,⟨⟨h₀,h₁⟩,hf⟩,he⟩
  refine ⟨hb,⟨by linarith,by linarith⟩,hf,?_⟩
  rw [he,dist_self]
  exact hp

def motion (g : C((E WZ),ℝ)) : C(ℝ × (E WZ),(E WZ)) where
  toFun u := (u.2.1 + u.1 * g u.2, slide u.1 u.2.2.1, u.2.2.2)
  continuous_toFun := by unfold slide; fun_prop

theorem motion_zero (g : C((E WZ),ℝ)) (p : (E WZ)) : motion g (0,p) = p := by
  simp [motion]

variable {K : Set (E WZ)} {g : C((E WZ),ℝ)}

theorem motion_free {p : (E WZ)} (h : free f q p.2) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    free f q (atTime (motion g) s p).2 := by
  change point p.2 ∈ Charts.domain (f (clip (slide s p.2.1))) q
  rw [clip_slide hs]
  exact h

theorem motion_region (hg : ∀ p ∈ K, g p = correct q p) :
    MapsTo (atTime (motion g) 1) (region f q (b+η) η ∩ K) (upper b ∩ lifted f q) := by
  rintro p ⟨h,hk⟩
  refine ⟨?_,⟨?_,motion_free (p := p) (g := g) h.2.2.1 (right_mem_Icc.mpr zero_le_one)⟩,?_⟩
  · change b < p.1 + 1 * g p
    rw [hg _ hk,one_mul]
    linarith [h.1,(abs_lt.mp (correct_abs h)).1]
  · change slide 1 p.2.1 ∈ Icc (-1:ℝ) 2
    rw [slide_one]
    exact clamp_mem _
  · change ((p.1 + 1 * g p : ℝ) : Angle) = q.angle (point p.2)
    rw [one_mul,hg _ hk,correct,AddCircle.coe_add,Window.diff_coe,add_sub_cancel]

theorem motion_cap (hg : ∀ p ∈ K, g p = correct q p) :
    MapsTo (atTime (motion g) 1) (cap f q e (b+η) η ∩ K) (upper b ∩ liftedEnd f q e) := by
  rintro p ⟨⟨h,he⟩,hk⟩
  obtain ⟨h₁,h₂⟩ := motion_region hg (x := p) ⟨h,hk⟩
  refine ⟨h₁,h₂,?_⟩
  change slide 1 p.2.1 = endpoint e
  rw [slide_one,clamp_end he]

theorem motion_lifted (hp : 0 < η) (hg : ∀ p ∈ K, g p = correct q p)
    (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    MapsTo (atTime (motion g) s) ((upper (b+η) ∩ lifted f q) ∩ K)
      (upper b ∩ lifted f q) := by
  rintro p ⟨⟨hb,h⟩,hk⟩
  have hh : (atTime (motion g) s p).1 = p.1 := by
    change p.1 + s * g p = p.1
    rw [hg _ hk,correct_zero h,mul_zero,add_zero]
  refine ⟨?_,⟨slide_mem (t := p.2.1) (s := s) h.1.1 hs,motion_free (p := p) (g := g) (f := f) (q := q) (s := s) h.1.2 hs⟩,?_⟩
  · exact ((lt_add_of_pos_right b hp).trans hb).trans_eq hh.symm
  · rw [hh]
    exact h.2

theorem motion_end (hp : 0 < η) (hg : ∀ p ∈ K, g p = correct q p)
    (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    MapsTo (atTime (motion g) s) ((upper (b+η) ∩ liftedEnd f q e) ∩ K)
      (upper b ∩ liftedEnd f q e) := by
  rintro p ⟨⟨hb,h,he⟩,hk⟩
  obtain ⟨h₁,h₂⟩ := motion_lifted hp hg s hs (x := p) ⟨⟨hb,h⟩,hk⟩
  refine ⟨h₁,h₂,?_⟩
  change slide s p.2.1 = endpoint e
  rw [he,slide_end]

end Pull
open Pull

/-- Pull back a relative filling, losing at most one thickening radius in height. -/
theorem pull_fill (f : C(I,C(N,WZ))) (q : Charts.AngularAxis WZ) (e : Bool) {b η : ℝ}
    (hp : 0 < η) (hs : η < 1/4) {n : ℕ} {x : Chain (E WZ) (n+1)}
    (hx : x ∈ onSet (n+1) (upper (b+η) ∩ lifted f q))
    (hd : boundary n x ∈ onSet n (upper (b+η) ∩ liftedEnd f q e))
    (h : BoundsRel (region f q (b+η) η) (cap f q e (b+η) η) x) :
    BoundsRel (upper b ∩ lifted f q) (upper b ∩ liftedEnd f q e) x := by
  obtain ⟨p,hp',hq⟩ := h
  obtain ⟨X,hcX,hX,hxX⟩ := compact_carrier hx
  obtain ⟨P,hcP,hP,hpP⟩ := compact_carrier hp'
  have hk := union_subset (hX.trans (lifted_region hp)) hP
  obtain ⟨g,hg⟩ := extend_correct hs (hcX.union hcP) hk
  have hxK : x ∈ onSet (n+1) (X ∪ P) := onSet_mono subset_union_left hxX
  have hpK : p ∈ onSet (n+2) (X ∪ P) := onSet_mono subset_union_right hpP
  have hqK := sub_mem hxK (boundary_mem hpK)
  let R := motion g
  refine ⟨push (atTime R 1) (n+2) p - prism R (n+1) x,
    sub_mem (push_mem _ (motion_region hg) (Pull.inter_mem hp' hpK))
      (prism_mem _ (motion_lifted hp hg) (Pull.inter_mem hx hxK)),?_⟩
  have hi : atTime R 0 = ContinuousMap.id (E WZ) := ContinuousMap.ext (motion_zero g)
  have he := prism_identity R x
  rw [hi,push_id] at he
  have he' : x - boundary (n+1) (push (atTime R 1) (n+2) p - prism R (n+1) x) =
      push (atTime R 1) (n+1) (x - boundary (n+1) p) - prism R n (boundary n x) := by
    rw [map_sub,push_boundary,map_sub,eq_sub_iff_add_eq.mpr he]
    abel
  rw [he']
  exact sub_mem (push_mem _ (motion_cap hg) (Pull.inter_mem hq hqK))
    (prism_mem _ (motion_end hp hg) (Pull.inter_mem hd (boundary_mem hxK)))

end
end WildKnot.ProductTrack
