module

public import WildKnot.TubeLift

@[expose] public section

/-!
# Winding of the limiting curve

In a fixed parametrized tube, choose a later core uniformly close to the
limit. The angular difference then misses the half-turn and admits a
continuous real representative. This gives a real angular correction for
the limit throughout the tube and an explicit homotopy to its core.
-/

open Filter Topology Set unitInterval
open WildKnot.Standard (Disk)

namespace WildKnot.TubeLift

noncomputable section

/-- The open disk coordinate, without identifying the image with an ambient
interior by invariance of domain. -/
def Stage.inner (s : Stage) : Set (ℂ × ℝ) :=
  {y | ∃ p : Solid, s.chart p = y ∧ dist p.2 Standard.center < 1}

def Stage.core (s : Stage) : Curves :=
  s.chart.comp (axis.comp Placement.param.toContinuousMap)

/-- A continuous real angular correction witnesses winding one. -/
def Winds (s : Stage) (K : Curves) : Prop :=
  ∃ (q : C(Circle,Solid)) (f : C(Circle,ℝ)),
    (∀ x, s.chart (q x) = K x) ∧
    (∀ x, (q x).1 = Placement.param x + (f x : Angle)) ∧
    ∀ x, dist (q x).2 Standard.center < 1

theorem Winds.core (s : Stage) : Winds s s.core := by
  refine ⟨axis.comp Placement.param.toContinuousMap,0,fun _ => rfl,?_,?_⟩
  · intro x
    change Placement.param x = Placement.param x + ((0:ℝ):Angle)
    simp
  · intro x
    change dist Standard.center Standard.center < 1
    simp

theorem Winds.inside {s : Stage} {K : Curves} (h : Winds s K) : range K ⊆ s.inner := by
  obtain ⟨q,_,hq,_,hd⟩ := h
  rintro _ ⟨x,rfl⟩
  exact ⟨q x,hq x,hd x⟩

variable {P : Tube} {θ : ℕ → Framing} {s t : Stage} {K : Curves} {r n : ℕ}

/-- An insertion preserves winding even with an arbitrary change of framing. -/
theorem Winds.parent (ht : Winds t K) (h : step P θ r s t) : Winds s K := by
  obtain ⟨q,f,hq,hf,_⟩ := ht
  obtain ⟨_,_,a,b,he⟩ := h
  let v := a.map.comp ((θ r).change.toContinuousMap.comp q)
  have hv : Continuous (fun x => Lift.cover r (v x)) :=
    (v.continuous.fst.nsmul r).prodMk v.continuous.snd
  let g : C(Circle,ℝ) := ⟨fun x => P.F (Lift.cover r (v x)) / (r:ℝ),
    (P.F.continuous.comp hv).div_const _⟩
  refine ⟨(P.insert r (θ r) a b).comp q, f+g, ?_, ?_, fun _ => P.insert_inside _ _ _ _ _⟩
  · intro x
    rw [← hq, he]
    rfl
  · intro x
    change ((θ r).change (q x)).1 + (g x : Angle) = Placement.param x + ((f x + g x : ℝ) : Angle)
    rw [(θ r).first,hf,AddCircle.coe_add,add_assoc]

theorem Winds.ancestors (ht : Winds t K) (h : (placement P θ).Steps r n s t) :
    Winds s K := by
  induction n generalizing s with
  | zero =>
    have he : s = t := h
    exact he.symm ▸ ht
  | succ n ih =>
    obtain ⟨u,hs,hu⟩ := h
    exact (ih hu).parent (P := P) (θ := θ) (r := r) hs

theorem inside_parent (h : (placement P θ).Steps r (n+1) s t) :
    range t.chart ⊆ s.inner := by
  induction n generalizing s with
  | zero =>
    obtain ⟨u,h,hu⟩ := h
    have he : u = t := hu
    subst u
    obtain ⟨_,_,a,b,eq⟩ := (h : step P θ r s t)
    rintro _ ⟨x,rfl⟩
    exact ⟨P.insert r (θ r) a b x,by rw [eq]; rfl,P.insert_inside _ _ _ _ _⟩
  | succ n ih =>
    obtain ⟨u,h,hu⟩ := h
    obtain ⟨_,_,a,b,eq⟩ := (h : step P θ r s u)
    intro y hy
    obtain ⟨x,hx,_⟩ := ih hu hy
    exact ⟨P.insert r (θ r) a b x,by rw [← hx,eq]; rfl,P.insert_inside _ _ _ _ _⟩

/-- Two close angular coordinates differ by a continuous real-valued function. -/
theorem correct_angle (q p : C(Circle,Solid))
    (h : ∀ x, dist (q x) (p x) < 1/2) :
    ∃ g : C(Circle,ℝ), ∀ x, (q x).1 = (p x).1 + (g x : Angle) := by
  let d : C(Circle,Angle) := ⟨fun x => (q x).1 - (p x).1,
    q.continuous.fst.sub p.continuous.fst⟩
  have avoid (x : Circle) : d x ≠ ((1/2:ℝ) : Angle) := by
    have small : ‖d x‖ < 1/2 := by
      have hx := h x
      rw [Prod.dist_eq,max_lt_iff] at hx
      rw [dist_eq_norm] at hx
      exact hx.1
    have norm := (AddCircle.norm_coe_eq_abs_iff 1 (x := (1/2:ℝ)) one_ne_zero).mpr (by norm_num)
    intro he
    rw [he,norm] at small
    norm_num at small
  let g (x : Circle) := (AddCircle.equivIco (1:ℝ) (1/2) (d x)).val
  have hg : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro x
    exact continuousAt_subtypeVal.comp
      ((AddCircle.continuousAt_equivIco _ _ (avoid x)).comp d.continuous.continuousAt)
  refine ⟨⟨g,hg⟩,fun x => ?_⟩
  have hc : (g x : Angle) = d x := AddCircle.coe_equivIco
  change (q x).1 = (p x).1 + (g x : Angle)
  rw [hc]
  exact (add_sub_cancel _ _).symm

theorem Winds.limit {F : ℕ → Curves}
    (hu : TendstoUniformly (fun j => ⇑(F j)) K atTop)
    (hw : ∀ᶠ j in atTop, Winds s (F j)) (hi : range K ⊆ s.inner) : Winds s K := by
  have h (x : Circle) : ∃ p, s.chart p = K x ∧ dist p.2 Standard.center < 1 :=
    hi (mem_range_self x)
  choose q hq hd using h
  have hc : Continuous q := s.emb.continuous_iff.mpr (by rw [show s.chart ∘ q = K from funext hq]; exact K.continuous)
  let Q : C(Circle,Solid) := ⟨q,hc⟩
  obtain ⟨d,hpos,hsep⟩ := separation s.emb (show (0:ℝ)<1/2 by norm_num)
  obtain ⟨j,hj,hwj⟩ := ((Metric.tendstoUniformly_iff.mp hu (4*d) (by positivity)).and hw).exists
  obtain ⟨p,f,hp,hf,_⟩ := hwj
  have close (x : Circle) : dist (Q x) (p x) < 1/2 := by
    by_contra! he
    have hl := hsep (q x) (p x) he
    rw [hq,hp] at hl
    exact (hj x).not_ge hl
  obtain ⟨g,hg⟩ := correct_angle Q p close
  refine ⟨Q,f+g,hq,fun x => ?_,hd⟩
  rw [hg,hf,ContinuousMap.add_apply,AddCircle.coe_add,add_assoc]

/-- Straightening the continuous real correction gives a homotopy *inside*
the tube. Each transverse coordinate stays strictly inside the disk. -/
theorem Winds.homotopic (h : Winds s K) :
    s.core.HomotopicWith K (fun L => range L ⊆ s.inner) := by
  obtain ⟨q,f,hq,hf,hd⟩ := h
  have bound (p : I × Circle) :
      dist (p.1.val • (q p.2).2.val) (0 : ℂ) < 1 := by
    rw [dist_zero_right,norm_smul,Real.norm_of_nonneg p.1.2.1]
    apply lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) p.1.2.2)
    rw [← dist_zero_right]
    exact hd p.2
  let z (p : I × Circle) : Disk :=
    ⟨p.1.val • (q p.2).2.val, Metric.mem_closedBall.mpr (bound p).le⟩
  have hz : Continuous z := by
    have h₁ : Continuous (fun p : I × Circle => p.1.val) :=
      continuous_subtypeVal.comp continuous_fst
    have h₂ : Continuous (fun p : I × Circle => (q p.2).2.val) :=
      continuous_subtypeVal.comp (q.continuous.comp continuous_snd).snd
    exact (h₁.smul h₂).subtype_mk _
  let u (p : I × Circle) := Placement.param p.2 + ((p.1.val * f p.2 : ℝ) : Angle)
  have hu : Continuous u := by
    have h₁ : Continuous (fun p : I × Circle => p.1.val * f p.2) := by fun_prop
    exact (Placement.param.continuous.comp continuous_snd).add
      ((AddCircle.continuous_mk' _).comp h₁)
  let G : C(I × Circle, ℂ × ℝ) :=
    ⟨fun p => s.chart (u p, z p), s.chart.continuous.comp (hu.prodMk hz)⟩
  have left (x : Circle) : G (0,x) = s.core x := by
    apply congrArg s.chart
    apply Prod.ext
    · change Placement.param x + ((0 * f x : ℝ) : Angle) = Placement.param x
      simp
    · apply Subtype.ext
      exact zero_smul ℝ _
  have right (x : Circle) : G (1,x) = K x := by
    rw [← hq]
    apply congrArg s.chart
    apply Prod.ext
    · change Placement.param x + ((1 * f x : ℝ) : Angle) = (q x).1
      rw [one_mul,hf]
    · apply Subtype.ext
      exact one_smul ℝ _
  refine ⟨⟨⟨G,left,right⟩,?_⟩⟩
  intro t
  rintro _ ⟨x,rfl⟩
  exact ⟨(u (t,x),z (t,x)),rfl,bound (t,x)⟩

variable {u : ℕ → Stage} (B : (placement P θ).scheme.Branch u K)

include B

theorem core_winds {i j : ℕ} (h : i ≤ j) : Winds (u i) (u j).core := by
  suffices hh : ∀ L, Winds (u j) L → Winds (u i) L from hh _ (Winds.core _)
  induction j, h using Nat.le_induction with
  | base => exact fun _ ht => ht
  | succ k _ ih =>
    intro L ht
    exact ih L (ht.ancestors (P := P) (θ := θ)
      (r := (u (k+1)).degree) (n := k+1) (B.step k))

theorem limit_winds (i : ℕ) : Winds (u i) K := by
  apply Winds.limit (F := fun j => (u j).core) B.limit
  · filter_upwards [eventually_ge_atTop i] with j hj
    exact core_winds B hj
  · rw [B.image]
    exact (iInter_subset _ (i+1)).trans
      (inside_parent (P := P) (θ := θ) (r := (u (i+1)).degree) (n := i) (B.step i))

theorem intermediate_winds {i : ℕ} (h : (placement P θ).Steps r n s (u i)) : Winds s K :=
  (limit_winds B i).ancestors h

theorem limit_homotopic (i : ℕ) :
    (u i).core.HomotopicWith K (fun L => range L ⊆ (u i).inner) :=
  (limit_winds B i).homotopic

theorem initial_homotopic :
    roundCircle.HomotopicWith K (fun L => range L ⊆ start.inner) := by
  have h := limit_homotopic B 0
  have e : u 0 = start := B.start
  have ec : start.core = roundCircle := ContinuousMap.ext Standard.core
  rwa [e,ec] at h

end
end WildKnot.TubeLift
