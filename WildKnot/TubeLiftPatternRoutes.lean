module

public import WildKnot.TubeLiftPatternCompleteness
public import WildKnot.ClaspModel

@[expose] public section

/-!
# Paths in the complement of the concrete pattern

Away from finitely many exceptional angles a meridional disk meets the core
in only finitely many points. Every point of the complement can be moved to
such a disk by a short angular displacement. Two straight segments in that
disk then suffice to reach the boundary.
-/

open Topology Set unitInterval

namespace WildKnot.Clasp
open Miter Standard TubeLift Diagram
noncomputable section

namespace Routes

def apex (a u : ℝ) : ℂ := a + u * Complex.I

def along (x y : ℂ) (t : I) : ℂ := x + t.val • (y - x)

def bad (a : ℝ) (x z : ℂ) : Set ℝ := {u | ∃ t : I, along x (apex a u) t = z}

theorem bad_finite {x z : ℂ} {a : ℝ} (ha : a ≠ x.re) (hz : x ≠ z) :
    (bad a x z).Finite := by
  apply Set.Subsingleton.finite
  rintro u ⟨t,ht⟩ v ⟨s,hs⟩
  have he := ht.trans hs.symm
  have hr := congrArg Complex.re he
  simp [along,apex,Complex.real_smul] at hr
  have hts : t = s := Subtype.ext (hr.resolve_right (sub_ne_zero.mpr ha))
  subst s
  have hne : t.val ≠ 0 := by
    intro h
    apply hz
    simpa [along,h] using ht
  have him := congrArg Complex.im he
  simp [along,apex,Complex.real_smul] at him
  exact him.resolve_right (fun he => hne (congrArg Subtype.val he))

theorem all_bad {F : Set ℂ} {x : ℂ} {a : ℝ}
    (hf : F.Finite) (ha : a ≠ x.re) (hx : x ∉ F) :
    (⋃ z ∈ F, bad a x z).Finite :=
  hf.biUnion (fun _ hz => bad_finite ha (fun e => hx (e.symm ▸ hz)))

theorem safe {F : Set ℂ} {x : ℂ} {a u : ℝ} (hu : u ∉ ⋃ z ∈ F, bad a x z) (t : I) :
    along x (apex a u) t ∉ F :=
  fun h => hu (mem_iUnion₂.mpr ⟨_,h,t,rfl⟩)

theorem free_apex {F : Set ℂ} (hf : F.Finite)
    (x y : Disk) (hx : x.val ∉ F) (hy : y.val ∉ F) :
    ∃ z : Disk, (∀ t, along x.val z.val t ∉ F) ∧ (∀ t, along y.val z.val t ∉ F) := by
  have inf := Set.Ioo_infinite (by norm_num : -(1/4:ℝ) < 1/4)
  obtain ⟨a,ha,hs⟩ := inf.exists_notMem_finite (Set.finite_singleton y.val.re |>.insert x.val.re)
  simp only [mem_insert_iff,mem_singleton_iff,not_or] at hs
  obtain ⟨u,hu,hf⟩ := inf.exists_notMem_finite
    ((all_bad hf hs.1 hx).union (all_bad hf hs.2 hy))
  have h : apex a u ∈ Metric.closedBall (0:ℂ) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right]
    apply le_trans (Complex.norm_le_abs_re_add_abs_im _)
    simp [apex]
    linarith [abs_le.mpr (show -(1/4:ℝ) ≤ a ∧ a ≤ 1/4 from ⟨ha.1.le,ha.2.le⟩),
      abs_le.mpr (show -(1/4:ℝ) ≤ u ∧ u ≤ 1/4 from ⟨hu.1.le,hu.2.le⟩)]
  exact ⟨⟨_,h⟩,safe (fun hz => hf (Or.inl hz)),safe (fun hz => hf (Or.inr hz))⟩

def line (x y : Disk) : Path x y where
  toFun t := ⟨along x.val y.val t, (convex_closedBall (0:ℂ) 1).add_smul_sub_mem
    x.property y.property t.property⟩
  continuous_toFun := by apply Continuous.subtype_mk; unfold along; fun_prop
  source' := Subtype.ext (by simp [along])
  target' := Subtype.ext (by simp [along])

theorem joined {F : Set ℂ} (hf : F.Finite)
    (x y : Disk) (hx : x.val ∉ F) (hy : y.val ∉ F) :
    JoinedIn {v : Disk | v.val ∉ F} x y := by
  obtain ⟨z,hx',hy'⟩ := free_apex hf x y hx hy
  exact JoinedIn.trans (y := z) ⟨line x z,hx'⟩ (JoinedIn.symm ⟨line y z,hy'⟩)

def critical : Set Angle :=
  Set.range (fun i : Fin 12 => (((((edge i).s.x : ℝ) / 100 : ℝ) : Angle)))

def blocked (a : Angle) : Set ℂ :=
  {z | ∃ w, (core w).1 = a ∧ (core w).2.val = z}

theorem on_patch (i : Fin 12) (t : I) :
    (core (time i t)).1 = ((eval (liftIndex i) t Vertex.x / 100 : ℝ) : Angle) ∧
      (core (time i t)).2.val = yz (point (liftIndex i) t) := by
  have h := on_core i t
  rw [point_eval] at h ⊢
  exact h

theorem represent (w : Angle) : ∃ i t, (time i t : Angle) = w := by
  obtain ⟨⟨i,t,p⟩,h⟩ := wrap_surj (w,center)
  exact ⟨i,t,congrArg Prod.fst h⟩

theorem finite_edge (w : Angle) (hw : w ∉ critical) (i : Fin 12)
    (a : ℝ) (ha : (a : Angle) = w) (k : ℤ) :
    {z | ∃ t, eval (liftIndex i) t Vertex.x / 100 = a + k ∧
      yz (point (liftIndex i) t) = z}.Finite := by
  apply Set.Subsingleton.finite
  rintro _ ⟨t,h,rfl⟩ _ ⟨u,g,rfl⟩
  have hn : dx (liftIndex i) ≠ 0 := by
    intro he
    apply hw
    have hs : Diagram.segment (liftIndex i) = edge i := by simp [Diagram.segment,liftIndex,i.isLt]
    rw [eval_x,he,hs] at h
    simp only [Int.cast_zero,mul_zero,add_zero] at h
    exact ⟨i,((angle_eq _ _).mpr ⟨k,h⟩).trans ha⟩
  have e : t = u := by
    apply Subtype.ext
    apply mul_right_cancel₀ (Int.cast_ne_zero.mpr hn : (dx (liftIndex i):ℝ) ≠ 0)
    rw [eval_x] at h g
    linarith
  rw [e]

theorem finite_blocked {w : Angle} (hw : w ∉ critical) : (blocked w).Finite := by
  let a := (AddCircle.equivIco (1:ℝ) 0) w
  have ha : (a.val : Angle) = w := (AddCircle.equivIco (1:ℝ) 0).symm_apply_apply w
  let B (i : Fin 12) (k : ℤ) := {z | ∃ t, eval (liftIndex i) t Vertex.x / 100 = a.val + k ∧
      yz (point (liftIndex i) t) = z}
  have hf : (⋃ i, ⋃ k ∈ Set.Icc (-2 : ℤ) 1, B i k).Finite :=
    Set.finite_iUnion fun i => (Set.finite_Icc _ _).biUnion (fun k _ => finite_edge w hw i _ ha k)
  apply hf.subset
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨i,t,rfl⟩ := represent v
  rw [(on_patch _ _).1,← ha] at hv
  obtain ⟨k,hk⟩ := (angle_eq _ _).mp hv
  have hb := Diagram.x_bounds (liftIndex i) t
  have hl : -2 ≤ k := by
    have : (-3:ℝ) < k := by linarith [a.property.2]
    have h' : -3 < k := by exact_mod_cast this
    omega
  have hu : k ≤ 1 := by
    have : (k:ℝ) ≤ 1 := by linarith [a.property.1]
    exact_mod_cast this
  exact mem_iUnion.mpr ⟨i,mem_iUnion₂.mpr ⟨k,⟨hl,hu⟩,t,hk,(on_patch _ _).2.symm⟩⟩


theorem small_shift (w : Angle) (δ : ℝ) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r < δ ∧ w + (r : Angle) ∉ critical := by
  let L : Fin 12 → Angle := fun i => (((edge i).s.x / (100:ℝ) : ℝ) : Angle)
  let A (i : Fin 12) := {u : ℝ | u ∈ Ioo (0:ℝ) 1 ∧ w + (u : Angle) = L i}
  have hf (i : Fin 12) : (A i).Finite := by
    apply Set.Subsingleton.finite
    rintro x ⟨⟨hx,hx'⟩,ex⟩ y ⟨⟨hy,hy'⟩,ey⟩
    obtain ⟨k,hk⟩ := (angle_eq x y).mp (add_left_cancel (ex.trans ey.symm))
    have hl : -1 < k := by
      have : (-1:ℝ) < k := by linarith
      exact_mod_cast this
    have hu : k < 1 := by
      have : (k:ℝ) < 1 := by linarith
      exact_mod_cast this
    have he : k = 0 := by omega
    simpa [he] using hk
  obtain ⟨r,hr,hout⟩ := (Set.Ioo_infinite (lt_min hδ zero_lt_one)).exists_notMem_finite
    (Set.finite_iUnion hf)
  obtain ⟨hrd,hrl⟩ := lt_min_iff.mp hr.2
  refine ⟨r,hr.1,hrd,?_⟩
  rintro ⟨i,hi⟩
  exact hout (mem_iUnion.mpr ⟨i,⟨hr.1,hrl⟩,hi.symm⟩)

def outer : Disk := ⟨1,by simp⟩

theorem outer_free (w : Angle) : outer.val ∉ blocked w := by
  rintro ⟨v,_,hv⟩
  have hu : ‖(core v).2.val‖ ≤ 27/50 := inside (axis v)
  rw [hv] at hu
  norm_num [outer] at hu

theorem clear {z : Disk} {w : Angle} (hz : z.val ∉ blocked w) : (w,z) ∉ range core := by
  rintro ⟨v,hv⟩
  exact hz ⟨v,congrArg Prod.fst hv,congrArg Subtype.val (congrArg Prod.snd hv)⟩

theorem clear_iff (w : Angle) (z : Disk) : (w,z) ∉ range core ↔ z.val ∉ blocked w := by
  refine ⟨fun h => ?_,clear⟩
  rintro ⟨v,hv,he⟩
  exact h ⟨v,Prod.ext hv (Subtype.ext he)⟩

theorem generic (w : Angle) (z : Disk) (h : (w,z) ∉ range core) :
    ∃ w' : Angle, w' ∉ critical ∧ JoinedIn (range core)ᶜ (w,z) (w',z) := by
  let g (x : ℝ) : Solid := (w + (x : Angle),z)
  have hg : Continuous g := (continuous_const.add (AddCircle.continuous_mk' _)).prodMk continuous_const
  have h₀ : g 0 ∈ (range core)ᶜ := by simpa [g] using h
  have he : ∀ᶠ x in 𝓝 (0 : ℝ), g x ∈ (range core)ᶜ :=
    hg.continuousAt ((isCompact_range core.continuous).isClosed.isOpen_compl.mem_nhds h₀)
  obtain ⟨δ,hδ,hmem⟩ := Metric.eventually_nhds_iff.mp he
  obtain ⟨r,hr,hrd,hout⟩ := small_shift w δ hδ
  let f : C(I,Solid) := ⟨fun t => g (t.val * r), hg.comp (by fun_prop)⟩
  refine ⟨_,hout,⟨f,?_,?_⟩,?_⟩
  · simp [f,g]
  · simp [f,g]
  · intro t
    apply hmem
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg t.2.1 hr.le)]
    exact (mul_le_of_le_one_left hr.le t.2.2).trans_lt hrd

theorem to_outer (w : Angle) (z : Disk) (h : (w,z) ∉ range core) :
    JoinedIn (range core)ᶜ (w,z) (0,outer) := by
  obtain ⟨w',hm,hj⟩ := generic w z h
  have hz : z.val ∉ blocked w' := (clear_iff w' z).mp hj.target_mem
  have p := joined (finite_blocked hm) z outer hz (outer_free w')
  have p' : JoinedIn (range core)ᶜ (w',z) (w',outer) :=
    (p.map (f := fun x => (w',x)) (by fun_prop)).mono (by
      rintro _ ⟨x,hx,rfl⟩
      exact clear hx)
  have q := (pathConnectedSpace_iff_univ.mp (inferInstance : PathConnectedSpace Angle)).joinedIn
    w' (mem_univ _) 0 (mem_univ _)
  have q' : JoinedIn (range core)ᶜ (w',outer) (0,outer) :=
    (q.map (f := fun x => (x,outer)) (by fun_prop)).mono (by
      rintro _ ⟨x,_,rfl⟩
      exact clear (outer_free x))
  exact (hj.trans p').trans q'

end Routes

def basepoint : Complement := ⟨(0,Routes.outer),Routes.clear (Routes.outer_free _)⟩

theorem complement_connected : PathConnectedSpace Complement := by
  have h (x : Complement) : Joined x basepoint :=
    (joinedIn_iff_joined (F := (range core)ᶜ) x.property basepoint.property).mp
      (Routes.to_outer x.val.1 x.val.2 x.property)
  exact ⟨⟨basepoint⟩,fun x y => (h x).trans (h y).symm⟩

def presentationOfIso {b : Complement} (e : Fox.Link ≃* PathBar.Loops b) : Presentation := by
  let : PathConnectedSpace Complement := complement_connected
  exact ⟨b,PathBar.routes b,e⟩

end
end WildKnot.Clasp
