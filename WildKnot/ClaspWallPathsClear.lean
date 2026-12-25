module

public import WildKnot.ClaspWallPaths

@[expose] public section

/-!
# Joining arbitrary points away from all walls

Lift each point past the greatest height of the core, then move across
at height ten. When the initial radial coordinate is large, the upward
segment also moves toward the axis to remain in the transverse disk.
-/

namespace WildKnot.Clasp.Wall
open Topology Set Filter unitInterval Miter Standard TubeLift Diagram
noncomputable section

theorem core_eq {x y z : ℝ} (h : ambient x y z ∈ range (into ∘ core)) :
    ∃ (i : Fin 12) (t : I),
      (((x+50)/100 : ℝ) : Angle) = ((eval (liftIndex i) t Vertex.x / 100 : ℝ) : Angle) ∧
      y = eval (liftIndex i) t Vertex.y ∧ z = eval (liftIndex i) t Vertex.z := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨i,t,rfl⟩ := Routes.represent u
  obtain ⟨hx,hy⟩ := Routes.on_patch i t
  have he : plane y z = yz (point (liftIndex i) t) := (congrArg Prod.snd hu).symm.trans hy
  rw [point_eval] at he
  have ha := congrArg Complex.re he
  have hb := congrArg Complex.im he
  simp only [plane_re,plane_im,yz_re,yz_im] at ha hb
  exact ⟨i,t,(congrArg Prod.fst hu).symm.trans hx,by linarith,by linarith⟩

theorem core_height {x y z : ℝ} (h : ambient x y z ∈ range (into ∘ core)) :
    -5 ≤ z ∧ z ≤ 5 := by
  obtain ⟨i,t,_,_,rfl⟩ := core_eq h
  have hv : ∀ j : Fin 12, (-5 ≤ (Diagram.segment (liftIndex j)).s.z ∧
      (Diagram.segment (liftIndex j)).s.z ≤ 5) ∧ (-5 ≤ (Diagram.segment (liftIndex j)).t.z ∧
      (Diagram.segment (liftIndex j)).t.z ≤ 5) := by decide +kernel
  exact blend_bound t (by exact_mod_cast (hv i).1) (by exact_mod_cast (hv i).2)

theorem projected_away {x y z : ℝ} (hx : 0 < x) (hx' : x < 100)
    (ha : awayX x) (hb : awayY y) : ambient x y z ∉ range (into ∘ core) := by
  intro hc
  obtain ⟨i,t,he,hy,_⟩ := core_eq hc
  have hvert (u v : ℝ) (m : ℤ) (hv : 0 ≤ v) (hv' : v < 100)
      (hm : (v+50)/100 = u/100 + (m:ℝ))
      (hu : eval (liftIndex i) t Vertex.x = u) : x = v := by
    apply add_right_cancel (b := (50:ℝ))
    apply exact_small
    · rw [he,hu]
      exact ((angle_eq _ _).mpr ⟨m,hm⟩).symm
    · linarith
    · linarith
  rcases ha with ⟨a,b,c,d,e⟩
  rcases hb with ⟨f,g,l,q,w⟩
  fin_cases i
  · exact a (hvert (-30) 20 1 (by norm_num) (by norm_num) (by norm_num) (by
      norm_num [eval,liftIndex,Diagram.segment,edge,vertex,blend]; ring))
  · exact l (hy.trans (by norm_num [eval,liftIndex,Diagram.segment,edge,vertex,blend]))
  · exact d (hvert 10 60 1 (by norm_num) (by norm_num) (by norm_num) (by
      norm_num [eval,liftIndex,Diagram.segment,edge,vertex,blend]; ring))
  · exact w (hy.trans (by norm_num [eval,liftIndex,Diagram.segment,edge,vertex,blend]; ring))
  · exact e (hvert (-80) 70 2 (by norm_num) (by norm_num) (by norm_num) (by
      norm_num [eval,liftIndex,Diagram.segment,edge,vertex,blend]; ring))
  · exact q (hy.trans (by norm_num [eval,liftIndex,Diagram.segment,edge,vertex,blend]; ring))
  · exact q (hy.trans (by norm_num [eval,liftIndex,Diagram.segment,edge,vertex,blend]; ring))
  · exact c (hvert (-110) 40 2 (by norm_num) (by norm_num) (by norm_num) (by
      norm_num [eval,liftIndex,Diagram.segment,edge,vertex,blend]; ring))
  · exact g (hy.trans (by norm_num [eval,liftIndex,Diagram.segment,edge,vertex,blend]; ring))
  · exact g (hy.trans (by norm_num [eval,liftIndex,Diagram.segment,edge,vertex,blend]; ring))
  · exact b (hvert (-20) 30 1 (by norm_num) (by norm_num) (by norm_num) (by
      norm_num [eval,liftIndex,Diagram.segment,edge,vertex,blend]; ring))
  · exact f (hy.trans (by norm_num [eval,liftIndex,Diagram.segment,edge,vertex,blend]; ring))

theorem good_of_free {x y z : ℝ} (h : free x y z)
    (hD : plane y z ∈ Metric.closedBall (0:ℂ) 1) : good x y z :=
  ⟨hD, h.2.2.elim (fun hz hc => hz.not_ge (core_height hc).2)
    (fun ha => projected_away h.1 h.2.1 ha.1 ha.2)⟩

theorem disk_box {y z : ℝ} (hy : |y| ≤ 30) (hz : |z| ≤ 10) :
    plane y z ∈ Metric.closedBall (0:ℂ) 1 := by
  rw [Metric.mem_closedBall,dist_zero_right]
  apply le_trans (Complex.norm_le_abs_re_add_abs_im _)
  rw [plane_re,plane_im,abs_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 50)]
  linarith

theorem here_clear {x y z : ℝ} (h : good x y z) (hf : free x y z) :
    clear (here x y z h) := by
  rw [clear_iff,here_X _ hf.1.le hf.2.1,here_Y,here_Z]
  exact hf

theorem join_segment {x y z u v w : ℝ} (h : good x y z) (k : good u v w)
    (hf : ∀ t, free (blend t x u) (blend t y v) (blend t z w)) :
    JoinedIn {p | clear p} (here x y z h) (here u v w k) := by
  have hv (t : I) : good (blend t x u) (blend t y v) (blend t z w) := by
    apply good_of_free (hf t)
    have he : plane (blend t y v) (blend t z w) =
        plane y z + t.val • (plane v w - plane y z) := by
      apply Complex.ext <;> simp [blend,Complex.real_smul] <;> ring
    rw [he]
    exact (convex_closedBall (0:ℂ) 1).add_smul_sub_mem h.1 k.1 t.property
  refine ⟨⟨⟨_,here_cont (by unfold blend; fun_prop) (by unfold blend; fun_prop)
    (by unfold blend; fun_prop) hv⟩,?_,?_⟩,fun t => here_clear (hv t) (hf t)⟩
  · simp [blend]
  · simp [blend]

theorem blend_same (t : I) (x : ℝ) : blend t x x = x := by unfold blend; ring

theorem blend_gt (t : I) {x y z : ℝ} (hx : z < x) (hy : z < y) : z < blend t x y :=
  (lt_min hx hy).trans_le (blend_bound t
    ⟨min_le_left _ _,le_max_left _ _⟩ ⟨min_le_right _ _,le_max_right _ _⟩).1

theorem blend_lt (t : I) {x y z : ℝ} (hx : x < z) (hy : y < z) : blend t x y < z :=
  lt_of_le_of_lt (blend_bound t
    ⟨min_le_left _ _,le_max_left _ _⟩ ⟨min_le_right _ _,le_max_right _ _⟩).2 (max_lt hx hy)

theorem anchor_good : good 50 0 10 :=
  good_of_free ⟨by norm_num,by norm_num,Or.inl (by norm_num)⟩ (disk_box (by norm_num) (by norm_num))

def anchor := here 50 0 10 anchor_good

theorem anchor_clear : clear anchor :=
  here_clear _ ⟨by norm_num,by norm_num,Or.inl (by norm_num)⟩

theorem clear_nonempty : ∃ p, clear p := ⟨anchor,anchor_clear⟩

theorem ascend {x y z : ℝ} (hf : free x y z) :
    ∃ v, |v| ≤ 30 ∧ ∀ t, free x (blend t y v) (blend t z 10) := by
  have hu : ∃ v, |v| ≤ 30 ∧ ∀ t, awayY y → awayY (blend t y v) := by
    rcases lt_trichotomy y (-25) with h|h|h
    · refine ⟨-25,by norm_num,fun t _ => ?_⟩
      have ht := blend_lt t (show y < -20 by linarith) (by norm_num : (-25:ℝ) < -20)
      unfold awayY
      exact ⟨ht.ne,by linarith,by linarith,by linarith,by linarith⟩
    · exact ⟨y,by rw [h]; norm_num,fun t hy => by rw [blend_same]; exact hy⟩
    · by_cases h' : 25 < y
      · refine ⟨25,by norm_num,fun t _ => ?_⟩
        have ht := blend_gt t (show 20 < y by linarith) (by norm_num : (20:ℝ) < 25)
        unfold awayY
        exact ⟨by linarith,by linarith,by linarith,by linarith,ht.ne'⟩
      · exact ⟨y,abs_le.mpr ⟨by linarith,by linarith⟩,fun t hy => by rw [blend_same]; exact hy⟩
  obtain ⟨v,hv,ht⟩ := hu
  refine ⟨v,hv,fun t => ⟨hf.1,hf.2.1,?_⟩⟩
  exact hf.2.2.imp (fun hz => blend_gt t hz (by norm_num)) (fun h => ⟨h.1,ht t h.2⟩)

theorem to_anchor {p : Complement} (hp : clear p) : JoinedIn {p | clear p} p anchor := by
  have h := (clear_iff p).mp hp
  obtain ⟨v,hv,ht⟩ := ascend h
  have hk : good (X p) v 10 :=
    good_of_free ⟨h.1,h.2.1,Or.inl (by norm_num)⟩ (disk_box hv (by norm_num))
  have ha := join_segment (good_self p) hk (fun t => by rw [blend_same]; exact ht t)
  rw [here_self] at ha
  exact ha.trans (join_segment hk anchor_good fun t =>
    ⟨blend_gt t h.1 (by norm_num),blend_lt t h.2.1 (by norm_num),
      Or.inl (by rw [blend_same]; norm_num)⟩)

theorem clear_joined {p q : Complement} (hp : clear p) (hq : clear q) :
    JoinedIn {p | clear p} p q := (to_anchor hp).trans (to_anchor hq).symm

end
end WildKnot.Clasp.Wall
