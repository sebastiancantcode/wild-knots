module

public import WildKnot.ClaspWallPathsClear

@[expose] public section

/-!
# Short paths crossing the two generating walls

An arbitrarily small arc at the chosen point crosses the wall of the
second generator below the core. Another crosses the meridional seam
above the core. The endpoints are clear, so either arc can be closed up
to a based loop without crossing any further walls.
-/

namespace WildKnot.Clasp.Wall
open Topology Set Filter
noncomputable section

theorem short_arc {p : Complement} (f : ℝ → Complement) (hf : Continuous f)
    (h0 : f 0 = p) {g : Complement → ℝ}
    (hneg : ∀ u < 0, clear (f u) ∧ g (f u) < 0)
    (hpos : ∀ u > 0, clear (f u) ∧ 0 < g (f u)) (U : Set Complement) (hU : U ∈ 𝓝 p) :
    ∃ a b, clear a ∧ clear b ∧ JoinedIn U a b ∧ g a < 0 ∧ 0 < g b := by
  rw [← h0] at hU
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp (hf.continuousAt.preimage_mem_nhds hU)
  let u := ε / 2
  have hu : 0 < u := half_pos hε
  have hlt : u < ε := half_lt_self hε
  have ha : -u ∈ Metric.ball (0:ℝ) ε := by simpa [Real.dist_eq,abs_of_pos hu] using hlt
  have hb : u ∈ Metric.ball (0:ℝ) ε := by simpa [Real.dist_eq,abs_of_pos hu] using hlt
  have hj := ((convex_ball (0:ℝ) ε).isPathConnected ⟨u,hb⟩).joinedIn _ ha _ hb
  obtain ⟨hc,hn⟩ := hneg _ (neg_neg_of_pos hu)
  obtain ⟨hc',hp⟩ := hpos _ hu
  exact ⟨_,_,hc,hc', (hj.map hf.continuousOn).mono (Set.image_subset_iff.mpr hs),hn,hp⟩

def step (u : ℝ) : ℝ := u / (1 + |u|)

theorem step_cont : Continuous step :=
  continuous_id.div (continuous_const.add continuous_id.abs)
    (fun u => ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg u)))

@[simp] theorem step_zero : step 0 = 0 := by simp [step]

theorem step_small (u : ℝ) : |step u| < 1 := by
  have hp : 0 < 1 + |u| := by positivity
  rw [step,abs_div,abs_of_pos hp,div_lt_iff₀ hp]
  linarith

theorem step_neg {u : ℝ} (hu : u < 0) : step u < 0 :=
  div_neg_of_neg_of_pos hu (by positivity)

theorem step_pos {u : ℝ} (hu : 0 < u) : 0 < step u :=
  div_pos hu (by positivity)

theorem below_good (u : ℝ) : good 55 (step u) (-7) :=
  ⟨disk_box ((step_small u).le.trans (by norm_num)) (by norm_num),
    fun hc => (by linarith [(core_height hc).1])⟩

def below (u : ℝ) : Complement := here _ _ _ (below_good u)

theorem below_clear {u : ℝ} (hu : step u ≠ 0) : clear (below u) := by
  have hs := abs_lt.mp (step_small u)
  apply here_clear
  refine ⟨by norm_num,by norm_num,.inr ⟨by norm_num [awayX],?_⟩⟩
  exact ⟨by linarith,by linarith,hu,by linarith,by linarith⟩

theorem below_delta (u : ℝ) : (delta (below 0) (below u)).2 = step u := by
  simp [delta_snd,below]

theorem cross_two :
    ∃ p, X p = 55 ∧ Y p = 0 ∧ Z p = -7 ∧ ∀ U ∈ 𝓝 p,
      ∃ a b, clear a ∧ clear b ∧ JoinedIn U a b ∧
        (delta p a).2 < 0 ∧ 0 < (delta p b).2 := by
  refine ⟨below 0,here_X _ (by norm_num) (by norm_num),by simp [below],here_Z _,?_⟩
  apply short_arc below (here_cont continuous_const step_cont continuous_const below_good)
    rfl (g := fun q => (delta (below 0) q).2)
  · intro u hu
    exact ⟨below_clear (step_neg hu).ne,(below_delta _).trans_lt (step_neg hu)⟩
  · intro u hu
    exact ⟨below_clear (step_pos hu).ne',(step_pos hu).trans_eq (below_delta _).symm⟩

theorem above_good (u : ℝ) : good (step u) 5 10 :=
  ⟨disk_box (by norm_num) (by norm_num),fun hc => (by linarith [(core_height hc).2])⟩

def above (u : ℝ) : Complement := here _ _ _ (above_good u)

theorem delta_bound (p q : Complement) : |(delta p q).1| ≤ 50 := by
  simp only [delta,abs_mul,Window.diff_norm]
  have h := AddCircle.norm_le_half_period 1 (x := Cyclic.angle q - Cyclic.angle p) one_ne_zero
  norm_num at h ⊢
  linarith

theorem above_delta (u : ℝ) : (delta (above 0) (above u)).1 = step u := by
  obtain ⟨hl,hu⟩ := abs_lt.mp (step_small u)
  obtain ⟨hm,hM⟩ := abs_le.mp (delta_bound (above 0) (above u))
  apply exact_small _ (by linarith) (by linarith)
  rw [delta_coe]
  change (((step u+50)/100 : ℝ) : Angle) - (((step 0+50)/100 : ℝ) : Angle) = _
  rw [← AddCircle.coe_sub,step_zero]
  congr 1
  ring

theorem above_X : X (above 0) = 0 := by
  rw [show X (above 0) = step 0 from here_X _ (by simp) (by simp),step_zero]

theorem above_clear {u : ℝ} (hu : step u ≠ 0) : clear (above u) := by
  refine ⟨fun h => hu ?_,Or.inl (by norm_num [above])⟩
  have he : Cyclic.angle (above u) = Cyclic.angle (above 0) := by
    have hl := X_eq (above u)
    have hr := X_eq (above 0)
    rw [h] at hl
    rw [above_X] at hr
    exact hl.symm.trans hr
  rw [← above_delta]
  have hzero := congrArg Prod.fst (delta_zero (above 0))
  simp only [delta,he] at hzero ⊢
  exact hzero

theorem cross_six :
    ∃ p, X p = 0 ∧ Y p = 5 ∧ Z p = 10 ∧ ∀ U ∈ 𝓝 p,
      ∃ a b, clear a ∧ clear b ∧ JoinedIn U a b ∧
        (delta p a).1 < 0 ∧ 0 < (delta p b).1 := by
  refine ⟨above 0,above_X,here_Y _,here_Z _,?_⟩
  apply short_arc above (here_cont step_cont continuous_const continuous_const above_good)
    rfl (g := fun q => (delta (above 0) q).1)
  · intro u hu
    exact ⟨above_clear (step_neg hu).ne,(above_delta _).trans_lt (step_neg hu)⟩
  · intro u hu
    exact ⟨above_clear (step_pos hu).ne',(step_pos hu).trans_eq (above_delta _).symm⟩

end
end WildKnot.Clasp.Wall
