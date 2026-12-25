module

public import WildKnot.CompactLine
public import WildKnot.SingularCollar
public import Mathlib.Topology.TietzeExtension

@[expose] public section

/-!
# A controlled motion of the two closed obstacles

Extend the parameter on the terminal ray by assigning its initial value to
the entire lower half-space, then use the Tietze extension theorem. Clamping
the resulting function to the permitted height window keeps the motion
bounded in the upper cylinder without changing it on the ray.
-/

open Topology Set

namespace WildKnot.Cut.Line
open Standard Singular
noncomputable section

variable {η : ℝ} (L : Line Disk η) (b : ℝ) {r : ℝ}

theorem closed_diskIncl : IsClosedEmbedding diskIncl :=
  IsClosedEmbedding.id.prodMap Metric.isClosed_closedBall.isClosedEmbedding_subtypeVal

theorem closed_image_ray : IsClosed (diskIncl '' L.positiveRay b) :=
  closed_diskIncl.isClosedMap _ (L.pos_closed b)

theorem region_open : IsOpen (Collar.region b (diskIncl '' L.positiveRay b)) :=
  (isOpen_lt continuous_const continuous_fst).inter (L.closed_image_ray b).isOpen_compl

private def point : C(ℝ, ℝ × ℂ) :=
  ⟨diskIncl ∘ L.curve,closed_diskIncl.continuous.comp L.curve.continuous⟩

private theorem mem_ray {x : ℝ × ℂ} :
    x ∈ diskIncl '' L.positiveRay b ↔ ∃ u, L.last b ≤ u ∧ L.point u = x := by
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
    exact ⟨u,hu,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨L.curve u,⟨u,hu,rfl⟩,rfl⟩

theorem within_closed (h : L.Within b r) {u : ℝ} (hu : L.last b ≤ u) :
    ‖(L.curve u).2.val‖ ≤ r := by
  let S := {v | ‖(L.curve v).2.val‖ ≤ r}
  have hs : IsClosed S :=
    isClosed_le (continuous_subtypeVal.comp L.curve.continuous.snd).norm continuous_const
  have sub : Ioi (L.last b) ⊆ S := fun v hv => h ⟨v,hv⟩
  exact closure_minimal sub hs (show u ∈ closure (Ioi (L.last b)) by
    rw [closure_Ioi]; exact hu)

/-- The inverse parameter extends from the terminal ray and the lower half-space. -/
private theorem parameter_extension :
    ∃ F : C(ℝ × ℂ,ℝ),
      (∀ x, x.1 ≤ b → F x = L.last b) ∧
      ∀ u, L.last b ≤ u → F (L.point u) = u := by
  have hp : IsClosedEmbedding L.point := closed_diskIncl.comp L.closed
  obtain ⟨g,hg⟩ := ContinuousMap.exists_extension' hp (ContinuousMap.id ℝ)
  have eg (u : ℝ) : g (L.point u) = u := congrFun hg u
  let A := diskIncl '' L.positiveRay b
  let B := {x : ℝ × ℂ | x.1 ≤ b}
  let f (x : ℝ × ℂ) := if x.1 ≤ b then L.last b else g x
  have hA : IsClosed A := L.closed_image_ray b
  have hB : IsClosed B := isClosed_le continuous_fst continuous_const
  have fa (u : ℝ) (hu : L.last b ≤ u) : f (L.point u) = u := by
    unfold f
    split
    · next hb => exact le_antisymm hu (le_of_not_gt fun e => (L.after e).not_ge hb)
    · exact eg u
  have ha : ContinuousOn f A := by
    apply g.continuous.continuousOn.congr
    intro x hx
    obtain ⟨u,hu,rfl⟩ := (L.mem_ray b).mp hx
    exact (fa u hu).trans (eg u).symm
  have hb : ContinuousOn f B :=
    (continuousOn_const (c := L.last b)).congr (fun _ hx => ite_eq_left hx)
  have hf := ha.union_of_isClosed hb hA hB
  obtain ⟨F,hF⟩ := ContinuousMap.exists_restrict_eq (hA.union hB)
    ⟨_,hf.domRestrict⟩
  have e (x : ℝ × ℂ) (hx : x ∈ A ∪ B) : F x = f x :=
    DFunLike.congr_fun hF ⟨x,hx⟩
  refine ⟨F,fun x hx => (e x (Or.inr hx)).trans (ite_eq_left hx),fun u hu => ?_⟩
  exact (e _ (Or.inl ((L.mem_ray b).mpr ⟨u,hu,rfl⟩))).trans (fa _ hu)

private theorem parameter :
    ∃ P : C(ℝ × ℂ,ℝ), (∀ x, L.last b ≤ P x) ∧
      (∀ x, x.1 ≤ b → P x = L.last b) ∧
      (∀ u, L.last b ≤ u → P (L.point u) = u) ∧
      (∀ x, b < x.1 → x.1 - η ≤ P x ∧ P x ≤ x.1 + η) := by
  obtain ⟨F,hB,hA⟩ := L.parameter_extension b
  let P : C(ℝ × ℂ,ℝ) :=
    ⟨fun x => max (L.last b) (max (x.1 - η) (min (x.1 + η) (F x))),by fun_prop⟩
  refine ⟨P,fun x => le_max_left _ _,?_,?_,?_⟩
  · intro x hx
    apply max_eq_left
    refine max_le ?_ ((min_le_right _ _).trans (hB x hx).le)
    have he := L.below (L.last b)
    rw [L.last_eq] at he
    linarith
  · intro u hu
    change max (L.last b) (max (L.height u - η) (min (L.height u + η) (F (L.point u)))) = u
    rw [hA _ hu,min_eq_right (by linarith [L.above u] : u ≤ L.height u + η),
      max_eq_right (by linarith [L.below u] : L.height u - η ≤ u),max_eq_right hu]
  · intro x hx
    exact ⟨le_max_of_le_right (le_max_left _ _),
      max_le (by linarith [L.last_bound b]) (max_le (by linarith [L.positive]) (min_le_left _ _))⟩

/-- The straight motion preserves each closed obstacle, sends the larger
one into the smaller one at the final time, and has bounded displacement
whenever a moving point of the larger obstacle lies in the open complement. -/
theorem motion (hr : 0 < r) (hr' : r < 1) (h : L.Within b r) :
    let X := Collar.region b (diskIncl '' L.positiveRay b)
    let Y := Collar.shell b r
    ∃ (R : ℝ) (H : C(ℝ × (ℝ × ℂ), ℝ × ℂ)), 0 < R ∧
      (∀ x, H (0,x) = x) ∧
      (∀ t ∈ Icc (0:ℝ) 1, MapsTo (atTime H t) Xᶜ Xᶜ) ∧
      (∀ t ∈ Icc (0:ℝ) 1, MapsTo (atTime H t) Yᶜ Yᶜ) ∧
      MapsTo (atTime H 1) Yᶜ Xᶜ ∧
      (∀ t ∈ Icc (0:ℝ) 1, ∀ y ∈ Yᶜ, atTime H t y ∈ X → ‖atTime H t y - y‖ < R) := by
  obtain ⟨P,hP,hB,hA,hW⟩ := L.parameter b
  let H : C(ℝ × (ℝ × ℂ), ℝ × ℂ) :=
    ⟨fun p => (1-p.1) • p.2 + p.1 • L.point (P p.2),by fun_prop⟩
  have low (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (x : ℝ × ℂ) (hx : x.1 ≤ b) :
      (atTime H t x).1 ≤ b := by
    change (1-t)*x.1 + t*L.height (P x) ≤ b
    rw [hB x hx,L.last_eq]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hx)]
  have inside (y : ℝ × ℂ) (hy : y ∈ (Collar.shell b r)ᶜ) (he : b < y.1) :
      ‖y.2‖ ≤ r := le_of_not_gt (fun e => hy ⟨he,e⟩)
  refine ⟨2*η + 2 + r,H,by linarith [L.positive],?_,?_,?_,?_,?_⟩
  · intro x
    simp [H]
  · intro t ht x hx he
    have high : b < x.1 := lt_of_not_ge (fun e => he.1.not_ge (low t ht x e))
    have hmem : x ∈ diskIncl '' L.positiveRay b := by
      by_contra hn
      exact hx ⟨high,hn⟩
    obtain ⟨u,hu,rfl⟩ := (L.mem_ray b).mp hmem
    have fix : atTime H t (L.point u) = L.point u := by
      change (1-t) • L.point u + t • L.point (P (L.point u)) = _
      rw [hA u hu,← add_smul,sub_add_cancel,one_smul]
    exact he.2 (fix.symm ▸ hmem)
  · intro t ht y hy he
    have high : b < y.1 := lt_of_not_ge (fun e => he.1.not_ge (low t ht y e))
    have hs : (atTime H t y).2 ∈ Metric.closedBall (0 : ℂ) r :=
      convex_closedBall _ _ (mem_closedBall_zero_iff.mpr (inside y hy high))
        (mem_closedBall_zero_iff.mpr (L.within_closed b h (hP y)))
        (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
    exact he.2.not_ge (mem_closedBall_zero_iff.mp hs)
  · intro y _ he
    apply he.2
    rw [show atTime H 1 y = L.point (P y) by simp [atTime,H]]
    exact (L.mem_ray b).mpr ⟨P y,hP y,rfl⟩
  · intro t ht y hy he
    have high : b < y.1 := lt_of_not_ge (fun e => he.1.not_ge (low t ht y e))
    have heq : atTime H t y - y = t • (L.point (P y) - y) := by
      change (1-t) • y + t • L.point (P y) - y = _
      rw [sub_smul,one_smul,smul_sub]
      abel
    rw [heq,norm_smul,Real.norm_of_nonneg ht.1]
    apply lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2)
    rw [Prod.norm_def]
    apply max_lt
    · change ‖L.height (P y) - y.1‖ < _
      rw [Real.norm_eq_abs]
      have ⟨h₁,h₂⟩ := hW y high
      exact abs_lt.mpr ⟨by linarith [L.above (P y)], by linarith [L.below (P y)]⟩
    · change ‖(L.curve (P y)).2.val - y.2‖ < _
      apply lt_of_le_of_lt (norm_sub_le _ _)
      linarith [L.within_closed b h (hP y),inside y hy high,L.positive]

end
end WildKnot.Cut.Line
