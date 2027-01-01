import Quadrisecants.Repeated

/-!
# Radial graphs have flat interior points

Extend the positive radius on the compact angular image and divide by
the extension along each ray. The arc now lies on a round sphere. From
a point on that sphere each chord direction determines its other end,
so the existing angular straightening theorem applies at that point.
-/

namespace Quadrisecants.ConeContact

open Set Columns Wild
noncomputable section

section Scaling
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem same_direction (x : E) {r : ℝ} (hr : 0 < r) :
    direction (r • x) = direction x := by
  rw [direction, norm_smul_of_nonneg hr.le, mul_inv_rev, ← smul_smul,
    inv_smul_smul₀ hr.ne']
  rfl

/-- A positive continuous radius function defines coordinates on punctured space. -/
def rescale (r : C(E,ℝ)) (hr : ∀ v, 0 < r v) : OpenPartialHomeomorph E E := by
  have cd : ContinuousOn (direction : E → E) ({0} : Set E)ᶜ :=
    (continuousOn_id.norm.inv₀ (fun _ hx => norm_ne_zero_iff.mpr hx)).smul continuousOn_id
  have cr := r.continuous.comp_continuousOn cd
  exact {
    toFun := fun x => (r (direction x))⁻¹ • x
    invFun := fun y => r (direction y) • y
    source := ({0} : Set E)ᶜ
    target := ({0} : Set E)ᶜ
    map_source' := fun x hx => smul_ne_zero (inv_ne_zero (hr _).ne') hx
    map_target' := fun y hy => smul_ne_zero (hr _).ne' hy
    left_inv' := fun x _ => by
      rw [same_direction x (inv_pos.mpr (hr _)), smul_inv_smul₀ (hr _).ne']
    right_inv' := fun y _ => by
      rw [same_direction y (hr _), inv_smul_smul₀ (hr _).ne']
    open_source := isClosed_singleton.isOpen_compl
    open_target := isClosed_singleton.isOpen_compl
    continuousOn_toFun := (cr.inv₀ (fun _ _ => (hr _).ne')).smul continuousOn_id
    continuousOn_invFun := cr.smul continuousOn_id }

theorem radial_graph {a b : ℝ} {γ : ℝ → E} (hc : ContinuousOn γ (Icc a b))
    (hp : ∀ t ∈ Icc a b, 0 < ‖γ t‖) (hd : InjOn (direction ∘ γ) (Icc a b)) :
    ∃ e : OpenPartialHomeomorph E E, MapsTo γ (Icc a b) e.source ∧
      ∀ t ∈ Icc a b, e (γ t) = direction (γ t) := by
  let d : Icc a b → E := fun x => direction (γ x)
  have c : Continuous (fun x : Icc a b => γ x) :=
    continuousOn_iff_continuous_domRestrict.mp hc
  have cd : Continuous d := (c.norm.inv₀ (fun x => (hp x x.property).ne')).smul c
  have embed := cd.isClosedEmbedding
    (fun x y h => Subtype.ext (hd x.property y.property h))
  let f : C(Icc a b,ℝ) := ⟨fun x => ‖γ x‖, c.norm⟩
  obtain ⟨r,hr,eq⟩ := f.exists_extension_forall_mem_of_isClosedEmbedding
    (t := Ioi 0) (fun x => hp x x.property) ⟨1, (zero_lt_one : (0 : ℝ) < 1)⟩ embed
  refine ⟨rescale r hr, fun t ht => norm_pos_iff.mp (hp t ht), ?_⟩
  intro t ht
  have h : r (direction (γ t)) = ‖γ t‖ := congrFun eq ⟨t,ht⟩
  change (r (direction (γ t)))⁻¹ • γ t = ‖γ t‖⁻¹ • γ t
  rw [h]

end Scaling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem chord {p x : E} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1) (hne : x ≠ p) :
    ‖x - p‖ = -2 * inner ℝ (direction (x - p)) p := by
  have h := norm_add_sq_real (x - p) p
  rw [sub_add_cancel, hx, hp] at h
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  apply mul_left_cancel₀ hn
  rw [← mul_assoc, mul_right_comm, ← real_inner_smul_left,
    (direction_spec (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).2]
  linarith

/-- Rays from one point of the unit sphere meet the rest of it at most once. -/
theorem sphere_chord {p x y : E} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (nx : x ≠ p) (ny : y ≠ p) (h : direction (x - p) = direction (y - p)) : x = y := by
  have eq : ‖x - p‖ = ‖y - p‖ := by rw [chord hp hx nx, h, ← chord hp hy ny]
  have e := (direction_spec (norm_pos_iff.mpr (sub_ne_zero.mpr nx))).2
  rw [eq, h, (direction_spec (norm_pos_iff.mpr (sub_ne_zero.mpr ny))).2] at e
  exact sub_left_inj.mp e.symm

variable [FiniteDimensional ℝ E] [Nontrivial E]

theorem flat_spherical {B : ℝ} {γ : ℝ → E} (hB : 0 < B)
    (hc : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B))
    (hu : ∀ x ∈ Icc (-B) B, ‖γ x‖ = 1) :
    FlatAt (γ '' Icc (-B) B) (γ 0) := by
  have hz : (0 : ℝ) ∈ Icc (-B) B := ⟨neg_nonpos.mpr hB.le, hB.le⟩
  refine Repeated.flat_of_injOn hB hc hi ?_
  intro x hx y hy e
  exact hi hx.1 hy.1 (sphere_chord (hu _ hz) (hu _ hx.1) (hu _ hy.1)
    (hi.ne hx.1 hz hx.2) (hi.ne hy.1 hz hy.2) e)

theorem flat_of_direction {B : ℝ} {γ : ℝ → E} (hB : 0 < B)
    (hc : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B))
    (hp : ∀ t ∈ Icc (-B) B, 0 < ‖γ t‖) (hd : InjOn (direction ∘ γ) (Icc (-B) B)) :
    FlatAt (γ '' Icc (-B) B) (γ 0) := by
  obtain ⟨e,hs,he⟩ := radial_graph hc hp hd
  refine Rays.pull_flat e hs.image_subset (hs ⟨neg_nonpos.mpr hB.le, hB.le⟩) ?_
  rw [image_image]
  refine flat_spherical hB (e.continuousOn.comp hc hs) (e.injOn.comp hi hs) ?_
  intro t ht
  rw [he t ht]
  exact (direction_spec (hp t ht)).1

end
end Quadrisecants.ConeContact
