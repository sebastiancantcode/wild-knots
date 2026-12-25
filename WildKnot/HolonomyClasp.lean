module

public import WildKnot.FramingWallAtlas
public import WildKnot.PathBarWalls
public import WildKnot.ClaspWallPaths
public import WildKnot.PathBarClaspQuotient
public import WildKnot.FramingWallCalibration
public import WildKnot.ClaspWallCodes

@[expose] public section

/-!
# A calibrated quotient from two wall crossings

The crossing equations express every arc in terms of meridians 2 and 6.
For surjectivity it suffices to cross one ordinary horizontal wall and the
meridional seam, returning through clear points. The exponent of the lifted
labels is compared locally to a real angular lift along a loop. Their
difference, corrected by the chosen angular representative, is constant.
-/

open Topology Set Filter unitInterval

namespace WildKnot.Clasp.Wall
open Holonomy Fox Pattern PathBar
noncomputable section

private theorem outgoing_mem (S : Subgroup Link) (a : Arc)
    (ha : gen a ∈ S) (ho : Link.word [over a] ∈ S) : gen (outgoing a) ∈ S := by
  rw [← mul_inv_cancel_right (gen (outgoing a)) (Link.word [over a]),conjugate]
  exact S.mul_mem (S.mul_mem ho ha) (S.inv_mem ho)

/-- The two meridians represented by the chosen crossings generate the
whole diagram group. -/
theorem generated (S : Subgroup Link) (h₂ : gen 2 ∈ S) (h₆ : gen 6 ∈ S) :
    ∀ g : Link, g ∈ S := by
  have hn (a : Arc) (h : gen a ∈ S) : Link.word [Letter.neg a] ∈ S := by
    rw [Link.negative]
    exact S.inv_mem h
  have h₃ : gen 3 ∈ S := outgoing_mem S 2 h₂ (hn 6 h₆)
  have h₄ : gen 4 ∈ S := outgoing_mem S 3 h₃ (hn 2 h₂)
  have h₅ : gen 5 ∈ S := outgoing_mem S 4 h₄ h₆
  have h₁ : gen 1 ∈ S := by
    rw [← mul_inv_cancel_right (gen 1) (gen 4),← rel1]
    exact S.mul_mem (S.mul_mem h₄ h₂) (S.inv_mem h₄)
  have h₀ : gen 0 ∈ S := outgoing_mem S 5 h₅ h₁
  have h₇ : gen 7 ∈ S := outgoing_mem S 6 h₆ (hn 2 h₂)
  have h₈ : gen 8 ∈ S := outgoing_mem S 7 h₇ h₅
  have hall : ∀ a, gen a ∈ S := by
    intro a
    fin_cases a <;> assumption
  intro g
  obtain ⟨w,rfl⟩ := (show Function.Surjective Link.word from Quotient.mk_surjective) g
  induction w with
  | nil => exact S.one_mem
  | cons l w ih =>
    rw [Link.word_cons]
    apply S.mul_mem _ ih
    cases l with
    | pos a => exact hall a
    | neg a => exact hn a (hall a)

variable (R : GRID Complement Link)

/-- The angular exponent follows the displacement of the representative
minus the displacement of the lift. -/
def LocallyCalibrated : Prop :=
  ∀ p, ∀ᶠ q in 𝓝 p,
    ↑(Link.exponent true (R.atlas.f p q) - Link.exponent true (R.atlas.f p p)) =
      (X q - X p - (delta p q).1) / 100

theorem calibrated_hom (hc : LocallyCalibrated R) {b : Complement} (g : Loops b) :
    Link.exponent true (R.atlas.hom b g) = -Cyclic.winding g := by
  obtain ⟨a,ha,h₀,h₁⟩ := Cyclic.exists_lift g
  let p := rep g
  let v := R.atlas.follow p (R.atlas.start b)
  let F (t : I) := (Link.exponent true (v t) : ℝ) - X (p t) / 100 + a t
  have hF : IsLocallyConstant F := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    have hδ : ∀ᶠ s in 𝓝 t, (delta (p t) (p s)).1 = 100 * (a s - a t) :=
      delta_lift p.toContinuousMap a ha t
    filter_upwards [R.atlas.follow_chart p (R.atlas.start b) (p t) t (R.mem_atlas _),
      (p.continuous.tendsto t).eventually (hc (p t)),hδ] with s hs he hd
    have he' := congrArg (Link.exponent true) hs
    change Link.exponent true (v s * (R.atlas.f (p t) (p s))⁻¹) =
      Link.exponent true (v t * (R.atlas.f (p t) (p t))⁻¹) at he'
    simp only [Link.exponent_mul,Link.exponent_inv] at he'
    have hr := congrArg (Int.cast : ℤ → ℝ) he'
    simp only [Int.cast_add,Int.cast_neg] at hr
    rw [Int.cast_sub,hd] at he
    unfold F
    linarith
  have H := hF.apply_eq_of_preconnectedSpace 0 1
  have v₀ : v 0 = 1 := by simp [v]
  have v₁ : v 1 = R.atlas.hom b g := rfl
  rw [show F 0 = (Link.exponent true (v 0) : ℝ) - X (p 0) / 100 + a 0 from rfl,
    show F 1 = (Link.exponent true (v 1) : ℝ) - X (p 1) / 100 + a 1 from rfl,
    h₀,h₁,v₀,v₁,p.source,p.target,Link.exponent_one,Int.cast_zero] at H
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_neg]
  linarith

variable (cd : ∀ p, R.code p = raw (X p) (Y p) (Z p)) (dd : R.delta = delta)

include cd in
theorem atlas_flat : R.atlas.Flat {p | clear p} := by
  intro p hp
  refine ⟨p,R.mem_atlas p,Eventually.of_forall ?_⟩
  intro q _
  simp [R.atlas_label,cd,clear_code p hp,Code.gauge]

include cd dd in
theorem local_calibration : LocallyCalibrated R := by
  intro p
  simpa only [R.atlas_label,cd,dd,delta_zero] using calibration p

/-- An upward crossing at the chosen ordinary horizontal wall. -/
def PassTwo : Prop :=
  ∃ p, X p = 55 ∧ Y p = 0 ∧ Z p = -7 ∧ ∀ U ∈ 𝓝 p,
    ∃ a b, clear a ∧ clear b ∧ JoinedIn U a b ∧ (delta p a).2 < 0 ∧ 0 < (delta p b).2

/-- A rightward crossing of the seam, above every strand. -/
def PassSix : Prop :=
  ∃ p, X p = 0 ∧ Y p = 5 ∧ Z p = 10 ∧ ∀ U ∈ 𝓝 p,
    ∃ a b, clear a ∧ clear b ∧ JoinedIn U a b ∧ (delta p a).1 < 0 ∧ 0 < (delta p b).1

include cd dd in
theorem atlas_two (h : PassTwo) : R.atlas.SingleWall {p | clear p} (gen 2) := by
  obtain ⟨p,hx,hy,hz,hp⟩ := h
  obtain ⟨a,b,ha,hb,hj,h₀,h₁⟩ := hp _ ((R.atlas.isOpen p).mem_nhds (R.mem_atlas _))
  refine ⟨p,a,b,ha,hb,hj,Or.inl ?_⟩
  simp [R.atlas_label,cd,dd,hx,hy,hz,code_two,Code.gauge,h₀,h₁.not_gt]

include cd dd in
theorem atlas_six (h : PassSix) : R.atlas.SingleWall {p | clear p} (gen 6) := by
  obtain ⟨p,hx,hy,hz,hp⟩ := h
  obtain ⟨a,b,ha,hb,hj,h₀,h₁⟩ := hp _ ((R.atlas.isOpen p).mem_nhds (R.mem_atlas _))
  refine ⟨p,a,b,ha,hb,hj,Or.inr ?_⟩
  simp [R.atlas_label,cd,dd,hx,hy,hz,code_six,Code.gauge,h₀,h₁.not_gt]

/-- The calibrated quotient of the actual fundamental group, with the
base point chosen in the clear region. -/
def quotient (cd : ∀ p, R.code p = raw (X p) (Y p) (Z p)) (dd : R.delta = delta)
    (join : ∀ {p q : Complement}, clear p → clear q → JoinedIn {p | clear p} p q)
    (two : PassTwo) (six : PassSix) : Epimorphism := by
  have hn : ∃ p, clear p := by
    obtain ⟨p,_,_,_,hp⟩ := two
    obtain ⟨a,_,ha,_⟩ := hp _ univ_mem
    exact ⟨a,ha⟩
  let b := hn.choose
  haveI : PathConnectedSpace Complement := complement_connected
  refine ⟨b,routes b,R.atlas.hom b,?_,calibrated_hom R (local_calibration R cd dd)⟩
  have hj : ∀ x ∈ {p | clear p}, JoinedIn {p | clear p} b x :=
    fun _ hx => join hn.choose_spec hx
  have hm {g : Link} (h : R.atlas.SingleWall {p | clear p} g) := R.atlas.wall_mem (atlas_flat R cd) hj h
  intro g
  exact MonoidHom.mem_range.mp (generated _ (hm (atlas_two R cd dd two))
    (hm (atlas_six R cd dd six)) g)

end
end WildKnot.Clasp.Wall
