import Quadrisecants.Glue
import Quadrisecants.Cone
import Quadrisecants.Motion
import Quadrisecants.Sector
import Quadrisecants.OpeningData

/-!
# Extending a box opening to the entire ambient space

Represent the change by its closed graph in physical coordinates. At
radius zero the input and output angular coordinates can be completely
unrelated. Both points nevertheless map to the same origin. This avoids
having to show continuity of a normalized chart map at zero.
-/

noncomputable section
namespace Quadrisecants.Ambient

open Set Quadrisecants.Realize Quadrisecants.Cone
open Quadrisecants.OpeningData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {R ε δ : ℝ} {φ : Coord → Coord → E} {D : Set (Datum R)} {H : Box R ≃ₜ Box R}

def physical (φ : Coord → Coord → E) (H : Box R ≃ₜ Box R) : Set (E × E) :=
  (fun p : Datum R => (point φ p.1 p.2.1, point φ p.1 p.2.2)) '' Sector.Graph H

theorem compact_physical (hc : Chart φ) (H : Box R ≃ₜ Box R) :
    IsCompact (physical φ H) := by
  have h := continuous_point (R := R) hc
  exact (Sector.compact_graph H).image
    ((h.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (h.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))

theorem projections (φ : Coord → Coord → E) (h : Realizes D ε H) :
    Prod.fst '' physical φ H = region φ R ∧ Prod.snd '' physical φ H = region φ R := by
  constructor
  · apply Subset.antisymm
    · rintro _ ⟨_,⟨⟨b,y,z⟩,_,rfl⟩,rfl⟩
      exact ⟨b,y,rfl⟩
    · rintro _ ⟨b,y,rfl⟩
      obtain ⟨z,hz⟩ := Sector.exists_output h b y
      exact ⟨_,⟨(b,y,z),hz,rfl⟩,rfl⟩
  · apply Subset.antisymm
    · rintro _ ⟨_,⟨⟨b,y,z⟩,_,rfl⟩,rfl⟩
      exact ⟨b,z,rfl⟩
    · rintro _ ⟨b,z,rfl⟩
      obtain ⟨y,hy⟩ := Sector.exists_input h b z
      exact ⟨_,⟨(b,y,z),hy,rfl⟩,rfl⟩

private theorem at_zero (hc : Chart φ) {b b' : Base R} {t t' : Coord}
    (he : point φ b t = point φ b' t') (hz : (b.2 : ℝ) = 0) (u u' : Coord) :
    point φ b u = point φ b' u' := by
  have hz' : (b'.2 : ℝ) = 0 := by
    rw [← norm_point hc b' t',← he,norm_point hc,hz]
  simp [point,hz,hz']

theorem unique_projections (hc : Chart φ) (H : Box R ≃ₜ Box R) :
    InjOn Prod.fst (physical φ H) ∧ InjOn Prod.snd (physical φ H) := by
  constructor
  · rintro _ ⟨⟨b,y,z⟩,hp,rfl⟩ _ ⟨⟨b',y',z'⟩,hq,rfl⟩ he
    change point φ b y = point φ b' y' at he
    apply Prod.ext he
    rcases b.2.property.1.eq_or_lt with hr|hr
    · exact at_zero hc he hr.symm z z'
    obtain ⟨rfl,rfl⟩ := Cone.unique hc hr he
    exact congrArg (point φ b) (Sector.output_unique hp hq hr)
  · rintro _ ⟨⟨b,y,z⟩,hp,rfl⟩ _ ⟨⟨b',y',z'⟩,hq,rfl⟩ he
    change point φ b z = point φ b' z' at he
    refine Prod.ext ?_ he
    rcases b.2.property.1.eq_or_lt with hr|hr
    · exact at_zero hc he hr.symm y y'
    obtain ⟨rfl,rfl⟩ := Cone.unique hc hr he
    exact congrArg (point φ b) (Sector.input_unique hp hq hr)

theorem fixes_frontier (hc : Chart φ) (h : Realizes D ε H) :
    ∀ x ∈ frontier (region φ R), (x,x) ∈ physical φ H := by
  intro x hx
  have hx' := (compact_region hc R).isClosed.frontier_subset hx
  obtain ⟨b,y,rfl⟩ := hx'
  obtain ⟨z,hz⟩ := Sector.exists_output h b y
  refine ⟨(b,y,z),hz,Prod.ext rfl ?_⟩
  rcases b.2.property.1.eq_or_lt with hr|hr
  · exact at_zero hc (b := b) (b' := b) (t := y) (t' := y) rfl hr.symm z y
  have hf := Cone.boundary hc hx
  have eq := Sector.fixed h hz hr
    (hf.imp_right fun h' => h'.imp_right fun h'' => h''.resolve_left hr.ne')
  exact congrArg (point φ b) eq.symm

/-- The global map realizes every requested datum, preserves all radii,
and is the identity off the chart truncated at radius R. -/
structure Action (φ : Coord → Coord → E) (D : Set (Datum R)) (δ : ℝ) (e : E ≃ₜ E) :
    Prop where
  acts : ∀ b y z, (b,y,z) ∈ D → e (point φ b y) = point φ b z
  outside : ∀ x ∉ region φ R, e x = x
  uc : UniformContinuous e.symm
  norm : ∀ x, ‖e x‖ = ‖x‖
  move : ∀ x, dist x (e x) ≤ δ
  angle : ∀ x, dist (Columns.direction x) (Columns.direction (e x)) ≤ δ

theorem Action.fixes_zero {e : E ≃ₜ E} (h : Action φ D δ e) : e 0 = 0 :=
  norm_eq_zero.mp ((h.norm 0).trans norm_zero)

theorem extend (hc : Chart φ) (R : ℝ) (hδ : 0 < δ) :
    ∃ ε > 0, ∀ {a : ℝ} {D : Set (Datum R)} {H : Box R ≃ₜ Box R}, a ≤ ε →
      Realizes D a H → ∃ e, Action φ D δ e := by
  obtain ⟨ε,hε,hm⟩ := Motion.uniform_motion hc.continuous hc.unit R hδ
  refine ⟨ε,hε,?_⟩
  intro a D H ha h
  obtain ⟨hf,hs⟩ := projections φ h
  obtain ⟨hi,hj⟩ := unique_projections hc H
  obtain ⟨e,he,hout,hu⟩ := Glue.of_compact_graph
    (compact_physical hc H) hf hs hi hj (fixes_frontier hc h)
  have bounds (x : E) : ‖e x‖ = ‖x‖ ∧ dist x (e x) ≤ δ ∧
      dist (Columns.direction x) (Columns.direction (e x)) ≤ δ := by
    by_cases hx : x ∈ region φ R
    · obtain ⟨b,y,rfl⟩ := hx
      obtain ⟨z,hz⟩ := Sector.exists_output h b y
      have eq : e (point φ b y) = point φ b z := he _ ⟨(b,y,z),hz,rfl⟩
      rw [eq]
      exact ⟨(norm_point hc b z).trans (norm_point hc b y).symm,
        hm b y z (fun hr => (Sector.bound h hz hr).trans ha)⟩
    · rw [hout x hx,dist_self,dist_self]
      exact ⟨rfl,hδ.le,hδ.le⟩
  exact ⟨e,fun b y z hp => he _ ⟨(b,y,z),Sector.subset_graph h hp,rfl⟩,
    hout,hu,fun x => (bounds x).1,fun x => (bounds x).2.1,fun x => (bounds x).2.2⟩

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]

/-- A contact chart with assigned sides yields an arbitrarily small
ambient homeomorphism acting as prescribed at every tracked point. -/
theorem opening (hc : Chart φ) (p : Paths T R) (hR : 0 ≤ R) (hδ : 0 < δ) :
    ∃ (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 2) (e : E ≃ₜ E),
      Action φ (p.track hη hη').data δ e ∧
      ∀ t, e (point φ ((p.track hη hη').base t) (p.y t)) =
        point φ ((p.track hη hη').base t) ((p.track hη hη').opened t) := by
  obtain ⟨ε,hε,he⟩ := extend hc R hδ
  let η := min (1/4 : ℝ) (ε/2)
  have hη : 0 < η := lt_min (by norm_num) (half_pos hε)
  have hη' : η < 1/2 := (min_le_left _ _).trans_lt (by norm_num)
  have ha : 2 * η ≤ ε := by linarith [show η ≤ ε/2 from min_le_right _ _]
  obtain ⟨H,hH,_⟩ := p.realize hη hη' hR
  obtain ⟨e,hh⟩ := he ha hH
  exact ⟨η,hη,hη',e,hh,fun t => hh.acts _ _ _ ((p.track hη hη').mem_data t)⟩

end Quadrisecants.Ambient
