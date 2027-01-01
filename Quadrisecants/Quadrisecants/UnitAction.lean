import Quadrisecants.Ambient

/-! A positive opening width gives a homeomorphism on the entire unit
chart. Track the square at radius one inside the cone of radius two. -/

noncomputable section
namespace Quadrisecants.UnitAction

open Set Realize Cone OpeningData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ : Coord → Coord → E} {ε : ℝ}

private def unitTrack (P : Profile ε) (hp : ∀ x, 0 < P.δ x) :
    Track (Coord × Coord) 2 ε where
  profile := P
  x := Prod.fst
  r _ := ⟨1, by norm_num⟩
  y := Prod.snd
  label _ := ⟨0, by norm_num⟩
  continuous_r := continuous_const
  continuous_x := continuous_fst.continuousOn
  continuous_y := continuous_snd.continuousOn
  below _ _ := by norm_num
  embedded := by
    intro t _ u _ h
    exact congrArg (fun p : Base 2 × Coord => (p.1.1, p.2)) h
  side t _ hd := ((hp t.1).ne' hd).elim

/-- Realize a given profile on the unit sphere without a smallness
condition on its prescribed displacement. -/
theorem extend (hc : Cone.Chart φ) (P : OpeningData.Profile ε) (hε : 0 ≤ ε)
    (hp : ∀ x, 0 < P.δ x) :
    ∃ H : E ≃ₜ E, (∀ v, ‖H v‖ = ‖v‖) ∧
      (∀ v, ‖v‖ = 1 → v ∉ range (Function.uncurry φ) → H v = v) ∧
      (∀ x y z : Coord, (z : ℝ) = Opening.value (P.a x) (P.δ x) 0 (y : ℝ) →
        H (φ x y) = φ x z) := by
  let c := unitTrack P hp
  obtain ⟨K, hK, _⟩ := c.realize (by norm_num) hε
  obtain ⟨hf, hs⟩ := Ambient.projections φ hK
  obtain ⟨hi, hj⟩ := Ambient.unique_projections hc K
  obtain ⟨H, he, hout, _⟩ := Glue.of_compact_graph
    (Ambient.compact_physical hc K) hf hs hi hj (Ambient.fixes_frontier hc hK)
  refine ⟨H, ?_, ?_, ?_⟩
  · intro v
    by_cases hv : v ∈ region φ 2
    · obtain ⟨b, y, rfl⟩ := hv
      obtain ⟨z, hz⟩ := Sector.exists_output hK b y
      have eq : H (point φ b y) = point φ b z := he _ ⟨(b,y,z), hz, rfl⟩
      rw [eq, norm_point hc, norm_point hc]
    · rw [hout v hv]
  · intro v hv hoff
    apply hout
    rintro ⟨b, y, rfl⟩
    rw [norm_point hc] at hv
    apply hoff
    refine ⟨(b.1, y), ?_⟩
    rw [point, hv, one_smul]
    rfl
  · intro x y z hz
    have hz' : z = c.opened (x,y) := Subtype.ext hz
    rw [hz']
    have eq : H (point φ (c.base (x,y)) y) = point φ (c.base (x,y)) (c.opened (x,y)) :=
      he _ ⟨c.point (x,y), Sector.subset_graph hK (c.mem_data (x,y)), rfl⟩
    change H ((1 : ℝ) • φ x y) = (1 : ℝ) • φ x (c.opened (x,y)) at eq
    simpa only [one_smul] using eq

end Quadrisecants.UnitAction
