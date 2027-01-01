import Quadrisecants.Slides
import Quadrisecants.Solid
import Quadrisecants.PatchCover

/-! The full secant columns in the unit interval parameter used for slides. -/

namespace Quadrisecants.Family.Patch
open Set Slides unitInterval Columns
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K L U O : Set E} {w : Window K} (P : Patch w L U)

def unitLevel (t : I) : ℝ := (1 - (t : ℝ)) * (-P.η) + t * P.η

@[simp] theorem unitLevel_zero : P.unitLevel 0 = -P.η := by simp [unitLevel]
@[simp] theorem unitLevel_one : P.unitLevel 1 = P.η := by simp [unitLevel]

theorem unitLevel_mem (t : I) : P.unitLevel t ∈ Icc (-P.η) P.η := by
  have h := P.height.1
  constructor
  · unfold unitLevel
    nlinarith [mul_nonneg t.property.1 h.le]
  · unfold unitLevel
    nlinarith [mul_nonneg (sub_nonneg.mpr t.property.2) h.le]

theorem unitLevel_injective : Function.Injective P.unitLevel := by
  intro s t e
  apply Subtype.ext
  apply mul_left_cancel₀ P.height.1.ne'
  unfold unitLevel at e
  linarith

abbrev Domain (O : Set E) := ↥(P.solid ∩ P.mapPoint ⁻¹' O)

def unitBox : C(P.R.base × I, E) where
  toFun x := P.mapPoint (x.1.val, P.unitLevel x.2)
  continuous_toFun := P.cont.comp_continuous (by unfold unitLevel; fun_prop)
    (fun x => ⟨x.1.property, P.unitLevel_mem x.2⟩)

def units (O : Set E) : C(P.Domain O, P.R.base × I) where
  toFun x := (⟨x.val.1, x.property.1.1⟩,
    ⟨(x.val.2 + P.η) / (2 * P.η), by
      have h := P.height.1
      have e : x.val.2 ∈ Icc (-P.η) P.η := x.property.1.2
      exact ⟨div_nonneg (by linarith [e.1]) (by positivity),
        (div_le_iff₀ (by positivity : 0 < 2 * P.η)).mpr (by linarith [e.2])⟩⟩)
  continuous_toFun := by fun_prop

theorem units_spec (x : P.Domain O) : P.unitBox (P.units O x) = P.mapPoint x.val := by
  have he : P.unitLevel (P.units O x).2 = x.val.2 := by
    change (1 - (x.val.2 + P.η) / (2 * P.η)) * (-P.η) +
      (x.val.2 + P.η) / (2 * P.η) * P.η = x.val.2
    have h := P.height.1
    field_simp
    ring
  change P.mapPoint (x.val.1, P.unitLevel (P.units O x).2) = _
  rw [he]

theorem box_maps (x : P.R.base × I) : P.unitBox x ∈ U :=
  P.maps (show (x.1.val, P.unitLevel x.2) ∈ P.solid from ⟨x.1.property, P.unitLevel_mem _⟩)

theorem box_caps (d : Side) (i : P.R.base) : P.unitBox (i,d.cap) ∉ L := by
  intro h
  have e := P.clearance _ i.property _ (P.unitLevel_mem d.cap) h
  have ht := P.height.1
  cases d <;> simp [Side.cap,abs_of_pos ht] at e <;> linarith

theorem box_one : OneHit P.unitBox L := by
  intro i s t hs ht
  let Z := hits (fun v : P.R.base => w.p.point v)
    (fun v : P.R.base => w.q.point v) P.η L
  have a : (i,P.unitLevel s) ∈ Z := mem_hits.mpr ⟨P.unitLevel_mem s,hs⟩
  have b : (i,P.unitLevel t) ∈ Z := mem_hits.mpr ⟨P.unitLevel_mem t,ht⟩
  obtain ⟨C, _, k, _, e⟩ := P.graph
  unfold Z at a b
  rw [e] at a b
  obtain ⟨v,hv⟩ := a
  obtain ⟨u,hu⟩ := b
  have ev : v = u := Subtype.ext ((congrArg Prod.fst hv).trans (congrArg Prod.fst hu).symm)
  subst u
  exact P.unitLevel_injective (congrArg Prod.snd (hv.symm.trans hu))

theorem box_monotone (z : E →ₗ[ℝ] ℝ)
    (hz : ∀ i : P.R.base, z (P.mapPoint (i.val,-P.η)) ≤ z (P.mapPoint (i.val,P.η)))
    (i : P.R.base) : Monotone (fun t => z (P.unitBox (i,t))) := by
  apply monotone_affine
  · intro t
    change z (P.mapPoint (i.val,P.unitLevel t)) = z (P.mapPoint (i.val,P.unitLevel 0)) +
      (t : ℝ) * (z (P.mapPoint (i.val,P.unitLevel 1)) - z (P.mapPoint (i.val,P.unitLevel 0)))
    rw [unitLevel_zero,unitLevel_one]
    unfold mapPoint point unitLevel
    rw [Secant.column_affine, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  · change z (P.mapPoint (i.val,P.unitLevel 0)) ≤ z (P.mapPoint (i.val,P.unitLevel 1))
    rw [unitLevel_zero,unitLevel_one]
    exact hz i

end
end Quadrisecants.Family.Patch
