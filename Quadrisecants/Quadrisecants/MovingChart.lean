import Quadrisecants.Window

/-! A chart on the sphere and its radial extension. A whole compact
family of points remains visible in the chart as the viewpoint moves. -/

namespace Quadrisecants.Family

open Set Columns Metric
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Chart

variable (H : Chart E) {v : E}

/-- The open cone of nonzero vectors whose directions lie in the chart. -/
def zone : Set E := {v | 0 < ‖v‖ ∧ direction v ∈ range H.ψ}

/-- Read the angular coordinate directly from a displacement vector. -/
def read (v : E) : ℂ := Function.invFun H.ψ (direction v)

private theorem open_cone {W : Set ℂ} (ho : IsOpen W) :
    IsOpen {v : E | 0 < ‖v‖ ∧ direction v ∈ H.ψ '' W} := by
  have he : {v : E | 0 < ‖v‖ ∧ direction v ∈ H.ψ '' W} =
      (fun v => v - H.ψ 0) ⁻¹' (Secant.model H.ψ '' (W ×ˢ Ioi (-1 : ℝ))) := by
    ext v
    constructor
    · rintro ⟨hp, x, hx, e⟩
      refine ⟨(x, ‖v‖ - 1), ⟨hx, show -1 < ‖v‖ - 1 by linarith⟩, ?_⟩
      simp only [Secant.model, e, show 1 + (‖v‖ - 1) = ‖v‖ by ring, (direction_spec hp).2]
    · rintro ⟨⟨x, r⟩, ⟨hx, hr⟩, e⟩
      have h : (1 + r) • H.ψ x = v := by
        simpa only [Secant.model, sub_add_cancel] using congrArg (fun u => u + H.ψ 0) e
      have hp : 0 < 1 + r := by
        change -1 < r at hr
        linarith
      have hn : ‖v‖ = 1 + r := by rw [← h, norm_smul_of_nonneg hp.le, H.unit, mul_one]
      have hv : 0 < ‖v‖ := hn.symm ▸ hp
      refine ⟨hv, x, hx, smul_right_injective E hp.ne' ?_⟩
      change (1 + r) • H.ψ x = (1 + r) • direction v
      rw [h, ← hn, (direction_spec hv).2]
  rw [he]
  exact (H.opened (W ×ˢ Ioi (-1 : ℝ)) (fun _ h => h.2) (ho.prod isOpen_Ioi)).preimage
    (continuous_id.sub continuous_const)

theorem open_zone : IsOpen H.zone := by
  simpa only [image_univ, zone] using H.open_cone isOpen_univ

theorem ψ_read_direction (hv : v ∈ H.zone) : H.ψ (H.read v) = direction v :=
  Function.invFun_eq hv.2

theorem ψ_read (hv : v ∈ H.zone) (hn : ‖v‖ = 1) : H.ψ (H.read v) = v := by
  rw [H.ψ_read_direction hv, direction, hn, inv_one, one_smul]

theorem ψ_mem_zone (x : ℂ) : H.ψ x ∈ H.zone := by
  refine ⟨by rw [H.unit]; exact zero_lt_one, x, ?_⟩
  rw [direction, H.unit, inv_one, one_smul]

@[simp] theorem read_ψ (x : ℂ) : H.read (H.ψ x) = x :=
  H.inj (H.ψ_read (H.ψ_mem_zone x) (H.unit x))

theorem direction_mem_zone (hv : v ∈ H.zone) : direction v ∈ H.zone :=
  H.ψ_read_direction hv ▸ H.ψ_mem_zone (H.read v)

theorem read_direction (hv : v ∈ H.zone) : H.read (direction v) = H.read v := by
  rw [← H.ψ_read_direction hv, H.read_ψ]

theorem continuousOn_read : ContinuousOn H.read H.zone := by
  refine (continuousOn_open_iff H.open_zone).mpr fun W ho => ?_
  have he : H.zone ∩ H.read ⁻¹' W = {v | 0 < ‖v‖ ∧ direction v ∈ H.ψ '' W} := by
    ext v
    constructor
    · exact fun hv => ⟨hv.1.1, H.read v, hv.2, H.ψ_read_direction hv.1⟩
    · rintro ⟨hp, x, hx, e⟩
      have hv : v ∈ H.zone := ⟨hp, x, e⟩
      exact ⟨hv, show H.read v ∈ W from (H.inj (e.trans (H.ψ_read_direction hv).symm)) ▸ hx⟩
  rw [he]
  exact H.open_cone ho

theorem open_range : IsOpen {v : sphere (0 : E) 1 | v.val ∈ range H.ψ} := by
  have he : {v : sphere (0 : E) 1 | v.val ∈ range H.ψ} =
      (Subtype.val : sphere (0 : E) 1 → E) ⁻¹' H.zone := by
    ext v
    constructor
    · rintro ⟨x, hx⟩
      exact (show v.val ∈ H.zone from hx ▸ H.ψ_mem_zone x)
    · exact fun hv => ⟨H.read v.val, H.ψ_read hv (mem_sphere_zero_iff_norm.mp v.property)⟩
  rw [he]
  exact H.open_zone.preimage continuous_subtype_val

theorem stable {T : Type*} [TopologicalSpace T] {S : Set T} {p : T → E}
    (hS : IsCompact S) (hp : ContinuousOn p S) (hz : MapsTo p S H.zone) :
    ∃ V : Set E, IsOpen V ∧ 0 ∈ V ∧ ∀ i ∈ S, ∀ y ∈ V, p i - y ∈ H.zone := by
  let O := {v : E × E | v.1 - v.2 ∈ H.zone}
  have ho : IsOpen O := H.open_zone.preimage (continuous_fst.sub continuous_snd)
  have hs : (p '' S) ×ˢ ({0} : Set E) ⊆ O := by
    rintro ⟨x,y⟩ ⟨⟨i,hi,rfl⟩,(rfl : y = 0)⟩
    show p i - 0 ∈ H.zone
    rw [sub_zero]
    exact hz hi
  obtain ⟨U,V,_,hV,hU,h0,hUV⟩ := generalized_tube_lemma
    (hS.image_of_continuousOn hp) isCompact_singleton ho hs
  exact ⟨V,hV,h0 (mem_singleton 0), fun i hi y hy => hUV (show (p i,y) ∈ U ×ˢ V from
    ⟨hU ⟨i,hi,rfl⟩,hy⟩)⟩

end Chart

namespace View

variable {H : Chart E} {K : Set E} {D C : Set Base} (p : View H K D)

theorem to_zone : MapsTo p.point D H.zone := fun i hi => ⟨p.pos i hi, p.x i, p.dir i hi⟩

theorem read_point {i : Base} (hi : i ∈ D) : H.read (p.point i) = p.x i :=
  H.inj ((H.ψ_read_direction (p.to_zone hi)).trans (p.dir i hi).symm)

theorem moving (hC : IsCompact C) (hc : C ⊆ D) :
    ∃ V : Set E, IsOpen V ∧ 0 ∈ V ∧
      ContinuousOn (fun z : Base × E => H.read (p.point z.1 - z.2)) (C ×ˢ V) ∧
      ∀ i ∈ C, ∀ y ∈ V, p.point i - y ∈ H.zone ∧ direction (p.point i - y) ∈ H.zone ∧
        H.ψ (H.read (p.point i - y)) = direction (p.point i - y) := by
  obtain ⟨V, ho, h0, hv⟩ := H.stable hC (p.cp.mono hc) (fun _ hi => p.to_zone (hc hi))
  refine ⟨V, ho, h0, ?_, fun i hi y hy => ⟨hv i hi y hy,
    H.direction_mem_zone (hv i hi y hy), H.ψ_read_direction (hv i hi y hy)⟩⟩
  have cp : ContinuousOn (fun z : Base × E => p.point z.1) (C ×ˢ V) :=
    p.cp.comp continuous_fst.continuousOn (fun _ hz => hc hz.1)
  exact H.continuousOn_read.comp (cp.sub continuous_snd.continuousOn)
    (fun z hz => hv z.1 hz.1 z.2 hz.2)

end View
end
end Quadrisecants.Family
