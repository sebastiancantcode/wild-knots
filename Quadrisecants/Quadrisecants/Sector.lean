import Quadrisecants.Realize

/-!
# The angular graph of an ambient height change

Use a closed relation to record angular coordinates even at radius zero.
At each positive radius the graph is single-valued in both directions.
All pairs of angles on a zero-radius fiber represent the same physical point.
-/

noncomputable section
namespace Quadrisecants.Sector

open Set Realize

variable {R ε : ℝ} {D : Set (Datum R)} {H : Box R ≃ₜ Box R}
variable {b : Base R} {y y' z z' : Coord}

def Graph (H : Box R ≃ₜ Box R) : Set (Datum R) :=
  {p | H (p.1,scale p.1 p.2.1) = (p.1,scale p.1 p.2.2)}

theorem mem_graph_iff : (b,y,z) ∈ Graph H ↔ H (b,scale b y) = (b,scale b z) := Iff.rfl

theorem mem_graph_symm_iff : (b,z,y) ∈ Graph H.symm ↔ (b,y,z) ∈ Graph H := by
  rw [mem_graph_iff,mem_graph_iff]
  exact ⟨fun h => by rw [← h,H.apply_symm_apply],
    fun h => by rw [← h,H.symm_apply_apply]⟩

theorem closed_graph (H : Box R ≃ₜ Box R) : IsClosed (Graph H) := by
  unfold Graph scale
  apply isClosed_eq <;> fun_prop

theorem compact_graph (H : Box R ≃ₜ Box R) : IsCompact (Graph H) :=
  (closed_graph H).isCompact

theorem subset_graph (h : Realizes D ε H) : D ⊆ Graph H := by
  rintro ⟨b,y,z⟩ hp
  exact h.prescribed hp

theorem mem_graph_zero (h : Realizes D ε H) (hr : (b.2 : ℝ) = 0) :
    (b,y,z) ∈ Graph H := by
  rw [mem_graph_iff,h.fixes_center hr]
  exact Prod.ext rfl (Subtype.ext ((scale_zero hr y).trans (scale_zero hr z).symm))

private theorem scale_injective (hr : 0 < (b.2 : ℝ)) : Function.Injective (scale b) := by
  intro u v he
  apply Subtype.ext
  exact mul_left_cancel₀ hr.ne' (congrArg Subtype.val he)

theorem output_unique (hp : (b,y,z) ∈ Graph H) (hq : (b,y,z') ∈ Graph H)
    (hr : 0 < (b.2 : ℝ)) : z = z' := by
  rw [mem_graph_iff] at hp hq
  exact scale_injective hr (congrArg Prod.snd (hp.symm.trans hq))

theorem input_unique (hp : (b,y,z) ∈ Graph H) (hq : (b,y',z) ∈ Graph H)
    (hr : 0 < (b.2 : ℝ)) : y = y' :=
  output_unique (mem_graph_symm_iff.mpr hp) (mem_graph_symm_iff.mpr hq) hr

/-- Every point outside the angular interval in a fiber is already
fixed. Injectivity therefore prevents any interior point escaping. -/
private theorem output_of (hbase : ∀ p, (H p).1 = p.1)
    (hfix : ∀ {b t}, Fixed b t → H (b,t) = (b,t))
    (b : Base R) (y : Coord) : ∃ z, (b,y,z) ∈ Graph H := by
  rcases b.2.property.1.eq_or_lt with hr | hr
  · exact ⟨y,hfix (.inr (.inr (hr.symm.trans_le (abs_nonneg _))))⟩
  let w := (H (b,scale b y)).2
  have he : H (b,scale b y) = (b,w) := Prod.ext (hbase _) rfl
  have hw : |(w : ℝ)| ≤ (b.2 : ℝ) := by
    by_contra! hout
    have hf : H (b,w) = (b,w) := hfix (.inr (.inr hout.le))
    have hw' : w = scale b y := congrArg Prod.snd (H.injective (hf.trans he.symm))
    rw [hw',coe_scale,abs_mul,abs_of_pos hr] at hout
    exact (not_lt.mpr (mul_le_of_le_one_right hr.le (abs_le.mpr y.property))) hout
  have hd : |(w : ℝ) / b.2| ≤ 1 := by
    rw [abs_div, abs_of_pos hr, div_le_one hr]
    exact hw
  refine ⟨⟨(w : ℝ) / b.2,abs_le.mp hd⟩, mem_graph_iff.mpr (he.trans ?_)⟩
  exact Prod.ext rfl (Subtype.ext (mul_div_cancel₀ (w : ℝ) hr.ne').symm)

theorem exists_output (h : Realizes D ε H) (b : Base R) (y : Coord) :
    ∃ z, (b,y,z) ∈ Graph H := output_of h.base h.fixed b y

theorem exists_input (h : Realizes D ε H) (b : Base R) (z : Coord) :
    ∃ y, (b,y,z) ∈ Graph H := by
  have hb (p : Box R) : (H.symm p).1 = p.1 := by
    have hp := (h.base (H.symm p)).symm
    rwa [H.apply_symm_apply] at hp
  have hf {b : Base R} {t : Level R} (ht : Fixed b t) : H.symm (b,t) = (b,t) := by
    apply H.injective
    rw [H.apply_symm_apply,h.fixed ht]
  obtain ⟨y,hy⟩ := output_of hb hf b z
  exact ⟨y,mem_graph_symm_iff.mp hy⟩

theorem mem_graph_face (h : Realizes D ε H)
    (hf : |(b.1 : ℝ)| = 1 ∨ |(y : ℝ)| = 1 ∨ (b.2 : ℝ) = R) :
    (b,y,y) ∈ Graph H := by
  apply h.fixed
  rcases hf with hx | hy | hr
  · exact .inl hx
  · refine .inr (.inr ?_)
    rw [coe_scale,abs_mul,hy,mul_one,abs_of_nonneg b.2.property.1]
  exact .inr (.inl hr)

theorem fixed (h : Realizes D ε H) (hp : (b,y,z) ∈ Graph H) (hr : 0 < (b.2 : ℝ))
    (hf : |(b.1 : ℝ)| = 1 ∨ |(y : ℝ)| = 1 ∨ (b.2 : ℝ) = R) : y = z :=
  output_unique (mem_graph_face h hf) hp hr

theorem fixed_output (h : Realizes D ε H) (hp : (b,y,z) ∈ Graph H) (hr : 0 < (b.2 : ℝ))
    (hf : |(b.1 : ℝ)| = 1 ∨ |(z : ℝ)| = 1 ∨ (b.2 : ℝ) = R) : y = z :=
  input_unique hp (mem_graph_face h hf) hr

theorem bound (h : Realizes D ε H) (hp : (b,y,z) ∈ Graph H) (hr : 0 < (b.2 : ℝ)) :
    |(z : ℝ) - y| ≤ ε := by
  have hb := (h.angular_bounds hr y).1
  rw [mem_graph_iff.mp hp] at hb
  change |(scale b z : ℝ) / b.2 - y| ≤ ε at hb
  rwa [coe_scale,mul_div_cancel_left₀ _ hr.ne'] at hb

end Quadrisecants.Sector
