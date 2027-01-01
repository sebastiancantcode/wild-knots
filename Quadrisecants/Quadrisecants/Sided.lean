import Quadrisecants.ChartTrack
import Quadrisecants.Patch

/-!
# Sided angular charts give exact ambient moves

The geometric input only refers to directions, two open time sets and a
compact set of chart coordinates. The tracked subset of the arc, its
coordinate functions, and the ambient deformation are constructed here.
-/

noncomputable section
namespace Quadrisecants.Sided

open Set Realize OpeningData Columns Angular Obstruction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {γ : ℝ → E} {c R ε : ℝ}

def zero : Coord := ⟨0,by simp⟩

/-- The two paths may meet at a single parameter (a fold tip) provided
the mask vanishes there. Only their open, labelled pieces must be disjoint. -/
structure Layout (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  φ : Coord → Coord → E
  chart : Cone.Chart φ
  P : Set (ℝ × ℝ)
  compact : IsCompact P
  nonempty : P.Nonempty
  inside : ∀ x : Coord, ((x : ℝ),0) ∈ P → |(x : ℝ)| < 1
  mask : Mask
  I : Set ℝ
  J : Set ℝ
  oi : IsOpen I
  oj : IsOpen J
  sep : Disjoint I J

namespace Layout

variable (L : Layout E)

def active (v : E) : Prop :=
  ∃ x : Coord, ((x : ℝ),0) ∈ L.P ∧ 0 < L.mask.val x ∧ v = L.φ x zero

def cuts (γ : ℝ → E) : Set (ℝ × ℝ) :=
  {q | L.active (direction (γ q.1)) ∧ ¬(q.1 ∈ L.I ↔ q.2 ∈ L.I)}

structure Fits (γ : ℝ → E) (c : ℝ) : Prop where
  cover : ∀ t ∈ punctured (-c) c 0, L.active (direction (γ t)) → t ∈ L.I ∨ t ∈ L.J
  up : ∀ t ∈ punctured (-c) c 0, t ∈ L.I → ∀ x y, direction (γ t) = L.φ x y →
    ((x : ℝ),(y : ℝ)) ∈ L.P ∧ 0 ≤ (y : ℝ)
  down : ∀ t ∈ punctured (-c) c 0, t ∈ L.J → ∀ x y, direction (γ t) = L.φ x y →
    ((x : ℝ),(y : ℝ)) ∈ L.P ∧ (y : ℝ) ≤ 0

variable (d : ChartTrack.Data γ c L.φ R)
variable (hi : InjOn γ (Icc (-c) c)) (h0 : γ 0 = 0) (hf : L.Fits γ c)

include hi h0 in
private lemma in_times {t : ChartTrack.T γ c L.φ R} (ht : 0 < (d.r t : ℝ)) :
    t.val ∈ punctured (-c) c 0 :=
  ⟨t.property.1,fun he => ht.ne' ((d.zero_iff hi h0 t).mpr he)⟩

private lemma open_pos : IsOpen (positive d.r) :=
  isOpen_lt continuous_const d.continuous_r.subtype_val

def paths (hi : InjOn γ (Icc (-c) c)) (h0 : γ 0 = 0) (hf : L.Fits γ c) :
    Paths (ChartTrack.T γ c L.φ R) R where
  x := d.x
  y := d.y
  r := d.r
  continuous_x := d.continuous_x
  continuous_y := d.continuous_y
  continuous_r := d.continuous_r
  below := d.below
  embedded := d.embedded
  P := L.P
  compact := L.compact
  nonempty := L.nonempty
  inside := L.inside
  mask := L.mask
  U := positive d.r ∩ Subtype.val ⁻¹' L.I
  V := positive d.r ∩ Subtype.val ⁻¹' L.J
  up_open := (L.open_pos d).inter (L.oi.preimage continuous_subtype_val)
  down_open := (L.open_pos d).inter (L.oj.preimage continuous_subtype_val)
  separate := disjoint_left.mpr fun _ hu hv => disjoint_left.mp L.sep hu.2 hv.2
  cover := by
    intro t ht hx hy ha
    have hz : d.y t = zero := Subtype.ext hy
    have he : direction (γ t.val) = L.φ (d.x t) zero :=
      (d.direction_eq L.chart ht).trans (congrArg _ hz)
    exact (hf.cover _ (L.in_times d hi h0 ht) ⟨_,hx,ha,he⟩).imp
      (fun h => ⟨ht,h⟩) (fun h => ⟨ht,h⟩)
  up := fun t ht => hf.up _ (L.in_times d hi h0 ht.1) ht.2 _ _
    (d.direction_eq L.chart ht.1)
  down := fun t ht => hf.down _ (L.in_times d hi h0 ht.1) ht.2 _ _
    (d.direction_eq L.chart ht.1)

private theorem label {t : ℝ} (ht : t ∈ Icc (-c) c)
    {i : ChartTrack.T γ c L.φ R}
    (hp : Patch.Represents L.φ (L.paths d hi h0 hf) (γ t) i) :
    i ∈ (L.paths d hi h0 hf).U ↔ t ∈ L.I := by
  have he := d.time_eq hi ht (t := i) hp.2
  change 0 < (d.r i : ℝ) ∧ i.val ∈ L.I ↔ t ∈ L.I
  rw [he]
  exact and_iff_right hp.1

theorem split_iff (hbound : ∀ t ∈ Icc (-c) c, ‖γ t‖ < R)
    {q : ℝ × ℝ} (hq : q ∈ rayPairs γ c) :
    Patch.Split L.φ (L.paths d hi h0 hf) (γ q.1) (γ q.2) ↔ q ∈ L.cuts γ := by
  let p := L.paths d hi h0 hf
  have ht : direction (γ q.1) = direction (γ q.2) := by
    simpa only [angular,h0,sub_zero] using hq.2.2
  have rep {t} (ht : t ∈ punctured (-c) c 0) {x : Coord}
      (he : direction (γ t) = L.φ x zero) :
      ∃ i, Patch.Represents L.φ p (γ t) i := by
    rcases d.covered hi h0 hbound t ht with h|h
    · exact h
    · exact (h.2 ⟨(x,zero),he.symm⟩).elim
  constructor
  · rintro ⟨i,j,hi',hj,hx,hy,ha,hne⟩
    have hz : p.y i = zero := Subtype.ext hy
    have he : direction (γ q.1) = L.φ (p.x i) zero :=
      (Patch.represented L.chart hi').trans (congrArg _ hz)
    refine ⟨⟨_,hx,ha,he⟩,fun heq => hne ?_⟩
    exact (L.label d hi h0 hf hq.1.1.1 hi').trans
      (heq.trans (L.label d hi h0 hf hq.1.2.1 hj).symm)
  · rintro ⟨⟨x,hx,ha,he⟩,hne⟩
    obtain ⟨i,h₁⟩ := rep hq.1.1 he
    obtain ⟨j,h₂⟩ := rep hq.1.2 (ht.symm.trans he)
    have hxy : (p.x i,p.y i) = (x,zero) :=
      L.chart.injective ((Patch.represented L.chart h₁).symm.trans he)
    obtain ⟨hxi,hyi⟩ := Prod.mk.inj hxy
    refine ⟨i,j,h₁,h₂,?_,?_,?_,fun h => hne ?_⟩
    · exact (show ((p.x i : ℝ),0) ∈ L.P from hxi.symm ▸ hx)
    · exact congrArg Subtype.val hyi
    · exact (show 0 < L.mask.val (p.x i) from hxi.symm ▸ ha)
    · exact (L.label d hi h0 hf hq.1.1.1 h₁).symm.trans
        (h.trans (L.label d hi h0 hf hq.1.2.1 h₂))

include hi h0 hf in
/-- Exact deletion in the full ambient space. There are no data to
supply at the center, and no a priori bound on the arc is required. -/
theorem deform (hc : ContinuousOn γ (Icc (-c) c)) (hε : 0 < ε) :
    ∃ g : E ≃ₜ E, g 0 = 0 ∧ (∀ x, ‖g x‖ = ‖x‖) ∧ UniformContinuous g.symm ∧
      (∀ x, dist x (g x) ≤ ε) ∧ (∀ x, dist (direction x) (direction (g x)) ≤ ε) ∧
      rayPairs (g ∘ γ) c = rayPairs γ c \ L.cuts γ := by
  obtain ⟨M,hM⟩ := (isCompact_Icc.image_of_continuousOn hc.norm).bddAbove
  let R : ℝ := max M 0 + 1
  have hb (t) (ht : t ∈ Icc (-c) c) : ‖γ t‖ < R :=
    ((show ‖γ t‖ ≤ M from hM (mem_image_of_mem _ ht)).trans (le_max_left M 0)).trans_lt
      (lt_add_one _)
  have hR : 0 ≤ R := by unfold R; positivity
  let : CompactSpace (ChartTrack.T γ c L.φ R) := ChartTrack.compact_space L.chart hc R
  obtain ⟨d⟩ := ChartTrack.exists_data L.chart hc hi hb
  obtain ⟨g,hg,hu,hn,ha,hd,hp⟩ := Patch.open_arc L.chart (L.paths d hi h0 hf) hR hε
    γ c h0 (d.covered hi h0 hb)
  refine ⟨g,hg,hn,hu,ha,hd,?_⟩
  rw [hp]
  ext q
  simp only [mem_sdiff,mem_ofPred_eq]
  exact and_congr_right fun h => not_congr (L.split_iff d hi h0 hf hb h)

end Layout
end Quadrisecants.Sided
