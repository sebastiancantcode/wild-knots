import Quadrisecants.Footprint
import Quadrisecants.Sided

/-!
# From two paths on opposite sides to an ambient deformation

All chart input concerns the angular projection. Two visits saturate a
fiber. Consequently, control of the two designated path pieces suffices
even if infinitely many other visits accumulate on them from the center.
-/
noncomputable section
namespace Quadrisecants.Windows

open Set Realize OpeningData Columns Angular Obstruction Families Matching
open Quadrisecants.Sided

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The compact path pieces K can include unlabeled tips. Every active
axis point in the pieces is a designated contact, and conversely. -/
structure Window (h : ℝ → E) (V : Set (ℝ × ℝ)) where
  φ : Coord → Coord → E
  chart : Cone.Chart φ
  K : Set ℝ
  compact : IsCompact K
  cont : ContinuousOn h K
  mask : Mask
  I : Set ℝ
  J : Set ℝ
  oi : IsOpen I
  oj : IsOpen J
  sep : Disjoint I J
  left : I ⊆ K
  right : J ⊆ K
  up : ∀ t ∈ I, ∀ x y, h t = φ x y → 0 ≤ (y : ℝ)
  down : ∀ t ∈ J, ∀ x y, h t = φ x y → (y : ℝ) ≤ 0
  axis : ∀ t ∈ K, ∀ x, h t = φ x Sided.zero →
    |(x : ℝ)| < 1 ∧ (0 < mask.val x → ∃ q ∈ V, h q.1 = h t)
  contacts : ∀ q ∈ V, q.1 ∈ I ∧ q.2 ∈ J ∧
    ∃ x, 0 < mask.val x ∧ h q.1 = φ x Sided.zero

variable {h : ℝ → E} {T : Set ℝ} {V : Set (ℝ × ℝ)}
variable {γ : ℝ → E} {c ε : ℝ}

def Window.layout (W : Window h V) : Layout E where
  φ := W.φ
  chart := W.chart
  P := Footprint.trace W.φ h W.K
  compact := Footprint.compact W.chart W.compact W.cont
  nonempty := Footprint.nonempty _ _ _
  inside := by
    intro x hx
    obtain ⟨t,ht,he⟩ := Footprint.axis.mp hx
    exact (W.axis t ht x he).1
  mask := W.mask
  I := W.I
  J := W.J
  oi := W.oi
  oj := W.oj
  sep := W.sep

theorem Window.active_iff (W : Window h V) (v : E) :
    W.layout.active v ↔ ∃ q ∈ V, h q.1 = v := by
  constructor
  · rintro ⟨x,hx,ha,rfl⟩
    obtain ⟨t,ht,he⟩ := Footprint.axis.mp
      (show ((x : ℝ),0) ∈ Footprint.trace W.φ h W.K from hx)
    obtain ⟨q,hq,eq⟩ := (W.axis t ht x he).2 ha
    exact ⟨q,hq,eq.trans he⟩
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨hl,_,x,ha,hh⟩ := W.contacts q hq
    exact ⟨x,Footprint.axis.mpr ⟨q.1,W.left hl,hh⟩,ha,hh⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- A repeated direction gives the full fiber even at a non-isolated
pair of parameters. -/
theorem full_fiber (htwo : ∀ v, {t ∈ T | h t = v}.encard ≤ 2)
    {q : ℝ × ℝ} (hq : q ∈ pairs h T) {t : ℝ} (ht : t ∈ T) (he : h q.1 = h t) :
    t = q.1 ∨ t = q.2 := by
  have hh : {q.1, q.2} = {s ∈ T | h s = h q.1} := by
    apply ((finite_singleton q.2).insert q.1).eq_of_subset_of_encard_le
    · exact pair_subset ⟨hq.1.1,rfl⟩ ⟨hq.1.2,hq.2.2.symm⟩
    rw [encard_pair hq.2.1.ne]
    exact htwo _
  exact show t ∈ ({q.1,q.2} : Set ℝ) from hh.symm ▸ (show t ∈ {s ∈ T | h s = h q.1}
    from ⟨ht,he.symm⟩)

theorem Window.occupies (W : Window h V) (htwo : ∀ v, {t ∈ T | h t = v}.encard ≤ 2)
    (hv : V ⊆ pairs h T) {t : ℝ} (ht : t ∈ T) (ha : W.layout.active (h t)) :
    t ∈ W.I ∨ t ∈ W.J := by
  obtain ⟨q,hq,he⟩ := (W.active_iff _).mp ha
  rcases full_fiber htwo (hv hq) ht he with rfl | rfl
  · exact .inl (W.contacts q hq).1
  · exact .inr (W.contacts q hq).2.1

def AtMostTwo (γ : ℝ → E) (c : ℝ) : Prop :=
  ∀ v, {t ∈ punctured (-c) c 0 | look γ t = v}.encard ≤ 2

theorem look_eq (h0 : γ 0 = 0) (t : ℝ) : look γ t = direction (γ t) := by
  simp only [look, angular,h0,sub_zero]

theorem Window.fits (W : Window (look γ) V) (h0 : γ 0 = 0)
    (htwo : AtMostTwo γ c) (hv : V ⊆ rayPairs γ c) : W.layout.Fits γ c := by
  constructor
  · intro t ht ha
    rw [← look_eq h0] at ha
    exact W.occupies htwo hv ht ha
  · intro t _ ht x y he
    rw [← look_eq h0] at he
    exact ⟨Footprint.mem (W.left ht) he,W.up _ ht _ _ he⟩
  · intro t _ ht x y he
    rw [← look_eq h0] at he
    exact ⟨Footprint.mem (W.right ht) he,W.down _ ht _ _ he⟩

theorem Window.cuts_iff (W : Window (look γ) V) (h0 : γ 0 = 0)
    (htwo : AtMostTwo γ c) (hv : V ⊆ rayPairs γ c)
    {q : ℝ × ℝ} (hq : q ∈ rayPairs γ c) :
    q ∈ W.layout.cuts γ ↔ q ∈ V := by
  constructor
  · rintro ⟨ha,_⟩
    rw [← look_eq h0] at ha
    obtain ⟨p,hp,he⟩ := (W.active_iff _).mp ha
    exact unique_pair htwo (hv hp) hq he ▸ hp
  · intro h
    obtain ⟨h₁,h₂,_⟩ := W.contacts q h
    exact ⟨(W.active_iff _).mpr ⟨q,h,look_eq h0 _⟩,
      fun he => disjoint_left.mp W.sep (he.mp h₁) h₂⟩

def Delete (γ : ℝ → E) (c : ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ g : E ≃ₜ E, g 0 = 0 ∧ (∀ x, ‖g x‖ = ‖x‖) ∧
    UniformContinuous g.symm ∧ (∀ x, dist x (g x) ≤ ε) ∧
    (∀ x, dist (direction x) (direction (g x)) ≤ ε) ∧
    rayPairs (g ∘ γ) c = rayPairs γ c \ U

theorem delete_empty (hd : Disjoint (rayPairs γ c) V) : Delete γ c V := by
  intro ε hε
  refine ⟨Homeomorph.refl E,rfl,fun _ => rfl,uniformContinuous_id,
    fun x => by simpa using hε.le,fun x => by simpa using hε.le,?_⟩
  exact Subset.antisymm (fun _ h => ⟨h,disjoint_left.mp hd h⟩) sdiff_subset

theorem Window.delete (W : Window (look γ) V) (h0 : γ 0 = 0)
    (hc : ContinuousOn γ (Icc (-c) c)) (hi : InjOn γ (Icc (-c) c))
    (htwo : AtMostTwo γ c) (hv : V ⊆ rayPairs γ c) : Delete γ c V := by
  intro ε hε
  obtain ⟨g,hg,hn,hu,ha,hd,he⟩ :=
    W.layout.deform hi h0 (W.fits h0 htwo hv) hc hε
  refine ⟨g,hg,hn,hu,ha,hd,?_⟩
  rw [he]
  ext q
  simp only [mem_sdiff]
  exact and_congr_right fun h => not_congr (W.cuts_iff h0 htwo hv h)

end Quadrisecants.Windows
