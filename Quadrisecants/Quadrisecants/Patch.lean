import Quadrisecants.Ambient
import Quadrisecants.Stages

/-!
# Exactly which pairs does an opening remove?

Each noncentral point tracked by a chart is either represented at a
positive radius by a parameter of the chart data, or its direction is
outside the chart altogether. The compact parameter space can include
points representing limiting visits at radius zero.
-/

noncomputable section
namespace Quadrisecants.Patch

open Set Quadrisecants.Realize Quadrisecants.Cone Quadrisecants.Ambient
open Quadrisecants.OpeningData Quadrisecants.Columns
open Quadrisecants.Pipeline Quadrisecants.Obstruction Quadrisecants.Angular

variable {E T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace T]
variable {φ : Coord → Coord → E} {R δ η : ℝ} {p : Paths T R} {e : E ≃ₜ E}

def Represents (φ : Coord → Coord → E) (p : Paths T R) (v : E) (i : T) : Prop :=
  0 < (p.r i : ℝ) ∧ v = point φ (p.x i,p.r i) (p.y i)

def Outside (φ : Coord → Coord → E) (v : E) : Prop :=
  v ≠ 0 ∧ direction v ∉ range (Function.uncurry φ)

def Covered (φ : Coord → Coord → E) (p : Paths T R) (v : E) : Prop :=
  (∃ i, Represents φ p v i) ∨ Outside φ v

/-- Two visits assigned to opposite sides of an active contact.
On an equal-direction pair the horizontal coordinates agree automatically. -/
def Split (φ : Coord → Coord → E) (p : Paths T R) (v w : E) : Prop :=
  ∃ i j, Represents φ p v i ∧ Represents φ p w j ∧
    ((p.x i : ℝ),0) ∈ p.P ∧ (p.y i : ℝ) = 0 ∧ 0 < p.mask.val (p.x i) ∧ ¬(i ∈ p.U ↔ j ∈ p.U)

variable (hc : Chart φ) {hη : 0 < η} {hη' : η < 1/2}
    (he : Action φ (p.track hη hη').data δ e)

include hc in
theorem represented {v : E} {i : T} (hi : Represents φ p v i) :
    direction v = φ (p.x i) (p.y i) := by
  rw [hi.2]
  exact direction_point hc hi.1 _

include hc he in
theorem moved {v : E} {i : T} (hi : Represents φ p v i) :
    direction (e v) = φ (p.x i) ((p.track hη hη').opened i) := by
  have hh := he.acts _ _ _ ((p.track hη hη').mem_data i)
  rw [hi.2]
  change direction (e (point φ ((p.track hη hη').base i) ((p.track hη hη').y i))) = _
  rw [hh]
  exact direction_point hc hi.1 _

include hc he in
theorem outside {v : E} (h : Outside φ v) : e v = v := by
  apply he.outside
  rintro ⟨b,y,rfl⟩
  rcases b.2.property.1.eq_or_lt with hr|hr
  · exact h.1 (point_zero φ hr.symm _)
  · exact h.2 ⟨(b.1,y),(direction_point hc hr y).symm⟩

include hc he in
theorem direction_eq_iff {v w : E} (hv : Covered φ p v) (hw : Covered φ p w) :
    direction (e v) = direction (e w) ↔ direction v = direction w ∧ ¬Split φ p v w := by
  have coords {i j : T} (hi : Represents φ p v i) (hj : Represents φ p w j) :
      direction (e v) = direction (e w) ↔ direction v = direction w ∧
        (((p.x i : ℝ),0) ∈ p.P → (p.y i : ℝ) = 0 → 0 < p.mask.val (p.x i) →
          (i ∈ p.U ↔ j ∈ p.U)) := by
    rw [moved hc he hi,moved hc he hj,represented hc hi,represented hc hj]
    have inj (x y z w : Coord) : φ x y = φ z w ↔ (x,y) = (z,w) :=
      show Function.uncurry φ (x,y) = Function.uncurry φ (z,w) ↔ (x,y) = (z,w)
        from hc.injective.eq_iff
    rw [inj,inj]
    exact p.angular_eq_iff hη hη'
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · rcases hv with ⟨i,hi⟩|h₁ <;> rcases hw with ⟨j,hj⟩|h₂
      · exact ((coords hi hj).mp h).1
      · rw [outside hc he h₂,moved hc he hi] at h
        exact (h₂.2 ⟨(p.x i,_),h⟩).elim
      · rw [outside hc he h₁,moved hc he hj] at h
        exact (h₁.2 ⟨(p.x j,_),h.symm⟩).elim
      · rwa [outside hc he h₁,outside hc he h₂] at h
    · rintro ⟨i,j,hi,hj,hx,hy,ha,hn⟩
      exact hn (((coords hi hj).mp h).2 hx hy ha)
  · rintro ⟨h,hn⟩
    rcases hv with ⟨i,hi⟩|h₁ <;> rcases hw with ⟨j,hj⟩|h₂
    · exact (coords hi hj).mpr ⟨h,fun hx hy ha => by
        by_contra hno
        exact hn ⟨i,j,hi,hj,hx,hy,ha,hno⟩⟩
    · rw [represented hc hi] at h
      exact (h₂.2 ⟨(p.x i,_),h⟩).elim
    · rw [represented hc hj] at h
      exact (h₁.2 ⟨(p.x j,_),h.symm⟩).elim
    · rwa [outside hc he h₁,outside hc he h₂]

variable [CompactSpace T]

include hc in
/-- This step takes place in the whole ambient space. The equality
describes the complete new pair set, including contacts outside the
chosen patch and all pairs with one visit in another chart. -/
theorem open_arc (p : Paths T R) (hR : 0 ≤ R) (hδ : 0 < δ)
    (γ : ℝ → E) (c : ℝ) (h0 : γ 0 = 0)
    (hcover : ∀ t ∈ punctured (-c) c 0, Covered φ p (γ t)) :
    ∃ e : E ≃ₜ E, e 0 = 0 ∧ UniformContinuous e.symm ∧
      (∀ x, ‖e x‖ = ‖x‖) ∧ (∀ x, dist x (e x) ≤ δ) ∧
      (∀ x, dist (direction x) (direction (e x)) ≤ δ) ∧
      rayPairs (e ∘ γ) c = rayPairs γ c \ {q | Split φ p (γ q.1) (γ q.2)} := by
  obtain ⟨η,hη,hη',e,he,_⟩ := opening hc p hR hδ
  refine ⟨e,he.fixes_zero,he.uc,he.norm,he.move,he.angle,?_⟩
  have iff (u v : ℝ) (hu : u ∈ punctured (-c) c 0) (hv : v ∈ punctured (-c) c 0) :
      angular (e ∘ γ) ((e ∘ γ) 0) u = angular (e ∘ γ) ((e ∘ γ) 0) v ↔
      angular γ (γ 0) u = angular γ (γ 0) v ∧ ¬Split φ p (γ u) (γ v) := by
    simp only [angular,Function.comp_apply,h0,he.fixes_zero,sub_zero]
    exact direction_eq_iff hc he (hcover _ hu) (hcover _ hv)
  ext q
  constructor
  · intro h
    have ho := (iff _ _ h.1.1 h.1.2).mp h.2.2
    exact ⟨⟨h.1,h.2.1,ho.1⟩,ho.2⟩
  · rintro ⟨⟨⟨hu,hv⟩,hlt,h⟩,hn⟩
    exact ⟨⟨hu,hv⟩,hlt,(iff _ _ hu hv).mpr ⟨h,hn⟩⟩

end Quadrisecants.Patch
