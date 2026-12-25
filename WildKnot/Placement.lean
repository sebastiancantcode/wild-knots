module

public import WildKnot.Lift
public import WildKnot.Reduction
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section

/-!
# From a single thin tube to the nested construction

The stage type S can record the framing and the history of insertions.
A single admissible insertion is still geometric input. Uniform continuity,
choice of a common degree for a whole block, and summation of the angular
displacements are proved here.
-/

open Topology Set

namespace WildKnot

/-- Product coordinates on the current stage and a rule for a single insertion.
The rule permits a transverse compression and a thinner tube. The two size bounds
are in the coordinates of the immediate parent only. -/
structure Placement (S Z : Type*) [MetricSpace Z] where
  center : Z
  start : S
  degree : S → ℕ
  chart : S → C(Angle × Z, ℂ × ℝ)
  emb : ∀ s, IsEmbedding (chart s)
  f : C(Angle, ℝ)
  z : C(Angle, Z)
  pattern : IsEmbedding (Lift.base f z)
  one : ℕ → S → S → Prop
  place : ∀ (s : S) (r : ℕ), 0 < r → IsEmbedding (Lift.curve f z r) →
    ∀ ε : ℝ, 0 < ε → ∃ (u : S) (g : Angle × Z → Angle × Z),
      one r s u ∧ degree u = r ∧
      (∀ x, chart u x = chart s (g x)) ∧
      (∀ x, dist (g x).1 (Lift.angle f r x.1) < ε) ∧
      (∀ x, dist (g x).2 center < ε)

namespace Placement

noncomputable section
variable {S Z : Type*} [MetricSpace Z] (P : Placement S Z)

def Steps (r : ℕ) : ℕ → S → S → Prop
  | 0, s, u => s = u
  | n+1, s, u => ∃ v, P.one r s v ∧ Steps r n v u

theorem compose {r : ℕ} (hr : 0 < r) {δ : ℝ} (hd : 0 < δ)
    (ha : ∀ u, dist (Lift.angle P.f r u) u < δ) (n : ℕ) (s : S) :
    ∃ (u : S) (g : Angle × Z → Angle × Z),
      P.Steps r n s u ∧ (0 < n → P.degree u = r) ∧
      (∀ x, P.chart u x = P.chart s (g x)) ∧
      (∀ x, dist (g x).1 x.1 ≤ n * (2*δ)) ∧
      (0 < n → ∀ x, dist (g x).2 P.center < δ) := by
  induction n generalizing s with
  | zero => exact ⟨s,id,rfl,by simp,fun _ => rfl,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨v,g,hg,hv,eg,ag,tg⟩ := P.place s r hr
      (Lift.embeds P.f P.z P.pattern hr) δ hd
    obtain ⟨u,k,hk,hu,ek,ak,_⟩ := ih v
    refine ⟨u,g ∘ k,⟨v,hg,hk⟩,?_,fun x => (ek x).trans (eg _),?_,fun _ x => tg _⟩
    · intro _
      by_cases hn : 0 < n
      · exact hu hn
      · have eq : v = u := by simpa [Nat.eq_zero_of_not_pos hn, Steps] using hk
        exact eq ▸ hv
    · intro x
      change dist (g (k x)).1 x.1 ≤ _
      push_cast
      have h := dist_triangle (g (k x)).1 (Lift.angle P.f r (k x).1) (k x).1
      linarith [ag (k x), ha (k x).1, ak x, dist_triangle (g (k x)).1 (k x).1 x.1]

def param : Circle ≃ₜ Angle := (AddCircle.homeomorphCircle (one_ne_zero : (1:ℝ) ≠ 0)).symm

def core (s : S) : Curves where
  toFun x := P.chart s (param x,P.center)
  continuous_toFun := (P.chart s).continuous.comp (param.continuous.prodMk continuous_const)

theorem core_emb (s : S) : IsEmbedding (P.core s) := by
  apply IsClosedEmbedding.isEmbedding
  apply (P.core s).continuous.isClosedEmbedding
  intro x y h
  exact param.injective (congrArg Prod.fst ((P.emb s).injective h))

variable [CompactSpace Z]

/-- One admissible insertion, at an arbitrary scale, suffices for the finite
block hypothesis of the limiting embedding theorem. -/
def scheme : Scheme S where
  start := P.start
  degree := P.degree
  core := P.core
  tube s := Set.range (P.chart s)
  step n s u := P.Steps (P.degree u) n s u
  emb := P.core_emb
  inside s x := ⟨(param x,P.center),rfl⟩
  closed s := (isCompact_range (P.chart s).continuous).isClosed
  insert := by
    intro n s ε he
    obtain ⟨δ,hd,hc⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (P.chart s).continuous) ε he
    let a := δ / (4*((n:ℝ)+1))
    have hap : 0 < a := by unfold a; positivity
    have hadd : ((n:ℝ)+1)*(2*a) = δ/2 := by
      unfold a
      field_simp
      norm_num
    have had : a < δ := by nlinarith [show 0 ≤ (n:ℝ)*a by positivity]
    obtain ⟨r,hr,hsmall⟩ := Lift.small P.f (P.degree s) hap
    obtain ⟨u,g,hg,hu,eg,ag,tg⟩ := P.compose ((Nat.zero_le _).trans_lt hr) hap hsmall (n+1) s
    have hu' := hu (Nat.succ_pos n)
    have close (x : Angle × Z) : dist (P.chart u x) (P.chart s (x.1, P.center)) < ε := by
      rw [eg]
      apply hc
      rw [Prod.dist_eq, max_lt_iff]
      have h := ag x
      rw [Nat.cast_add, Nat.cast_one, hadd] at h
      exact ⟨h.trans_lt (half_lt_self hd), (tg (Nat.succ_pos n) x).trans had⟩
    refine ⟨u,by rw [hu']; exact hg, by rw [hu']; exact hr,?_,?_,?_⟩
    · rintro _ ⟨x,rfl⟩
      exact ⟨g x,(eg x).symm⟩
    · intro x
      rw [dist_comm]
      exact (close (param x,P.center)).le
    · rintro _ ⟨x,rfl⟩
      refine ⟨param.symm x.1,?_⟩
      change dist (P.chart u x) (P.chart s (param (param.symm x.1), P.center)) ≤ ε
      rw [param.apply_symm_apply]
      exact (close x).le

/-- The version with geometric coordinates only assumes a one-step placement
rule. It still needs the axis data and the identifications of the cut pieces. -/
theorem obstruction {A : Type*} (D : AxisData A) (axis : A)
    (R : Realization P.scheme D axis) : ImageGoal :=
  reduction_image P.scheme D axis R

end
end Placement
end WildKnot
