module

public import WildKnot.SubcomplexGauge
public import WildKnot.MayerVertices
public import WildKnot.AngularAxis

@[expose] public section

/-!
# Changing the angular representative in an interior complex

Let q and p be two angles with q = p + g modulo one, where g is a bounded
continuous real function. Lift q and p independently on each simplex.
The integer q̃ − p̃ − g is constant on a simplex, but may be unbounded as
the simplex varies. It gives precisely the sheet correction in the change
of frame. The filtration bound uses only the bound on g.
-/

namespace WildKnot.Chains
open MV Topology Filter
noncomputable section

/-- Two angular functions with a bounded real lift of their difference. -/
structure AngularChange (X : Type) [TopologicalSpace X] where
  q : X → Angle
  p : X → Angle
  g : C(X,ℝ)
  B : ℝ
  bound : ∀ x, ‖g x‖ ≤ B
  congr : ∀ x, q x = p x + (g x : Angle)

/-- The compact neighborhood in the comparison of two angular axes supplies
the bounded real change. -/
theorem angularChange_of_valid {K : Curves} (he : IsEmbedding K) {q p : AngularAxis}
    (hq : AngularAxis.valid K q) (hp : AngularAxis.valid K p) :
    ∃ (s : BallFamily) (G : AngularChange s.outer),
      Set.range K ⊆ s.inner ∧ s.outer ⊆ q.domain ∩ p.domain ∧
      (∀ y, G.q y = q.angle y) ∧ (∀ y, G.p y = p.angle y) := by
  obtain ⟨s,g,B,hk,hs,hg⟩ := AngularAxis.common he hq hp
  exact ⟨s,⟨fun y => q.angle y,fun y => p.angle y,g,B,fun y => (hg y).1,
    fun y => (hg y).2⟩,hk,hs,fun _ => rfl,fun _ => rfl⟩

namespace AngularChange

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {G : AngularChange X} {ι κ α β : Type} {w : ι → ℝ} {v : κ → ℝ}
  {w' : α → ℝ} {v' : β → ℝ} {U : Set ι} {V : Set κ} {U' : Set α} {V' : Set β}
  {r : ℕ}

def minimum [CompactSpace Y] [Nonempty Y] (f : C(Y,ℝ)) : ℝ :=
  f (isCompact_univ.exists_isMinOn Set.univ_nonempty f.continuous.continuousOn).choose

theorem minimum_le [CompactSpace Y] [Nonempty Y] (f : C(Y,ℝ)) (x : Y) :
    minimum f ≤ f x :=
  (isCompact_univ.exists_isMinOn Set.univ_nonempty f.continuous.continuousOn).choose_spec.2
    (Set.mem_univ x)

theorem min_attained [CompactSpace Y] [Nonempty Y] (f : C(Y,ℝ)) : ∃ x, minimum f = f x :=
  ⟨_,rfl⟩

/-- A continuous integer-valued error on a connected simplex is constant. -/
theorem period_exists [ConnectedSpace Y] (f : C(Y,ℝ)) (h : ∀ y, (f y : Angle) = 0) :
    ∃ n : ℤ, ∀ y, f y = (n : ℝ) := by
  have values (y : Y) : ∃ n : ℤ, f y = (n : ℝ) := by
    obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff 1).mp (h y)
    exact ⟨n, by simpa [zsmul_eq_mul] using hn.symm⟩
  choose n hn using values
  have lc : IsLocallyConstant n := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [Metric.tendsto_nhds.mp (f.continuous.tendsto x) 1 one_pos] with y hy
    rw [Real.dist_eq,hn,hn,abs_lt] at hy
    have h₁ : (-1 : ℤ) < n y - n x := by exact_mod_cast hy.1
    have h₂ : n y - n x < 1 := by exact_mod_cast hy.2
    omega
  obtain ⟨x⟩ := (inferInstance : Nonempty Y)
  exact ⟨n x,fun y => (hn y).trans (congrArg Int.cast (lc.apply_eq_of_preconnectedSpace y x))⟩

/-- Coordinates on matched simplices, in a shared compact parameter space.
We use the same geometric simplex parametrization in both systems, after the
relabeling. The old and new lifts may use unrelated deck shifts. -/
structure Frames (G : AngularChange X) (Y : Type) [TopologicalSpace Y]
    [CompactSpace Y] [ConnectedSpace Y] (r : ℕ)
    (w : ι → ℝ) (v : κ → ℝ) (U : Set ι) (V : Set κ) where
  index : U ≃ V
  cell : U → C(Y,X)
  old : U → C(Y,ℝ)
  new : U → C(Y,ℝ)
  old_lift : ∀ i y, (old i y : Angle) = G.q (cell i y)
  new_lift : ∀ i y, (new i y : Angle) = G.p (cell i y)
  old_weight : ∀ i, w i.val = r * minimum (old i)
  new_weight : ∀ i, v (index i).val = r * minimum (new i)
  meridian : U → ℤ

namespace Frames
variable [CompactSpace Y] [ConnectedSpace Y] (F : Frames G Y r w v U V)

theorem sheet_exists (i : U) :
    ∃ n : ℤ, ∀ y, F.old i y - F.new i y - G.g (F.cell i y) = n := by
  apply period_exists (F.old i - F.new i - G.g.comp (F.cell i))
  intro y
  change ((F.old i y - F.new i y - G.g (F.cell i y) : ℝ) : Angle) = 0
  rw [AddCircle.coe_sub,AddCircle.coe_sub,F.old_lift,F.new_lift,G.congr]
  abel

def sheet (i : U) : ℤ := (F.sheet_exists i).choose

theorem difference (i : U) (y : Y) :
    F.old i y - F.new i y - G.g (F.cell i y) = F.sheet i :=
  (F.sheet_exists i).choose_spec y

theorem min_change (i : U) :
    |minimum (F.new i) + F.sheet i - minimum (F.old i)| ≤ G.B := by
  obtain ⟨x,hx⟩ := min_attained (F.new i)
  obtain ⟨y,hy⟩ := min_attained (F.old i)
  have bx := G.bound (F.cell i x)
  have by' := G.bound (F.cell i y)
  rw [Real.norm_eq_abs,abs_le] at bx by'
  rw [abs_le]
  exact ⟨by linarith [F.difference i x, minimum_le (F.old i) x],
    by linarith [F.difference i y, minimum_le (F.new i) y]⟩

def gauge : Gauge w v U V where
  index := F.index
  factor i := multiplier r (F.meridian i) (F.sheet i)
  nonzero i := multiplier_ne _ _ _
  loss := (r : ℝ) * G.B
  bound i := by
    rw [multiplier_order,F.new_weight,F.old_weight,Int.cast_mul,Int.cast_natCast]
    have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
    rw [show (r : ℝ) * minimum (F.new i) + (F.sheet i : ℝ) * r - r * minimum (F.old i) =
        r * (minimum (F.new i) + F.sheet i - minimum (F.old i)) by ring,
      abs_mul, abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left (F.min_change i) hr

variable [CompactSpace Z] [ConnectedSpace Z] (H : Frames G Z r w' v' U' V')

/-- The two matrix entries are compared at one point on the face.
The incidence scalar c includes the orientation sign. The two integer
meridional transports can differ by a change of frame. -/
def Face (A : Operator w w' 0) (B : Operator v v' 0) (i : U) (j : U') : Prop :=
  (A.entry i.val j.val = 0 ∧ B.entry (F.index i).val (H.index j).val = 0) ∨
    ∃ (y : Y) (z : Z) (c : Coeff) (k l a b : ℤ),
      F.cell i y = H.cell j z ∧
      F.old i y - H.old j z = a ∧ F.new i y - H.new j z = b ∧
      F.meridian i + l = H.meridian j + k ∧
      A.entry i.val j.val = c * multiplier r k a ∧
      B.entry (F.index i).val (H.index j).val = c * multiplier r l b

theorem compatible (A : Operator w w' 0) (B : Operator v v' 0)
    (h : ∀ i j, F.Face H A B i j) : F.gauge.Compatible H.gauge A B := by
  intro i j
  change multiplier r (F.meridian i) (F.sheet i) * B.entry (F.index i).val (H.index j).val =
    multiplier r (H.meridian j) (H.sheet j) * A.entry i.val j.val
  rcases h i j with ⟨ha,hb⟩ | ⟨y,z,c,k,l,a,b,he,ho,hn,hm,ha,hb⟩
  · rw [ha,hb,mul_zero,mul_zero]
  · have hf := F.difference i y
    rw [he] at hf
    have ht : F.sheet i + b = H.sheet j + a := by
      have h₁ : (F.sheet i : ℝ) + b = H.sheet j + (a : ℝ) := by
        linarith [H.difference j z]
      exact_mod_cast h₁
    rw [ha,hb,mul_left_comm _ c, ← multiplier_add,hm,ht,multiplier_add,mul_left_comm c]

end Frames
/-- The three degrees of simplex data needed for a common-interior comparison. -/
structure Matching (G : AngularChange X) (r : ℕ) {D E : Cells} (P : D.Part) (Q : E.Part) where
  Y₂ : Type
  Y₁ : Type
  Y₀ : Type
  [top₂ : TopologicalSpace Y₂]
  [top₁ : TopologicalSpace Y₁]
  [top₀ : TopologicalSpace Y₀]
  [compact₂ : CompactSpace Y₂]
  [compact₁ : CompactSpace Y₁]
  [compact₀ : CompactSpace Y₀]
  [connected₂ : ConnectedSpace Y₂]
  [connected₁ : ConnectedSpace Y₁]
  [connected₀ : ConnectedSpace Y₀]
  frame₂ : Frames G Y₂ r D.w₂ E.w₂ P.S₂ Q.S₂
  frame₁ : Frames G Y₁ r D.w₁ E.w₁ P.S₁ Q.S₁
  frame₀ : Frames G Y₀ r D.w₀ E.w₀ P.S₀ Q.S₀
  face₂ : ∀ i j, frame₂.Face frame₁ D.d₂ E.d₂ i j
  face₁ : ∀ i j, frame₁.Face frame₀ D.d₁ E.d₁ i j

namespace Matching

attribute [local instance] top₂ top₁ top₀ compact₂ compact₁ compact₀
  connected₂ connected₁ connected₀

variable {D E : Cells} {P : D.Part} {Q : E.Part} (M : Matching G r P Q)

def gauge : Cells.Part.Gauge P Q where
  g₂ := M.frame₂.gauge
  g₁ := M.frame₁.gauge
  g₀ := M.frame₀.gauge
  compat₂ := M.frame₂.compatible M.frame₁ _ _ M.face₂
  compat₁ := M.frame₁.compatible M.frame₀ _ _ M.face₁

def equiv : P.H₁ ≃ₗ[Coeff] Q.H₁ := M.gauge.equiv

include M in
/-- For one exponent, matching angular charts on a common interior give
presentations of the two total homologies with the same interior term. The
cost depends only on the exterior one-cell counts, even though the bound
on filtration loss grows with the exponent. -/
theorem common (U : D.Part) (V : E.Part) {a b cost : ℕ}
    (hu : U.S₁.Finite) (hv : V.S₁.Finite)
    (hcu : U.S₁.ncard ≤ cost) (hcv : V.S₁.ncard ≤ cost)
    (h₀ : Function.Surjective (U.inter P).complex.d₁)
    (h₀' : Function.Surjective (V.inter Q).complex.d₁)
    (su : (U.union P).H₁ ≃ₗ[Coeff] Vec a)
    (sv : (V.union Q).H₁ ≃ₗ[Coeff] Vec b) :
    ∃ c, Presentation cost c a ∧ Presentation cost c b :=
  (AxisCut.ofParts U P hu hcu h₀ su).common
    (AxisCut.ofParts V Q hv hcv h₀' sv) M.equiv

end Matching
end AngularChange
end
end WildKnot.Chains
