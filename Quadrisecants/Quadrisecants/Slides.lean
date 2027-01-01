import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Opposite column slides in Section 5.2

The closed column parameter has been rescaled to the unit interval.
The map `g` names the coordinates of points of the open source `X`.
In the application it is the inclusion of the preimage of the punctured
box. Hits are always tested on *full* columns, even outside that box.

For the lower face take `Side.up`, and for the upper face take `Side.down`.
The first slide stays on the inward side and avoids the chosen tail.
The opposite slide stays off the entire knot but may leave the half-space.
-/

noncomputable section

namespace Quadrisecants.Slides

open Set unitInterval

inductive Side where
  | up
  | down

namespace Side

def opposite : Side → Side
  | up => down
  | down => up

def cap : Side → I
  | up => 1
  | down => 0

/-- The closed part of the column from `t` to the specified cap. -/
def reaches (d : Side) (t s : I) : Prop :=
  match d with
  | up => t ≤ s
  | down => s ≤ t

theorem same_height {d : Side} {t s : I}
    (h : d.reaches t s) (k : d.opposite.reaches t s) : t = s := by
  cases d
  · exact le_antisymm h k
  · exact le_antisymm k h

theorem closed_reaches {Y : Type*} [TopologicalSpace Y] {t s : Y → I}
    (d : Side) (ht : Continuous t) (hs : Continuous s) :
    IsClosed {y | d.reaches (t y) (s y)} := by
  cases d
  · exact isClosed_le ht hs
  · exact isClosed_le hs ht

/-- Linear interpolation to the cap, with time `u` and starting height `t`. -/
def slide (d : Side) (u t : I) : I :=
  match d with
  | up => σ (σ u * σ t)
  | down => σ u * t

@[simp] theorem slide_zero (d : Side) (t : I) : d.slide 0 t = t := by
  cases d <;> simp [slide]

@[simp] theorem slide_one (d : Side) (t : I) : d.slide 1 t = d.cap := by
  cases d <;> simp [slide, cap]

theorem reaches_slide (d : Side) (u t : I) : d.reaches t (d.slide u t) := by
  cases d
  · exact le_symm_comm.mpr mul_le_right
  · exact mul_le_right

theorem continuous_slide {Y : Type*} [TopologicalSpace Y] {u t : Y → I}
    (d : Side) (hu : Continuous u) (ht : Continuous t) :
    Continuous (fun y => d.slide (u y) (t y)) := by
  have cm {a b : Y → I} (ha : Continuous a) (hb : Continuous b) :
      Continuous (fun y => a y * b y) :=
    (ha.subtype_val.mul hb.subtype_val).subtype_mk _
  cases d
  · exact continuous_symm.comp (cm (continuous_symm.comp hu) (continuous_symm.comp ht))
  · exact cm (continuous_symm.comp hu) ht

/-- The strict inward side of the face at level `a`. -/
def inward (d : Side) (a z : ℝ) : Prop :=
  match d with
  | up => a < z
  | down => z < a

theorem stay_inward {d : Side} {t s : I} {a : ℝ} {z : I → ℝ}
    (hz : Monotone z) (h : d.inward a (z t)) (hs : d.reaches t s) :
    d.inward a (z s) := by
  cases d
  · exact lt_of_lt_of_le h (hz hs)
  · exact lt_of_le_of_lt (hz hs) h

end Side

/-- For a height affine in the column parameter the order of the end values suffices. -/
theorem monotone_affine {z : I → ℝ} (ha : ∀ t : I, z t = z 0 + (t : ℝ) * (z 1 - z 0))
    (h : z 0 ≤ z 1) : Monotone z := by
  intro t s hts
  rw [ha t, ha s]
  exact add_le_add_right
    (mul_le_mul_of_nonneg_right (show (t : ℝ) ≤ s from hts) (sub_nonneg.mpr h)) _

variable {D E X : Type*} [TopologicalSpace D] [TopologicalSpace E] [TopologicalSpace X]
variable {f : C(D × I, E)} {g : C(X, D × I)} {J K U : Set E}

/-- Points whose column meets `J` on the way to the indicated cap. -/
def hit (d : Side) (f : C(D × I, E)) (g : C(X, D × I)) (J : Set E) : Set X :=
  {x | ∃ s : I, d.reaches (g x).2 s ∧ f ((g x).1, s) ∈ J}

/-- The whole closed segment in the given direction avoids the deleted set. -/
def clear (d : Side) (f : C(D × I, E)) (g : C(X, D × I)) (K : Set E) : Set X :=
  (hit d f g K)ᶜ

theorem closed_hit (d : Side) (f : C(D × I, E)) (g : C(X, D × I)) (hJ : IsClosed J) :
    IsClosed (hit d f g J) := by
  let R := {p : X × I | d.reaches (g p.1).2 p.2}
  let F := fun p : X × I => f ((g p.1).1, p.2)
  have hr : IsClosed R := d.closed_reaches (g.continuous.comp continuous_fst).snd continuous_snd
  have hf : Continuous F :=
    f.continuous.comp ((g.continuous.comp continuous_fst).fst.prodMk continuous_snd)
  have he : hit d f g J = Prod.fst '' (R ∩ F ⁻¹' J) := by
    ext x
    constructor
    · rintro ⟨s, hs, hj⟩
      exact ⟨(x, s), ⟨hs, hj⟩, rfl⟩
    · rintro ⟨⟨y, s⟩, ⟨hs, hj⟩, rfl⟩
      exact ⟨s, hs, hj⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ (hr.inter (hJ.preimage hf))

theorem open_clear (d : Side) (f : C(D × I, E)) (g : C(X, D × I)) (hK : IsClosed K) :
    IsOpen (clear d f g K) :=
  (closed_hit d f g hK).isOpen_compl

def OneHit (f : C(D × I, E)) (K : Set E) : Prop :=
  ∀ v : D, ∀ s t : I, f (v, s) ∈ K → f (v, t) ∈ K → s = t

/-- A tail hit forces the *opposite* segment to be clear of the full knot. -/
theorem hit_subset_opposite_clear (d : Side) (hJ : J ⊆ K) (hu : OneHit f K)
    (hx : ∀ x, f (g x) ∉ K) : hit d f g J ⊆ clear d.opposite f g K := by
  rintro x ⟨s, hs, hj⟩ ⟨t, ht, hk⟩
  have he := hu (g x).1 s t (hJ hj) hk
  subst t
  have es := Side.same_height hs ht
  exact hx x (by rw [← es] at hk; exact hk)

/-- The given restriction admits a nullhomotopy *in the indicated target*. -/
def ContractsOn (f : C(D × I, E)) (g : C(X, D × I)) (S : Set X) (V : Set E) : Prop :=
  ∃ h : C(S, V), (∀ x : S, (h x : E) = f (g x)) ∧ h.Nullhomotopic

/-- Slide to the cap, then use contractibility of the disk through which
the endpoint map factors. Only the cap and the swept segments have to lie in `V`. -/
theorem contracts_by_slide [ContractibleSpace D] (d : Side) {S : Set X} {V : Set E}
    (hcap : ∀ v, f (v, d.cap) ∈ V)
    (hsweep : ∀ x ∈ S, ∀ s : I, d.reaches (g x).2 s → f ((g x).1, s) ∈ V) :
    ContractsOn f g S V := by
  let p : C(S, D) := ⟨fun x => (g x).1, (g.continuous.comp continuous_subtype_val).fst⟩
  let e : C(D, V) := ⟨fun v => ⟨f (v, d.cap), hcap v⟩,
    (f.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  have h0 (x : S) : f (g x) ∈ V := by
    have h := hsweep x x.property _ (d.reaches_slide 0 (g x).2)
    simpa only [Side.slide_zero, Prod.mk.eta] using h
  let h : C(S, V) := ⟨fun x => ⟨f (g x), h0 x⟩,
    (f.continuous.comp (g.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  have hc : Continuous (fun y : I × S => g y.2) :=
    g.continuous.comp (continuous_subtype_val.comp continuous_snd)
  have hh : h.Homotopic (e.comp p) := by
    refine ⟨{
      toFun := fun y => ⟨f ((g y.2).1, d.slide y.1 (g y.2).2),
        hsweep y.2 y.2.property _ (d.reaches_slide y.1 (g y.2).2)⟩
      continuous_toFun := (f.continuous.comp
        (hc.fst.prodMk (d.continuous_slide continuous_fst hc.snd))).subtype_mk _
      map_zero_left := ?_
      map_one_left := ?_
    }⟩
    · intro x
      apply Subtype.ext
      change f ((g x).1, d.slide 0 (g x).2) = f (g x)
      rw [Side.slide_zero]
    · intro x
      apply Subtype.ext
      change f ((g x).1, d.slide 1 (g x).2) = f ((g x).1, d.cap)
      rw [Side.slide_one]
  have he : (e.comp p).Nullhomotopic :=
    ((id_nullhomotopic D).comp_right e).comp_left p
  obtain ⟨v, hv⟩ := he
  exact ⟨h, fun _ => rfl, v, hh.trans hv⟩

/-- A slide through the full knot complement, with no height restriction. -/
theorem contracts_clear [ContractibleSpace D] (d : Side)
    (g : C(X, D × I)) (hU : ∀ y, f y ∈ U) (hcap : ∀ v, f (v, d.cap) ∉ K) :
    ContractsOn f g (clear d f g K) (U \ K) := by
  refine contracts_by_slide d ?_ ?_
  · exact fun v => ⟨hU _, hcap v⟩
  intro x hx s hs
  exact ⟨hU _, fun hk => hx ⟨s, hs, hk⟩⟩

def inwardRegion (d : Side) (z : E → ℝ) (a : ℝ) (U : Set E) : Set E :=
  {y ∈ U | d.inward a (z y)}

/-- A slide through the tail complement. It may cross the rest of the knot. -/
theorem contracts_inward [ContractibleSpace D] (d : Side) {z : E → ℝ} {a : ℝ}
    (hU : ∀ y, f y ∈ U) (hz : ∀ v, Monotone (fun t => z (f (v, t))))
    (hx : ∀ x, d.inward a (z (f (g x))))
    (hcap : ∀ v, d.inward a (z (f (v, d.cap)))) (hmiss : ∀ v, f (v, d.cap) ∉ J) :
    ContractsOn f g (clear d f g J) (inwardRegion d z a U \ J) := by
  refine contracts_by_slide d ?_ ?_
  · exact fun v => ⟨⟨hU _, hcap v⟩, hmiss v⟩
  intro x hx' s hs
  exact ⟨⟨hU _, Side.stay_inward (hz (g x).1) (hx x) hs⟩, fun hj => hx' ⟨s, hs, hj⟩⟩

/-- One open neighborhood works simultaneously for all directions and
all tails outside the central strand. The proof excludes the image of
every full column meeting the closed remainder of the knot. -/
theorem common_neighborhood [CompactSpace D] [T2Space E] {A B : Set E} {p : E}
    (g : C(X, D × I)) (hu : OneHit f K) (hc : IsClosed (K \ A))
    (hp : p ∈ K ∩ A) (ho : IsOpen B) (hb : p ∈ B) :
    ∃ W : Set E, IsOpen W ∧ p ∈ W ∧ W ⊆ B \ (K \ A) ∧
      ∀ d : Side, ∀ J ⊆ K \ A, Disjoint (hit d f g J) ((f ∘ g) ⁻¹' W) := by
  let i := ContinuousMap.id (D × I)
  let T := hit .up f i (K \ A) ∪ hit .down f i (K \ A)
  have hT : IsClosed T := (closed_hit .up f i hc).union (closed_hit .down f i hc)
  have hfT : IsClosed (f '' T) := (hT.isCompact.image f.continuous).isClosed
  have hpT : p ∉ f '' T := by
    rintro ⟨⟨v, t⟩, ht, rfl⟩
    have hs : ∃ s : I, f (v, s) ∈ K \ A := by
      rcases ht with ⟨s, _, hs⟩ | ⟨s, _, hs⟩ <;> exact ⟨s, hs⟩
    obtain ⟨s, hs⟩ := hs
    have he := hu v t s hp.1 hs.1
    subst s
    exact hs.2 hp.2
  refine ⟨(B \ (K \ A)) \ (f '' T), (ho.sdiff hc).sdiff hfT,
    ⟨⟨hb, fun h => h.2 hp.2⟩, hpT⟩, fun _ h => h.1, ?_⟩
  intro d J hJ
  apply disjoint_left.mpr
  rintro x ⟨s, hs, hj⟩ hx
  apply hx.2
  refine ⟨g x, ?_, rfl⟩
  cases d
  · exact Or.inl ⟨s, hs, hJ hj⟩
  · exact Or.inr ⟨s, hs, hJ hj⟩

/-- Both slides and the relative support conditions for a single face.
The restricted target in the first contraction removes only the tail. -/
theorem opposite_slides [ContractibleSpace D] (d : Side) {z : E → ℝ} {a : ℝ}
    (hK : IsClosed K) (hJ : IsClosed J) (hsub : J ⊆ K)
    (hu : OneHit f K) (hU : ∀ y, f y ∈ U) (hX : ∀ x, f (g x) ∉ K)
    (hcaps : ∀ c : Side, ∀ v, f (v, c.cap) ∉ K)
    (hz : ∀ v, Monotone (fun t => z (f (v, t))))
    (hx : ∀ x, d.inward a (z (f (g x))))
    (hcap : ∀ v, d.inward a (z (f (v, d.cap)))) :
    IsClosed (hit d f g J) ∧ IsOpen (clear d.opposite f g K) ∧
      hit d f g J ⊆ clear d.opposite f g K ∧
      ContractsOn f g (hit d f g J)ᶜ (inwardRegion d z a U \ J) ∧
      ContractsOn f g (clear d.opposite f g K) (U \ K) :=
  ⟨closed_hit d f g hJ, open_clear d.opposite f g hK,
    hit_subset_opposite_clear d hsub hu hX,
    contracts_inward d hU hz hx hcap (fun v h => hcaps d v (hsub h)),
    contracts_clear d.opposite g hU (hcaps d.opposite)⟩

end Quadrisecants.Slides
