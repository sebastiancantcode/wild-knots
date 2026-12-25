module

public import WildKnot.Lift
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-!
# Cutting the lifted line

Let Γ be the lift of a winding-one embedded circle into ℝ × Z. The parameter of
the last crossing of height b separates Γ into two closed rays. Inside the open
upper half-space these rays are disjoint. The positive ray becomes a proper line,
while the other ray misses the smaller half-space above b + 2η. The proof works
even if the height function has infinitely many crossings of b.
-/

open Topology Filter Set

namespace WildKnot.Cut

noncomputable section

variable {Z : Type*} [TopologicalSpace Z]

/-- Projection from the infinite cyclic covering space. -/
def down (p : ℝ × Z) : Angle × Z := (p.1, p.2)

/-- A lift of the parametrization in product coordinates. -/
def up (f : C(Angle, ℝ)) (z : C(Angle, Z)) : C(ℝ, ℝ × Z) where
  toFun u := (u + f (u : Angle), z (u : Angle))
  continuous_toFun := (continuous_id.add (f.continuous.comp
    (AddCircle.continuous_mk' _))).prodMk (z.continuous.comp (AddCircle.continuous_mk' _))

section Lift
variable (f : C(Angle, ℝ)) (z : C(Angle, Z))

theorem up_apply (u : ℝ) : up f z u = (u + f (u : Angle), z (u : Angle)) := rfl

theorem projects (u : ℝ) : down (up f z u) = Lift.base f z (u : Angle) :=
  Prod.ext (AddCircle.coe_add _ _ _) rfl

theorem period (u : ℝ) : up f z (u+1) = ((up f z u).1 + 1, (up f z u).2) := by
  simp [up_apply, add_right_comm]

theorem full : range (up f z) = down ⁻¹' range (Lift.base f z) := by
  ext ⟨a,w⟩
  constructor
  · rintro ⟨u,h⟩
    exact ⟨u,(projects f z u).symm.trans (congrArg down h)⟩
  · rintro ⟨u,h⟩
    have ha : u + (f u : Angle) = (a : Angle) := congrArg Prod.fst h
    have hw : z u = w := congrArg Prod.snd h
    have he : ((a - f u : ℝ) : Angle) = u := by
      rw [AddCircle.coe_sub, ← ha, add_sub_cancel_right]
    refine ⟨a - f u,?_⟩
    simp [up_apply, he, hw]

theorem inj (h : IsEmbedding (Lift.base f z)) : Function.Injective (up f z) := by
  intro u v he
  have hp := congrArg down he
  rw [projects,projects] at hp
  have hv := h.injective hp
  have e : u + f (u : Angle) = v + f (v : Angle) := congrArg Prod.fst he
  rw [hv] at e
  exact add_right_cancel e

end Lift

/-- Points of height strictly greater than b. -/
def upper (b : ℝ) : Set (ℝ × Z) := {p | b < p.1}

theorem upper_open (b : ℝ) : IsOpen (upper (Z := Z) b) :=
  isOpen_lt continuous_const continuous_fst

/-- A continuous injective parametrization with uniformly bounded horizontal error. -/
structure Line (Z : Type*) [TopologicalSpace Z] (η : ℝ) where
  curve : C(ℝ, ℝ × Z)
  injective : Function.Injective curve
  error : ∀ u, |(curve u).1 - u| < η

namespace Line
variable {η : ℝ}

/-- A parametrization on the circle produces a single lifted line. -/
def ofCircle (f : C(Angle, ℝ)) (z : C(Angle, Z)) (he : IsEmbedding (Lift.base f z))
    (hf : ∀ t, |f t| < η) : Line Z η where
  curve := up f z
  injective := inj f z he
  error u := by simp [up_apply, hf]

variable (L : Line Z η)

abbrev height (u : ℝ) := (L.curve u).1

include L in
theorem positive : 0 < η := (abs_nonneg _).trans_lt (L.error 0)

theorem above (u : ℝ) : u - η < L.height u := by
  unfold height
  linarith [(abs_lt.mp (L.error u)).1]

theorem below (u : ℝ) : L.height u < u + η := by
  unfold height
  linarith [(abs_lt.mp (L.error u)).2]

theorem cont : Continuous L.height := continuous_fst.comp L.curve.continuous

theorem tends_right : Tendsto L.height atTop atTop := by
  refine tendsto_atTop.mpr (fun b => ?_)
  filter_upwards [eventually_ge_atTop (b+η)] with u hu
  linarith [L.above u]

theorem tends_left : Tendsto L.height atBot atBot := by
  refine tendsto_atBot.mpr (fun b => ?_)
  filter_upwards [eventually_le_atBot (b-η)] with u hu
  linarith [L.below u]

/-- Last parameter of height at most b. -/
def last (b : ℝ) := sSup {u | L.height u ≤ b}

theorem greatest (b : ℝ) : IsGreatest {u | L.height u ≤ b} (L.last b) := by
  apply (isClosed_le L.cont continuous_const).isGreatest_csSup
  · refine ⟨b-η,?_⟩
    change L.height (b-η) ≤ b
    linarith [L.below (b-η)]
  · refine ⟨b+η,fun u (hu : L.height u ≤ b) => ?_⟩
    linarith [L.above u]

theorem after {b u : ℝ} (hu : L.last b < u) : b < L.height u :=
  lt_of_not_ge (fun he => hu.not_ge ((L.greatest b).2 he))

theorem last_eq (b : ℝ) : L.height (L.last b) = b := by
  refine le_antisymm (L.greatest b).1 ?_
  have h : closure (Ioi (L.last b)) ⊆ {u | b ≤ L.height u} :=
    closure_minimal (fun _ hu => (L.after hu).le) (isClosed_le continuous_const L.cont)
  rw [closure_Ioi] at h
  exact h le_rfl

theorem last_bound (b : ℝ) : L.last b < b + η := by
  linarith [L.above (L.last b), L.last_eq b]

/-- The only height estimate needed to discard all other components. -/
theorem deep {b u : ℝ} (hu : b + 2*η < L.height u) : L.last b < u := by
  linarith [L.last_bound b,L.below u]

/-- Removing the final crossing leaves an upper ray and a lower ray. -/
def positiveRay (b : ℝ) : Set (ℝ × Z) := L.curve '' Ici (L.last b)
def negativeRay (b : ℝ) : Set (ℝ × Z) := L.curve '' Iic (L.last b)

theorem rays_union (b : ℝ) :
    L.positiveRay b ∪ L.negativeRay b = range L.curve := by
  rw [positiveRay, negativeRay, ← image_union, Ici_union_Iic, image_univ]

theorem split (b : ℝ) : upper b ∩ (L.positiveRay b ∩ L.negativeRay b) = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro _ ⟨hu,⟨u,hl,rfl⟩,⟨v,hr,e⟩⟩
  have h : u = L.last b := le_antisymm (L.injective e ▸ hr) hl
  exact (L.last_eq b).not_gt (h ▸ (hu : b < L.height u))

theorem terminal (b : ℝ) :
    upper b ∩ L.positiveRay b = L.curve '' Ioi (L.last b) := by
  ext y
  constructor
  · rintro ⟨hu,u,hl,rfl⟩
    have hn : L.last b ≠ u := by
      rintro rfl
      exact (L.last_eq b).not_gt hu
    exact ⟨u,lt_of_le_of_ne hl hn,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨L.after hu, u, le_of_lt hu, rfl⟩

theorem avoid (b : ℝ) : upper (b+2*η) ⊆ upper b \ L.negativeRay b := by
  intro y hy
  change b+2*η < y.1 at hy
  refine ⟨show b < y.1 by linarith [L.positive],?_⟩
  rintro ⟨u,hu,rfl⟩
  exact (L.deep hy).not_ge hu

theorem deep_trace (b : ℝ) :
    upper (b+2*η) ∩ range L.curve ⊆ L.curve '' Ioi (L.last b) := by
  rintro _ ⟨hy,u,rfl⟩
  exact ⟨u,L.deep hy,rfl⟩

variable [T2Space Z]

/-- Over every small open interval of heights, the lifted line lies in the
image of a compact interval of parameters. -/
theorem closed : IsClosedEmbedding L.curve := by
  rw [IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap]
  refine ⟨L.curve.continuous,L.injective,fun s hs => closure_subset_iff_isClosed.mp ?_⟩
  intro y hy
  let V : Set (ℝ × Z) := Prod.fst ⁻¹' Ioo (y.1-1) (y.1+1)
  have ho : IsOpen V := isOpen_Ioo.preimage continuous_fst
  have hm : y ∈ V := ⟨by linarith, by linarith⟩
  let K := Icc (y.1-1-η) (y.1+1+η)
  have h : V ∩ L.curve '' s ⊆ L.curve '' (K ∩ s) := by
    rintro _ ⟨hv,u,hs',rfl⟩
    change y.1-1 < L.height u ∧ L.height u < y.1+1 at hv
    exact ⟨u,⟨⟨by linarith [L.below u], by linarith [L.above u]⟩, hs'⟩,rfl⟩
  have hk : IsCompact (K ∩ s) := isCompact_Icc.inter_right hs
  exact image_mono inter_subset_right
    (closure_minimal h (hk.image L.curve.continuous).isClosed (ho.inter_closure ⟨hm,hy⟩))

theorem proper : IsProperMap L.curve := L.closed.isProperMap

theorem pos_closed (b : ℝ) : IsClosed (L.positiveRay b) :=
  L.closed.isClosedMap _ isClosed_Ici

theorem neg_closed (b : ℝ) : IsClosed (L.negativeRay b) :=
  L.closed.isClosedMap _ isClosed_Iic

/-- The two sets in the open cover for Mayer–Vietoris. -/
def V (b : ℝ) := upper b \ L.positiveRay b
def W (b : ℝ) := upper b \ L.negativeRay b
def complement (b : ℝ) := upper b \ range L.curve

theorem open_cover (b : ℝ) :
    IsOpen (L.V b) ∧ IsOpen (L.W b) ∧ L.V b ∪ L.W b = upper b ∧
      L.V b ∩ L.W b = L.complement b ∧ upper (b+2*η) ⊆ L.W b := by
  refine ⟨(upper_open b).sdiff (L.pos_closed b), (upper_open b).sdiff (L.neg_closed b),
    ?_, ?_, L.avoid b⟩
  · ext y
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hy
      by_cases hp : y ∈ L.positiveRay b
      · refine Or.inr ⟨hy,fun hn => ?_⟩
        have e : y ∈ upper b ∩ (L.positiveRay b ∩ L.negativeRay b) := ⟨hy,hp,hn⟩
        rw [L.split b] at e
        exact e
      · exact Or.inl ⟨hy,hp⟩
  · unfold complement V W
    rw [← L.rays_union b]
    ext y
    simp only [mem_inter_iff,Set.mem_sdiff,mem_union]
    tauto

/-- The open terminal ray is an entire component, even if the remaining
trace has infinitely many components. -/
theorem component {b u : ℝ} (hu : L.last b < u) :
    connectedComponentIn (upper b ∩ range L.curve) (L.curve u) =
      L.curve '' Ioi (L.last b) := by
  have hm : L.curve u ∈ upper b ∩ range L.curve := ⟨L.after hu, mem_range_self _⟩
  apply Subset.antisymm
  · let T := connectedComponentIn (upper b ∩ range L.curve) (L.curve u)
    have sub : T ⊆ upper b ∩ range L.curve := connectedComponentIn_subset _ _
    have sub' : T ⊆ L.positiveRay b ∪ L.negativeRay b := by
      rw [L.rays_union]
      exact sub.trans inter_subset_right
    have dis : T ∩ (L.positiveRay b ∩ L.negativeRay b) = ∅ := by
      refine eq_empty_of_subset_empty ?_
      rw [← L.split b]
      exact inter_subset_inter (sub.trans inter_subset_left) Subset.rfl
    have con : IsPreconnected T := isPreconnected_connectedComponentIn
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp con _ _ (L.pos_closed b)
      (L.neg_closed b) sub' dis with h | h
    · rw [← L.terminal b]
      exact subset_inter (sub.trans inter_subset_left) h
    · have hy : L.curve u ∈ T ∩ (L.positiveRay b ∩ L.negativeRay b) :=
        ⟨mem_connectedComponentIn hm,⟨u,hu.le,rfl⟩,h (mem_connectedComponentIn hm)⟩
      rw [dis] at hy
      exact hy.elim
  · apply (isPreconnected_Ioi.image L.curve L.curve.continuous.continuousOn).subset_connectedComponentIn
    · exact ⟨u,hu,rfl⟩
    · rintro _ ⟨v,hv,rfl⟩
      exact ⟨L.after hv,mem_range_self _⟩

/-- The final component as a parametrized curve inside the open upper half-space. -/
def tail (b : ℝ) : Ioi (L.last b) → ↥(upper (Z := Z) b) :=
  Set.MapsTo.restrict L.curve _ _ (fun _ h => L.after h)

omit [T2Space Z] in
theorem tail_range (b : ℝ) :
    range (L.tail b) = Subtype.val ⁻¹' L.positiveRay b := by
  refine (Set.MapsTo.range_restrict L.curve (Ioi (L.last b)) (upper b)
    (fun _ h => L.after h)).trans ?_
  rw [← L.terminal b]
  exact Set.ext fun y => and_iff_right y.property

theorem tail_closed (b : ℝ) : IsClosedEmbedding (L.tail b) := by
  refine ⟨L.closed.isEmbedding.restrict (fun _ h => L.after h), ?_⟩
  rw [L.tail_range]
  exact (L.pos_closed b).preimage continuous_subtypeVal

/-- Translation between two open rays. -/
def translate (a b : ℝ) : Ioi a ≃ₜ Ioi b :=
  (Homeomorph.addLeft (b-a)).subtype (fun x => by
    change a < x ↔ b < b - a + x
    constructor <;> intro h <;> linarith)

def ray (a : ℝ) : ℝ ≃ₜ Ioi a := Real.expOrderIso.toHomeomorph.trans (translate 0 a)

/-- In the open upper half-space the terminal component is a proper embedded line. -/
theorem proper_line (b : ℝ) :
    ∃ g : ℝ → ↥(upper (Z := Z) b), IsClosedEmbedding g ∧ IsProperMap g ∧
      range g = Subtype.val ⁻¹' L.positiveRay b := by
  let g := L.tail b ∘ ray (L.last b)
  have h : IsClosedEmbedding g := (L.tail_closed b).comp (ray _).isClosedEmbedding
  refine ⟨g,h,h.isProperMap,?_⟩
  rw [show g = L.tail b ∘ ray (L.last b) from rfl, range_comp,
    (ray _).surjective.range_eq, image_univ, L.tail_range]

end Line
end
end WildKnot.Cut
