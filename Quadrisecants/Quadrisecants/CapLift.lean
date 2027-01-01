import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Lifting transports on two simply connected sets

A weight assigns a group element to each path class. Coherence requires
multiplicativity only for paths lying in the specified set. The lift below
has a single value even when a class admits representatives on both sides.
-/

namespace Quadrisecants.CapLift

open Set Path.Homotopic.Quotient
local notation "cls" => Path.Homotopic.Quotient.mk

variable {X G E : Type*} [TopologicalSpace X] [Group G] [Group E]
  {A B : Set X} {x y z : X}

structure Weight (X G : Type*) [TopologicalSpace X] where
  val : ∀ {x y : X}, Path.Homotopic.Quotient x y → G

namespace Weight

variable {T : Weight X G}

def Coherent (T : Weight X G) (A : Set X) : Prop :=
  ∀ ⦃x y z : X⦄ (p : Path x y) (q : Path y z), range p ⊆ A → range q ⊆ A →
    T.val (cls (p.trans q)) = T.val (cls p) * T.val (cls q)

theorem Coherent.mono (h : T.Coherent A) (hBA : B ⊆ A) : T.Coherent B :=
  fun _ _ _ p q hp hq => h p q (hp.trans hBA) (hq.trans hBA)

theorem Coherent.refl (h : T.Coherent A) (hx : x ∈ A) :
    T.val (cls (Path.refl x)) = 1 := by
  have hs : range (Path.refl x) ⊆ A := by rwa [Path.refl_range, singleton_subset_iff]
  have he := h _ _ hs hs
  rw [mk_trans, mk_refl, refl_trans] at he
  exact mul_left_cancel (he.symm.trans (mul_one _).symm)

theorem Coherent.symm (h : T.Coherent A) (p : Path x y) (hp : range p ⊆ A) :
    T.val (cls p.symm) = (T.val (cls p))⁻¹ := by
  have he := h p p.symm hp (by rwa [Path.symm_range])
  rw [mk_trans, mk_symm, trans_symm] at he
  exact mul_eq_one_iff_eq_inv'.mp (he.symm.trans (h.refl (hp p.source_mem_range)))

def Potential (T : Weight X G) (A : Set X) (a : X → G) : Prop :=
  ∀ ⦃x y : X⦄ (p : Path x y), range p ⊆ A → T.val (cls p) = (a x)⁻¹ * a y

theorem Potential.coherent {a : X → G} (h : T.Potential A a) : T.Coherent A := by
  intro x y z p q hp hq
  rw [h _ (by rw [Path.trans_range]; exact union_subset hp hq), h _ hp, h _ hq,
    mul_assoc, mul_inv_cancel_left]

private theorem same_class (ha : IsSimplyConnected A) (p q : Path x y)
    (hp : range p ⊆ A) (hq : range q ⊆ A) : cls p = cls q := by
  let := ha.simplyConnectedSpace
  let u : A := ⟨x, hp p.source_mem_range⟩
  let v : A := ⟨y, hp p.target_mem_range⟩
  let restrict (r : Path x y) (hr : range r ⊆ A) : Path u v :=
    { toFun := fun t => ⟨r t, hr (mem_range_self t)⟩
      continuous_toFun := r.continuous.subtype_mk _
      source' := Subtype.ext r.source
      target' := Subtype.ext r.target }
  exact Path.Homotopic.Quotient.eq.mpr
    ((SimplyConnectedSpace.paths_homotopic (restrict p hp) (restrict q hq)).map
      ⟨Subtype.val, continuous_subtype_val⟩)

/-- Within one cap, even independently chosen sides give a commuting triangle. -/
theorem Coherent.triangle (h : T.Coherent A) (ha : IsSimplyConnected A)
    (p : Path x y) (q : Path y z) (r : Path x z)
    (hp : range p ⊆ A) (hq : range q ⊆ A) (hr : range r ⊆ A) :
    T.val (cls r) = T.val (cls p) * T.val (cls q) := by
  rw [← h p q hp hq, same_class ha r (p.trans q) hr
    (by rw [Path.trans_range]; exact union_subset hp hq)]

theorem Coherent.potential (h : T.Coherent A) (ha : IsSimplyConnected A) :
    ∃ a : X → G, T.Potential A a := by
  classical
  obtain ⟨o, _, join⟩ := ha.isPathConnected
  refine ⟨fun x => if hx : x ∈ A then T.val (cls (join hx).somePath) else 1, ?_⟩
  intro x y p hp
  have hx := hp p.source_mem_range
  have hy := hp p.target_mem_range
  have hs : range (join hx).somePath ⊆ A := range_subset_iff.mpr (join hx).somePath_mem
  simp only [dite_eq_left hx, dite_eq_left hy]
  rw [eq_inv_mul_iff_mul_eq, ← h _ _ hs hp]
  exact congrArg (fun q : Path.Homotopic.Quotient o y => T.val q)
    (same_class ha _ _ (by rw [Path.trans_range]; exact union_subset hs hp)
      (range_subset_iff.mpr (join hy).somePath_mem))

end Weight

/-- Lift the two endpoint rules simultaneously. The section of the group
surjection is just a function. It is applied to the transition element,
which is constant on each component of the overlap. -/
theorem lift_potentials (π : E →* G) (hs : Function.Surjective π) (T : Weight X G)
    {a b : X → G} (ha : T.Potential A a) (hb : T.Potential B b) :
    ∃ (L : Weight X E) (α β : X → E),
      (∀ ⦃x y : X⦄ (p : Path.Homotopic.Quotient x y), π (L.val p) = T.val p) ∧
      L.Potential A α ∧ L.Potential B β ∧
      ∀ ⦃x y : X⦄ (p q : Path.Homotopic.Quotient x y), T.val p = T.val q → L.val p = L.val q := by
  obtain ⟨s, h⟩ := hs.hasRightInverse
  let α (x : X) := s (a x)
  let β (x : X) := (s (a x * (b x)⁻¹))⁻¹ * α x
  let L : Weight X E :=
    ⟨fun {x y} p => (α x)⁻¹ * (s (a x * T.val p * (b y)⁻¹) * β y)⟩
  have hα (x : X) : π (α x) = a x := h _
  have hβ (x : X) : π (β x) = b x := by
    simp [β, hα, show ∀ g, π (s g) = g from h, mul_assoc]
  refine ⟨L, α, β, ?_, ?_, ?_, ?_⟩
  · intro x y p
    simp [L, hα, hβ, show ∀ g, π (s g) = g from h, mul_assoc]
  · intro x y p hp
    simp [L, ha p hp, β]
  · intro x y p hp
    simp [L, hb p hp, β, mul_assoc]
  · intro x y p q he
    simp only [L, he]

/-- The same lift works on both sides, so no gluing condition is left on
the overlap. No global multiplicativity is asserted for non-small paths. -/
theorem lift (π : E →* G) (hs : Function.Surjective π) (T : Weight X G)
    (hA : IsSimplyConnected A) (hB : IsSimplyConnected B)
    (ha : T.Coherent A) (hb : T.Coherent B) :
    ∃ L : Weight X E,
      (∀ ⦃x y : X⦄ (p : Path.Homotopic.Quotient x y), π (L.val p) = T.val p) ∧
      L.Coherent A ∧ L.Coherent B := by
  obtain ⟨_, hα⟩ := ha.potential hA
  obtain ⟨_, hβ⟩ := hb.potential hB
  obtain ⟨L, _, _, h, h₁, h₂, _⟩ := lift_potentials π hs T hα hβ
  exact ⟨L, h, h₁.coherent, h₂.coherent⟩

end Quadrisecants.CapLift
