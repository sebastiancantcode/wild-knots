import Mathlib.Topology.Compactness.Bases
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Sets.Closeds

/-! A cofinal sequence of finite clopen partitions of the contact set.
The maps between successive partitions are surjective. Compatible labels
specify one point, and continuous images of the parts shrink uniformly. -/

namespace Quadrisecants.Family
open Set TopologicalSpace
noncomputable section

/-- Enumerate the clopen sets and distinguish points by membership in
the first `n` sets. This gives a nested sequence of finite partitions. -/
structure ContactSequence (X : Type*) [TopologicalSpace X] where
  cut : ℕ → Set X
  clopen : ∀ n, IsClopen (cut n)
  covers : ∀ U : Set X, IsClopen U → ∃ n, cut n = U

namespace ContactSequence
variable {X : Type*} [TopologicalSpace X]

theorem exists_sequence (X : Type*) [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] : Nonempty (ContactSequence X) := by
  have finite_basis (s : Clopens X) :
      ∃ t : Finset (countableBasis X), s.1 = (t : Set (countableBasis X)).sUnion :=
    eq_sUnion_finset_of_isTopologicalBasis_of_isCompact_open _
      (isBasis_countableBasis X) s.1 s.2.1.isCompact s.2.2
  choose parts hp using finite_basis
  have inj : Function.Injective parts := by
    intro x y h
    apply SetLike.ext'
    change x.1 = y.1
    rw [hp x,hp y,h]
  have : Countable (Clopens X) := inj.countable
  obtain ⟨f,hf⟩ := exists_surjective_nat (Clopens X)
  refine ⟨⟨fun n => (f n).1,fun n => (f n).2,?_⟩⟩
  intro U hU
  obtain ⟨n,hn⟩ := hf ⟨U,hU⟩
  exact ⟨n,congrArg (fun s : Clopens X => s.1) hn⟩

variable (S : ContactSequence X)

open Classical in
def bit (n : ℕ) (x : X) : Bool := if x ∈ S.cut n then true else false

theorem continuous_bit (n : ℕ) : Continuous (S.bit n) := by
  have h : IsLocallyConstant (S.bit n) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
    by_cases hx : x ∈ S.cut n
    · filter_upwards [(S.clopen n).2.mem_nhds hx] with y hy
      simp [bit,hx,hy]
    · filter_upwards [(S.clopen n).1.isOpen_compl.mem_nhds hx] with y hy
      simp [bit,hx,show y ∉ S.cut n from hy]
  exact h.continuous

def label (n : ℕ) (x : X) (i : Fin n) := S.bit i x

abbrev stage (n : ℕ) := ↥(range (S.label n))

def proj (n : ℕ) (x : X) : S.stage n := ⟨S.label n x,x,rfl⟩

theorem proj_continuous (n : ℕ) : Continuous (S.proj n) :=
  (continuous_pi fun i : Fin n => S.continuous_bit i).subtype_mk _

theorem proj_surjective (n : ℕ) : Function.Surjective (S.proj n) := by
  rintro ⟨_,x,rfl⟩
  exact ⟨x,rfl⟩

theorem finite (n : ℕ) : Finite (S.stage n) := inferInstance

theorem fiber (n : ℕ) (i : S.stage n) :
    IsClopen (S.proj n ⁻¹' {i}) ∧ (S.proj n ⁻¹' {i}).Nonempty :=
  ⟨(isClopen_discrete _).preimage (S.proj_continuous n),
    (singleton_nonempty _).preimage (S.proj_surjective n)⟩

theorem earlier {m n : ℕ} (hm : m ≤ n) {x y : X}
    (e : S.proj n x = S.proj n y) : S.proj m x = S.proj m y := by
  apply Subtype.ext
  funext i
  exact congrFun (congrArg Subtype.val e) ⟨i.val, lt_of_lt_of_le i.isLt hm⟩

theorem resolves {U : Set X} (hu : IsClopen U) :
    ∃ n, ∀ m ≥ n, ∀ x y : X, S.proj m x = S.proj m y → (x ∈ U ↔ y ∈ U) := by
  obtain ⟨i,rfl⟩ := S.covers U hu
  refine ⟨i+1, fun m hm x y e => ?_⟩
  have he : S.bit i x = S.bit i y := congrFun (congrArg Subtype.val e) ⟨i,hm⟩
  simpa [bit] using he

def drop (n : ℕ) (i : S.stage (n+1)) : S.stage n :=
  S.proj n ((S.proj_surjective (n+1)) i).choose

@[simp] theorem drop_proj (n : ℕ) (x : X) :
    S.drop n (S.proj (n+1) x) = S.proj n x :=
  S.earlier (Nat.le_succ n) ((S.proj_surjective (n+1)) _).choose_spec

theorem onto (n : ℕ) : Function.Surjective (S.drop n) := by
  intro i
  obtain ⟨x,rfl⟩ := S.proj_surjective n i
  exact ⟨_, S.drop_proj n x⟩

/-- The inverse limit described by the successive bonding maps. -/
abbrev Limit := {v : ∀ n, S.stage n // ∀ n, S.drop n (v (n+1)) = v n}

def code (x : X) : S.Limit := ⟨fun n => S.proj n x, fun n => S.drop_proj n x⟩

theorem continuous_code : Continuous S.code :=
  (continuous_pi fun n => (S.proj_continuous n)).subtype_mk _

variable [CompactSpace X]

theorem surjective_code : Function.Surjective S.code := by
  intro v
  let F (n : ℕ) := S.proj n ⁻¹' {v.val n}
  have cl (n) : IsClosed (F n) := ((S.fiber n _).1).1
  have dec (n) : F (n+1) ⊆ F n := by
    intro x hx
    change S.proj (n+1) x = v.val (n+1) at hx
    change S.proj n x = v.val n
    rw [← S.drop_proj n, hx, v.property n]
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
    dec (fun n => (S.fiber n _).2) (cl 0).isCompact cl
  exact ⟨x, Subtype.ext (funext (fun n => mem_iInter.mp hx n))⟩

variable [T2Space X] [TotallyDisconnectedSpace X]

theorem separates {x y : X} (h : ∀ n, S.proj n x = S.proj n y) :
    x = y := by
  rw [← mem_singleton_iff, ← connectedComponent_eq_singleton,
    connectedComponent_eq_iInter_isClopen, mem_iInter]
  rintro ⟨U,hU,hy⟩
  obtain ⟨n,rfl⟩ := S.covers U hU
  have he : S.bit n x = S.bit n y :=
    congrFun (congrArg Subtype.val (h (n+1))) ⟨n,Nat.lt_succ_self _⟩
  by_contra hn
  simp [bit,hy,hn] at he

theorem injective_code : Function.Injective S.code := by
  intro x y h
  exact S.separates (fun n => congrArg (fun v : S.Limit => v.val n) h)

def homeomorph : X ≃ₜ S.Limit :=
  (Equiv.ofBijective S.code ⟨S.injective_code, S.surjective_code⟩).toHomeomorphOfContinuousClosed
    S.continuous_code S.continuous_code.isClosedMap

/-- One finite partition suffices for all pairs at a prescribed positive
distance in the parameter space or in the ambient space. -/
theorem small {Y : Type*} [MetricSpace Y] {f : X → Y} (hf : Continuous f)
    {ε : ℝ} (he : 0 < ε) :
    ∃ n, ∀ m ≥ n, ∀ x y : X, S.proj m x = S.proj m y →
      dist (f x) (f y) < ε := by
  let F (n : ℕ) := {p : X × X | S.proj n p.1 = S.proj n p.2 ∧
    ε ≤ dist (f p.1) (f p.2)}
  have cl (n) : IsClosed (F n) :=
    (isClosed_eq ((S.proj_continuous n).comp continuous_fst)
      ((S.proj_continuous n).comp continuous_snd)).inter
        (isClosed_le continuous_const ((hf.comp continuous_fst).dist (hf.comp continuous_snd)))
  have dec {m n} (h : m ≤ n) : F n ⊆ F m := fun _ hp => ⟨S.earlier h hp.1, hp.2⟩
  have empty : ∃ n, F n = ∅ := by
    by_contra! h
    obtain ⟨⟨x,y⟩,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
      (fun n => dec (Nat.le_succ n)) h
      (cl 0).isCompact cl
    have eq : x = y := S.separates (fun n => (mem_iInter.mp hp n).1)
    have bad : ε ≤ dist (f x) (f y) := (mem_iInter.mp hp 0).2
    rw [eq, dist_self] at bad
    exact he.not_ge bad
  obtain ⟨n,hn⟩ := empty
  refine ⟨n,fun m hm x y eq => lt_of_not_ge ?_⟩
  intro h
  have bad : (x,y) ∈ F n := dec hm ⟨eq,h⟩
  rwa [hn] at bad

end ContactSequence
end
end Quadrisecants.Family
