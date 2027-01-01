import Quadrisecants.TraceTransfer
import Quadrisecants.LocalIndex
import Quadrisecants.PatchOrigins

/-!
# Choosing origins and descending an affine lift

Over a local chart the space T i consists of all points in the
upstairs torsor above the prescribed i-th origin. The difference
of two origins lies in the first chart's vector space. The input
does not choose continuous origins on any full preimage.
-/

namespace Quadrisecants.Trace
open Set Fiber
noncomputable section

universe u v t z m n

variable {X : Type u} {Y : Type v} {ι : Type t} {M : Type m} {N : Type n}
  [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup M] [Module ℚ M]
  [AddCommGroup N] [Module ℚ N]

/-- Pairs of local origins over the same point. -/
def matched {A B : Type*} (a : A → X) (b : B → X) : Set (A × B) :=
  {p | a p.1 = b p.2}

structure Atlas (f : X → Y) (U : ι → Set Y) (g : ι → ι → Y → (M →ₗ[ℚ] M))
    (q : M →ₗ[ℚ] N) (d : ι → ι → Y → N) where
  opens : ∀ i, IsOpen (U i)
  cover : ∀ y, ∃ i, y ∈ U i
  T : ι → Type z
  top : ∀ i, TopologicalSpace (T i)
  π : ∀ i, T i → X
  chart : ∀ i, let _ := top i; IsLocalHomeomorph (π i)
  onto : ∀ i, f ⁻¹' U i ⊆ range (π i)
  hom : ∀ i, let _ := top i; Homogeneous (π i)
  diff : ∀ i j, T i → T j → M
  constant : ∀ i j, let _ := top i; let _ := top j; Parallel (matched (π i) (π j)) (Function.uncurry (diff i j))
  projects : ∀ i j a b, π i a = π j b → q (diff i j a b) = d i j (f (π i a))
  chain : ∀ i j k a b c, π i a = π j b → π j b = π k c →
    diff i k a c = diff i j a b + g i j (f (π i a)) (diff j k b c)

attribute [local instance] Atlas.top

variable {f : X → Y} {U : ι → Set Y} {g : ι → ι → Y → (M →ₗ[ℚ] M)}
  {q : M →ₗ[ℚ] N} {d : ι → ι → Y → N}

namespace Atlas
variable (A : Atlas f U g q d)

/-- One arbitrary choice above each chart origin on a refined cover. -/
structure Choices where
  i : Y → ι
  V : Y → Set Y
  op : ∀ a, IsOpen (V a)
  mem : ∀ a, a ∈ V a
  sub : ∀ a, V a ⊆ U (i a)
  s : ∀ a, X → A.T (i a)
  cont : ∀ a, ContinuousOn (s a) (f ⁻¹' V a)
  section_eq : ∀ a x, f x ∈ V a → A.π (i a) (s a x) = x

/-- A section on the full preimage of W, written relative to every
possible local origin. No choices on an entire fiber are implicit. -/
structure Trivial (W : Set Y) where
  val : ∀ i, A.T i → M
  parallel : ∀ i, Parallel ((f ∘ A.π i) ⁻¹' W) (val i)
  shift : ∀ i j a b, A.π i a = A.π j b → f (A.π i a) ∈ W →
    val i a = A.diff i j a b + g i j (f (A.π i a)) (val j b)

theorem choose [T2Space X] (hf : IsProperMap f) (sur : Function.Surjective f)
    {r s : X → ℝ} (cr : Continuous r) (cs : Continuous s)
    (nc : ∀ y, NoCorner (f ⁻¹' {y}) r s) : Nonempty A.Choices := by
  choose i h using A.cover
  have loc (a : Y) : ∃ V, IsOpen V ∧ a ∈ V ∧ V ⊆ U (i a) ∧
      ∃ t : X → A.T (i a), ContinuousOn t (f ⁻¹' V) ∧
      ∀ x, f x ∈ V → A.π (i a) (t x) = x := by
    obtain ⟨x,hx⟩ := sur a
    have sub := preimage_mono (f := f) (singleton_subset_iff.mpr (h a))
    obtain ⟨S,o,b,t,ct,st⟩ := (nc a).section_local (hf.isCompact_preimage isCompact_singleton)
      cr cs (A.chart (i a)) ⟨x,hx⟩ (sub.trans (A.onto _)) (A.hom _)
    obtain ⟨V,ov,av,m⟩ := full_neighborhood hf.isClosedMap o b
    exact ⟨V ∩ U (i a),ov.inter (A.opens _),⟨av,h a⟩,inter_subset_right,
      t,ct.mono (fun _ hx' => m hx'.1),fun _ hx' => st _ (m hx'.1)⟩
  choose V op mem sub t ct st using loc
  exact ⟨⟨i,V,op,mem,sub,t,ct,st⟩⟩

end Atlas
end
end Quadrisecants.Trace
