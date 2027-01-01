import Quadrisecants.SeparatorSection
import Quadrisecants.CutLabelsAction

/-! Give each component of the overlap a coordinate. The change of
chart on that component adds its coordinate vector. -/
namespace Quadrisecants.Separator
open Set Filter Finsupp Trace
open scoped Topology
noncomputable section

variable {X I : Type*} [TopologicalSpace X] {A B : Set X}

structure Band (A B : Set X) (W : I → Set X) : Prop where
  left : IsOpen A
  right : IsOpen B
  cover : ∀ x, x ∈ A ∨ x ∈ B
  opens : ∀ i, IsOpen (W i)
  connected : ∀ i, IsPreconnected (W i)
  split : ∀ x, x ∈ A ∩ B ↔ ∃ i, x ∈ W i
  unique : ∀ {x i j}, x ∈ W i → x ∈ W j → i = j

variable {W : I → Set X} (b : Band A B W)

open scoped Classical in
def jump (W : I → Set X) (x : X) : I →₀ ℤ :=
  if h : ∃ i, x ∈ W i then single h.choose 1 else 0

include b in
theorem jump_eq {i : I} {x : X} (h : x ∈ W i) : jump W x = single i 1 := by
  have hx : ∃ i, x ∈ W i := ⟨i,h⟩
  rw [jump,dite_eq_left hx,b.unique hx.choose_spec h]

abbrev patch (A B : Set X) (k : Bool) : Set X := if k then B else A

def value (W : I → Set X) (k : Bool) (x : X) : I →₀ ℤ :=
  if k then 0 else jump W x

def change (W : I → Set X) (k l : Bool) (x : X) (z : I →₀ ℤ) :=
  value W k x - value W l x + z

include b in
theorem transitions : System (patch A B) (change W) := by
  refine ⟨by rintro (_|_); exact b.left; exact b.right,
    fun x => (b.cover x).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩),?_,?_,?_⟩
  · intro k l v
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    by_cases e : k = l
    · subst l
      exact Eventually.of_forall fun _ => by simp [change]
    have hx : x.val ∈ A ∩ B := by
      have h := x.property
      cases k <;> cases l
      · exact (e rfl).elim
      · exact h
      · exact ⟨h.2,h.1⟩
      · exact (e rfl).elim
    obtain ⟨i,hi⟩ := (b.split x.val).mp hx
    filter_upwards [((b.opens i).preimage continuous_subtype_val).mem_nhds
      (show x ∈ Subtype.val ⁻¹' W i from hi)] with y hy
    simp only [change,value,jump_eq b hi,jump_eq b (show y.val ∈ W i from hy)]
  · intro k x _ v
    simp [change]
  · intro i j k x _ _ _ v
    unfold change
    abel

def ConstantOnPieces {M : Type*} (A : Set X) (a : X → M) : Prop :=
  ∀ x ∈ A, ∀ᶠ y in 𝓝 x, a y = a x

variable [LocallyPathConnectedSpace X] [SimplyConnectedSpace X]

include b in
theorem coordinates :
    ∃ a d : X → I →₀ ℤ, ConstantOnPieces A a ∧ ConstantOnPieces B d ∧
      ∀ i, ∀ x ∈ W i, a x = single i 1 + d x := by
  obtain ⟨f,hf,e⟩ := (transitions b).parallel_section 0
  refine ⟨f false,f true,hf false,hf true,?_⟩
  intro i x hx
  have h := (b.split x).mpr ⟨i,hx⟩
  simpa [change,value,jump_eq b hx] using e false true x h.1 h.2

end
end Quadrisecants.Separator
