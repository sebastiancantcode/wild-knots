import Quadrisecants.GridSpaceValues
import Quadrisecants.LiftedSplitDegree
import Quadrisecants.MeshComplex
import Quadrisecants.MeshChains

/-!
Every germ of two-cycles has a unique germ of ambient finite fillings.
Its values on the deleted set stabilize under subdivision. Vanishing
there is exactly the condition that the filling lies in the complement.
-/
namespace Quadrisecants.LiftedSplit.Grid
open Set Filter Mesh
noncomputable section

abbrev GridComplex := Mesh.Complex Space (Mesh.Limit (Cube →₀ ℤ))
  (Mesh.Limit (Face →₀ ℤ)) (Mesh.Limit (Edge →₀ ℤ)) (Mesh.Limit (Cube →₀ ℤ))

abbrev fillSeq := ℕ → Cube →₀ ℤ
abbrev faceSeq := ℕ → Face →₀ ℤ

def bdrySeq (v : fillSeq) : faceSeq := fun i => boundaryOver ℤ (v i)

structure Dyadic (C : GridComplex) : Prop where
  faces : ∀ U z, z ∈ C.faces.part U ↔ ∃ a : faceSeq, Germ.ofFun a = z ∧
    ∀ᶠ n in atTop, a (n+1) = refineFace (a n) ∧ SupportedIn (faceCell n) U (a n)
  cubes : ∀ U z, z ∈ C.cubes.part U ↔ ∃ v : fillSeq, Germ.ofFun v = z ∧
    ∀ᶠ n in atTop, v (n+1) = refineCube (v n) ∧ SupportedIn (cell n) U (v n)
  d₂ : ∀ a : faceSeq, C.d₂ (Germ.ofFun a) = Germ.ofFun (fun i => faceBoundary (a i))
  d₃ : ∀ v : fillSeq, C.d₃ (Germ.ofFun v) = Germ.ofFun (bdrySeq v)

def Tracks {K : Set Space} (z : Mesh.Limit (Face →₀ ℤ)) (f : K → ℤ) : Prop :=
  ∃ v : fillSeq, Germ.ofFun (bdrySeq v) = z ∧
    ∀ᶠ n in atTop, v (n+1) = refineCube (v n) ∧ Represents n (v n) f

variable {C : GridComplex} {K L : Set Space} {f g : K → ℤ}
  {z w : Mesh.Limit (Face →₀ ℤ)}

namespace Tracks

theorem restrict (h : Tracks z f) (s : L ⊆ K) :
    Tracks z (fun x : L => f ⟨x,s x.property⟩) := by
  obtain ⟨v,e,hv⟩ := h
  refine ⟨v,e,?_⟩
  filter_upwards [hv] with n hn
  exact ⟨hn.1,hn.2.restrict s⟩

theorem locally_constant (h : Tracks z f) : IsLocallyConstant f := by
  obtain ⟨v,_,hv⟩ := h
  obtain ⟨n,_,hr⟩ := hv.exists
  have eq : (fun x : K => v n (locate n x)) = f := funext fun x => hr x _ (mem_locate n x)
  exact eq ▸ hr.support.locally_constant

theorem add (a : Tracks z f) (b : Tracks w g) : Tracks (z+w) (f+g) := by
  obtain ⟨v,rfl,hv⟩ := a
  obtain ⟨u,rfl,hu⟩ := b
  refine ⟨v+u,?_,?_⟩
  · apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun i => map_add (boundaryOver ℤ) (v i) (u i)
  · filter_upwards [hv,hu] with n hn hm
    exact ⟨(congrArg₂ (· + ·) hn.1 hm.1).trans (map_add refineCube _ _).symm,
      fun x p hp => congrArg₂ (· + ·) (hn.2 x p hp) (hm.2 x p hp)⟩

theorem neg (a : Tracks z f) : Tracks (-z) (-f) := by
  obtain ⟨v,rfl,hv⟩ := a
  refine ⟨-v,?_,?_⟩
  · apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun i => map_neg (boundaryOver ℤ) (v i)
  · filter_upwards [hv] with n hn
    exact ⟨(congrArg Neg.neg hn.1).trans (map_neg refineCube _).symm,
      fun x p hp => congrArg Neg.neg (hn.2 x p hp)⟩

theorem sub (a : Tracks z f) (b : Tracks w g) : Tracks (z-w) (f-g) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact a.add b.neg

theorem zero_iff (a : Tracks z f) (d : Dyadic C) :
    z ∈ C.two.B Kᶜ ↔ f = 0 := by
  obtain ⟨v,rfl,hv⟩ := a
  rw [C.bound₂]
  constructor
  · rintro ⟨u,hu,he⟩
    obtain ⟨t,rfl,ht⟩ := (d.cubes _ _).mp hu
    rw [d.d₃] at he
    obtain ⟨n,hn,hm,e⟩ := (hv.and (ht.and (Germ.coe_eq.mp he))).exists
    have eq : t n = v n := boundary_injective e
    exact funext (hn.2.eq_zero_iff.mpr (eq ▸ hm.2))
  · intro e
    refine ⟨Germ.ofFun v,(d.cubes _ _).mpr ⟨v,rfl,?_⟩,d.d₃ v⟩
    filter_upwards [hv] with n hn
    exact ⟨hn.1,hn.2.eq_zero_iff.mp (fun x => congrFun e x)⟩

theorem cycle (a : Tracks z f) (d : Dyadic C) : z ∈ C.two.Z Kᶜ := by
  obtain ⟨v,rfl,hv⟩ := a
  refine C.cycle₂.mpr ⟨(d.faces _ _).mpr ⟨bdrySeq v,rfl,?_⟩,?_⟩
  · filter_upwards [hv] with n hn
    exact ⟨(congrArg (boundaryOver ℤ) hn.1).trans (boundary_refineCube _),hn.2.support⟩
  · rw [← d.d₃]
    exact C.zero₂ _

theorem exists_of_function (hk : IsCompact K) (hf : IsLocallyConstant f) :
    ∃ z, Tracks z f := by
  obtain ⟨N,hN⟩ := represent_cubes hk hf
  obtain ⟨u,hu,_⟩ := hN N le_rfl
  let v : fillSeq := fun i => refineCube^[i-N] u
  have step (i : ℕ) (hi : N ≤ i) : v (i+1) = refineCube (v i) := by
    unfold v
    rw [show i+1-N = i-N+1 by omega, Function.iterate_succ_apply']
  refine ⟨_,v,rfl,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  refine ⟨step n hn,?_⟩
  induction n,hn using Nat.le_induction with
  | base => simpa [v] using hu
  | succ n hn ih => rw [step n hn]; exact ih.refine

end Tracks

theorem Dyadic.tracks (d : Dyadic C) (c : C.two.Z Kᶜ) :
    ∃ f : K → ℤ, Tracks c.val f := by
  obtain ⟨a,ea,ha⟩ := (d.faces _ _).mp (C.supported₂ c)
  have cl := C.closed₂ c
  rw [← ea,d.d₂] at cl
  have ev : ∀ᶠ n in atTop, faceBoundary (a n) = 0 :=
    Germ.coe_eq.mp (show Germ.ofFun (fun n => faceBoundary (a n)) =
      (Germ.ofFun (fun _ : ℕ => (0 : Edge →₀ ℤ)) : Mesh.Limit _) from cl)
  classical
  have fillable (n) (h : faceBoundary (a n) = 0) :
      ∃ y : Cube →₀ ℤ, boundaryOver ℤ y = a n :=
    (closed_iff _).mp ((faceBoundary_eq_zero_iff _).mp h)
  let v : fillSeq := fun n =>
    if h : faceBoundary (a n) = 0 then (fillable n h).choose else 0
  have fills : ∀ᶠ n in atTop, boundaryOver ℤ (v n) = a n := by
    filter_upwards [ev] with n hn
    simp only [v,dite_eq_left hn]
    exact (fillable n hn).choose_spec
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ha.and fills)
  have hs : SupportedIn (faceCell N) Kᶜ (boundaryOver ℤ (v N)) :=
    (hN N le_rfl).2.symm ▸ (hN N le_rfl).1.2
  have step (i : ℕ) (hi : N ≤ i) : v (i+1) = refineCube (v i) := by
    apply boundary_injective
    rw [boundary_refineCube,(hN i hi).2,(hN (i+1) (hi.trans i.le_succ)).2,(hN i hi).1.1]
  refine ⟨fun x : K => v N (locate N x),v,(Germ.coe_eq.mpr fills).trans ea,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  refine ⟨step n hn,?_⟩
  induction n,hn using Nat.le_induction with
  | base => exact hs.represents
  | succ n hn ih => rw [step n hn]; exact ih.refine

end
end Quadrisecants.LiftedSplit.Grid
