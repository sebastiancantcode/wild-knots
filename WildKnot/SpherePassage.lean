module

public import WildKnot.SphereComplement
public import WildKnot.MovingPole
public import WildKnot.SphereMove
public import TauCeti.Topology.Homotopy.Isotopy.Basic
import Mathlib.Topology.Algebra.Module.LocallyConvex

@[expose] public section

/-!
# Passing from the three-sphere to three-space

For a family of embedded circles consider pairs consisting of a time
and a point off the corresponding circle. This is an open set with
path-connected fibers. Joining the two endpoint pairs lets us vary the
pole while traversing the family, with the original endpoints unchanged.
-/

namespace WildKnot.SphereKnot
open Set Topology unitInterval TauCeti SphereMove SphereChart
noncomputable section

local notation "S" => (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 : Type)
local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- A path of admissible pairs. The time component of this path may
vary freely between 0 and 1. -/
theorem moving_point (F : C(I × Circle,S))
    (hi : ∀ t : I, Function.Injective (fun z => F (t,z)))
    {p q : S} (hp : p ∉ range (fun z => F (0,z))) (hq : q ∉ range (fun z => F (1,z))) :
    ∃ γ : Path ((0 : I),p) ((1 : I),q), ∀ (s : I) (z : Circle), F ((γ s).1,z) ≠ (γ s).2 := by
  let trace : I × Circle → I × S := fun a => (a.1,F a)
  let U := (range trace)ᶜ
  have free (t : I) (y : S) : (t,y) ∈ U ↔ y ∉ range (fun z => F (t,z)) := by
    constructor
    · rintro h ⟨z,rfl⟩
      exact h ⟨(t,z),rfl⟩
    · rintro h ⟨⟨u,z⟩,he⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact h ⟨z,rfl⟩
  have op : IsOpen U :=
    (isCompact_range (continuous_fst.prodMk F.continuous)).isClosed.isOpen_compl
  have fibers (t : I) : IsPathConnected {y : S | (t,y) ∈ U} := by
    rw [show {y : S | (t,y) ∈ U} = (range (F.curry t))ᶜ from Set.ext (free t)]
    exact complement _ ((F.curry t).continuous.isClosedEmbedding (hi t)).isEmbedding
  let : LocallyPathConnectedSpace I := (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).locallyPathConnectedSpace
  obtain ⟨γ,hγ⟩ := MovingPole.joinedIn_open U op fibers ((free 0 p).mpr hp) ((free 1 q).mpr hq)
  exact ⟨γ,fun s z he => (free _ _).mp (hγ s) ⟨z,he⟩⟩

/-- Stereographic inclusion of Euclidean three-space into the unit three-sphere. -/
def includeE : C(E,S) := includeAt north

theorem includeE_embedding : IsEmbedding includeE := includeAt_embedding north

/-- If just the endpoints omit the north pole, an isotopy on the sphere
can be replaced by a Euclidean isotopy with these very endpoints in
stereographic coordinates. No fixed point outside the entire trace is assumed. -/
theorem return_to_chart (F : C(I × Circle,S))
    (hi : ∀ t : I, Function.Injective (fun z => F (t,z)))
    (h₀ : north ∉ range (fun z => F (0,z))) (h₁ : north ∉ range (fun z => F (1,z))) :
    ∃ G : C(I × Circle,E), (∀ t : I, Function.Injective (fun z => G (t,z))) ∧
      (∀ z, includeE (G (0,z)) = F (0,z)) ∧
      (∀ z, includeE (G (1,z)) = F (1,z)) := by
  obtain ⟨γ,hγ⟩ := moving_point F hi h₀ h₁
  let M : I × Circle → S := fun a => move (γ a.1).2 (F ((γ a.1).1,a.2))
  have cm : Continuous M := continuous_move.comp
    ((γ.continuous.comp continuous_fst).snd.prodMk
      (F.continuous.comp ((γ.continuous.comp continuous_fst).fst.prodMk continuous_snd)))
  have miss (a : I × Circle) : M a ≠ north := by
    intro he
    exact hγ a.1 a.2 (move_injective (γ a.1).2 (he.trans (move_self _).symm))
  let G : C(I × Circle,E) := ⟨fun a => chart north ⟨M a,miss a⟩,
    (chart north).continuous.comp (cm.subtype_mk miss)⟩
  have inc (a : I × Circle) : includeE (G a) = M a := includeAt_chart _ ⟨_,miss a⟩
  refine ⟨G,?_,?_,?_⟩
  · intro t x y he
    have eq := (inc (t,x)).symm.trans ((congrArg includeE he).trans (inc (t,y)))
    exact hi (γ t).1 (move_injective (γ t).2 eq)
  · intro z
    rw [inc]
    simp [M]
  · intro z
    rw [inc]
    simp [M]

/-- Stereographic inclusion both preserves and reflects isotopy through
embeddings, with fixed parametrizations at the two ends. -/
theorem isotopic_include_iff (f g : C(Circle,E)) :
    Isotopic (includeE.comp f) (includeE.comp g) ↔ Isotopic f g := by
  rw [isotopic_def,isotopic_def]
  constructor
  · rintro ⟨H⟩
    let F : C(I × Circle,S) := ⟨H,H.continuous⟩
    have h₀ (z : Circle) : F (0,z) = includeE (f z) := H.map_zero_left z
    have h₁ (z : Circle) : F (1,z) = includeE (g z) := H.map_one_left z
    obtain ⟨G,hG,e₀,e₁⟩ := return_to_chart F (fun t => (H.isEmbedding_apply t).injective)
      (by rintro ⟨z,h⟩; exact includeAt_ne north (f z) ((h₀ z).symm.trans h))
      (by rintro ⟨z,h⟩; exact includeAt_ne north (g z) ((h₁ z).symm.trans h))
    exact ⟨{
      toFun := G
      continuous_toFun := G.continuous
      map_zero_left := fun z => includeE_embedding.injective ((e₀ z).trans (h₀ z))
      map_one_left := fun z => includeE_embedding.injective ((e₁ z).trans (h₁ z))
      prop' := fun t => ((G.curry t).continuous.isClosedEmbedding (hG t)).isEmbedding }⟩
  · rintro ⟨H⟩
    exact ⟨{
      toFun := fun a => includeE (H a)
      continuous_toFun := includeE.continuous.comp H.continuous
      map_zero_left := fun z => congrArg includeE (H.map_zero_left z)
      map_one_left := fun z => congrArg includeE (H.map_one_left z)
      prop' := fun t => includeE_embedding.comp (H.isEmbedding_apply t) }⟩

end
end WildKnot.SphereKnot
