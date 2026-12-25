module

public import WildKnot.SingularFinite
public import WildKnot.BoundedNerveCones

@[expose] public section

/-!
# Exact finite representatives for a bounded map with finite output support

The restriction of every algebraic functional to a fixed finite set of
coordinates is bounded. Composing with it and using density shows that a
bounded map landing in those coordinates has the same image on completed
chains and finite chains. This is equality over the Laurent field, with no
passage to a closure on homology.
-/

namespace WildKnot.Chains
noncomputable section

variable {ι κ : Type} {w : ι → ℝ} {v : κ → ℝ} {S : Set ι} {E : Set κ} {s : ℝ}

theorem bounded_functional (hE : E.Finite) (f : space v →ₗ[Coeff] Coeff) :
    ∃ (a : ℝ) (A : Operator v unitWeight a),
      ∀ y ∈ supported v E, (A.linear y).val () = f y := by
  classical
  let weight (i : κ) := ((f (atom v i)).order : ℝ) - v i
  obtain ⟨a,ha⟩ := (hE.image weight).bddBelow
  let A : Operator v unitWeight a := {
    entry i _ := if i ∈ E then f (atom v i) else 0
    finite _ := Set.toFinite _
    bound i _ hn := by
      by_cases hi : i ∈ E
      · have h := ha (Set.mem_image_of_mem weight hi)
        change a ≤ ((f (atom v i)).order : ℝ) - v i at h
        rw [ite_eq_left hi,unitWeight,zero_add]
        linarith
      · exact (hn (ite_eq_right hi)).elim }
  refine ⟨a,A,?_⟩
  intro y hy
  have hi : Function.support y.val ⊆ E :=
    fun i h => by_contra fun hi => h (hy i hi)
  let := hE.fintype
  rw [decompose hE y hi,map_sum,map_sum,Submodule.coe_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  have he : (A.linear (atom v i.val)).val () = f (atom v i.val) :=
    (A.column i.val ()).trans (ite_eq_left i.property)
  rw [map_smul,map_smul,Submodule.coe_smul,Pi.smul_apply,he]

theorem finite_image (P : space w →ₗ[Coeff] space v)
    (hP : ∀ x t, coordinates w x ∈ filtration w t →
      coordinates v (P x) ∈ filtration v (t+s))
    (hE : E.Finite) (he : ∀ x, P x ∈ supported v E)
    {x : space w} (hx : x ∈ supported w S) :
    ∃ y ∈ finiteChains w S, P y = P x := by
  change P x ∈ (finiteChains w S).map P
  by_contra hn
  obtain ⟨f,hfx,hf⟩ := Submodule.exists_le_ker_of_notMem hn
  obtain ⟨a,A,ha⟩ := bounded_functional hE f
  have hz : A.linear (P x) = 0 := by
    refine agree_on_support (A.linear.comp P) 0 (a := s+a) (b := 0) ?_ ?_ ?_ x hx
    · intro y t hy
      rw [LinearMap.comp_apply,A.coordinates_linear,← add_assoc]
      exact A.shift _ _ (hP y t hy)
    · intro _ _ _
      simp
    · intro i hi
      apply Subtype.ext
      funext j
      cases j
      have hfi : P (atom w i) ∈ LinearMap.ker f :=
        hf (Submodule.mem_map.mpr ⟨_,⟨atom_finSupp _ _,atom_supported hi⟩,rfl⟩)
      exact (ha _ (he _)).trans hfi
  exact hfx ((ha _ (he x)).symm.trans (congrArg (fun z : space unitWeight => z.val ()) hz))

end
end WildKnot.Chains
