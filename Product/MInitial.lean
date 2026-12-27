module

public import Product.Cutoff
public import Product.Multiplicity

@[expose] public section

/-!
# A compactly supported initial phase

Cut off the Berry phase at infinity before pulling it back to the
product. The correction lifts to a real function, so all meridional
windings are unchanged. Only the angular phase controls the filtration.
-/

namespace WildKnot.Multiplicity
open Topology Set Energy
noncomputable section

theorem initial (F : Type) [TopologicalSpace F] [PathConnectedSpace F]
    {L : Curves} (hL : IsEmbedding L) :
    ∃ (m : C(↥((range L)ᶜ),Angle)) (T : Set (ℂ × ℝ)), IsCompact T ∧
      (∀ x, x.val ∉ T → m x = 0) ∧
      ∀ p : C(↥(domain L AngularAxis.standard) × F,Target),
        (∀ z, p z = (AngularAxis.standard.angle z.1.val,m ⟨z.1.val,z.1.property.2⟩)) →
        (fun n => Module.finrank Coeff (cells p (n+1)).all.H₁) =
          Simple.counts L AngularAxis.standard := by
  obtain ⟨m,g,T,hT,hm,_,hs⟩ :=
    Cutoff.space L (Berry.onComplement L) (S := ∅) isCompact_empty.isBounded
  refine ⟨m,T,hT,hs,fun p hp => ?_⟩
  let q := base (phases L AngularAxis.standard) F
  let j : C(↥(domain L AngularAxis.standard) × F,↥((range L)ᶜ)) :=
    ⟨fun z => ⟨z.1.val,z.1.property.2⟩,continuous_fst.subtypeVal.subtype_mk _⟩
  let A : PhaseChange p q :=
    { g := 0
      B := 0
      bound := by simp
      congr := by
        intro z
        rw [hp,ContinuousMap.zero_apply,AddCircle.coe_zero,add_zero]
        rfl
      winding := fun _ a => Standard.winding_corrected
        (f := ContinuousMap.snd.comp q) (g := ContinuousMap.snd.comp p) (g.comp j)
        (fun z => by
          rw [ContinuousMap.comp_apply,hp]
          exact hm (j z))
        (Standard.loopClass a) }
  funext n
  obtain ⟨e⟩ := standard_equiv F hL (n+1) (Nat.succ_pos n)
  exact ((A.equiv (n+1)).trans e).finrank_eq

end
end WildKnot.Multiplicity
