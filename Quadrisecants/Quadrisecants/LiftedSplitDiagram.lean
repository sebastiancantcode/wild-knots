import Quadrisecants.LiftedSplitLoops

/-!
# Loops realizing a diagram in the fundamental group of a cover

We represent inverses so that the first factor of a product is traversed
first. The maps into the groups of the two open sets only need to be
homomorphisms. On the intersection we use the given isomorphism in both
directions, to choose loops and to evaluate arbitrary paths.
-/

namespace Quadrisecants.LiftedSplit.Grid.Twist.LoopModel
open Set FundamentalGroup
noncomputable section

variable {U V W : Set Space}

private theorem rep_exists {x : U} (g : FundamentalGroup U x) :
    ∃ p : Path x x, fromPath (.mk p) = g := by
  rcases g with ⟨g⟩
  induction g using Path.Homotopic.Quotient.ind with
  | mk p => exact ⟨p,rfl⟩

private def rep {x : U} (g : FundamentalGroup U x) : Path x x :=
  (rep_exists g⁻¹).choose

private theorem rep_eq {x : U} (g : FundamentalGroup U x) :
    fromPath (.mk (rep g)) = g⁻¹ :=
  (rep_exists g⁻¹).choose_spec

private def deform {x : U} {p q : Path x x}
    (h : fromPath (.mk p) = fromPath (.mk q)) : Deformation U (forget p) (forget q) := by
  let F : p.Homotopy q := (Path.Homotopic.Quotient.exact (congrArg toPath h)).some
  exact {
    F := ⟨fun z => (F z).val,continuous_subtype_val.comp F.continuous⟩
    left := fun t => congrArg Subtype.val (F.apply_zero t)
    right := fun t => congrArg Subtype.val (F.apply_one t)
    source := fun t => congrArg Subtype.val (F.source t)
    target := fun t => congrArg Subtype.val (F.target t)
    stays := fun z => (F z).property }

private def compare (s : U ⊆ V) (x : U)
    {g : FundamentalGroup U x} {h : FundamentalGroup V (ContinuousMap.inclusion s x)}
    (e : FundamentalGroup.map (ContinuousMap.inclusion s) x g = h) :
    Deformation V (forget (rep g)) (forget (x := ContinuousMap.inclusion s x)
      (y := ContinuousMap.inclusion s x) (rep h)) := by
  apply deform (p := (rep g).map (ContinuousMap.inclusion s).continuous) (q := rep h)
  change FundamentalGroup.map (ContinuousMap.inclusion s) x (fromPath (.mk (rep g))) = _
  rw [rep_eq,rep_eq,map_inv,e]

universe u
variable {Γ G J S : Type u} [Group Γ] [Group G] [Group J] [Group S]
  {φ : G →* Γ} {ψ : J →* Γ} {i : S →* G} {j : S →* J}

private def product {x : U} (A : G →* FundamentalGroup U x) (g h : G) :
    Deformation U (forget (rep (A (g*h))))
      ((forget (rep (A g))).trans (forget (rep (A h)))) := by
  unfold forget
  rw [← Path.map_trans]
  apply deform
  change fromPath (.mk (rep (A (g*h)))) =
    fromPath (.mk (rep (A h))) * fromPath (.mk (rep (A g)))
  rw [rep_eq,rep_eq,rep_eq,map_mul,mul_inv_rev]

def of_diagram (cover : U ∪ V = W) (u : U ⊆ W) (v : V ⊆ W) (x : ↥(U ∩ V))
    (A : G →* FundamentalGroup U (ContinuousMap.inclusion inter_subset_left x))
    (B : J →* FundamentalGroup V (ContinuousMap.inclusion inter_subset_right x))
    (C : S ≃* FundamentalGroup ↥(U ∩ V) x)
    (D : FundamentalGroup W (ContinuousMap.inclusion (inter_subset_left.trans u) x) →* Γ)
    (ai : ∀ s, FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left) x (C s) = A (i s))
    (bj : ∀ s, FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right) x (C s) = B (j s))
    (ag : ∀ g, D (FundamentalGroup.map (ContinuousMap.inclusion u) _ (A g)) = φ g)
    (bh : ∀ h, D (FundamentalGroup.map (ContinuousMap.inclusion v) _ (B h)) = ψ h) :
    LoopModel φ ψ i j U V W where
  cover := cover
  sub := inter_subset_left.trans u
  x := x
  seam s := rep (C s)
  left g := (rep (A g)).map (ContinuousMap.inclusion u).continuous
  right h := (rep (B h)).map (ContinuousMap.inclusion v).continuous
  compareLeft s := compare _ x (ai s)
  compareRight s := compare _ x (bj s)
  productLeft g h := product A g h
  productRight g h := product B g h
  eS := C.symm.toMonoidHom
  eW := D
  commute g := by
    obtain ⟨s,rfl⟩ := C.surjective g
    rw [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply, ← ag, ← ai]
    apply congrArg D
    rcases C s with ⟨p⟩
    induction p using Path.Homotopic.Quotient.ind
    rfl
  seamValue s := by rw [rep_eq, map_inv, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
  leftValue g := by
    change D (FundamentalGroup.map (ContinuousMap.inclusion u) _ (fromPath (.mk (rep (A g))))) = _
    rw [rep_eq, ← map_inv]
    exact (ag g⁻¹).trans (map_inv φ g)
  rightValue h := by
    change D (FundamentalGroup.map (ContinuousMap.inclusion v) _ (fromPath (.mk (rep (B h))))) = _
    rw [rep_eq, ← map_inv]
    exact (bh h⁻¹).trans (map_inv ψ h)

end
end Quadrisecants.LiftedSplit.Grid.Twist.LoopModel
