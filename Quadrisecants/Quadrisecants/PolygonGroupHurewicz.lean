import Quadrisecants.PolygonGroup
import Quadrisecants.PolygonGroupPeriods
import Quadrisecants.PolygonGroupSurjective
import Quadrisecants.ComplementDuality

/-!
# Degree-one Hurewicz for open sets via polygonal chains

The Hurewicz map sends a loop to the class of any polygonal
representative. It is natural under inclusions. Its kernel is the
commutator subgroup even if the ambient space is disconnected.
-/

namespace Quadrisecants.PolygonGroup
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U V : Set E}
  (op : IsOpen U) (x : U)

def loop (g : FundamentalGroup U x) : (model E).groups.H U :=
  ((loopEquiv op x).symm g).homology

theorem loop_realize (p : Class x x) :
    loop op x (loopEquiv op x p) = p.homology := by
  rw [loop, MulEquiv.symm_apply_apply]

theorem loop_mul (g h : FundamentalGroup U x) :
    loop op x (g * h) = loop op x g + loop op x h := by
  unfold loop
  rw [map_mul, add_comm]
  exact Class.homology_trans _ _

theorem loop_natural (ov : IsOpen V) (i : U ⊆ V) (g : FundamentalGroup U x) :
    (model E).groups.map i (loop op x g) =
      loop ov (ContinuousMap.inclusion i x) (FundamentalGroup.map (ContinuousMap.inclusion i) x g) := by
  obtain ⟨p, rfl⟩ := (loopEquiv op x).surjective g
  rw [← loopEquiv_natural op ov i, loop_realize]
  exact (Class.homology_map i p).symm.trans (loop_realize ov (Set.inclusion i x)
    (loopMap i x p)).symm

theorem loop_onto (pc : IsPathConnected U) : Function.Surjective (loop op x) := by
  intro v
  obtain ⟨p, rfl⟩ := Class.homology_surjective x op pc v
  exact ⟨_, loop_realize op x p⟩

theorem loop_kernel (g : FundamentalGroup U x) (h : loop op x g = 0) :
    Group.Abelianization.of g = 1 := by
  obtain ⟨p, rfl⟩ := (loopEquiv op x).surjective g
  rw [loop_realize] at h
  induction p using Class.induction with | step w =>
  have hw : w.chain ∈ boundaries U := ((model E).mk_zero_iff (U := U) w.cycle).mp h
  exact Period.detect (Group.Abelianization.of.comp (loopEquiv op x).toMonoidHom) w hw

def hurewicz (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Complement.Hurewicz (model E).groups where
  loop op x := loop op x
  mul op x := loop_mul op x
  natural op ov i x := loop_natural op x ov i
  onto op x := loop_onto op x
  kernel op x := loop_kernel op x

end
end Quadrisecants.PolygonGroup
