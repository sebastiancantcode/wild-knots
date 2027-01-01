import Quadrisecants.ComplementPull
import Quadrisecants.ComplementDuality
import Quadrisecants.AbelianImage
import Quadrisecants.VanKampenCollar

/-! Transport the loop comparison by a change of linear coordinates.
Use the restriction of the same homeomorphism for every open set. -/
namespace Quadrisecants.Complement.Hurewicz
open Set VanKampen
noncomputable section

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : Groups Y}
    (e : E ≃L[ℝ] Y) {U V : Set E}

def chart (U : Set E) : U ≃ₜ (e.symm ⁻¹' U) where
  toFun x := ⟨e x,Groups.pull_mem e x.property⟩
  invFun y := ⟨e.symm y,y.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv y := Subtype.ext (e.apply_symm_apply y)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

def loops (x : U) : FundamentalGroup U x ≃* FundamentalGroup (e.symm ⁻¹' U) (chart e U x) :=
  induced (chart e U).toHomotopyEquiv x

theorem loops_natural (s : U ⊆ V) (x : U) (g : FundamentalGroup U x) :
    FundamentalGroup.map (ContinuousMap.inclusion (preimage_mono (f := e.symm) s))
      (chart e U x) (loops e x g) =
      loops e (ContinuousMap.inclusion s x) (FundamentalGroup.map (ContinuousMap.inclusion s) x g) := by
  exact (Trace.fundamental_comp (chart e U).toHomotopyEquiv.toFun
    (ContinuousMap.inclusion (preimage_mono (f := e.symm) s)) x g).symm.trans
    (Trace.fundamental_comp (ContinuousMap.inclusion s) (chart e V).toHomotopyEquiv.toFun x g)

def pull (H : Hurewicz F) (e : E ≃L[ℝ] Y) : Hurewicz (F.pull e) where
  loop op x g := H.loop (op.preimage e.symm.continuous) (chart e _ x) (loops e x g)
  mul op x g h := by
    rw [map_mul]
    exact H.mul _ _ _ _
  natural op oq s x g := by
    refine (H.natural (op.preimage e.symm.continuous) (oq.preimage e.symm.continuous)
      (preimage_mono s) (chart e _ x) (loops e x g)).trans ?_
    exact congrArg _ (loops_natural e s x g)
  onto op x pc := by
    have := isPathConnected_iff_pathConnectedSpace.mp pc
    exact (H.onto _ _ (isPathConnected_iff_pathConnectedSpace.mpr
      (chart e _).pathConnectedSpace)).comp (loops e x).surjective
  kernel op x g h := by
    have hz := H.kernel _ _ (loops e x g) h
    let φ := Group.Abelianization.of.comp (loops e x).symm.toMonoidHom
    have k : φ (loops e x g) = 1 := by
      rw [← Group.Abelianization.lift_apply_of φ _,hz,map_one]
    simpa only [φ,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply] using k

end
end Quadrisecants.Complement.Hurewicz
