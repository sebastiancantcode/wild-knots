import Quadrisecants.ComplementPull
import Quadrisecants.ComplementMV

/-! Transport Mayer--Vietoris by inverse images. -/
namespace Quadrisecants.Complement.MV
open Set
noncomputable section

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {F G : Groups Y} (m : MV F G) (e : E ≃L[ℝ] Y)

theorem pull_cover {K U V : Set E} (h : Kᶜ = U ∪ V) :
    (e.symm ⁻¹' K)ᶜ = (e.symm ⁻¹' U) ∪ (e.symm ⁻¹' V) :=
  congrArg (fun S => e.symm ⁻¹' S) h

def pull : MV (F.pull e) (G.pull e) where
  bd h := m.bd (pull_cover e h)
  natural h h' s t r ou ov ou' ov' := m.natural (pull_cover e h) (pull_cover e h')
    (preimage_mono s) (preimage_mono t) (preimage_mono r)
    (ou.preimage e.symm.continuous) (ov.preimage e.symm.continuous)
    (ou'.preimage e.symm.continuous) (ov'.preimage e.symm.continuous)
  exact₁ h ou ov := m.exact₁ (pull_cover e h)
    (ou.preimage e.symm.continuous) (ov.preimage e.symm.continuous)
  exact₂ h ou ov := m.exact₂ (pull_cover e h)
    (ou.preimage e.symm.continuous) (ov.preimage e.symm.continuous)
  empty₁ := m.empty₁
  point₁ x := Groups.pull_subsingleton e (m.point₁ (e x))
  localZero := Groups.pull_localZero e m.localZero
  convex₁ op cv := m.convex₁ (op.preimage e.symm.continuous)
    (cv.linear_preimage e.symm.toLinearEquiv.toLinearMap)
  convex₂ op cv := m.convex₂ (op.preimage e.symm.continuous)
    (cv.linear_preimage e.symm.toLinearEquiv.toLinearMap)

end
end Quadrisecants.Complement.MV
