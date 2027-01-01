import Quadrisecants.ConeContractsPresentation
import Quadrisecants.ConePatchFrame

/-!
# Applying the universal lift on a path-connected open set

Use ball charts for the target and the clear sides for the source.
No chart data or section choices occur in the hypotheses.
-/

namespace Quadrisecants.Family.Patch.Moving
open Set Metric Trace Projective LiftedPaths SupportDrop

variable {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K L U : Set E} {w : Window K} {P : Patch w L U} {ε : ℝ}
    (m : P.Moving ε) (h : Local.marked K = ∅) (c : Coordinates w)
    {O : Set E} [PathConnectedSpace ↥O] {o : O} (s : O ⊆ ball (0 : E) ε)
    (e : O ⊆ U \ L) (hL : IsClosed L) (hO : IsOpen O)

local notation "Γ" => FundamentalGroup (U \ L : Set E) ((ContinuousMap.inclusion e) o)
local notation "φ" => (ambient e o)
local notation "ρ" => (CutLabels.rho φ)

set_option maxHeartbeats 800000
include m h c s hL hO

theorem projective_of_open_kernel (B : KernelPeriods φ) :
    Module.Projective (MonoidAlgebra ℚ Γ) (PG ρ) := by
  let _ : LocallyPathConnectedSpace ↥O := hO.locallyPathConnectedSpace
  obtain ⟨V, ⟨F⟩, op, cv⟩ := BasedFrame.open_cover hO o
  exact m.projective_of_kernel F o e hL op cv h c s hO B

theorem images_of_open_kernel (B : KernelPeriods φ)
    (hi : LocallyIndicable Γ) {W : Set ↥O} (ow : IsOpen W) (ho : o ∈ W)
    (l : J → PG (1 : FundamentalGroup ↥O o →* ℚ) →ₗ[ℚ] ℚ)
    (C : J → P.Cut O) (clear : ∀ j, (C j).ClearOver W)
    (ext : ∀ j, BasedFrame.Extends o (ContinuousMap.inclusion ((C j).subset e))
      (fun g => l j (Projective.d (1 : FundamentalGroup ↥O o →* ℚ) g))) :
    BasedFrame.Conclusion φ (loopImage ho) l := by
  let _ : LocallyPathConnectedSpace ↥O := hO.locallyPathConnectedSpace
  let _ : LocallyPathConnectedSpace (P.Domain O) := (m.open_source s hO).locallyPathConnectedSpace
  obtain ⟨V, ⟨F⟩, op, cv⟩ := BasedFrame.open_cover hO o
  exact m.images_of_slides h c s F e hL hO op cv hi ow ho l
    (P.presentation_of_kernel F o e hL op cv B) C clear ext

end Quadrisecants.Family.Patch.Moving
