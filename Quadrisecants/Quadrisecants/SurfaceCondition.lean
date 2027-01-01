import Quadrisecants.VanKampenCollarApply
import Quadrisecants.VanKampenCollarBasepoint
import Quadrisecants.LiftedSplit
import Quadrisecants.BoxDuality
import Quadrisecants.FlatIntervals

/-!
# From the punctured frontier to the uniform loop condition

The surface group is taken at a point of the punctured frontier.
The group on the inside and the ambient group are based at the
point of the small ball where the loop is given.
-/

namespace Quadrisecants.Family
open Set Metric Trace SupportDrop LiftedPaths CutLabels LiftedSplit VanKampen
open Wild Local Face
noncomputable section
set_option maxHeartbeats 1600000

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {L : Set E} {δ : ℝ}

namespace LocalBox
variable (C : LocalBox L δ)

def FreeSurface : Prop :=
  ∀ z : C.punctured, ∃ T : Type u, Nonempty (FundamentalGroup ↥C.punctured z ≃* FreeGroup T)

def InjectiveCycles (hd : Module.finrank ℝ E = 3) : Prop :=
  ∀ (t : Height) (z : C.punctured) (o : C.O) (p : Path (C.radial t z) o),
    CycleInjective (agree_of_isPushout ((C.local_pushout hd t z).rebase p))

theorem kernel_periods (hd : Module.finrank ℝ E = 3)
    (free : C.FreeSurface) (inj : C.InjectiveCycles hd) (o : C.O) :
    Nonempty (KernelPeriods (C.φ o)) := by
  have s := C.A.frontier_connected hd C.D.op C.D.convex ⟨0,C.D.zero_mem⟩ C.D.comp
  obtain ⟨z,hz⟩ := s.nonempty
  let w : C.punctured := ⟨z,hz⟩
  obtain ⟨T,⟨B⟩⟩ := free w
  let t : Height := ⟨1/2,by norm_num,by norm_num⟩
  let _ : PathConnectedSpace ↥C.O := isPathConnected_iff_pathConnectedSpace.mp
    (C.A.path_connected hd C.D.op C.D.convex.isPreconnected ⟨0,C.D.zero_mem⟩)
  let p := PathConnectedSpace.somePath (C.radial t w) o
  exact of_pushout ((C.local_pushout hd t w).rebase p) B (inj t w o p)

theorem abelian_of_surface (hd : Module.finrank ℝ E = 3)
    (model : ArcDuality C.A) (ind : ∀ o : C.O, LocallyIndicable (C.Γ o))
    (free : C.FreeSurface) (inj : C.InjectiveCycles hd) :
    AbelianIn C.inclusion :=
  C.abelian_of_duality hd model ind (C.kernel_periods hd free inj)

end LocalBox

theorem box_condition (hd : Module.finrank ℝ E = 3)
    (model : ∀ {K : Set E} (A : ParamArc K), Nonempty (ArcDuality A))
    (ind : ∀ {K : Set E} {r : ℝ} (C : LocalBox K r) (o : C.O), LocallyIndicable (C.Γ o))
    (free : ∀ {K : Set E} {r : ℝ} (C : LocalBox K r), C.FreeSurface)
    (inj : ∀ {K : Set E} {r : ℝ} (C : LocalBox K r), C.InjectiveCycles hd) :
    BoxCondition E := by
  intro K r C
  exact C.abelian_of_surface hd (model C.A).some (ind C) (free C) (inj C)

end
end Quadrisecants.Family
