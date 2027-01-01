import Quadrisecants.ComplementPull
import Quadrisecants.ComplementDegrees

/-! Point degrees and compact-set degree classes survive a linear
change of coordinates. The point equivalence uses the restriction map
for the equality of the corresponding singleton sets. -/
namespace Quadrisecants.Complement
open Set
noncomputable section

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : Groups Y}

def Groups.resEquiv (F : Groups Y) {A B : Set Y} (h : A = B) :
    F.H Aᶜ ≃+ F.H Bᶜ where
  toFun := F.res h.symm.subset
  invFun := F.res h.subset
  left_inv w := (F.res_comp h.subset h.symm.subset w).trans (F.ident _ w)
  right_inv w := (F.res_comp h.symm.subset h.subset w).trans (F.ident _ w)
  map_add' := map_add _

namespace Degrees
variable (D : Degrees F) (e : E ≃L[ℝ] Y)

def pullPoint (x : E) : (F.pull e).H {x}ᶜ ≃+ ℤ :=
  (F.resEquiv (Groups.pull_singleton e x)).trans (D.point (e x))

theorem pullPoint_res {K : Set E} (w : (F.pull e).H Kᶜ) {x : E} (hx : x ∈ K) :
    D.pullPoint e x ((F.pull e).res (singleton_subset_iff.mpr hx) w) =
      D.point (e x) (F.res (singleton_subset_iff.mpr (Groups.pull_mem e hx)) w) :=
  congrArg (D.point (e x)) (F.res_comp (Groups.pull_singleton e x).symm.subset
    (preimage_mono (singleton_subset_iff.mpr hx)) w)

def pull : Degrees (F.pull e) where
  point := D.pullPoint e
  big := by
    intro K hk
    obtain ⟨w,hw⟩ := D.big (Groups.pull_compact e hk)
    exact ⟨w,fun x hx => (D.pullPoint_res e (K := K) w hx).trans (hw _ (Groups.pull_mem e hx))⟩
  localZero := Groups.pull_localZero e D.localZero
  sep := Groups.pull_separated e D.sep
  empty := D.empty
  glue ha hb := D.glue (Groups.pull_compact e ha) (Groups.pull_compact e hb)

theorem pull_atPoint {K : Set E} (x : E) (hx : x ∈ K) (w : (F.pull e).H Kᶜ) :
    (D.pull e).atPoint x hx w = D.atPoint (e x) (Groups.pull_mem e hx) w :=
  D.pullPoint_res e w hx

end Degrees
end
end Quadrisecants.Complement
