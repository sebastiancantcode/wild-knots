import Quadrisecants.ComplementGroups

/-!
# Degree functions on an arbitrary compact subset

The point computations give one generator on the outside of each
compact set. Exactness supplies a class for each locally constant
function on any compact subset parametrized inside an arc.
-/

namespace Quadrisecants.Complement
open Set Metric
noncomputable section

variable {E : Type*} [TopologicalSpace E]

structure Degrees (F : Groups E) where
  point : ∀ x : E, F.H {x}ᶜ ≃+ ℤ
  big : ∀ {K : Set E}, IsCompact K → ∃ w : F.H Kᶜ, ∀ x (hx : x ∈ K),
    point x (F.res (singleton_subset_iff.mpr hx) w) = 1
  localZero : F.LocalZero
  sep : F.Separated
  empty : Subsingleton (F.H ∅ᶜ)
  glue : ∀ {A B : Set E}, IsCompact A → IsCompact B →
    ∀ (a : F.H Aᶜ) (b : F.H Bᶜ), F.res (inter_subset_left (t := B)) a =
      F.res (inter_subset_right (s := A)) b →
      ∃ w : F.H (A ∪ B)ᶜ, F.res subset_union_left w = a ∧ F.res subset_union_right w = b

namespace Degrees
variable {F : Groups E} (D : Degrees F) {K L : Set E}

def atPoint (x : E) (hx : x ∈ K) : F.H Kᶜ →+ ℤ :=
  (D.point x).toAddMonoidHom.comp (F.res (singleton_subset_iff.mpr hx))

theorem at_res (sub : L ⊆ K) (x : E) (hx : x ∈ L) (w : F.H Kᶜ) :
    D.atPoint x hx (F.res sub w) = D.atPoint x (sub hx) w :=
  congrArg (D.point x) (F.res_comp _ _ w)

theorem unit (hk : IsCompact K) :
    ∃ w : F.H Kᶜ, ∀ x (hx : x ∈ K), D.atPoint x hx w = 1 := D.big hk

theorem constant (hk : IsCompact K) (n : ℤ) :
    ∃ w : F.H Kᶜ, ∀ x (hx : x ∈ K), D.atPoint x hx w = n := by
  obtain ⟨w,h⟩ := D.unit hk
  exact ⟨n • w,fun x hx => by rw [map_zsmul,h x hx,smul_eq_mul,mul_one]⟩

theorem locally_constant (hk : IsCompact K) (w : F.H Kᶜ) :
    IsLocallyConstant (fun x : K => D.atPoint x x.property w) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
  obtain ⟨c,hc⟩ := D.constant hk (D.atPoint x x.property w)
  have e : F.res (singleton_subset_iff.mpr x.property) (w - c) = 0 := by
    apply (D.point x).injective
    rw [map_zero]
    change D.atPoint x x.property (w - c) = 0
    rw [map_sub, hc, sub_self]
  obtain ⟨U,op,hx,h⟩ := D.localZero hk (w - c) x x.property e
  filter_upwards [(op.preimage (continuous_subtype_val (p := (· ∈ K)))).mem_nhds
    (show x ∈ Subtype.val ⁻¹' U from hx)] with y hy
  have hy' : y.val ∈ K ∩ U := ⟨y.property,hy⟩
  have van := D.at_res inter_subset_left y hy' (w-c)
  rw [h, map_zero, map_sub, hc] at van
  exact sub_eq_zero.mp van.symm

theorem determined {S : Set ℝ} {f : ℝ → E} (hs : IsCompact S) (hf : ContinuousOn f S)
    (hi : InjOn f S) (v w : F.H (f '' S)ᶜ)
    (e : ∀ x (hx : x ∈ f '' S), D.atPoint x hx v = D.atPoint x hx w) : v = w := by
  apply sub_eq_zero.mp
  refine F.zero_of_points D.localZero D.sep D.empty hs hf hi _ ?_
  intro t ht
  apply (D.point (f t)).injective
  rw [map_zero]
  change D.atPoint (f t) (mem_image_of_mem f ht) (v - w) = 0
  rw [map_sub,e,sub_self]

end Degrees
end
end Quadrisecants.Complement
