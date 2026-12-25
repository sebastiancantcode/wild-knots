module

public import WildKnot.FramingCompressionMap
public import WildKnot.BoundedTorusLayer
public import WildKnot.SingularExcision

@[expose] public section

/-!
# Injectivity into completed homology on an actual clasp region

Each compression track first moves in the child's tube and then in the
parent's tube. Both radial motions preserve the angular coordinate of
their respective charts. The real angular corrections on those two
solid tori are bounded by compactness. Hence one filtration estimate
works throughout the open region, including points approaching its ends.
-/

namespace WildKnot
open TubeLift TubeLift.Collar Energy Topology Set unitInterval
noncomputable section

namespace TubeLift.Collar

private theorem difference_bound (f : C(Solid,ℝ)) (x y : Solid) :
    -2 * ‖f‖ ≤ f x - f y := by
  have h (z) := abs_le.mp (show |f z| ≤ ‖f‖ by simpa using f.norm_coe_le_norm z)
  linarith [(h x).1,(h y).2]

variable {s t : Stage} (h : Tucked s t)

private theorem push_correction (f : C(Solid,ℝ))
    (hf : ∀ v, AngularAxis.standard.angle (t.chart v) = v.1 + (f v : Angle))
    (x : openLayer s t) :
    ∃ a : C(I,ℝ), a 0 = 0 ∧ -2 * ‖f‖ ≤ a 1 ∧
      ∀ u, (a u : Angle) = AngularAxis.standard.angle (pushMotion h (u,x)).val -
        AngularAxis.standard.angle x.val := by
  by_cases hx : x.val ∈ range t.chart
  · obtain ⟨v,hv⟩ := hx
    have hn := (outside_iff t.chart t.emb v).mp (hv.symm ▸ avoids_axis x)
    let a : C(I,ℝ) := ⟨fun u => f (radial u v) - f v,
      (f.continuous.comp (radial_cont continuous_id continuous_const (fun _ => hn))).sub
        continuous_const⟩
    refine ⟨a,?_,difference_bound _ _ _,fun u => ?_⟩
    · change f (radial 0 v) - f v = 0
      rw [initial,sub_self]
    · change ((f (radial u v) - f v : ℝ) : Angle) =
        AngularAxis.standard.angle (slide t.chart t.emb u x.val) -
          AngularAxis.standard.angle x.val
      rw [← hv,slide_in,hf,hf,AddCircle.coe_sub]
      exact (add_sub_add_left_eq_sub _ _ v.1).symm
  refine ⟨0,rfl,by change -2 * ‖f‖ ≤ 0; linarith [norm_nonneg f],fun u => ?_⟩
  change ((0:ℝ) : Angle) = AngularAxis.standard.angle (slide t.chart t.emb u x.val) -
    AngularAxis.standard.angle x.val
  rw [slide_out _ _ _ hx,sub_self,AddCircle.coe_zero]

theorem compression_bound (p : C(↥(openLayer s t),Target))
    (he : ∀ x, (p x).1 = AngularAxis.standard.angle x.val)
    (hs : s.axisCorrect) (ht : t.axisCorrect) :
    ∃ L : ℝ, ∀ x, L ≤ Compression.offset p (compression h p) x := by
  obtain ⟨g,hg⟩ := hs
  obtain ⟨f,hf⟩ := ht
  refine ⟨-2 * ‖g‖ + -2 * ‖f‖,fun x => ?_⟩
  obtain ⟨a,ha,hb,he'⟩ := push_correction h f hf x
  let v : C(I,Solid) := (unpack s open_in).comp ((pushMotion h).comp
    ⟨fun u => (u,x),continuous_id.prodMk continuous_const⟩)
  let b : C(I,ℝ) := ⟨fun u => g (squeeze (u,v u)) - g (v u) + a u, by fun_prop⟩
  have h₀ : b 0 = 0 := by
    change g (squeeze (0,v 0)) - g (v 0) + a 0 = 0
    rw [squeeze_zero,ha,sub_self,add_zero]
  have h₁ (u : I) : (b u : Angle) = (p (compression h p (u,x))).1 - (p x).1 := by
    rw [he,he]
    change ((g (squeeze (u,v u)) - g (v u) + a u : ℝ) : Angle) =
      AngularAxis.standard.angle (s.chart (squeeze (u,v u))) - AngularAxis.standard.angle x.val
    have hv : (pushMotion h (u,x)).val = s.chart (v u) := (chart_unpack s open_in _).symm
    rw [AddCircle.coe_add,AddCircle.coe_sub,he',hv,hg,hg]
    change _ = ((v u).1 + _) - _
    abel
  rw [Compression.offset_eq _ _ _ b h₀ h₁]
  exact add_le_add (difference_bound g _ _) hb

end TubeLift.Collar

namespace Clasp.Ambient

theorem region_bound (i : ℕ) (j : Fin (i+1)) :
    ∃ L : ℝ, ∀ x, L ≤ Compression.offset (phases.comp (regionInclusion i j))
      (regionHomotopy i j) x :=
  compression_bound ((run i).tucked j) (phases.comp (regionInclusion i j))
    (fun _ => rfl) (stage_correct i j.castSucc) (stage_correct i j.succ)

/-- No ordinary one-dimensional class of a region is lost on completion. -/
theorem region_injective (i : ℕ) (j : Fin (i+1)) :
    Function.Injective (Energy.cells (phases.comp (regionInclusion i j))
      (degree i)).all.includeFinite.induced := by
  obtain ⟨_,h⟩ := region_bound i j
  exact Compression.transfer _ (regionHomotopy i j) h _
    ((regionIntermediate i j).cover.inclusion_injective (degree i))

end Clasp.Ambient
end
end WildKnot
