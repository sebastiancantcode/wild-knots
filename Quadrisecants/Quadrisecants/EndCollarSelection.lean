import Quadrisecants.EndCollarWindow
import Quadrisecants.EndCollarBall

/-!
# Choosing disjoint straight balls

Choose disjoint open neighborhoods by strict comparison of distances
to the finitely many centers. The closed chart balls inside these
neighborhoods avoid the distinguished point and both endpoints.
-/

namespace Quadrisecants.EndCollar
open Set Metric Filter
open scoped Topology
noncomputable section

variable {Y : Type*} [MetricSpace Y] {f : ℝ → Y} {a b p : ℝ} {U : Set Y}

namespace Window

variable (W : Window a b p)

def kept := Icc a b ∩ Icc W.c W.d

theorem sites_kept : W.sites ⊆ W.kept := by
  rintro t ⟨h,ht⟩
  refine ⟨ht,?_⟩
  rcases h with e|e
  · exact (show t = W.c from e).symm ▸ left_mem_Icc.mpr (W.left.trans W.right).le
  exact (show t = W.d from e).symm ▸ right_mem_Icc.mpr (W.left.trans W.right).le

theorem select (hf : InjOn f (Icc a b)) (hp : p ∈ Icc a b)
    (ou : IsOpen U) (sub : f '' W.kept ⊆ U)
    (charts : ∀ i : W.sites, NormalChart (f '' Icc a b)ᶜ (f i) univ) :
    ∃ B : W.sites → CutBall (f '' Icc a b), (∀ i, (B i).center = f i) ∧
      (∀ i, (B i).solid ⊆ U \ {f a,f p,f b}) ∧
      Pairwise (fun i j => Disjoint (B i).solid (B j).solid) := by
  let Z := U \ {f a,f p,f b}
  have opz : IsOpen Z := ou.sdiff (by exact (finite_singleton (f b) |>.insert (f p)
    |>.insert (f a)).isClosed)
  let V (i : W.sites) := Z ∩ ⋂ j ∈ ({i}ᶜ : Set W.sites), {z | dist z (f i) < dist z (f j)}
  have near (i : W.sites) : V i ∈ 𝓝 (f i) := by
    have op : IsOpen (V i) := opz.inter ((Set.toFinite _).isOpen_biInter
      fun _ _ => isOpen_lt (continuous_id.dist continuous_const)
        (continuous_id.dist continuous_const))
    apply op.mem_nhds
    refine ⟨⟨sub (mem_image_of_mem _ (W.sites_kept i.property)),?_⟩,?_⟩
    · have h := i.property.2
      have ab := hp.1.trans hp.2
      have int := W.interior_sites i
      rintro (e|e|e)
      · exact int.1.ne' (hf h (left_mem_Icc.mpr ab) e)
      · exact W.site_ne i (hf h hp e)
      exact int.2.ne (hf h (right_mem_Icc.mpr ab) e)
    · apply mem_iInter₂.mpr
      intro j hj
      change dist (f i) (f i) < dist (f i) (f j)
      rw [dist_self]
      exact dist_pos.mpr fun eq => hj (Subtype.ext (hf j.property.2 i.property.2 eq.symm))
  choose B center small using fun i => (charts i).cutBall (near i)
  refine ⟨B,center,fun i => (small i).trans inter_subset_left,?_⟩
  intro i j neq
  apply disjoint_left.mpr
  intro z zi zj
  exact (show dist z (f i) < dist z (f j) from
    mem_iInter₂.mp (small i zi).2 j (Ne.symm neq)).not_ge
      (show dist z (f j) < dist z (f i) from mem_iInter₂.mp (small j zj).2 i neq).le

end Window
end
end Quadrisecants.EndCollar
