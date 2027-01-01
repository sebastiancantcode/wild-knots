import Quadrisecants.ConeContactRadial
import Quadrisecants.ArcTails

/-!
# A nontrivial interval of injective directions forces a flat point

Use the inverse parameter on the embedded arc to locate a nontrivial
closed parameter interval inside the remote image. On its interior
the smaller arc and the whole arc have the same ambient germ.
-/

namespace Quadrisecants.Family.ParamArc
open Set Filter Columns Wild
open scoped Topology
noncomputable section

section Parameter
variable {E : Type*} [NormedAddCommGroup E] {K : Set E} (A : ParamArc K)

/-- The inverse parameter extends continuously to the ambient space. -/
theorem parameter :
    ∃ θ : C(E,ℝ), ∀ t ∈ Icc A.a A.b, θ (A.k t) = t := by
  have ck : Continuous (fun x : Icc A.a A.b => A.k x) :=
    continuousOn_iff_continuous_domRestrict.mp A.cont
  have e := ck.isClosedEmbedding (fun x y h => Subtype.ext (A.inj x.property y.property h))
  obtain ⟨θ,he⟩ := ContinuousMap.exists_extension' e
    (⟨Subtype.val, continuous_subtype_val⟩ : C(Icc A.a A.b,ℝ))
  exact ⟨θ, fun t ht => congrFun he ⟨t,ht⟩⟩

theorem interval_in_image {f : ℝ → E} (hf : ContinuousOn f (Icc 0 1))
    (hi : InjOn f (Icc 0 1)) (hs : MapsTo f (Icc 0 1) K) :
    ∃ a b, a < b ∧ Icc a b ⊆ Icc A.a A.b ∧ A.k '' Icc a b ⊆ f '' Icc 0 1 := by
  obtain ⟨θ,hθ⟩ := A.parameter
  let u := θ ∘ f
  have back (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      u x ∈ Icc A.a A.b ∧ A.k (u x) = f x := by
    obtain ⟨t,ht,he⟩ := A.image.symm.subset (hs hx)
    have e : u x = t := (congrArg θ he.symm).trans (hθ t ht)
    rwa [e, and_iff_right ht]
  have hz : (0 : ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have ho : (1 : ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hn : u 0 ≠ u 1 := by
    intro e
    exact hi.ne hz ho zero_ne_one
      ((back 0 hz).2.symm.trans ((congrArg A.k e).trans (back 1 ho).2))
  have conn := isPreconnected_Icc.image u (θ.continuous.comp_continuousOn hf)
  obtain ⟨a,b,lt,sub⟩ : ∃ a b, a < b ∧ Icc a b ⊆ u '' Icc 0 1 := by
    rcases hn.lt_or_gt with h | h
    · exact ⟨_,_,h,conn.Icc_subset (mem_image_of_mem u hz) (mem_image_of_mem u ho)⟩
    · exact ⟨_,_,h,conn.Icc_subset (mem_image_of_mem u ho) (mem_image_of_mem u hz)⟩
  refine ⟨a,b,lt,?_,?_⟩
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := sub ht
    exact (back x hx).1
  · rintro _ ⟨t,ht,rfl⟩
    obtain ⟨x,hx,rfl⟩ := sub ht
    exact ⟨x,hx,(back x hx).2.symm⟩

/-- Test the smaller arc by the extended parameter near an interior point. -/
theorem subarc_germ {a b t : ℝ} (sub : Icc a b ⊆ Icc A.a A.b) (ht : t ∈ Ioo a b) :
    (A.k '' Icc a b) =ᶠ[𝓝 (A.k t)] K := by
  obtain ⟨θ,hθ⟩ := A.parameter
  have h : θ (A.k t) ∈ Ioo a b := by rw [hθ t (sub (Ioo_subset_Icc_self ht))]; exact ht
  filter_upwards [(isOpen_Ioo.preimage θ.continuous).mem_nhds h] with y hy
  constructor
  · exact fun hy => A.image.subset (image_mono sub hy)
  · intro hK
    obtain ⟨s,hs,rfl⟩ := A.image.symm.subset hK
    change θ (A.k s) ∈ Ioo a b at hy
    rw [hθ s hs] at hy
    exact mem_image_of_mem _ (Ioo_subset_Icc_self hy)

end Parameter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {K : Set E} (A : ParamArc K)

theorem flat_of_interval {a b : ℝ} (hab : a < b)
    (sub : Icc a b ⊆ Icc A.a A.b) (hp : ∀ t ∈ Icc a b, 0 < ‖A.k t‖)
    (hd : InjOn (direction ∘ A.k) (Icc a b)) :
    ∃ t ∈ Ioo A.a A.b, FlatAt K (A.k t) := by
  let t := (a+b)/2
  let r := (b-a)/2
  have hr : 0 < r := half_pos (sub_pos.mpr hab)
  have ht : t ∈ Ioo a b := ⟨by unfold t; linarith, by unfold t; linarith⟩
  have he : t ∈ Ioo A.a A.b :=
    ⟨(sub (left_mem_Icc.mpr hab.le)).1.trans_lt ht.1,
      ht.2.trans_le (sub (right_mem_Icc.mpr hab.le)).2⟩
  let v : ℝ → ℝ := fun x => t + x
  have vm : MapsTo v (Icc (-r) r) (Icc a b) := by
    intro x hx
    change a ≤ t + x ∧ t + x ≤ b
    dsimp [r] at hx
    dsimp [t]
    constructor <;> linarith [hx.1,hx.2]
  have vi : InjOn v (Icc (-r) r) := fun _ _ _ _ e => add_left_cancel e
  have vf : (A.k ∘ v) '' Icc (-r) r = A.k '' Icc a b := by
    rw [image_comp]
    apply congrArg (A.k '' ·)
    refine Subset.antisymm vm.image_subset ?_
    intro x hx
    refine ⟨x-t,?_,add_sub_cancel _ _⟩
    dsimp [t,r]
    constructor <;> linarith [hx.1,hx.2]
  have flat := ConeContact.flat_of_direction (γ := A.k ∘ v) hr
    ((A.cont.mono sub).comp (continuous_const.add continuous_id).continuousOn vm)
    ((A.inj.mono sub).comp vi vm) (fun _ hx => hp _ (vm hx)) (hd.comp vi vm)
  rw [vf,Function.comp_apply,show v 0 = t from add_zero t] at flat
  exact ⟨t,he,(flatAt_congr (A.subarc_germ sub ht)).mp flat⟩

/-- A remote arc of distinct directions anywhere in the given arc
produces a flat interior point of the given arc. -/
theorem flat_of_remote {f : ℝ → E} (hf : ContinuousOn f (Icc 0 1))
    (hi : InjOn f (Icc 0 1)) (hs : ∀ t ∈ Icc (0:ℝ) 1, f t ∈ K ∧ 0 < ‖f t‖)
    (hd : InjOn (direction ∘ f) (Icc 0 1)) :
    ∃ t ∈ Ioo A.a A.b, FlatAt K (A.k t) := by
  obtain ⟨a,b,hab,sub,hf'⟩ := A.interval_in_image hf hi (fun _ ht => (hs _ ht).1)
  refine A.flat_of_interval hab sub ?_ ?_
  · intro t ht
    obtain ⟨x,hx,e⟩ := hf' (mem_image_of_mem A.k ht)
    rw [← e]
    exact (hs x hx).2
  · intro s hs' t ht' h
    obtain ⟨x,hx,ex⟩ := hf' (mem_image_of_mem A.k hs')
    obtain ⟨y,hy,ey⟩ := hf' (mem_image_of_mem A.k ht')
    have eq := hd hx hy ((congrArg direction ex).trans (h.trans (congrArg direction ey.symm)))
    exact A.inj (sub hs') (sub ht') (ex.symm.trans ((congrArg f eq).trans ey))

end
end Quadrisecants.Family.ParamArc
