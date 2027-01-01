import Quadrisecants.BoxContraction
import Quadrisecants.CannonUniform

/-! The local box condition concerns centered compact subarcs. -/

namespace Quadrisecants.Wild
open Set Metric Local Family Face Trace Filter
open scoped Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def BoxCondition (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∀ {L : Set E} {δ : ℝ} (C : LocalBox L δ), AbelianIn C.inclusion

/-- The tameness implication needed for compact arcs, stated separately. -/
def CannonCriterion (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∀ (f : ℝ → E) (a b : ℝ), a < b → ContinuousOn f (Icc a b) → InjOn f (Icc a b) →
    UniformAbelian (f '' Icc a b) → ∀ t ∈ Ioo a b, FlatAt (f '' Icc a b) (f t)

omit [InnerProductSpace ℝ E] in
theorem germ_of_subarc {f : ℝ → E} {a b c d t : ℝ} (hf : ContinuousOn f (Icc a b))
    (hi : InjOn f (Icc a b)) (s : Icc c d ⊆ Icc a b) (ht : t ∈ Ioo c d) :
    (f '' Icc c d) =ᶠ[𝓝 (f t)] (f '' Icc a b) := by
  let R := Icc a b ∩ (Ioo c d)ᶜ
  have hk : IsCompact R := isCompact_Icc.inter_right isOpen_Ioo.isClosed_compl
  have h := (hk.image_of_continuousOn (hf.mono inter_subset_left)).isClosed.isOpen_compl
  have ht' : f t ∈ (f '' R)ᶜ := by
    rintro ⟨u,hu,e⟩
    exact hu.2 ((hi hu.1 (s (Ioo_subset_Icc_self ht)) e).symm ▸ ht)
  filter_upwards [h.mem_nhds ht'] with y hy
  constructor
  · exact fun h => image_mono s h
  · rintro ⟨u,hu,rfl⟩
    have in' : u ∈ Ioo c d := by
      by_contra hout
      exact hy ⟨u,⟨hu,hout⟩,rfl⟩
    exact mem_image_of_mem _ (Ioo_subset_Icc_self in')

variable [FiniteDimensional ℝ E] [Nontrivial E]
    (h : DiskTheorem (sphere (0:E) 1)) (hd : Module.finrank ℝ E = 3)
    (boxes : BoxCondition E) (cannon : CannonCriterion E)
    {f : ℝ → E} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b))
    (hm : marked (f '' Icc a b) = ∅)

include h hd boxes hf hi hm

theorem uniform_of_wild_interval (hw : ∀ t ∈ Ioo a b, ¬FlatAt (f '' Icc a b) (f t))
    {c d : ℝ} (hc : a < c) (hd' : d < b) (lt : c < d) :
    UniformAbelian (f '' Icc c d) := by
  have hs := Icc_subset_Icc hc.le hd'.le
  apply uniform_of_local (isCompact_Icc.image_of_continuousOn (hf.mono hs))
  intro p hp
  apply local_of_centered
  intro ε he
  obtain ⟨C⟩ := local_boxes h hd hf hi hm hw hc hd' lt hp he
  have s : C.target ⊆ ball (0:E) ε \ ((fun x => x - p) '' (f '' Icc c d)) :=
    sdiff_subset_sdiff_left (ball_subset_ball C.lt.le)
  exact ⟨C.D.r,C.D.pos,C.inclusion.trans s,(boxes C).mono Subset.rfl s⟩

include cannon

theorem exists_flat (hab : a < b) : ∃ t ∈ Ioo a b, FlatAt (f '' Icc a b) (f t) := by
  by_contra! hw
  obtain ⟨c,hc,hc'⟩ := exists_between hab
  obtain ⟨d,lt,hd'⟩ := exists_between hc'
  obtain ⟨t,ht,ht'⟩ := exists_between lt
  have hs := Icc_subset_Icc hc.le hd'.le
  have unif := uniform_of_wild_interval h hd boxes hf hi hm hw hc hd' lt
  have flat := cannon f c d lt (hf.mono hs) (hi.mono hs) unif t ⟨ht,ht'⟩
  exact hw t ⟨hc.trans ht,ht'.trans hd'⟩
    ((flatAt_congr (germ_of_subarc hf hi hs ⟨ht,ht'⟩)).mp flat)

/-- Every nondegenerate interval contains an interior flat point of the original arc. -/
theorem flat_in_every_interval {c d : ℝ} (hc : a ≤ c) (hd' : d ≤ b) (lt : c < d) :
    ∃ t ∈ Ioo c d, FlatAt (f '' Icc a b) (f t) := by
  have hs := Icc_subset_Icc hc hd'
  have he : marked (f '' Icc c d) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro Q hQ
    have e := marked_mono (image_mono hs) hQ
    rw [hm] at e
    exact e
  obtain ⟨t,ht,flat⟩ := exists_flat h hd boxes cannon (hf.mono hs) (hi.mono hs) he lt
  exact ⟨t,ht,(flatAt_congr (germ_of_subarc hf hi hs ht)).mp flat⟩

end
end Quadrisecants.Wild
