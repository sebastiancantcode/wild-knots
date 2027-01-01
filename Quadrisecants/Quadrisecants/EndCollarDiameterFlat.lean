import Quadrisecants.EndCollarDiameter
import Quadrisecants.EndCollarPole

/-! One small cut in the image of an embedded arc. The two endpoints
of the retained diameter have exterior charts with the same half-axis. -/

namespace Quadrisecants.EndCollar
open Set Topology Wild
noncomputable section

variable {Y : Type*} [MetricSpace Y] {U : Set Y} {a b p : ℝ}

theorem CutBall.normal_ends {f : ℝ → Y} {c d : ℝ} (B : CutBall (f '' Icc a b))
    (hi : InjOn f (Icc a b)) (ac : a < c) (cd : c < d) (db : d < b)
    (closed : B.solid ∩ f '' Icc a b = f '' Icc c d)
    (opened : B.hole ∩ f '' Icc a b = f '' Ioo c d) :
    NormalChart (B.holeᶜ \ f '' Icc a b) (f c) (Ici 0) ∧
    NormalChart (B.holeᶜ \ f '' Icc a b) (f d) (Ici 0) := by
  have atEnd {t : ℝ} (ht : t ∈ Icc c d) (no : t ∉ Ioo c d) :
      NormalChart (B.holeᶜ \ f '' Icc a b) (f t) (Ici 0) := by
    have sub : Icc c d ⊆ Icc a b := Icc_subset_Icc ac.le db.le
    have hit := closed.symm.subset (mem_image_of_mem _ ht)
    apply B.normal _ hit.2
    rw [B.rim_eq]
    refine ⟨hit.1,fun h => ?_⟩
    obtain ⟨u,hu,he⟩ := opened.subset ⟨h,hit.2⟩
    exact no (hi (sub (Ioo_subset_Icc_self hu)) (sub ht) he ▸ hu)
  exact ⟨atEnd (left_mem_Icc.mpr cd.le) (fun h => lt_irrefl _ h.1),
    atEnd (right_mem_Icc.mpr cd.le) (fun h => lt_irrefl _ h.2)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : ℝ → E} {j : E → Y} {K : Set E}

theorem cut_of_flat (hd : Module.finrank ℝ E = 3)
    (hf : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b)) (hk : f '' Icc a b = K)
    (emb : IsOpenEmbedding j) (hp : p ∈ Ioo a b) (flat : FlatAt K (f p))
    (ou : IsOpen U) (near : j (f p) ∈ U) :
    ∃ B : CutBall (j '' K), B.center = j (f p) ∧ IsOpen B.hole ∧ closure B.hole ⊆ U ∧
      ∃ c d : ℝ, a < c ∧ c < p ∧ p < d ∧ d < b ∧
        closure B.hole ∩ j '' K = (j ∘ f) '' Icc c d ∧ B.hole ∩ j '' K = (j ∘ f) '' Ioo c d ∧
        NormalChart (B.holeᶜ \ j '' K) (j (f c)) (Ici 0) ∧
        NormalChart (B.holeᶜ \ j '' K) (j (f d)) (Ici 0) := by
  have h : f p ∈ K := hk.subset (mem_image_of_mem _ (Ioo_subset_Icc_self hp))
  have normal := (normal_of_flat hd h flat).embed emb
  have inj := emb.injective.comp_injOn hi
  have mem : j (f p) ∈ U \ {j (f a),j (f b)} := by
    have ab := (hp.1.trans hp.2).le
    refine ⟨near,?_⟩
    rintro (e | e)
    · exact hp.1.ne' (inj (Ioo_subset_Icc_self hp) (left_mem_Icc.mpr ab) e)
    exact hp.2.ne (inj (Ioo_subset_Icc_self hp) (right_mem_Icc.mpr ab) e)
  subst K
  rw [image_image] at normal ⊢
  obtain ⟨B,he,sub⟩ := normal.cutBall
    ((ou.sdiff (((finite_singleton _).insert _).isClosed)).mem_nhds mem)
  obtain ⟨c,d,ac,cp,pd,db,closed,opened⟩ := B.diameter
    (emb.continuous.comp_continuousOn hf) inj hp he
    (fun h => (sub h).2 (Or.inl rfl)) (fun h => (sub h).2 (Or.inr rfl))
  refine ⟨B,he,B.isOpen,?_,c,d,ac,cp,pd,db,?_,opened,
    B.normal_ends inj ac (cp.trans pd) db closed opened⟩
  · rw [B.closure_hole]
    exact sub.trans sdiff_subset
  · rwa [B.closure_hole]

end
end Quadrisecants.EndCollar
