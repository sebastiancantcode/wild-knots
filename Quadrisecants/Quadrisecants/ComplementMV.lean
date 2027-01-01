import Quadrisecants.ComplementRealize

/-! Mayer--Vietoris in the two degrees used by an arc. -/

namespace Quadrisecants.Complement
open Set
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F G : Groups E}

structure MV (F G : Groups E) where
  bd : ∀ {U V K : Set E}, Kᶜ = U ∪ V → F.H Kᶜ →+ G.H (U ∩ V)
  natural : ∀ {U V K U' V' K' : Set E} (h : Kᶜ = U ∪ V) (h' : K'ᶜ = U' ∪ V')
    (s : U ⊆ U') (t : V ⊆ V') (r : K' ⊆ K), IsOpen U → IsOpen V → IsOpen U' → IsOpen V' →
    ∀ w, bd h' (F.res r w) = G.map (inter_subset_inter s t) (bd h w)
  exact₁ : ∀ {U V K : Set E} (h : Kᶜ = U ∪ V), IsOpen U → IsOpen V →
    ∀ x : G.H (U ∩ V), G.map inter_subset_left x = 0 → G.map inter_subset_right x = 0 →
      ∃ w, bd h w = x
  exact₂ : ∀ {U V K : Set E} (h : Kᶜ = U ∪ V), IsOpen U → IsOpen V →
    ∀ w, bd h w = 0 ↔ ∃ a b,
      F.map (subset_union_left.trans h.symm.subset) a +
        F.map (subset_union_right.trans h.symm.subset) b = w
  empty₁ : Subsingleton (G.H ∅ᶜ)
  point₁ : ∀ x : E, Subsingleton (G.H {x}ᶜ)
  localZero : G.LocalZero
  convex₁ : ∀ {U : Set E}, IsOpen U → Convex ℝ U → Subsingleton (G.H U)
  convex₂ : ∀ {U : Set E}, IsOpen U → Convex ℝ U → Subsingleton (F.H U)

namespace MV
variable (M : MV F G) (D : Degrees F)
include M D

theorem separated : G.Separated := by
  intro A B ka kb cut
  have h : (A ∩ B)ᶜ = Aᶜ ∪ Bᶜ := compl_inter _ _
  have van (w : F.H (A ∩ B)ᶜ) : M.bd h w = 0 := by
    apply (M.exact₂ h ka.isClosed.isOpen_compl kb.isClosed.isOpen_compl w).mpr
    rcases (A ∩ B).eq_empty_or_nonempty with e | ⟨x,hx⟩
    · have sub : Subsingleton (F.H (A ∩ B)ᶜ) := by rw [e]; exact D.empty
      exact ⟨0,0,sub.elim _ _⟩
    obtain ⟨v,hv⟩ := D.constant ka (D.atPoint x hx w)
    refine ⟨v,0,?_⟩
    rw [map_zero, add_zero]
    apply D.eq_on_small cut
    intro y hy
    have eq := cut hy hx
    subst y
    exact (D.at_res inter_subset_left x hy v).trans (hv _ _)
  intro x a b
  have s : (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ := compl_union _ _
  have l : G.map inter_subset_left (G.map s.subset x) = 0 :=
    (G.comp _ _ _).trans a
  have r : G.map inter_subset_right (G.map s.subset x) = 0 :=
    (G.comp _ _ _).trans b
  obtain ⟨w,e⟩ := M.exact₁ h ka.isClosed.isOpen_compl kb.isClosed.isOpen_compl _ l r
  have z := congrArg (G.map s.symm.subset) (e.symm.trans (van w))
  rw [G.comp, map_zero] at z
  exact (G.ident _ _).symm.trans z

theorem arc_acyclic {S : Set ℝ} {f : ℝ → E}
    (hs : IsCompact S) (hf : ContinuousOn f S) (hi : InjOn f S) :
    Subsingleton (G.H (f '' S)ᶜ) := by
  have vanish (x : G.H (f '' S)ᶜ) : x = 0 :=
    G.zero_of_points M.localZero (M.separated D) M.empty₁ hs hf hi x
      (fun t _ => (M.point₁ (f t)).elim _ _)
  exact ⟨fun x y => (vanish x).trans (vanish y).symm⟩

end MV
end
end Quadrisecants.Complement
