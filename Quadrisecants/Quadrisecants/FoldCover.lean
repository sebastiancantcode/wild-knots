import Quadrisecants.Families

/-!
# Countability and successive removal of folds

A nondegenerate component contains an interval of first parameters with
nonempty interior. These intervals are pairwise disjoint, so separability
gives countability. This argument does not count singleton components.
The schedules below allow empty stages and visit each specified fold once.
-/

namespace Quadrisecants.FoldCover

open Set Quadrisecants.EndsOfPairs Quadrisecants.Matching Quadrisecants.Families

variable {Y : Type*} {h : ℝ → Y} {B : ℝ} {C D : Set (ℝ × ℝ)}
  {S : Set (Set (ℝ × ℝ))}

/-- All folds, independently of which radial order they carry. -/
def folds (h : ℝ → Y) (B : ℝ) : Set (Set (ℝ × ℝ)) :=
  {C ∈ components h B | ∃ a u b, Fold.IsFold C a u b}

theorem disjoint_parameters (htwo : ∀ v, {s ∈ domain B | h s = v}.encard ≤ 2) :
    (components h B).PairwiseDisjoint used := by
  intro C hc D hd hne
  exact Set.disjoint_left.mpr fun _ hx hy =>
    hne (eq_of_common_parameter htwo hc hd hx hy)

theorem nontrivial_countable (htwo : ∀ v, {s ∈ domain B | h s = v}.encard ≤ 2) :
    {C ∈ components h B | C.Nontrivial}.Countable := by
  have hd : {C ∈ components h B | C.Nontrivial}.PairwiseDisjoint used :=
    (disjoint_parameters htwo).subset (fun _ hc => hc.1)
  apply hd.countable_of_nonempty_interior
  rintro C ⟨hc, hn⟩
  have hi := (pair_projections htwo (component_subset hc)).1
  obtain ⟨x, hx, y, hy, hxy⟩ := (hn.image_of_injOn hi).exists_lt
  have ho := (projections (component_connected hc).2).1
  have hs : Ioo x y ⊆ used C :=
    Ioo_subset_Icc_self.trans ((ho.out hx hy).trans subset_union_left)
  exact (nonempty_Ioo.mpr hxy).mono (interior_maximal hs isOpen_Ioo)

theorem folds_countable (htwo : ∀ v, {s ∈ domain B | h s = v}.encard ≤ 2) :
    (folds h B).Countable := by
  apply (nontrivial_countable htwo).mono
  rintro C ⟨hc, a, u, b, hf⟩
  obtain ⟨t, hat, htu⟩ := exists_between hf.left_lt
  have ht : t ∈ Prod.fst '' C := hf.fst_image.symm ▸ (show t ∈ Ico a u from ⟨hat.le, htu⟩)
  obtain ⟨p, hp, he⟩ := ht
  exact ⟨hc, (a, b), hf.base, p, hp, fun h => hat.ne ((congrArg Prod.fst h).trans he)⟩

/-- Deleting the base pair leaves exactly the trace of an open vertical
strip on the full coincidence space. -/
theorem strip {a u b : ℝ} (htwo : ∀ v, {s ∈ domain B | h s = v}.encard ≤ 2)
    (hc : C ∈ components h B) (hf : Fold.IsFold C a u b) :
    C \ {(a, b)} = pairs h (domain B) ∩ Prod.fst ⁻¹' Ioo a u := by
  have hi := (pair_projections htwo (Subset.rfl : pairs h (domain B) ⊆ _)).1
  have hs := component_subset hc
  ext p
  constructor
  · rintro ⟨hp, hne⟩
    have hx : p.1 ∈ Ico a u := hf.fst_image ▸ mem_image_of_mem _ hp
    exact ⟨hs hp, hx.1.lt_of_ne (fun he => hne (hi (hs hp) (hs hf.base) he.symm)), hx.2⟩
  · rintro ⟨hp, hx⟩
    have hm : p.1 ∈ Prod.fst '' C := hf.fst_image.symm ▸ Ioo_subset_Ico_self hx
    obtain ⟨q, hq, he⟩ := hm
    have hqp : q = p := hi (hs hq) hp he
    exact ⟨hqp ▸ hq, fun heq => hx.1.ne (congrArg Prod.fst (Eq.symm heq))⟩

/-- The union of any selected folds is relatively open in the pair space
after removing a countable set of base pairs. -/
theorem open_except_bases (htwo : ∀ v, {s ∈ domain B | h s = v}.encard ≤ 2)
    (hs : S ⊆ folds h B) :
    ∃ Q ⊆ ⋃₀ S, Q.Countable ∧ ∃ U : Set (ℝ × ℝ), IsOpen U ∧
      (⋃₀ S) \ Q = pairs h (domain B) ∩ U := by
  have : Countable S := ((folds_countable htwo).mono hs).to_subtype
  have witnesses (W : S) : ∃ a u b, Fold.IsFold W.val a u b := (hs W.property).2
  choose a u b hf using witnesses
  let base := fun W : S => (a W, b W)
  let U := ⋃ W : S, (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Ioo (a W) (u W)
  have hc (W : S) := (hs W.property).1
  have trace (W : S) := strip htwo (hc W) (hf W)
  refine ⟨range base, ?_, countable_range _, U,
    isOpen_iUnion (fun _ => isOpen_Ioo.preimage continuous_fst), ?_⟩
  · rintro _ ⟨W, rfl⟩
    exact ⟨W.val, W.property, (hf W).base⟩
  ext p
  constructor
  · rintro ⟨⟨C, hC, hp⟩, hn⟩
    let W : S := ⟨C, hC⟩
    have hm := (trace W).subset ⟨hp, fun he => hn ⟨W, Eq.symm he⟩⟩
    exact ⟨hm.1, mem_iUnion.mpr ⟨W, hm.2⟩⟩
  · rintro ⟨hp, hu⟩
    obtain ⟨W, hw⟩ := mem_iUnion.mp hu
    have hm := (trace W).symm.subset ⟨hp, hw⟩
    refine ⟨⟨W.val, W.property, hm.1⟩, ?_⟩
    rintro ⟨V, he⟩
    have hv : p ∈ V.val := he ▸ (hf V).base
    have heq : V = W := Subtype.ext (eq_of_common_parameter htwo (hc V) (hc W)
      (.inl (mem_image_of_mem Prod.fst hv)) (.inl (mem_image_of_mem Prod.fst hm.1)))
    subst V
    exact hm.2 he.symm

/-- An empty stage calls for no change. Distinct stages cannot act on the
same parameter, and the scheduled union is exactly the requested family. -/
structure IsSchedule (S : Set (Set (ℝ × ℝ))) (F : ℕ → Set (ℝ × ℝ)) : Prop where
  stage : ∀ n, F n = ∅ ∨ F n ∈ S
  once : ∀ C ∈ S, ∃! n, F n = C
  separate : Pairwise (fun m n => Disjoint (used (F m)) (used (F n)))
  cover : (⋃ n, F n) = ⋃₀ S

theorem schedule_of_countable (htwo : ∀ v, {s ∈ domain B | h s = v}.encard ≤ 2)
    (hs : S ⊆ components h B) (hk : S.Countable) :
    ∃ F, IsSchedule S F := by
  obtain ⟨code, hi⟩ := countable_iff_exists_injOn.mp hk
  let F := fun n : ℕ => ⋃₀ {C ∈ S | code C = n}
  have at_code (C) (hc : C ∈ S) : F (code C) = C := by
    refine Subset.antisymm ?_ (fun _ hx => ⟨C, ⟨hc, rfl⟩, hx⟩)
    rintro x ⟨D, ⟨hd, he⟩, hx⟩
    exact hi hd hc he ▸ hx
  have spec (n : ℕ) : F n = ∅ ∨ F n ∈ S ∧ code (F n) = n := by
    rcases (F n).eq_empty_or_nonempty with h | ⟨x, C, ⟨hc, he⟩, _⟩
    · exact .inl h
    · subst n
      rw [at_code C hc]
      exact .inr ⟨hc, rfl⟩
  refine ⟨F, fun n => (spec n).imp_right And.left, ?_, ?_, ?_⟩
  · intro C hc
    refine ⟨code C, at_code C hc, ?_⟩
    intro n hn
    rcases spec n with he | ⟨_, he⟩
    · exact ((component_connected (hs hc)).nonempty.ne_empty (hn.symm.trans he)).elim
    · exact he.symm.trans (congrArg code hn)
  · intro m n hmn
    rcases spec m with hm | ⟨hm, em⟩
    · simp [hm, used]
    rcases spec n with hn | ⟨hn, en⟩
    · simp [hn, used]
    exact disjoint_parameters htwo (hs hm) (hs hn)
      (fun he => hmn (em.symm.trans ((congrArg code he).trans en)))
  · ext p
    rw [mem_iUnion]
    constructor
    · rintro ⟨n, C, ⟨hc, _⟩, hp⟩
      exact ⟨C, hc, hp⟩
    · rintro ⟨C, hc, hp⟩
      exact ⟨code C, C, ⟨hc, rfl⟩, hp⟩

theorem folds_schedule (htwo : ∀ v, {s ∈ domain B | h s = v}.encard ≤ 2) :
    ∃ F, IsSchedule (folds h B) F :=
  schedule_of_countable htwo (fun _ hc => hc.1) (folds_countable htwo)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {γ : ℝ → E}

theorem reversed_subset : reversedFolds γ B ⊆ folds (look γ) B := by
  rintro C ⟨hc, ⟨a, u, b, hf, _, _⟩, _⟩
  exact ⟨hc, a, u, b, hf⟩

theorem reversedFolds_countable (htwo : TwoVisits γ B) : (reversedFolds γ B).Countable :=
  (folds_countable htwo).mono reversed_subset

theorem reversedFolds_schedule (htwo : TwoVisits γ B) :
    ∃ F, IsSchedule (reversedFolds γ B) F :=
  schedule_of_countable htwo (fun _ hc => hc.1) (reversedFolds_countable htwo)

end Quadrisecants.FoldCover
