import Quadrisecants.EndsOfPairs
import Quadrisecants.Obstruction

/-!
# Isolating the angular components that can obstruct flatness

For an embedded arc at a nonflat point, under the two-visit bound,
no single component of the ordered double pairs has the centre pair
in its closure. The component could otherwise use both whole tails.
The finite order obstruction would then contradict the constant radial
order on this one component. It follows that every sufficiently small
double pair belongs to a compact component or a fold. Infinitely many
different such components must occur.
-/

namespace Quadrisecants.Families

open Set
open Quadrisecants.EndsOfPairs Quadrisecants.Matching Quadrisecants.Angular
open Quadrisecants.Obstruction Quadrisecants.Wild

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {γ : ℝ → E} {B b : ℝ} {C : Set (ℝ × ℝ)}

noncomputable abbrev look (γ : ℝ → E) := angular γ (γ 0)

def TwoVisits (γ : ℝ → E) (B : ℝ) : Prop :=
  ∀ v, {s ∈ domain B | look γ s = v}.encard ≤ 2

lemma dom_subset : domain B ⊆ punctured (-B) B 0 :=
  fun _ ht => ⟨Ioo_subset_Icc_self ht.1,ht.2⟩

theorem visits_of_empty (hB : 0 < B) (hi : InjOn γ (Icc (-B) B))
    (hk : Local.marked (γ '' Icc (-B) B) = ∅) : TwoVisits γ B := by
  intro v
  refine (encard_mono ?_).trans
    (fiber_encard_le_two hi ⟨neg_nonpos.mpr hB.le,hB.le⟩ hk v)
  exact fun _ h => ⟨dom_subset h.1,h.2⟩

theorem small_subset (hb : b < B) : rayPairs γ b ⊆ pairs (look γ) (domain B) := by
  have sub : punctured (-b) b 0 ⊆ domain B := fun _ h =>
    ⟨⟨(neg_lt_neg hb).trans_le h.1.1,h.1.2.trans_lt hb⟩,h.2⟩
  exact fun _ hp => ⟨⟨sub hp.1.1,sub hp.1.2⟩,hp.2⟩

lemma straddling_component (hB : 0 < B) (htwo : TwoVisits γ B)
    (hC : C ∈ components (look γ) B) (h0 : (0,0) ∈ closure C) :
    ∃ b ∈ Ioo 0 B, rayPairs γ b ⊆ C := by
  obtain ⟨l,r,hl,hr,_,h₁,h₂⟩ := both_tails htwo hC h0
  let b := min (B/2) (min (-l) r)
  have hb : 0 < b := lt_min (half_pos hB) (lt_min (neg_pos.mpr hl) hr)
  have hlt : b < B := (min_le_left _ _).trans_lt (half_lt_self hB)
  have hle : b ≤ min (-l) r := min_le_right _ _
  have hbl : l ≤ -b := by linarith [hle.trans (min_le_left _ _)]
  have hbr := hle.trans (min_le_right _ _)
  refine ⟨b,⟨hb,hlt⟩,?_⟩
  intro p hp
  have h := small_subset hlt hp
  have hx : p.1 ∈ used C := by
    have hn : p.1 ≠ 0 := hp.1.1.2
    rcases hn.lt_or_gt with hn|hn
    · exact .inl (h₁ ⟨hbl.trans hp.1.1.1.1,hn⟩)
    · exact .inr (h₂ ⟨hn,hp.1.1.1.2.trans hbr⟩)
  let D := connectedComponentIn (pairs (look γ) (domain B)) p
  have hd : D ∈ components (look γ) B := ⟨p,h,rfl⟩
  have hp' : p ∈ D := mem_connectedComponentIn h
  have he := eq_of_common_parameter htwo hC hd hx
    (.inl (show p.1 ∈ Prod.fst '' D from ⟨p,hp',rfl⟩))
  exact he.symm ▸ hp'

variable [FiniteDimensional ℝ E] [Nontrivial E]

theorem avoids_origin (hB : 0 < B)
    (hc : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B))
    (hw : ¬FlatAt (γ '' Icc (-B) B) (γ 0))
    (htwo : TwoVisits γ B) (hC : C ∈ components (look γ) B) :
    (0,0) ∉ closure C := by
  intro h0
  obtain ⟨b,hb,hsub⟩ := straddling_component hB htwo hC h0
  rcases small_witness hc hi hw hb.1 hb.2.le with ⟨p,hp,he⟩|⟨p,hp,q,hq,he⟩
  · obtain ⟨h₁,h₂⟩ := opposite_sides htwo hC h0 p (hsub hp)
    rcases he with h|h
    · exact lt_asymm h₂ h.1
    · exact lt_asymm h₁ h.1
  · have hz : 0 ∈ Icc (-B) B := ⟨neg_nonpos.mpr hB.le,hB.le⟩
    have hs : C ⊆ rayPairs γ B := by
      intro u hu
      have h := component_subset hC hu
      exact ⟨⟨dom_subset h.1.1,dom_subset h.1.2⟩,h.2⟩
    rcases radial_order hc hi hz (component_connected hC).2 hs with h|h
    · exact lt_asymm (h q (hsub hq)) he.2.1
    · exact lt_asymm (h p (hsub hp)) he.1


/-- The compact contacts in the original parameter domain. -/
def compacts (γ : ℝ → E) (B : ℝ) :=
  {C ∈ components (look γ) B | IsCompact C}

/-- Only same-branch folds whose order reverses the desired order
need to be opened to apply the radial criterion. -/
def reversedFolds (γ : ℝ → E) (B : ℝ) :=
  {C ∈ components (look γ) B |
    (∃ a u d, Fold.IsFold C a u d ∧ Icc a d ⊆ domain B ∧ look γ a = look γ d) ∧
    (∃ p ∈ C, invPair γ p)}

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem fold_same_side (hf : ∃ a u d, Fold.IsFold C a u d ∧
    Icc a d ⊆ domain B ∧ look γ a = look γ d) {p : ℝ × ℝ} (hp : p ∈ C) :
    ¬(p.1 < 0 ∧ 0 < p.2) := by
  obtain ⟨a,u,d,hc,ht,_⟩ := hf
  intro h
  have h₁ : p.1 ∈ Ico a u := hc.fst_image ▸ mem_image_of_mem Prod.fst hp
  have h₂ : p.2 ∈ Ioc u d := hc.snd_image ▸ mem_image_of_mem Prod.snd hp
  exact (ht (show 0 ∈ Icc a d from
    ⟨h₁.1.trans h.1.le,h.2.le.trans h₂.2⟩)).2 rfl

/-- A single radius cutoff works simultaneously for every member of
any specified finite collection, including the exceptional components. -/
theorem avoid_finite (hB : 0 < B)
    (hc : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B))
    (hw : ¬FlatAt (γ '' Icc (-B) B) (γ 0)) (htwo : TwoVisits γ B)
    {F : Set (Set (ℝ × ℝ))} (hf : F.Finite) (hF : F ⊆ components (look γ) B) :
    ∃ b ∈ Ioo 0 B, ∀ C ∈ F, Disjoint (rayPairs γ b) C := by
  have cl : IsClosed (⋃ C ∈ F, closure C) := hf.isClosed_biUnion (fun _ _ => isClosed_closure)
  have hz : ((0,0) : ℝ × ℝ) ∈ (⋃ C ∈ F, closure C)ᶜ := by
    intro hh
    obtain ⟨C,hC,hp⟩ := mem_iUnion₂.mp hh
    exact avoids_origin hB hc hi hw htwo (hF hC) hp
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp cl.isOpen_compl _ hz
  let b := min (B/2) (δ/2)
  have hlt : b < B := (min_le_left _ _).trans_lt (half_lt_self hB)
  have hlt' : b < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  refine ⟨b,⟨lt_min (half_pos hB) (half_pos hδ),hlt⟩,?_⟩
  intro C hC
  rw [disjoint_left]
  intro p hp hp'
  have h₁ := (abs_le.mpr hp.1.1.1).trans_lt hlt'
  have h₂ := (abs_le.mpr hp.1.2.1).trans_lt hlt'
  have hm : p ∈ Metric.ball ((0,0) : ℝ × ℝ) δ := by
    simpa [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,max_lt_iff] using And.intro h₁ h₂
  exact hball hm (mem_iUnion₂.mpr ⟨C,hC,subset_closure hp'⟩)

/-- Every sufficiently small inversion, and each member of any
sufficiently small linked pair, is accounted for by one of these
two types of component. -/
theorem locate (hB : 0 < B)
    (hc : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B))
    (hw : ¬FlatAt (γ '' Icc (-B) B) (γ 0)) (htwo : TwoVisits γ B) :
    ∃ b ∈ Ioo 0 B, ∀ p ∈ rayPairs γ b,
      invPair γ p ∨ (p.1 < 0 ∧ 0 < p.2) →
      ∃ C ∈ compacts γ B ∪ reversedFolds γ B, p ∈ C := by
  obtain ⟨b,hb,disj⟩ := avoid_finite hB hc hi hw htwo (exceptional_finite htwo)
    (fun _ h => h.1)
  refine ⟨b,hb,?_⟩
  intro p hp ha
  let C := connectedComponentIn (pairs (look γ) (domain B)) p
  have h := small_subset hb.2 hp
  have hC : C ∈ components (look γ) B := ⟨p,h,rfl⟩
  have cp : p ∈ C := mem_connectedComponentIn h
  refine ⟨C,?_,cp⟩
  by_cases hk : IsCompact C
  · exact .inl ⟨hC,hk⟩
  have he : C ∉ exceptional (look γ) B :=
    fun hm => disjoint_left.mp (disj C hm) hp cp
  have hh : ContinuousOn (look γ) (domain B) :=
    (continuousOn_angular hc hi ⟨neg_nonpos.mpr hB.le,hB.le⟩).mono dom_subset
  have hf := fold_of_nonexceptional hh htwo hC he hk
  exact .inr ⟨hC,hf,p,cp,ha.resolve_right (fold_same_side hf cp)⟩


omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem monotone_pairs {d b : ℝ} (h : d ≤ b) : rayPairs γ d ⊆ rayPairs γ b := by
  have sub : punctured (-d) d 0 ⊆ punctured (-b) b 0 :=
    fun _ ht => ⟨Icc_subset_Icc (neg_le_neg h) h ht.1,ht.2⟩
  exact fun _ hp => ⟨⟨sub hp.1.1, sub hp.1.2⟩,hp.2⟩

/-- In every sufficiently small square an inversion or a crossing
belongs to one of the compact or reversed fold components. -/
theorem infinite_components (hB : 0 < B)
    (hc : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B))
    (hw : ¬FlatAt (γ '' Icc (-B) B) (γ 0)) (htwo : TwoVisits γ B) :
    (compacts γ B).Infinite ∨ (reversedFolds γ B).Infinite := by
  by_cases hf : (compacts γ B).Finite
  · right
    intro hj
    obtain ⟨b,hb,hl⟩ := locate hB hc hi hw htwo
    obtain ⟨e,he,hd⟩ := avoid_finite hB hc hi hw htwo (hf.union hj)
      (fun _ h => h.elim (fun a => a.1) (fun a => a.1))
    have hno (p) (hp : p ∈ rayPairs γ (min b e))
        (h : invPair γ p ∨ (p.1 < 0 ∧ 0 < p.2)) : False := by
      obtain ⟨C,hC,cp⟩ := hl p (monotone_pairs (min_le_left _ _) hp) h
      exact disjoint_left.mp (hd C hC) (monotone_pairs (min_le_right _ _) hp) cp
    rcases small_witness hc hi hw (lt_min hb.1 he.1)
      ((min_le_left _ _).trans hb.2.le) with ⟨p,hp,h⟩|⟨p,hp,q,hq,h⟩
    · exact hno _ hp (.inl h)
    · exact hno _ hp (.inr ⟨h.2.2.1.trans_lt h.2.2.2.1,h.2.2.2.2.1⟩)
  · exact .inl hf

/-- Precise interface for the geometric opening steps. Only original
compact components and folds with reversed radial order are requested.
Neither preservation of the four-hit hypothesis nor injectivity of the
new angular map is required. -/
def Opens (γ : ℝ → E) (B : ℝ) : Prop :=
  ∃ c ∈ Ioc 0 B, ∃ e : OpenPartialHomeomorph E E,
    MapsTo γ (Icc (-c) c) e.source ∧
    (∀ t ∈ Icc (-c) c, ‖e (γ t) - e (γ 0)‖ = ‖γ t - γ 0‖) ∧
    rayPairs (e ∘ γ) c ⊆ rayPairs γ c ∧
    ∀ C ∈ compacts γ B ∪ reversedFolds γ B, Disjoint (rayPairs (e ∘ γ) c) C

theorem flat_of_opens (hB : 0 < B)
    (hc : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B))
    (htwo : TwoVisits γ B) (hop : Opens γ B) :
    FlatAt (γ '' Icc (-B) B) (γ 0) := by
  by_contra hw
  obtain ⟨c,hc',e,hs,hr,href,hsep⟩ := hop
  have sub : Icc (-c) c ⊆ Icc (-B) B := Icc_subset_Icc (neg_le_neg hc'.2) hc'.2
  have he : ¬FlatAt ((e ∘ γ) '' Icc (-c) c) ((e ∘ γ) 0) := by
    intro he
    apply hw
    apply (flatAt_congr (restrict_germ hc'.1 hc'.2 hc hi)).mp
    apply Rays.pull_flat e hs.image_subset (hs (show 0 ∈ Icc (-c) c from
      ⟨neg_nonpos.mpr hc'.1.le,hc'.1.le⟩))
    rw [image_image]
    exact he
  obtain ⟨b,hb,loc⟩ := locate hB hc hi hw htwo
  have no (p : ℝ × ℝ) (hp : p ∈ rayPairs (e ∘ γ) (min b c))
      (h : invPair (e ∘ γ) p ∨ (p.1 < 0 ∧ 0 < p.2)) : False := by
    have hh := monotone_pairs (min_le_right b c) hp
    have h' : invPair γ p ∨ (p.1 < 0 ∧ 0 < p.2) := by
      simpa only [invPair,leftInner,rightInner,Function.comp_apply,hr _ hh.1.1.1,
        hr _ hh.1.2.1] using h
    have hb' := monotone_pairs (min_le_left b c) hp
    have pr : p ∈ rayPairs γ b :=
      ⟨hb'.1,hb'.2.1,(href hh).2.2⟩
    obtain ⟨C,hC,cp⟩ := loc _ pr h'
    exact disjoint_left.mp (hsep C hC) hh cp
  rcases small_witness (e.continuousOn.comp (hc.mono sub) hs)
      (e.injOn.comp (hi.mono sub) hs) he (lt_min hb.1 hc'.1) (min_le_right _ _)
      with ⟨p,hp,h⟩|⟨p,hp,q,hq,h⟩
  · exact no p hp (.inl h)
  · exact no p hp (.inr ⟨h.2.2.1.trans_lt h.2.2.2.1,h.2.2.2.2.1⟩)

end Quadrisecants.Families

