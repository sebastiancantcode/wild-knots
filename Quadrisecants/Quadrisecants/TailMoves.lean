import Quadrisecants.Peel

/-!
# Tracking a larger arc while opening folds on shorter tails

The finite history is recorded on the whole closed parameter interval
punctured at the center. Only the sets to be deleted are restricted to
the two tails, whose cutoffs can be different. In particular all pairs
involving a parameter outside those tails are still tracked. The final
convergence argument can use any smaller symmetric interval inside them.
-/

noncomputable section
namespace Quadrisecants.TailMoves

open Set
open Quadrisecants.Families Quadrisecants.Obstruction Quadrisecants.Pipeline
open Quadrisecants.Stages Quadrisecants.Matching Quadrisecants.EndsOfPairs
open Quadrisecants.Angular

variable {T : Set ℝ} {F : Set (Set (ℝ × ℝ))} {U : Set (ℝ × ℝ)}

/-- Restrict the deletions, keeping the ambient set of pairs unchanged. -/
def restrictFamily (F : Set (Set (ℝ × ℝ))) (T : Set ℝ) : Set (Set (ℝ × ℝ)) :=
  (fun U => U ∩ (T ×ˢ T)) '' F

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {γ η : ℝ → E} {B c d : ℝ} {e : E ≃ₜ E}

/-- A finite history in the restricted family is represented by a finite
subfamily of the original folds. This includes repeated or empty restrictions. -/
theorem history (he : Peel.Good η c (restrictFamily F T) e) :
    ∃ A ⊆ F, A.Finite ∧
      rayPairs (e ∘ η) c = rayPairs η c \ ((⋃₀ A) ∩ (T ×ˢ T)) := by
  obtain ⟨G,hG,hf,hr⟩ := he.remaining
  obtain ⟨A,hA,hfin,heq⟩ := hf.exists_subset_finite_image_eq
    (f := fun U => U ∩ (T ×ˢ T)) (s := F) hG
  refine ⟨A,hA,hfin,?_⟩
  have hs : ⋃₀ G = (⋃₀ A) ∩ (T ×ˢ T) := by
    rw [← heq]
    ext p
    constructor
    · rintro ⟨_,⟨U,hU,rfl⟩,hp,hT⟩
      exact ⟨⟨U,hU,hp⟩,hT⟩
    · rintro ⟨⟨U,hU,hp⟩,hT⟩
      exact ⟨_,⟨U,hU,rfl⟩,hp,hT⟩
  rw [hr,hs]

/-- A finite sequence of moves cannot change any pair touching the
untrimmed part of the outer interval. -/
theorem outside_iff (he : Peel.Good η c (restrictFamily F T) e)
    {p : ℝ × ℝ} (hp : p ∉ T ×ˢ T) :
    p ∈ rayPairs (e ∘ η) c ↔ p ∈ rayPairs η c := by
  obtain ⟨_,_,_,hr⟩ := history he
  rw [hr]
  exact ⟨fun h => h.1,fun h => ⟨h,fun hm => hp hm.2⟩⟩

variable {S : Type*}

/-- Retain all the states and their original invariants. Only the
interval for convergence of the angular observations changes. -/
def innerSystem (M : System η c S) (hd : d ≤ c) : System η d S where
  H := M.H
  good := M.good
  init := M.init
  start := M.start
  id := M.id
  uc := M.uc
  radius := fun s hs t ht => M.radius s hs t (Icc_subset_Icc (neg_le_neg hd) hd ht)

/-- On the inner interval a move deleting the restricted patch clears
the entire original patch. The move itself still operates on the outer arc. -/
theorem canOpen_inner (M : System η c S) (hd : d ≤ c)
    (hin : punctured (-d) d 0 ⊆ T) (hout : T ⊆ punctured (-c) c 0)
    (hm : CanOpen η c M.H M.good (U ∩ (T ×ˢ T))) :
    CanOpen η d (innerSystem M hd).H (innerSystem M hd).good U := by
  let lift : Times d → Times c := fun t => ⟨t,hout (hin t.2)⟩
  intro s hs ε hε
  obtain ⟨z,hz,hdis,hne,hv,ha⟩ := hm s hs ε hε
  refine ⟨z,hz,?_,fun u v => hne (lift u) (lift v),fun u => hv (lift u),ha⟩
  apply disjoint_left.mpr
  intro p hp hpU
  exact disjoint_left.mp hdis (monotone_pairs hd hp) ⟨hpU,hin hp.1.1,hin hp.1.2⟩

/-- Keep full finite histories through both phases. In the fold phase
the active tails may be asymmetric, and only pairs on those tails are
deleted from the outer coincidence relation. -/
theorem flat_of_moves [FiniteDimensional ℝ E] [Nontrivial E]
    (h0 : γ 0 = 0) (hb : c ∈ Ioc 0 B)
    (hc : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B))
    (htwo : TwoVisits γ B)
    (hcover : ∀ C ∈ compacts γ B, ∃ U ∈ F, C ⊆ U ∧
      IsOpen ((Subtype.val : pairs (look γ) (domain B) → ℝ × ℝ) ⁻¹' U))
    (hsub : ∀ U ∈ F, rayPairs γ c ∩ U ⊆ ⋃₀ compacts γ B)
    (hmove : ∀ U ∈ F, Peel.Moves γ c F U)
    (hfold : ∀ e : E ≃ₜ E, e 0 = 0 → Clears γ c (compacts γ B) e → Residual γ B c e →
      ∃ d ∈ Ioc 0 c, ∃ T : Set ℝ, punctured (-d) d 0 ⊆ T ∧ T ⊆ punctured (-c) c 0 ∧
        ∀ V ∈ restrictFamily (reversedFolds γ B) T,
          Peel.Moves (e ∘ γ) c (restrictFamily (reversedFolds γ B) T) V) :
    Wild.FlatAt (γ '' Icc (-B) B) (γ 0) := by
  refine flat_two_phases (T := E ≃ₜ E) hb hc hi htwo (Peel.system h0 c F) ?_ ?_ ?_
  · exact fun _ he => Peel.Good.keeps he hsub
  · intro C hC
    obtain ⟨U,hU,hCU,hop⟩ := hcover C hC
    exact ⟨U,hCU,hop,Peel.canOpen h0 hU (hmove U hU)⟩
  · intro e he hr
    let a := e.trans (Homeomorph.subRight (e (γ 0)))
    have ha : a 0 = 0 := by
      change e 0 - e (γ 0) = 0
      rw [h0,sub_self]
    have hlook : look (a ∘ γ) = look (e ∘ γ) := by
      funext t
      change Columns.direction (e (γ t) - e (γ 0) - (e (γ 0) - e (γ 0))) =
        Columns.direction (e (γ t) - e (γ 0))
      rw [sub_self,sub_zero]
    have hpair : rayPairs (a ∘ γ) c = rayPairs (e ∘ γ) c :=
      congrArg (fun f => pairs f (punctured (-c) c 0)) hlook
    have hclear : Clears γ c (compacts γ B) a := by
      refine ⟨?_,hpair.subset.trans he.subset,
        fun C hC => (he.avoids C hC).mono_left hpair.subset⟩
      intro t ht
      change ‖e (γ t) - e (γ 0) - (e (γ 0) - e (γ 0))‖ = _
      rw [sub_self,sub_zero,he.radius t ht]
    obtain ⟨d,hd,T,hin,hout,hstep⟩ := hfold a ha hclear (hpair.trans hr)
    have hz : Peel.centered (e ∘ γ) 0 = 0 := sub_self _
    let M := Peel.system hz c (restrictFamily (reversedFolds γ B) T)
    refine ⟨d,hd,Peel.shifted (e ∘ γ) (innerSystem M hd.2),?_⟩
    intro U hU
    have hV : U ∩ (T ×ˢ T) ∈ restrictFamily (reversedFolds γ B) T := ⟨U,hU,rfl⟩
    exact Peel.shifted_canOpen _ _ (canOpen_inner M hd.2 hin hout
      (Peel.canOpen hz hV (hstep _ hV)))

end Quadrisecants.TailMoves
