import Quadrisecants.Stages

/-!
# Opening only the surviving pairs

At a finite stage it suffices to remove the currently surviving part
of a prescribed patch. A state remembers its ambient homeomorphism.
The coincidence relation records exactly which patches have been removed.
At the transition to folds, recenter the transformed arc before asking
for another finite move.
-/

noncomputable section
namespace Quadrisecants.Peel

open Set
open Quadrisecants.Families Quadrisecants.Obstruction Quadrisecants.Pipeline
open Quadrisecants.Stages Quadrisecants.Matching Quadrisecants.EndsOfPairs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {γ : ℝ → E} {c B : ℝ} {F : Set (Set (ℝ × ℝ))} {U : Set (ℝ × ℝ)}
variable {e g : E ≃ₜ E}

/-- The allowed states after finitely many deletions from `F`. -/
structure Good (γ : ℝ → E) (c : ℝ) (F : Set (Set (ℝ × ℝ))) (e : E ≃ₜ E) : Prop where
  zero : e 0 = 0
  norm : ∀ x, ‖e x‖ = ‖x‖
  uc : UniformContinuous e.symm
  remaining : ∃ A ⊆ F, A.Finite ∧ rayPairs (e ∘ γ) c = rayPairs γ c \ ⋃₀ A

/-- A move acts on the current image of the arc. It deletes the pairs in
`U` that still occur, including the possibility that none remain. -/
def Moves (γ : ℝ → E) (c : ℝ) (F : Set (Set (ℝ × ℝ))) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ e, Good γ c F e → ∀ ε : ℝ, 0 < ε → ∃ g : E ≃ₜ E,
    g 0 = 0 ∧ (∀ x, ‖g x‖ = ‖x‖) ∧ UniformContinuous g.symm ∧
    (∀ x, dist x (g x) ≤ ε) ∧
    (∀ x, dist (Columns.direction x) (Columns.direction (g x)) ≤ ε) ∧
    rayPairs (g ∘ (e ∘ γ)) c = rayPairs (e ∘ γ) c \ U

theorem Good.trans (he : Good γ c F e) (hU : U ∈ F)
    (hg : g 0 = 0) (hn : ∀ x, ‖g x‖ = ‖x‖) (hu : UniformContinuous g.symm)
    (hp : rayPairs (g ∘ (e ∘ γ)) c = rayPairs (e ∘ γ) c \ U) :
    Good γ c F (e.trans g) := by
  obtain ⟨A,hA,hf,hr⟩ := he.remaining
  refine ⟨(congrArg g he.zero).trans hg,fun x => (hn _).trans (he.norm x),
    he.uc.comp hu,insert U A,insert_subset hU hA,hf.insert U,?_⟩
  change rayPairs (g ∘ (e ∘ γ)) c = _
  rw [hp,hr,sUnion_insert]
  ext p
  simp only [mem_sdiff,mem_union]
  tauto

/-- Use the ambient homeomorphism itself as the state. -/
def system (h0 : γ 0 = 0) (c : ℝ) (F : Set (Set (ℝ × ℝ))) :
    System γ c (E ≃ₜ E) where
  H := id
  good := Good γ c F
  init := Homeomorph.refl E
  start := by
    refine ⟨rfl,fun _ => rfl,uniformContinuous_id,∅,empty_subset _,finite_empty,?_⟩
    rw [sUnion_empty,sdiff_empty]
    rfl
  id := rfl
  uc := fun _ he => he.uc
  radius := by
    intro e he t _
    change ‖e (γ t) - e (γ 0)‖ = _
    rw [h0,he.zero,sub_zero,sub_zero,he.norm]

private theorem preserve_ne (h : rayPairs (g ∘ γ) c ⊆ rayPairs (e ∘ γ) c)
    (u v : Times c) (hne : view γ c e u ≠ view γ c e v) :
    view γ c g u ≠ view γ c g v := by
  intro he
  apply hne
  rcases lt_trichotomy (u : ℝ) (v : ℝ) with hlt | heq | hgt
  · exact (h (show (u.val,v.val) ∈ rayPairs (g ∘ γ) c from ⟨⟨u.2,v.2⟩,hlt,he⟩)).2.2
  · exact congrArg (view γ c e) (Subtype.ext heq)
  · exact (h (show (v.val,u.val) ∈ rayPairs (g ∘ γ) c from ⟨⟨v.2,u.2⟩,hgt,he.symm⟩)).2.2.symm

private lemma centered_view (h0 : γ 0 = 0) (he : Good γ c F e) (u : Times c) :
    view γ c e u = Columns.direction (e (γ u)) := by
  change Columns.direction (e (γ u) - e (γ 0)) = _
  rw [h0,he.zero,sub_zero]

/-- Exact deletion implies both separation of the patch and preservation
of every inequality of old angular values. -/
theorem canOpen (h0 : γ 0 = 0) (hU : U ∈ F) (hm : Moves γ c F U) :
    CanOpen γ c (system h0 c F).H (system h0 c F).good U := by
  intro e he ε hε
  change Good γ c F e at he
  obtain ⟨g,hg,hn,hu,ha,hd,hp⟩ := hm e he ε hε
  have hnew := he.trans hU hg hn hu hp
  have hdel : rayPairs (e.trans g ∘ γ) c = rayPairs (e ∘ γ) c \ U := hp
  refine ⟨e.trans g,hnew,?_,preserve_ne (hdel.subset.trans sdiff_subset),?_,fun x => ha (e x)⟩
  · exact disjoint_left.mpr fun _ h => (hdel.subset h).2
  · intro u
    change dist (view γ c e u) (view γ c (e.trans g) u) ≤ ε
    rw [centered_view h0 he,centered_view h0 hnew]
    exact hd (e (γ u))

/-- Finite histories cannot remove a pair outside the designated compact components. -/
theorem Good.keeps (he : Good γ c F e)
    (hsub : ∀ U ∈ F, rayPairs γ c ∩ U ⊆ ⋃₀ compacts γ B) :
    rayPairs γ c \ ⋃₀ compacts γ B ⊆ rayPairs (e ∘ γ) c := by
  obtain ⟨A,hA,_,hr⟩ := he.remaining
  rw [hr]
  intro p hp
  refine ⟨hp.1,?_⟩
  rintro ⟨U,hU,hpU⟩
  exact hp.2 (hsub U (hA hU) ⟨hp.1,hpU⟩)

/-! The limiting map in the first phase preserves distances from the
transformed center. The following translation lets the next phase use
the very same zero-centered move hypothesis. -/

def centered (γ : ℝ → E) : ℝ → E := fun t => γ t - γ 0

private def rebase (γ : ℝ → E) (g : E ≃ₜ E) : E ≃ₜ E :=
  ((Homeomorph.subRight (γ 0)).trans g).trans (Homeomorph.subRight (γ 0)).symm

private lemma rebase_look (γ : ℝ → E) (g : E ≃ₜ E) :
    look (rebase γ g ∘ γ) = look (g ∘ centered γ) := by
  funext t
  change Columns.direction (g (centered γ t) + γ 0 - (g (centered γ 0) + γ 0)) =
    Columns.direction (g (centered γ t) - g (centered γ 0))
  rw [add_sub_add_right_eq_sub]

variable {S : Type*}

def shifted (γ : ℝ → E) (M : System (centered γ) c S) : System γ c S where
  H := fun s => rebase γ (M.H s)
  good := M.good
  init := M.init
  start := M.start
  id := by
    rw [M.id]
    exact Homeomorph.ext fun x => sub_add_cancel x (γ 0)
  uc := by
    intro s hs
    have hu : UniformContinuous (fun x : E => x - γ 0) :=
      uniformContinuous_id.sub uniformContinuous_const
    change UniformContinuous (fun x : E => (M.H s).symm (x - γ 0) + γ 0)
    exact ((M.uc s hs).comp hu).add uniformContinuous_const
  radius := by
    intro s hs t ht
    change ‖M.H s (centered γ t) + γ 0 - (M.H s (centered γ 0) + γ 0)‖ = _
    rw [add_sub_add_right_eq_sub,M.radius s hs t ht]
    simp [centered]

theorem shifted_canOpen (γ : ℝ → E) (M : System (centered γ) c S)
    (hm : CanOpen (centered γ) c M.H M.good U) :
    CanOpen γ c (shifted γ M).H (shifted γ M).good U := by
  have hv (s : S) : view γ c ((shifted γ M).H s) = view (centered γ) c (M.H s) := by
    funext u
    exact congrFun (rebase_look γ (M.H s)) u
  intro s hs ε hε
  obtain ⟨z,hz,hd,hne,hv',ha⟩ := hm s hs ε hε
  refine ⟨z,hz,?_,?_,?_,?_⟩
  · change Disjoint (pairs (look (rebase γ (M.H z) ∘ γ)) _) U
    rw [rebase_look]
    exact hd
  · rw [hv s,hv z]
    exact hne
  · rw [hv s,hv z]
    exact hv'
  · intro x
    change dist (M.H s (x - γ 0) + γ 0) (M.H z (x - γ 0) + γ 0) ≤ ε
    rw [dist_add_right]
    exact ha _

/-- Reduce both phases to single moves on the currently surviving pairs.
Each first-phase patch is relatively open on the original double-pair
space and can remove only compact components on the tracked interval.
The fold moves are needed only after all these components are cleared. -/
theorem flat_of_moves [FiniteDimensional ℝ E] [Nontrivial E]
    (h0 : γ 0 = 0) (hb : c ∈ Ioc 0 B)
    (hc : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B))
    (htwo : TwoVisits γ B)
    (hcover : ∀ C ∈ compacts γ B, ∃ U ∈ F, C ⊆ U ∧
      IsOpen ((Subtype.val : pairs (look γ) (domain B) → ℝ × ℝ) ⁻¹' U))
    (hsub : ∀ U ∈ F, rayPairs γ c ∩ U ⊆ ⋃₀ compacts γ B)
    (hmove : ∀ U ∈ F, Moves γ c F U)
    (hfold : ∀ e : E ≃ₜ E, e 0 = 0 → Clears γ c (compacts γ B) e → Residual γ B c e →
      ∃ d ∈ Ioc 0 c, ∀ U ∈ reversedFolds γ B, Moves (e ∘ γ) d (reversedFolds γ B) U) :
    Wild.FlatAt (γ '' Icc (-B) B) (γ 0) := by
  refine flat_two_phases (T := E ≃ₜ E) hb hc hi htwo (system h0 c F) ?_ ?_ ?_
  · exact fun _ he => Good.keeps he hsub
  · intro C hC
    obtain ⟨U,hU,hCU,hop⟩ := hcover C hC
    exact ⟨U,hCU,hop,canOpen h0 hU (hmove U hU)⟩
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
      congrArg (fun f => pairs f (Angular.punctured (-c) c 0)) hlook
    have hclear : Clears γ c (compacts γ B) a := by
      refine ⟨?_,hpair.subset.trans he.subset,
        fun C hC => (he.avoids C hC).mono_left hpair.subset⟩
      intro t ht
      change ‖e (γ t) - e (γ 0) - (e (γ 0) - e (γ 0))‖ = _
      rw [sub_self,sub_zero,he.radius t ht]
    obtain ⟨d,hd,hstep⟩ := hfold a ha hclear (hpair.trans hr)
    have hz : centered (e ∘ γ) 0 = 0 := sub_self _
    let M := system hz d (reversedFolds γ B)
    refine ⟨d,hd,shifted (e ∘ γ) M,?_⟩
    intro U hU
    exact shifted_canOpen (e ∘ γ) M (canOpen hz hU (hstep U hU))

end Quadrisecants.Peel
