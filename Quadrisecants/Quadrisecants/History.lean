import Quadrisecants.Fresh
import Quadrisecants.ClopenPairs
import Quadrisecants.Transport
import Quadrisecants.WindowOpen
import Quadrisecants.WindowSet

/-!
# Opening compact contacts using charts of the original projection

A state remembers a compact relatively open set of deleted pairs.
For each compact set of untouched times there is a norm preserving
homeomorphism agreeing with the cumulative angular change there.
This permits using the original windows in any order.
-/
noncomputable section
namespace Quadrisecants.Agreement

open Set Angular EndsOfPairs Families Obstruction Pipeline Windows
open Matching Stages ClopenPairs OpeningData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {γ : ℝ → E} {B : ℝ} {e g : E ≃ₜ E} {D V : Set (ℝ × ℝ)}

structure State (γ : ℝ → E) (B : ℝ) (e : E ≃ₜ E) (D : Set (ℝ × ℝ)) : Prop where
  zero : e 0 = 0
  norm : ∀ x, ‖e x‖ = ‖x‖
  uc : UniformContinuous e.symm
  block : Blocks (look γ) (domain B) D
  remaining : rayPairs (e ∘ γ) B = rayPairs γ B \ D
  agree : Matches (look γ) (look (e ∘ γ)) (punctured (-B) B 0) D

theorem State.next (s : State γ B e D) (h : Blocks (look γ) (domain B) V)
    {ε : ℝ} (m : Move (e ∘ γ) B (V \ D) ε g) :
    State γ B (e.trans g) (D ∪ V) := by
  refine ⟨(congrArg g s.zero).trans m.zero,fun x => (m.norm _).trans (s.norm x),
    s.uc.comp m.uc,s.block.union h,?_,s.agree.next m.matches_on⟩
  change rayPairs (g ∘ (e ∘ γ)) B = _
  rw [m.exact_pairs,s.remaining]
  ext q
  simp only [mem_sdiff,mem_union]
  tauto

theorem whole {U : Set (ℝ × ℝ)} (h : U ⊆ pairs (look γ) (domain B)) :
    U ⊆ rayPairs γ B := by
  intro q hq
  exact ⟨⟨dom_subset (h hq).1.1,dom_subset (h hq).1.2⟩,(h hq).2⟩

theorem State.open_window (s : State γ B e D) (h0 : γ 0 = 0) (hB : 0 < B)
    (hc : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B))
    (htwo : AtMostTwo γ B) (h : Blocks (look γ) (domain B) V)
    (W : Window (look γ) V) (hk : W.K ⊆ domain B) (hf : W.mask = Mask.full)
    {ε : ℝ} (hε : 0 < ε) : ∃ g, Move (e ∘ γ) B (V \ D) ε g := by
  have hd : D ⊆ rayPairs γ B := whole s.block.sub
  have hr := h.diff s.block
  have hdis := disjoint_used htwo (whole hr.sub) hd
    (disjoint_left.mpr fun _ hx => hx.2)
  obtain ⟨W',_,hm⟩ := Transport.transport W s.block.compact hr.compact
    (hk.trans dom_subset) hdis (saturate htwo hd) s.agree
  have hsub : V \ D ⊆ rayPairs (e ∘ γ) B := by
    rw [s.remaining]
    exact fun _ hx => ⟨whole h.sub hx.1,hx.2⟩
  exact make_move W' (hm.trans hf) ((congrArg e h0).trans s.zero)
    ⟨neg_nonpos.mpr hB.le,hB.le⟩ (e.continuous.comp_continuousOn hc)
    (e.injective.comp_injOn hi)
    (at_most_two htwo (s.remaining.subset.trans sdiff_subset)) hsub hε

def system (h0 : γ 0 = 0) (B : ℝ) : System γ B (E ≃ₜ E) where
  H := id
  good e := ∃ D, State γ B e D
  init := Homeomorph.refl E
  start := ⟨∅,rfl,fun _ => rfl,uniformContinuous_id,Blocks.empty,
    sdiff_empty.symm,identity _ _⟩
  id := rfl
  uc _ h := h.choose_spec.uc
  radius := by
    intro e he t _
    change ‖e (γ t) - e (γ 0)‖ = _
    rw [h0,he.choose_spec.zero,sub_zero,sub_zero,he.choose_spec.norm]

theorem keeps (h0 : γ 0 = 0) (he : (system h0 B).good e) :
    rayPairs γ B \ ⋃₀ compacts γ B ⊆ rayPairs ((system h0 B).H e ∘ γ) B := by
  obtain ⟨D,s⟩ := he
  change _ ⊆ rayPairs (e ∘ γ) B
  rw [s.remaining]
  exact fun _ h => ⟨h.1,fun hd => h.2 (s.block.components hd)⟩

theorem can_open (h0 : γ 0 = 0) (hB : 0 < B)
    (hc : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B))
    (htwo : AtMostTwo γ B) (h : Blocks (look γ) (domain B) V)
    (W : Window (look γ) V) (hk : W.K ⊆ domain B) (hf : W.mask = Mask.full) :
    CanOpen γ B (system h0 B).H (system h0 B).good V := by
  rintro e ⟨D,s⟩ ε hε
  obtain ⟨g,m⟩ := s.open_window h0 hB hc hi htwo h W hk hf hε
  have hs := s.next h m
  refine ⟨e.trans g,⟨_,hs⟩,?_,?_,?_,fun x => m.move (e x)⟩
  · change Disjoint (rayPairs (e.trans g ∘ γ) B) V
    rw [hs.remaining]
    exact disjoint_left.mpr fun _ hp hq => hp.2 (.inr hq)
  · intro u v hn he
    exact hn (earlier_eq (m.exact_pairs.subset.trans sdiff_subset) u.property v.property he)
  · intro u
    have h₁ : (e ∘ γ) 0 = 0 := (congrArg e h0).trans s.zero
    have h₂ : (e.trans g ∘ γ) 0 = 0 := (congrArg g h₁).trans m.zero
    change dist (look (e ∘ γ) u) (look (e.trans g ∘ γ) u) ≤ ε
    rw [look_eq h₁,look_eq h₂]
    exact m.angle _

end Quadrisecants.Agreement
