module

public import WildKnot.CutComparisonFlat
public import WildKnot.Window

@[expose] public section

/-!
# A uniform neighborhood of embeddings with twisted acyclicity

For a fixed solid torus, a single height bound and one radius strictly
below one work on an open neighborhood of the chosen embedding. Every
circle-valued character on the complement gives a twisted relative
complex. Its acyclicity in degrees zero through two follows from the
ordinary finite-chain filling problem for each terminal line.
-/

open Topology Set Filter
namespace WildKnot
open Standard TubeLift
noncomputable section

variable {r : ℕ} {η : ℝ}

def Deck.Skeleton.Acyclic (D : Deck.Skeleton r) : Prop :=
  Function.Surjective D.cells.d₁.linear ∧
  Function.Exact D.cells.d₂.linear D.cells.d₁.linear ∧
  Function.Exact (D.d₃.down.twist D.k₃).linear D.cells.d₂.linear

namespace Window

variable (W : Window) {K : Curves}

def Character (K : Curves) :=
  {χ : Solid → Angle // ContinuousOn χ (W.place '' range K)ᶜ}

theorem uniform_radius (h : W.Fits K η) :
    ∃ d : ℝ, 0 ≤ d ∧ d < 1 ∧
      ∀ᶠ L in 𝓝 K, ∀ x, ‖(W.place (L x)).2.val‖ ≤ d := by
  have hc : Continuous (fun x => ‖(W.place (K x)).2.val‖) := by
    refine continuous_iff_continuousAt.mpr (fun x => ?_)
    exact (continuous_subtypeVal.continuousAt.comp_of_eq
      ((W.continuous _ (h x).1).comp_of_eq K.continuous.continuousAt rfl).snd rfl).norm
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  obtain ⟨d,hd,hd'⟩ := exists_between (W.inside _ (h x).1)
  refine ⟨d,(norm_nonneg _).trans hd.le,hd',?_⟩
  have ht : ∀ᶠ L in 𝓝 K, ∀ y ∈ (univ : Set Circle), ‖(W.place (L y)).2.val‖ < d := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro y hy
    have he : ContinuousAt (fun p : Curves × Circle => p.1 p.2) (K,y) :=
      continuous_eval.continuousAt
    have hp : ContinuousAt (fun p : Curves × Circle => ‖(W.place (p.1 p.2)).2.val‖) (K,y) :=
      (continuous_subtypeVal.continuousAt.comp_of_eq
        ((W.continuous _ (h y).1).comp_of_eq he rfl).snd rfl).norm
    exact hp.tendsto.eventually (gt_mem_nhds ((hx hy).trans_lt hd))
  exact ht.mono fun _ hl y => (hl y (mem_univ y)).le

variable {W} (χ : W.Character K)

/-- The extension off the disk is irrelevant on the permitted simplices. -/
def Character.phase (p : Cut.Orbit.E) : Angle := by
  classical
  exact if hz : p.2 ∈ Metric.closedBall (0 : ℂ) 1 then χ.val (p.1,⟨p.2,hz⟩) else 0

theorem Character.phase_disk (p : Cut.Orbit.Space) :
    χ.phase (Singular.diskIncl p) = χ.val (Cut.down p) := by
  unfold phase
  rw [dite_eq_left (show (Singular.diskIncl p).2 ∈ Metric.closedBall (0 : ℂ) 1 from p.2.property)]
  rfl

theorem Character.phase_invariant (k : ℤ) (x : Cut.Orbit.E) :
    χ.phase (x.1+k,x.2) = χ.phase x := by
  simp [phase]


def Coordinates.periodic (C : W.Coordinates K η) (χ : W.Character K) : Cut.Orbit.Lift η where
  line := C.line
  period := Cut.Orbit.periodic_ofCircle C.f C.z C.emb C.small
  phase := χ.phase
  continuous := by
    have he : χ.phase ∘ Singular.diskIncl = χ.val ∘ Cut.down := funext χ.phase_disk
    rw [he,C.full]
    have hc : Continuous (Cut.down (Z := Disk)) :=
      ((AddCircle.continuous_mk' _).comp continuous_fst).prodMk continuous_snd
    exact χ.property.comp hc.continuousOn (fun _ h => h)
  invariant := χ.phase_invariant

def Coordinates.skeleton (C : W.Coordinates K η) (χ : W.Character K) (r : ℕ) : Deck.Skeleton r :=
  Cut.Orbit.skeleton (C.periodic χ) r

theorem Coordinates.acyclic (C : W.Coordinates K η) (χ : W.Character K)
    (hr : 0 < r) (hη : (r:ℝ)*η ≤ 1/32)
    (single : ∀ n ≤ 2, Cut.SingleLine C.line n) :
    (C.skeleton χ r).Acyclic :=
  Cut.Orbit.acyclic (C.periodic χ) hr hη single

variable (W)

theorem eventually_acyclic (h : W.Fits K η) (hr : 0 < r) (hη : (r:ℝ)*η ≤ 1/32) :
    ∃ d : ℝ, 0 ≤ d ∧ d < 1 ∧ ∀ᶠ L : Curves in 𝓝 K, IsEmbedding L →
      ∃ D : W.Coordinates L η, (∀ u, ‖(D.line.curve u).2.val‖ ≤ d) ∧
        ∀ ψ : W.Character L, (∀ n ≤ 2, Cut.SingleLine D.line n) →
          (D.skeleton ψ r).Acyclic := by
  obtain ⟨d,hd,hd',hu⟩ := W.uniform_radius h
  refine ⟨d,hd,hd',?_⟩
  filter_upwards [hu,W.stable h] with L hl hf he
  have hpos : 0 < η := (dist_nonneg (x := (W.place (K 1)).1)).trans_lt (h 1).2
  have hn : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hm : η ≤ 1/2 := by nlinarith
  let D := W.coordinates hf hm he
  refine ⟨D,fun u => ?_,fun ψ => D.acyclic ψ hr hη⟩
  have hb := hl (Placement.param.symm (u : Angle))
  rw [← D.image] at hb
  exact hb

/-- A single assumption about ordinary chains in the half-cylinder
suffices simultaneously for all nearby embeddings and all characters. -/
theorem eventually_acyclic_of_lines (h : W.Fits K η) (hr : 0 < r)
    (hη : (r:ℝ)*η ≤ 1/32)
    (single : ∀ (Y : Cut.Line Disk η) (d : ℝ), 0 ≤ d → d < 1 →
      (∀ u, ‖(Y.curve u).2.val‖ ≤ d) → ∀ n ≤ 2, Cut.SingleLine Y n) :
    ∀ᶠ L : Curves in 𝓝 K, IsEmbedding L →
      ∃ D : W.Coordinates L η, ∀ ψ : W.Character L, (D.skeleton ψ r).Acyclic := by
  obtain ⟨d,hd,hd',hu⟩ := W.eventually_acyclic h hr hη
  filter_upwards [hu] with L hl he
  obtain ⟨D,hD,hψ⟩ := hl he
  exact ⟨D,fun ψ => hψ ψ (single D.line d hd hd' hD)⟩

end Window
end
end WildKnot
