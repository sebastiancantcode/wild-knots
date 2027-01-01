import Quadrisecants.FrameModule
import Quadrisecants.Strebel

/-!
# Parallel sections over the two slide domains

Choose one point per path component of the open domain, then transport
the same initial value from each chosen point. Only loops based in the
domain must fix that value. In particular the domain may be disconnected.
-/

namespace Quadrisecants.Trace.BasedFrame

open Set Projective Rank SupportDrop
open scoped Topology
noncomputable section

variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {o : Y} {U : ι → Set Y} (F : BasedFrame o U)
  {f : X → Y} {D : Set X}

local notation "G" => FundamentalGroup Y o

/-- Read a path in the domain in the two endpoint charts after applying `f`. -/
def slideWord (hf : Continuous f) {x y : D} (p : Path x y) (i j : ι) : G :=
  F.word (.mk (p.map (hf.comp continuous_subtype_val))) i j

theorem slideWord_trans (hf : Continuous f) {x y z : D} (p : Path x y) (q : Path y z)
    (i j k : ι) :
    F.slideWord hf (p.trans q) i k = F.slideWord hf q j k * F.slideWord hf p i j := by
  unfold slideWord
  rw [Path.map_trans, Path.Homotopic.Quotient.mk_trans, F.word_trans _ _ i j k]

variable [LocallyPathConnectedSpace X]

/-- Transport of a value fixed by all loop actions. The last condition
keeps track of its orbit, for example to preserve augmentation one. -/
theorem slide_origin {M : Type*} (a : G → M → M)
    (unit : ∀ w, a 1 w = w) (mul : ∀ g h w, a (g*h) w = a g (a h w))
    (v : M) (hf : Continuous f) (op : ∀ i, IsOpen (U i)) (hD : IsOpen D)
    (hloop : ∀ (x : D) (p : Path x x) (i : ι), a (F.slideWord hf p i i) v = v) :
    ∃ s : ι → X → M, (∀ i, Parallel (D ∩ f ⁻¹' U i) (s i)) ∧
      (∀ i j x, x ∈ D → s i x = a (F.change i j (f x)) (s j x)) ∧
      ∀ i x, x ∈ D → ∃ g : G, s i x = a g v := by
  classical
  by_cases hi : Nonempty ι
  case neg =>
    exact ⟨fun _ _ => v, fun i => (hi ⟨i⟩).elim, fun i => (hi ⟨i⟩).elim,
      fun i => (hi ⟨i⟩).elim⟩
  obtain ⟨k⟩ := hi
  let b (x : D) := (Quotient.mk (pathSetoid D) x).out
  have hb (x : D) : Joined (b x) x := @Quotient.mk_out' D (pathSetoid D) x
  let r (x : D) := (hb x).somePath
  let s (i : ι) (x : X) := if hx : x ∈ D then a (F.slideWord hf (r ⟨x,hx⟩) k i) v else v
  have same {x y z : D} (he : x = y) (p : Path x z) (q : Path y z) (i : ι) :
      a (F.slideWord hf p k i) v = a (F.slideWord hf q k i) v := by
    subst y
    have cancel : F.slideWord hf q k i * F.slideWord hf q.symm i k = 1 := by
      rw [← F.slideWord_trans, slideWord, Path.map_trans, ← Path.map_symm,
        Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.symm_trans]
      exact F.change_self i _
    have h := hloop x (p.trans q.symm) k
    rw [F.slideWord_trans _ _ _ k i k, mul] at h
    have e := congrArg (a (F.slideWord hf q k i)) h
    rw [← mul, cancel, unit] at e
    exact e
  have along {x y : D} (p : Path x y) (i j : ι) :
      s j y = a (F.slideWord hf p i j) (s i x) := by
    have he : b y = b x := congrArg Quotient.out (ZerothHomotopy.sound p).symm
    simp only [s, dite_eq_left x.property, dite_eq_left y.property]
    rw [← mul, ← F.slideWord_trans]
    exact same he (r y) ((r x).trans p) j
  refine ⟨s, ?_, ?_, ?_⟩
  · intro i
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
    have h := pathComponentIn_mem_nhds
      ((hD.inter ((op i).preimage hf)).mem_nhds x.property)
    filter_upwards [(continuous_subtype_val.tendsto x).eventually h] with y hy
    obtain ⟨p,hp⟩ := hy
    let q : Path (⟨x.val,x.property.1⟩ : D) ⟨y.val,y.property.1⟩ :=
      { toFun := fun t => ⟨p t,(hp t).1⟩
        continuous_toFun := p.continuous.subtype_mk _
        source' := Subtype.ext p.source
        target' := Subtype.ext p.target }
    have e := along q i i
    rw [slideWord, F.word_chart _ i (fun t => (hp t).2), unit] at e
    exact e
  · intro i j x hx
    exact along (Path.refl (⟨x,hx⟩ : D)) j i
  · intro i x hx
    exact ⟨F.slideWord hf (r ⟨x,hx⟩) k i, dite_eq_left hx⟩

/-- A scalar origin on the domain sliding away from the tail. -/
theorem scalar_origin (hf : Continuous f) (op : ∀ i, IsOpen (U i)) (hD : IsOpen D)
    {u : G → ℚ} (hu : Crossed (1 : G →* ℚ) u)
    (hloop : ∀ (x : D) (p : Path x x) (i : ι), u (F.slideWord hf p i i) = 0) :
    ∃ s : ι → X → ℚ, (∀ i, Parallel (D ∩ f ⁻¹' U i) (s i)) ∧
      ∀ i j x, x ∈ D → f x ∈ U i → f x ∈ U j → s i x = F.offset u i j (f x) + s j x := by
  have unit (w : ℚ) : u 1 + w = w := by
    simpa only [MonoidHom.one_apply, one_smul] using affine_one (1 : G →* ℚ) hu w
  have mul (g h : G) (w : ℚ) : u (g*h) + w = u g + (u h + w) := by
    rw [hu, MonoidHom.one_apply, one_smul, add_assoc]
  obtain ⟨s, hs, eq, _⟩ := F.slide_origin (fun g w => u g + w) unit mul 0 hf op hD
    (fun x p i => (add_zero _).trans (hloop x p i))
  exact ⟨s, hs, fun i j x hx _ _ => eq i j x hx⟩

variable {H : Type*} [Group H] (φ : FundamentalGroup Y o →* H)
local notation "R" => MonoidAlgebra ℚ H
local notation "ε" => (augmentation (k := ℚ) (P := H))
local notation "ρ" => (MonoidHom.comp (MonoidAlgebra.of ℚ H) φ)

/-- An augmentation-one section on the opposite domain, where the slide
avoids the whole arc. -/
theorem linear_origin (hf : Continuous f) (op : ∀ i, IsOpen (U i)) (hD : IsOpen D)
    (hloop : ∀ (x : D) (p : Path x x) (i : ι), φ (F.slideWord hf p i i) = 1) :
    ∃ σ : ι → X → R, (∀ i, Parallel (D ∩ f ⁻¹' U i) (σ i)) ∧
      (∀ i x, x ∈ D → f x ∈ U i → ε (σ i x) = 1) ∧
      ∀ i j x, x ∈ D → f x ∈ U i → f x ∈ U j →
        σ i x = F.linear ρ R i j (f x) (σ j x) := by
  obtain ⟨σ, hs, eq, orbit⟩ := F.slide_origin (fun g (w : R) => ρ g * w)
    (fun w => by rw [map_one, one_mul]) (fun g h w => by rw [map_mul, mul_assoc]) 1 hf op hD
    (fun x p i => by rw [MonoidHom.comp_apply, hloop, map_one, one_mul])
  refine ⟨σ, hs, ?_, fun i j x hx _ _ => eq i j x hx⟩
  intro i x hx _
  obtain ⟨g,hg⟩ := orbit i x hx
  rw [hg, mul_one]
  exact augmentation_action φ g

end
end Quadrisecants.Trace.BasedFrame
