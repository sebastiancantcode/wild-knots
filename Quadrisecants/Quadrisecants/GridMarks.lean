import Quadrisecants.GridFlux
import Quadrisecants.GridMesh
import Quadrisecants.LocalIndex
import Quadrisecants.PatchOrigins

/-! A sufficiently fine grid separates the two parts of a marked
fiber. Once assigned, the same cell marks work on all nearby fibers. -/

namespace Quadrisecants.Grid

open Family Set Filter Metric
open scoped Topology Classical

variable {X Y : Type*} {f : X → Y} {p : X → Base} {R : Rect}
  {y : Y} {V : Set X} {n : ℕ} {w : Field}

def Marks (f : X → Y) (p : X → Base) (R : Rect) (y : Y) (c : X → ℤ)
    (n : ℕ) (w : Field) : Prop :=
  ∀ i, i < n → ∀ j, j < n → ∀ x, f x = y → p x ∈ cell R n i j → w i j = c x

noncomputable def flag (V : Set X) (x : X) : ℤ := if x ∈ V then 1 else 0

variable [TopologicalSpace X] [TopologicalSpace Y]

omit [TopologicalSpace Y] in
private theorem outside (hv : Trace.IndexValid f y V) {x : X} (hx : f x = y) (ho : x ∉ V) :
    x ∉ closure V :=
  fun hc => disjoint_left.mp hv.2 (show x ∈ f ⁻¹' {y} from hx)
    ⟨hc, fun hi => ho (interior_subset hi)⟩

/-- Compactness of the distance image also handles an empty side. -/
private theorem separation {A B : Set Base} (ha : IsCompact A) (hb : IsCompact B)
    (hd : Disjoint A B) : ∃ δ > 0, ∀ a ∈ A, ∀ b ∈ B, ¬dist a b < δ := by
  let D := (fun z : Base × Base => dist z.1 z.2) '' (A ×ˢ B)
  have hc : IsClosed D := ((ha.prod hb).image (continuous_fst.dist continuous_snd)).isClosed
  have h0 : 0 ∈ Dᶜ := by
    rintro ⟨⟨a,b⟩,⟨ha,hb⟩,e⟩
    have he : a = b := dist_eq_zero.mp e
    exact disjoint_left.mp hd ha (he.symm ▸ hb)
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp (hc.isOpen_compl.mem_nhds h0)
  refine ⟨δ,hδ,fun a ha b hb h => ?_⟩
  exact sub (show dist a b ∈ ball (0 : ℝ) δ by simpa using h) ⟨(a,b),⟨ha,hb⟩,rfl⟩

theorem marks_fine (hf : IsProperMap f) (hp : Continuous p)
    (inj : Set.InjOn p (f ⁻¹' {y})) (R : Rect) (hv : Trace.IndexValid f y V) :
    ∀ᶠ n : ℕ in atTop, ∃ w, Marks f p R y (flag V) n w := by
  let A := p '' (f ⁻¹' {y} ∩ closure V)
  let B := p '' (f ⁻¹' {y} ∩ Vᶜ)
  have k : IsCompact (f ⁻¹' {y}) := hf.isCompact_preimage isCompact_singleton
  have ka : IsCompact A := (k.inter_right isClosed_closure).image hp
  have kb : IsCompact B := (k.inter_right hv.1.isClosed_compl).image hp
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    rintro _ ⟨x,⟨hx,hc⟩,rfl⟩ ⟨x',⟨hx',ho⟩,e⟩
    exact outside hv hx' ho ((inj hx' hx e).symm ▸ hc)
  obtain ⟨δ,hδ,sep⟩ := separation ka kb hd
  filter_upwards [fine R hδ] with n hn
  refine ⟨fun i j => if ∃ a ∈ A, a ∈ cell R n i j then 1 else 0, ?_⟩
  intro i _ j _ x hx hc
  by_cases h : x ∈ V
  · have hA : p x ∈ A := ⟨x,⟨hx,subset_closure h⟩,rfl⟩
    simp [flag, h, show ∃ a ∈ A, a ∈ cell R n i j from ⟨p x,hA,hc⟩]
  · have hB : p x ∈ B := ⟨x,⟨hx,h⟩,rfl⟩
    have hm : ¬∃ a ∈ A, a ∈ cell R n i j := by
      rintro ⟨a,ha,hi⟩
      exact sep a ha (p x) hB (hn i j a hi (p x) hc)
    simp [flag, h, hm]

theorem Marks.near (h : Marks f p R y (flag V) n w) (hf : IsProperMap f)
    (hp : Continuous p) (hv : Trace.IndexValid f y V) :
    ∀ᶠ z in 𝓝 y, Marks f p R z (flag V) n w := by
  have all : ∀ᶠ z in 𝓝 y, ∀ i j : Fin n, ∀ x, f x = z → p x ∈ cell R n i j →
      w i j = flag V x := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    let S := {x | p x ∈ cell R n i j → w i j = flag V x}
    have sub : f ⁻¹' {y} ⊆ interior S := by
      intro x hx
      apply mem_interior_iff_mem_nhds.mpr
      by_cases hc : p x ∈ cell R n i j
      · have he := h i i.isLt j j.isLt x hx hc
        by_cases hm : x ∈ V
        · filter_upwards [hv.1.mem_nhds hm] with x' hx'
          exact fun _ => by simpa [flag, hm, hx'] using he
        · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (outside hv hx hm)] with x' hx'
          have hn : x' ∉ V := fun ht => hx' (subset_closure ht)
          exact fun _ => by simpa [flag, hm, hn] using he
      · have k : IsClosed (cell R n i j) := isClosed_Icc.prod isClosed_Icc
        filter_upwards [(k.preimage hp).isOpen_compl.mem_nhds hc] with x' hx'
        exact fun hs => (hx' hs).elim
    obtain ⟨U,ho,hy,hu⟩ := Fiber.full_neighborhood hf.isClosedMap isOpen_interior sub
    filter_upwards [ho.mem_nhds hy] with z hz
    intro x hx
    exact (show x ∈ S from interior_subset (hu (show f x ∈ U from hx.symm ▸ hz)))
  exact all.mono fun _ hz i hi j hj => hz ⟨i,hi⟩ ⟨j,hj⟩

end Quadrisecants.Grid
