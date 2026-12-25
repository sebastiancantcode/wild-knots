module

public import WildKnot.Local
public import TauCeti.Topology.Homotopy.Isotopy.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section

/-!
# A conditional obstruction to isotopy through embeddings

An index r : ℕ stands for the positive exponent r+1. All axes and nullities are
parameters. The local geometric inputs are proved later in the library. Here we show how
local constancy at each exponent gives a global bound uniform in the exponent.
-/

open TauCeti Filter Topology Set unitInterval Module

namespace WildKnot

/-- Two sequences differ by a uniformly bounded amount. -/
def Close (f g : ℕ → ℕ) : Prop :=
  ∃ B : ℕ, ∀ r, f r ≤ g r + B ∧ g r ≤ f r + B

namespace Close

variable {f g h : ℕ → ℕ}

theorem refl (f : ℕ → ℕ) : Close f f := ⟨0, by simp⟩

theorem symm (e : Close f g) : Close g f := by
  obtain ⟨c,hc⟩ := e
  exact ⟨c, fun i => (hc i).symm⟩

theorem trans (e : Close f g) (e' : Close g h) : Close f h := by
  obtain ⟨a,ha⟩ := e
  obtain ⟨b,hb⟩ := e'
  refine ⟨a+b, fun i => ?_⟩
  have := ha i
  have := hb i
  omega

end Close

/-- An exact Mayer–Vietoris segment in bases. The boundary and exterior dimensions
are at most `cost`, while the common interior has dimension `c`. -/
def Presentation (cost c n : ℕ) : Prop :=
  ∃ a b : ℕ, a ≤ cost ∧ b ≤ cost ∧
    ∃ (f : Vec a →ₗ[Coeff] Vec b × Vec c) (q : Vec b × Vec c →ₗ[Coeff] Vec n),
      Function.Exact f q ∧ Function.Surjective q

theorem Presentation.bounds {cost c n : ℕ} (h : Presentation cost c n) :
    c ≤ n + cost ∧ n ≤ c + cost := by
  obtain ⟨a,b,ha,hb,f,q,he,hs⟩ := h
  have H := (gluing_bounds f q he hs).2
  simp [Vec] at H
  omega

theorem compare_axes {f g : ℕ → ℕ} (cost : ℕ)
    (common : ∀ r, ∃ c, Presentation cost c (f r) ∧ Presentation cost c (g r)) :
    Close f g := by
  refine ⟨2 * cost, fun r => ?_⟩
  obtain ⟨c,hf,hg⟩ := common r
  have := hf.bounds
  have := hg.bounds
  omega

/-- On a preconnected parameter patch with a common axis, the coordinate charts
may shrink as the index increases. Each individual coordinate is constant. -/
theorem fixed_on_patch {s : Set I} (hs : IsPreconnected s)
    {n : I → ℕ → ℕ}
    (fixed : ∀ t ∈ s, ∀ r, ∀ᶠ u in 𝓝 t, n u r = n t r)
    {x y : I} (hx : x ∈ s) (hy : y ∈ s) : n x = n y := by
  let : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hs
  funext r
  have loc : IsLocallyConstant (fun t : s => n t.val r) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    exact (continuous_subtypeVal.tendsto t).eventually (fixed t.val t.property r)
  exact loc.apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨y,hy⟩

/-- Local representatives which agree up to bounded error at each time determine
one class throughout the interval. Connectedness replaces a finite subdivision. -/
theorem interval_of_local_constancy {A : Type*} (valid : I → A → Prop) (n : I → A → ℕ → ℕ)
    (cover : ∀ t, ∃ q, ∀ᶠ u in 𝓝 t, valid u q)
    (change : ∀ t q p, valid t q → valid t p → Close (n t q) (n t p))
    (fixed : ∀ t q, valid t q → ∀ r, ∀ᶠ u in 𝓝 t, n u q r = n t q r)
    {q p : A} (hq : valid 0 q) (hp : valid 1 p) : Close (n 0 q) (n 1 p) := by
  let ok (t : I) := ∃ a, valid t a ∧ Close (n 0 q) (n t a)
  have loc : IsLocallyConstant ok := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    obtain ⟨a,ha⟩ := cover t
    obtain ⟨l,r,ht,hs,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds ha
    have hchar (u : I) (hu : u ∈ Icc l r) : ok u ↔ Close (n 0 q) (n u a) := by
      constructor
      · rintro ⟨b,hb,e⟩
        exact e.trans (change u b a hb (hsub hu))
      · exact fun e => ⟨a,hsub hu,e⟩
    filter_upwards [hs] with u hu
    have e : n u a = n t a :=
      fixed_on_patch (n := fun x => n x a) isPreconnected_Icc
        (fun x hx => fixed x a (hsub hx)) hu ht
    exact propext (by rw [hchar u hu, hchar t ht, e])
  have ok0 : ok 0 := ⟨q,hq,Close.refl _⟩
  have ok1 : ok 1 := (loc.apply_eq_of_preconnectedSpace 0 1) ▸ ok0
  obtain ⟨b,hb,e⟩ := ok1
  exact e.trans (change 1 b p hb hp)

/-- The matrix version follows by applying the local constancy result for
each boundary chart. -/
theorem interval_comparison {A : Type*} (valid : I → A → Prop) (n : I → A → ℕ → ℕ)
    (cover : ∀ t, ∃ q, ∀ᶠ u in 𝓝 t, valid u q)
    (change : ∀ t q p, valid t q → valid t p → Close (n t q) (n t p))
    (charts : ∀ t q, valid t q → ∀ r, Nonempty (BoundaryChart (fun x => n x q r) t))
    {q p : A} (hq : valid 0 q) (hp : valid 1 p) : Close (n 0 q) (n 1 p) := by
  apply interval_of_local_constancy valid n cover change _ hq hp
  intro t a ha r
  obtain ⟨C⟩ := charts t a ha r
  exact C.fixed

/-- Real three-space presented as the complex plane times the real line. -/
abbrev Curves := C(Circle, ℂ × ℝ)

def roundCircle : Curves := ⟨fun z => (z.val, 0), by fun_prop⟩

theorem round_embedding : IsEmbedding roundCircle :=
  (roundCircle.continuous.isClosedEmbedding
    (fun _ _ h => Subtype.ext (congrArg Prod.fst h))).isEmbedding

/-- The original existence problem. No local flatness or ambient extension is assumed. -/
def Goal : Prop := ∃ K : Curves, IsEmbedding K ∧ ¬ Isotopic K roundCircle

/-- Interfaces still required from the geometric part of the argument. -/
structure AxisData (A : Type*) where
  valid : Curves → A → Prop
  n : Curves → A → ℕ → ℕ
  cover : ∀ K : Curves, IsEmbedding K → ∃ q, ∀ᶠ L in 𝓝 K, valid L q
  common : ∀ K : Curves, IsEmbedding K → ∀ q p, valid K q → valid K p →
    ∃ cost, ∀ r, ∃ c, Presentation cost c (n K q r) ∧ Presentation cost c (n K p r)
  localModel : ∀ {K L : Curves} (F : Isotopy K L) (t : I) (q : A),
    valid (F.toHomotopy.curry t) q → ∀ r, Nonempty (LocalModel
      (fun u => n (F.toHomotopy.curry u) q r) t)

variable {A : Type*} (D : AxisData A)

/-- Conditional form of the bounded-change assertion of Theorem B. -/
theorem AxisData.invariance {K L : Curves} {q p : A}
    (hq : D.valid K q) (hp : D.valid L p) (iso : Isotopic K L) :
    Close (D.n K q) (D.n L p) := by
  obtain ⟨F⟩ := isotopic_def.mp iso
  let f := F.toHomotopy.curry
  have emb (t : I) : IsEmbedding (f t) := F.isEmbedding_apply t
  have hz : f 0 = K := F.toHomotopy.curry_zero
  have ho : f 1 = L := F.toHomotopy.curry_one
  rw [← hz, ← ho]
  apply interval_comparison (fun u => D.valid (f u)) (fun u => D.n (f u)) _ _
    (fun t a hv r => (D.localModel F t a hv r).map LocalModel.chart) (hz ▸ hq : D.valid (f 0) q) (ho ▸ hp : D.valid (f 1) p)
  · intro t
    obtain ⟨a,ha⟩ := D.cover _ (emb t)
    exact ⟨a,(f.continuous.tendsto t).eventually ha⟩
  · intro u a b ha hb
    obtain ⟨cost,hc⟩ := D.common _ (emb u) a b ha hb
    exact compare_axes cost hc

/-- Independence of i classes in the repeated block is incompatible with the
uniform finite-cell bound at the other endpoint. -/
theorem AxisData.not_isotopic {K L : Curves} {q p : A}
    (hq : D.valid K q) (hp : D.valid L p)
    (blocks : ∀ i : ℕ, ∃ r, ∃ f : Vec i →ₗ[Coeff] Vec (D.n K q r), Function.Injective f)
    (bounded : ∃ B, ∀ r, D.n L p r ≤ B) : ¬ Isotopic K L := by
  intro h
  obtain ⟨C,hC⟩ := D.invariance hq hp h
  obtain ⟨B,hB⟩ := bounded
  obtain ⟨r,f,hf⟩ := blocks (B + C + 1)
  have hl := block_lower_bound _ f hf
  simp [Vec] at hl
  have := (hC r).1
  have := hB r
  omega

end WildKnot
