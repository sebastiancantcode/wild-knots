module

public import WildKnot.GraphLabelMatrix
public import WildKnot.GraphLabelSmall

@[expose] public section

/-!
# Comparison of the orbit complex with the path complex on each subspace

Restriction to any subspace is defined using simplex images. Its completed
homology identifies with the unrestricted path homology of the same piece
by the bounded diagonal comparison and adaptive subdivision.
-/

namespace WildKnot.Cut.GraphBridge.Labels
noncomputable section
open Set WildKnot.Singular.PathModel Chains
variable {η : ℝ} {X : Type} [TopologicalSpace X] {L : Data η}
    {p : C(X,Energy.Target)} (A : Labels L X p) (r : ℕ) (U : Set X)

def part : (skeleton L.full r).cells.Part where
  S₂ := {i | range (A.base (n:=2) i) ⊆ U}
  S₁ := {i | range (A.base (n:=1) i) ⊆ U}
  S₀ := {i | range (A.base (n:=0) i) ⊆ U}
  face₂ i hi j h := (A.below r (n:=1) (i:=i) (j:=j) h).trans hi
  face₁ i hi j h := (A.below r (n:=0) (i:=i) (j:=j) h).trans hi

variable {n : ℕ} {α : Type} (e : S X (n+1) ≃ α) (B : Set α)
    (he : ∀ φ, e φ ∈ B ↔ range φ ⊆ U ∧ A.small (range φ))

include he in
def matched : {i : Index L.full (n+1) | range (A.base i) ⊆ U} ≃ B :=
  Equiv.ofBijective
    (fun i => ⟨e (A.base i.val),(he _).mpr ⟨i.property,(A.small_iff n _).mpr
      ⟨i.val,rfl⟩⟩⟩) (by
    constructor
    · intro i j h
      exact Subtype.ext (A.injective n (e.injective (congrArg Subtype.val h)))
    · rintro ⟨y,hy⟩
      obtain ⟨φ,rfl⟩ := e.surjective y
      obtain ⟨hu,hs⟩ := (he _).mp hy
      obtain ⟨i,rfl⟩ := (A.small_iff n _).mp hs
      exact ⟨⟨i,hu⟩,rfl⟩)

include he in
def frame (P : Energy.Adaptive.Profile p n) (w : α → ℝ) (hw : ∀ φ,w (e φ)=P.lo φ*r) :
    Chains.Gauge (weight r) w {i : Index L.full (n+1) | range (A.base i) ⊆ U} B where
  index := A.matched U e B he
  factor i := A.factor r i.val
  nonzero _ := MV.multiplier_ne _ _ _
  loss := 0
  bound i := by
    change |w (e (A.base i.val)) + ((A.factor r i.val).order : ℝ) - weight r i.val| ≤ 0
    rw [hw,A.weight_factor,sub_self,abs_zero]

theorem point_iff (φ : S X 1) : point φ ∈ U ↔ range φ ⊆ U ∧ A.small (range φ) := by
  have h : range φ = {point φ} := by
    ext x
    constructor
    · rintro ⟨u,rfl⟩
      rw [unique_vertex u]
      rfl
    · rintro rfl
      exact ⟨vertex 0,rfl⟩
  obtain ⟨V,hv,hs⟩ := A.near (point φ)
  rw [h,singleton_subset_iff]
  exact ⟨fun hu => ⟨hu,A.mono (singleton_subset_iff.mpr (mem_of_mem_nhds hv)) hs⟩,And.left⟩

def gauge : (A.part r U).Gauge (A.narrow r U) where
  g₂ := A.frame r U (n:=2) simplex (A.narrow r U).S₂ (fun φ => by
      rw [← simplex_range]; rfl) (Energy.Adaptive.sheet p) (Energy.wt₂ p r) (fun _ => rfl)
  g₁ := A.frame r U (n:=1) edge (A.narrow r U).S₁ (fun φ => by
      rw [← edge_range]; rfl) (Energy.Adaptive.line p) (Energy.wt₁ p r) (fun _ => rfl)
  g₀ := A.frame r U (n:=0) point U (A.point_iff U) (zeroProfile p) (Energy.wt₀ p r) (fun _ => rfl)
  compat₂ i j := A.edges r i.val j.val
  compat₁ i j := A.vertices r i.val j.val

def partEquiv : (A.part r U).H₁ ≃ₗ[Coeff] (Energy.part p r U).H₁ :=
  (A.gauge r U).equiv.trans (A.narrowEquiv r U)

def partEquiv₀ : (A.part r U).complex.H₀ ≃ₗ[Coeff] (Energy.part p r U).complex.H₀ :=
  (A.gauge r U).equiv₀.trans (A.narrowEquiv₀ r U)

end
end WildKnot.Cut.GraphBridge.Labels
