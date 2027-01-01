import Quadrisecants.GridPolygonForward

/-! The comparison is bijective if the two finite-stage assertions hold.
A single witness to bounding at one level determines a filling on all
subsequent levels. -/
namespace Quadrisecants.LiftedSplit.Grid.Polygon
open Mesh Filter Set
noncomputable section

def Covers (U : Set Space) : Prop :=
  ∀ {c : PolygonGroup.Chain Space}, c ∈ PolygonGroup.cycles U →
    ∀ᶠ n in atTop, ∃ w, SupportedIn (edgeCell n) U w ∧ edgeBoundary w = 0 ∧
      PolygonGroup.reduce U (realize n w) = PolygonGroup.reduce U c

def Detects (U : Set Space) : Prop :=
  ∀ f : edgeSeq, (∀ᶠ n in atTop, f (n+1) = refineEdge (f n) ∧
    SupportedIn (edgeCell n) U (f n) ∧ PolygonGroup.reduce U (realize n (f n)) = 0) →
    ∀ᶠ n in atTop, ∃ v, SupportedIn (faceCell n) U v ∧ faceBoundary v = f n

variable {U : Set Space}

theorem iterate_refine {A : Type*} (r : A → A) (a : A) {m n : ℕ} (h : m ≤ n) :
    r^[n+1-m] a = r (r^[n-m] a) := by
  rw [show n+1-m = n-m+1 by omega,Function.iterate_succ_apply']

theorem lift_surjective (h : Covers U) : Function.Surjective (forward U) := by
  intro y
  obtain ⟨c,rfl⟩ := P.mk_surjective U y
  obtain ⟨m,w,hw,cl,eq⟩ := (h c.property).exists
  let f : edgeSeq := fun i => refineEdge^[i-m] w
  have step (n) (hn : m ≤ n) : f (n+1) = refineEdge (f n) := iterate_refine _ _ hn
  have all (n) (hn : m ≤ n) : SupportedIn (edgeCell n) U (f n) ∧
      edgeBoundary (f n) = 0 ∧ PolygonGroup.reduce U (realize n (f n)) =
        PolygonGroup.reduce U c.val := by
    induction n,hn using Nat.le_induction with
    | base => simpa [f] using And.intro hw (And.intro cl eq)
    | succ n hn ih =>
      rw [step n hn,edgeBoundary_refineEdge,ih.2.1,map_zero,reduce_refinement ih.1]
      exact ⟨(supportedIn_refineEdge_iff _).mpr ih.1,rfl,ih.2.2⟩
  have hz : Germ.ofFun f ∈ G.Z U := by
    refine complex.cycle₁.mpr ⟨(edges _ _).mpr ⟨f,rfl,?_⟩,?_⟩
    · filter_upwards [eventually_ge_atTop m] with n hn
      exact ⟨step n hn,(all n hn).1⟩
    · rw [d₁]
      apply Germ.coe_eq.mpr
      filter_upwards [eventually_ge_atTop m] with n hn
      exact (all n hn).2.1
  refine ⟨G.mk U ⟨_,hz⟩,(presents_forward _).unique ⟨_,f,rfl,rfl,?_⟩⟩
  filter_upwards [eventually_ge_atTop m] with n hn
  obtain ⟨hs,he,hq⟩ := all n hn
  exact ⟨cycle hs he,(P.mk_eq_iff _ _).mpr ((PolygonGroup.reduce_eq _ _).mp hq)⟩

theorem lift_injective (h : Detects U) : Function.Injective (forward U) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨z,f,ex,ef,hf⟩ := presents_forward x
  obtain ⟨g,eg,hg⟩ := stages z
  have same : ∀ᶠ n in atTop, f n = g n := Germ.coe_eq.mp (ef.trans eg.symm)
  have fills : ∀ᶠ n in atTop, ∃ v, SupportedIn (faceCell n) U v ∧ faceBoundary v = g n := by
    apply h
    filter_upwards [hf,hg,same] with n hf hg eq
    obtain ⟨hc,he⟩ := hf
    refine ⟨hg.1,hg.2.1,?_⟩
    rw [← eq,PolygonGroup.reduce_zero]
    exact (P.mk_zero_iff ⟨_,hc⟩).mp (he.trans hx)
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hg.and fills)
  obtain ⟨v,hs,he⟩ := (hm m le_rfl).2
  let b : faceSeq := fun i => refineFace^[i-m] v
  have step (n) (hn : m ≤ n) : b (n+1) = refineFace (b n) := iterate_refine _ _ hn
  have all (n) (hn : m ≤ n) : SupportedIn (faceCell n) U (b n) ∧ faceBoundary (b n) = g n := by
    induction n,hn using Nat.le_induction with
    | base => simpa [b] using And.intro hs he
    | succ n hn ih =>
      rw [step n hn,faceBoundary_refineFace,ih.2,(hm n hn).1.1]
      exact ⟨(supportedIn_refineFace_iff _).mpr ih.1,rfl⟩
  rw [← ex,G.mk_zero_iff]
  refine complex.bound₁.mpr ⟨Germ.ofFun b,(dyadic.faces _ _).mpr ⟨b,rfl,?_⟩,?_⟩
  · filter_upwards [eventually_ge_atTop m] with n hn
    exact ⟨step n hn,(all n hn).1⟩
  · rw [dyadic.d₂,← eg]
    apply Germ.coe_eq.mpr
    filter_upwards [eventually_ge_atTop m] with n hn
    exact (all n hn).2

def comparison (a : Covers U) (b : Detects U) : G.groups.H U ≃+ P.groups.H U :=
  AddEquiv.ofBijective (forward U) ⟨lift_injective b,lift_surjective a⟩

end
end Quadrisecants.LiftedSplit.Grid.Polygon
