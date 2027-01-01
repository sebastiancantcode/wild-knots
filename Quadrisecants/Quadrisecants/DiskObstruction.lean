import Quadrisecants.Obstructions
import Quadrisecants.VisitsExist
import Quadrisecants.FaceRegion

/-!
# The disk obstruction

Every eligible choice of two visits at a resistant component fails the
separating disk test. Even a parametrization that is only injective on
the open disk and over contacts would supply such a disk.
-/

namespace Quadrisecants.Obstructions

open Set Filter Metric Separator Families EndsOfPairs Wild Local
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {γ : ℝ → E} {B : ℝ}
  {k : ℝ → sphere (0:E) 1} {C : Set (ℝ × ℝ)}

def NoDisk (k : ℝ → sphere (0:E) 1) (B : ℝ) (C : Set (ℝ × ℝ)) : Prop :=
  IntervalVisits k (domain B) C ∧ ∀ v : Visits k (domain B) C,
    ¬Nonempty (Region (k '' v.A) (k '' v.B)) ∧ ¬Nonempty (Filling (k '' v.A) (k '' v.B))

theorem Resistant.noDisk (hd : Module.finrank ℝ E = 3) (hs : Slit.ArcTheorem)
    (hk : ∀ t ∈ domain B, (k t : E) = look γ t) (hc : ContinuousOn k (domain B))
    (htwo : TwoVisits γ B) (hC : C ∈ compacts γ B) (hr : Resistant γ B C) :
    NoDisk k B C := by
  have h₂ : ∀ w, {t ∈ domain B | k t = w}.encard ≤ 2 := by
    intro w
    refine (encard_mono ?_).trans (htwo w)
    exact fun t ht => ⟨ht.1,(hk _ ht.1).symm.trans (congrArg Subtype.val ht.2)⟩
  have ep : Matching.pairs k (domain B) = Matching.pairs (look γ) (domain B) := by
    ext q
    constructor
    · intro h
      exact ⟨h.1,h.2.1,(hk _ h.1.1).symm.trans ((congrArg Subtype.val h.2.2).trans (hk _ h.1.2))⟩
    · intro h
      exact ⟨h.1,h.2.1,Subtype.ext ((hk _ h.1.1).trans (h.2.2.trans (hk _ h.1.2).symm))⟩
  obtain ⟨p,hp,eq⟩ := hC.1
  rw [← ep] at hp eq
  refine ⟨visits_exist (isOpen_Ioo.sdiff isClosed_singleton) hc h₂ hp eq hC.2,?_⟩
  intro v
  have hne := (component_connected hC.1).1
  have no : ¬Nonempty (Region (k '' v.A) (k '' v.B)) :=
    fun ⟨d⟩ => hr (v.chart hd hs hk hc htwo hne (component_subset hC.1) d)
  refine ⟨no,?_⟩
  rintro ⟨f⟩
  obtain ⟨p,hp⟩ := hne
  exact no (f.region (v.cb.image_of_continuousOn (hc.mono v.sb)) ⟨_,_,(v.cover p hp).2,rfl⟩)

def DiskObstruction (γ : ℝ → E) (B : ℝ) : Prop :=
  ∃ k : ℝ → sphere (0:E) 1, ContinuousOn k (domain B) ∧
    (∀ t ∈ domain B, (k t : E) = look γ t) ∧
    ∃ (r : ℕ → ℝ) (C : ℕ → Set (ℝ × ℝ)),
      r 0 = B ∧ Function.Injective C ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ n : ℕ, 0 < r (n+1) ∧ r (n+1) < r n / 2 ∧ C n ∈ compacts γ B ∧
        Resistant γ B (C n) ∧ NoDisk k B (C n) ∧
        ∀ x ∈ used (C n), r (n+1) < |x| ∧ |x| < r n

theorem disks (hd : Module.finrank ℝ E = 3) (hs : Slit.ArcTheorem)
    (hB : 0 < B) (hc : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B))
    (htwo : TwoVisits γ B) (hr : Recurring γ B) : DiskObstruction γ B := by
  have : Nontrivial E := Module.finrank_pos_iff.mp
    (show 0 < Module.finrank ℝ E by rw [hd]; decide)
  have hz : (0 : ℝ) ∈ Icc (-B) B := ⟨neg_nonpos.mpr hB.le,hB.le⟩
  obtain ⟨f,hf,hk,_⟩ := lift_sphere (look γ) (domain B)
    (fun _ h => Angular.norm_angular hi hz (dom_subset h))
    ((Angular.continuousOn_angular hc hi hz).mono dom_subset)
  obtain ⟨r,C,h0,inj,lim,h⟩ := hr
  refine ⟨f,hf,hk,r,C,h0,inj,lim,?_⟩
  intro n
  obtain ⟨a,b,c,d,e⟩ := h n
  exact ⟨a,b,c,d,Resistant.noDisk hd hs hk hf htwo c d,e⟩

theorem wild_alternatives (hd : Module.finrank ℝ E = 3) (hs : Slit.ArcTheorem)
    {S : Type*} [TopologicalSpace S] [ChartedSpace ℝ S]
    {k : S → E} (hk : Topology.IsEmbedding k) {p : E} (hp : p ∈ wildSet (range k))
    {U : Set E} (hu : U ∈ 𝓝 p) :
    (marked (range k ∩ U)).Infinite ∨
    ∃ (γ : ℝ → E) (B : ℝ), 0 < B ∧ ContinuousOn γ (Icc (-B) B) ∧
      InjOn γ (Icc (-B) B) ∧ γ 0 = p ∧ γ '' Icc (-B) B ⊆ range k ∩ U ∧
      marked (γ '' Icc (-B) B) = ∅ ∧ (Recurrence.Inversions γ B ∨ Recurrence.Crossings γ B) ∧
      DiskObstruction γ B := by
  rcases local_alternatives hd hs hk hp hu with h | ⟨γ,B,hB,hc,hi,h0,sub,he,ho,hr⟩
  · exact .inl h
  exact .inr ⟨γ,B,hB,hc,hi,h0,sub,he,ho,disks hd hs hB hc hi (visits_of_empty hB hi he) hr⟩

end Quadrisecants.Obstructions
