import Quadrisecants.CornerPatch

/-!
# A nontrivial core supplies an angularly injective arc

Rectangles of nonzero winding enclose the same compact core inside
every open neighborhood of it. Their convexity forces every chord of
the core to stay in the core. Its directions cannot repeat, since a
repeated direction would give a third remote point on one ray.
-/

namespace Quadrisecants.Family.Window
open Set Columns

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

private theorem same_hit (hK : Local.marked K = ∅) (h0 : 0 ∈ K)
    {x y z : E} (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K)
    (px : 0 < ‖x‖) (py : 0 < ‖y‖) (pz : 0 < ‖z‖)
    (xz : x ≠ z) (yz : y ≠ z)
    (xy : direction x = direction y) (xz' : direction x = direction z) : x = y := by
  by_contra ne
  apply no_four hK {x,y,z,0}
  · simp [insert_subset_iff,hx,hy,hz,h0]
  · exact ncard_eq_four.mpr ⟨x,y,z,0,ne,xz,norm_pos_iff.mp px,yz,norm_pos_iff.mp py,
      norm_pos_iff.mp pz,rfl⟩
  · rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨0,direction x,?_⟩
    intro v hv
    simp only [mem_insert_iff,mem_singleton_iff] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact ⟨‖v‖,by simp [(direction_spec px).2]⟩
    · exact ⟨‖v‖,by simp [xy,(direction_spec py).2]⟩
    · exact ⟨‖v‖,by simp [xz',(direction_spec pz).2]⟩
    · exact ⟨0,by simp⟩

variable (w : Window K)

/-- No uniqueness of the two remote coordinates off the core is needed. -/
theorem core_injective (c : Coordinates w) (hK : Local.marked K = ∅) (h0 : 0 ∈ K) :
    InjOn (direction ∘ w.p.point) w.C := by
  intro i hi j hj h
  have a := w.sub hi
  have b := w.sub hj
  have di : direction (w.p.point i) = direction (w.q.point i) := w.same hi
  have dj : direction (w.p.point j) = direction (w.q.point j) := w.same hj
  change direction (w.p.point i) = direction (w.p.point j) at h
  have ep := same_hit hK h0 (w.p.mem _ a) (w.p.mem _ b) (w.q.mem _ a)
    (w.p.pos _ a) (w.p.pos _ b) (w.q.pos _ a) (c.apart _ a _ a) (c.apart _ b _ a) h di
  have eq := same_hit hK h0 (w.q.mem _ a) (w.q.mem _ b) (w.p.mem _ a)
    (w.q.pos _ a) (w.q.pos _ b) (w.p.pos _ a) (c.apart _ a _ a).symm (c.apart _ a _ b).symm
    (di.symm.trans (h.trans dj)) di.symm
  exact c.pair a b (Prod.ext ((c.first _ a _ b).mp ep) ((c.second _ a _ b).mp eq))

/-- Exclude a missing point using the open complement of its singleton. -/
theorem core_convex : Convex ℝ w.C := by
  intro x hx y hy a b ha hb hab
  by_contra miss
  let z := a • x + b • y
  have sub : w.C ⊆ ({z} : Set Base)ᶜ := by
    intro v hv hvz
    rw [show v = z from hvz] at hv
    exact miss hv
  obtain ⟨R,core,hR,_⟩ := w.locate _ isClosed_singleton.isOpen_compl sub
  have h : Convex ℝ R.base := (convex_Icc _ _).prod (convex_Icc _ _)
  have hz : z ∈ R.base := h (interior_subset (core hx)) (interior_subset (core hy)) ha hb hab
  exact (hR hz).1 rfl

/-- A nondegenerate chord joins two core points. Its far endpoints
form an embedded arc in K with injective angular projection. -/
theorem remote_of_nontrivial (c : Coordinates w) (hK : Local.marked K = ∅) (h0 : 0 ∈ K)
    (hn : ¬ w.C.Subsingleton) :
    ∃ f : ℝ → E, ContinuousOn f (Icc 0 1) ∧ InjOn f (Icc 0 1) ∧
      (∀ t ∈ Icc (0:ℝ) 1, f t ∈ K ∧ 0 < ‖f t‖) ∧ InjOn (direction ∘ f) (Icc 0 1) := by
  obtain ⟨x,hx,y,hy,ne⟩ := not_subsingleton_iff.mp hn
  let a := (AffineMap.lineMap x y : ℝ → Base)
  have m : MapsTo a (Icc 0 1) w.C := fun _ ht =>
    w.core_convex.segment_subset hx hy (lineMap_mem_segment ℝ x y ht)
  have d : MapsTo a (Icc 0 1) w.D := fun _ ht => w.sub (m ht)
  have inj := (w.core_injective c hK h0).comp (AffineMap.lineMap_injective ℝ ne).injOn m
  exact ⟨w.p.point ∘ a, w.p.cp.comp AffineMap.lineMap_continuous.continuousOn d,
    fun _ hs _ ht e => inj hs ht (congrArg direction e),
    fun _ ht => ⟨w.p.mem _ (d ht),w.p.pos _ (d ht)⟩,inj⟩

end Quadrisecants.Family.Window
