import Quadrisecants.RayWalk
import Quadrisecants.Escaping
import Quadrisecants.Crossings

/-!
# Following the separating segments to their common end

In the slit disk the mixed-edge midpoints are the vertices. Each segment
travels across one triangle. The drawing need only be locally finite off
the missing point.
-/
namespace Quadrisecants.Route
open Set Filter
variable {V X : Type*} [MetricSpace X] {R : V → V → Prop} {o : V} {p : X}

structure Drawing (R : V → V → Prop) (p : X) where
  vertex : V → X
  edge : V → V → ℝ → X
  cont : ∀ {u v}, R u v → ContinuousOn (edge u v) (Icc 0 1)
  inj : ∀ {u v}, R u v → InjOn (edge u v) (Icc 0 1)
  first : ∀ {u v}, R u v → edge u v 0 = vertex u
  last : ∀ {u v}, R u v → edge u v 1 = vertex v
  avoids : ∀ {u v}, R u v → ∀ t ∈ Icc (0 : ℝ) 1, edge u v t ≠ p
  far : ∀ ε : ℝ, 0 < ε →
    {u | ∃ v, R u v ∧ ∃ t ∈ Icc (0 : ℝ) 1, ε ≤ dist p (edge u v t)}.Finite
  meet : ∀ {u v w z}, R u v → R w z → ({u,v} : Set V) ≠ {w,z} →
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, edge u v s = edge w z t →
    ∃ a ∈ ({u,v} : Set V) ∩ {w,z}, edge u v s = vertex a

namespace Drawing

variable (D : Drawing R p)

theorem chain {f : ℕ → V} (hadj : ∀ n, R (f n) (f (n+1))) (hf : Function.Injective f)
    {n m : ℕ} (hlt : n < m) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (he : D.edge (f n) (f (n+1)) s = D.edge (f m) (f (m+1)) t) :
    m = n + 1 ∧ s = 1 ∧ t = 0 := by
  have diff : ({f n, f (n+1)} : Set V) ≠ {f m, f (m+1)} := by
    intro eq
    have mem : f n ∈ ({f m,f (m+1)} : Set V) := eq.subset (mem_insert _ _)
    simp only [mem_insert_iff,mem_singleton_iff,hf.eq_iff] at mem
    omega
  obtain ⟨a,⟨h₁,h₂⟩,ha⟩ := D.meet (hadj n) (hadj m) diff s hs t ht he
  simp only [mem_insert_iff,mem_singleton_iff] at h₁ h₂
  have idx : a = f (n+1) ∧ a = f m := by
    rcases h₁ with h|h <;> rcases h₂ with h'|h'
    · exact (hlt.ne (hf (h.symm.trans h'))).elim
    · exact ((show n ≠ m + 1 by omega) (hf (h.symm.trans h'))).elim
    · exact ⟨h,h'⟩
    · exact ((show n+1 ≠ m+1 by omega) (hf (h.symm.trans h'))).elim
  refine ⟨hf (idx.2.symm.trans idx.1),D.inj (hadj n) hs (right_mem_Icc.mpr zero_le_one) ?_,
    D.inj (hadj m) ht (left_mem_Icc.mpr zero_le_one) ?_⟩
  · rw [ha,idx.1,D.last (hadj n)]
  · rw [← he,ha,idx.2,D.first (hadj m)]

def trace : Set X := {x | ∃ u v, R u v ∧ x ∈ D.edge u v '' Icc 0 1}

theorem arc (hs : ∀ {u v}, R u v → R v u) (hi : ∀ v, ¬ R v v)
    (ho : ∃! v, R o v)
    (step : ∀ {u v}, R u v → v ≠ o → ∃! w, R v w ∧ w ≠ u) :
    ∃ g : ℝ → X, ContinuousOn g (Icc 0 1) ∧ InjOn g (Icc 0 1) ∧
      g 0 = D.vertex o ∧ g 1 = p ∧ MapsTo g (Ico 0 1) D.trace := by
  obtain ⟨f,hf,ha,_,hinj,hesc⟩ := RayWalk.exists_walk (R := R) hs hi ho step
  let e := fun n => D.edge (f n) (f (n+1))
  have hj (n : ℕ) : e n 1 = e (n+1) 0 :=
    (D.last (ha n)).trans (D.first (ha (n+1))).symm
  have hu : TendstoUniformlyOn e (fun _ => p) atTop (Icc (0 : ℝ) 1) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [hesc _ (D.far ε hε)] with n hn
    intro x hx
    exact lt_of_not_ge fun h => hn ⟨f (n+1),ha n,x,hx,h⟩
  obtain ⟨g,hc,hi,h₀,h₁,hg⟩ := Escaping.exists_arc (e := e)
    (fun n => D.cont (ha n)) (fun n => D.inj (ha n)) hj
    (fun _ _ h _ h₁ _ h₂ he => D.chain ha hinj h h₁ h₂ he)
    (fun n => D.avoids (ha n)) hu
  refine ⟨g,hc,hi,h₀.trans ((D.first (ha 0)).trans (congrArg _ hf)),h₁,?_⟩
  intro s h
  have ht : s ∈ Icc (0 : ℝ) 1 := ⟨h.1,h.2.le⟩
  have hm := hg.subset (mem_image_of_mem g ht)
  rcases mem_insert_iff.mp hm with h'|h'
  · exact (h.2.ne (hi ht (right_mem_Icc.mpr zero_le_one) (h'.trans h₁.symm))).elim
  obtain ⟨n,hn⟩ := mem_iUnion.mp h'
  exact ⟨_,_,ha n,hn⟩

end Drawing

theorem mesh_arc {P F : Type*} (M : Crossings.Mesh P F)
    (D : Drawing (Crossings.R M) p) :
    ∃ g : ℝ → X, ContinuousOn g (Icc 0 1) ∧ InjOn g (Icc 0 1) ∧
      g 0 = D.vertex (Crossings.origin M) ∧ g 1 = p ∧ MapsTo g (Ico 0 1) D.trace :=
  D.arc (Crossings.symm M) (Crossings.irrefl M) (Crossings.first M) (Crossings.step M)

end Quadrisecants.Route
