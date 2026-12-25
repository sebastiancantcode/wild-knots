module

public import WildKnot.LoopSampling
public import WildKnot.BerryMatrix

@[expose] public section

/-! # Finite cyclic samples of a continuous loop off a point -/

namespace WildKnot.Berry
open Set Filter Topology
noncomputable section

variable {q : Pairs} {n m : ℕ}

theorem free_of_mesh (h : 0 < mesh q) : free q := by
  rintro ⟨x,hx⟩
  let t := ((AddCircle.equivIco (1:ℝ) 0) (Placement.param x)).val
  have ht : t ∈ Ico (0:ℝ) 1 := by
    simpa [t] using ((AddCircle.equivIco (1:ℝ) 0) (Placement.param x)).property
  let u : unitInterval := ⟨t,ht.1,ht.2.le⟩
  have hx' : difference q u = 0 := by
    have hu : turn u = x := by
      change Placement.param.symm (t : Angle) = x
      rw [show (t : Angle) = Placement.param x from AddCircle.coe_equivIco,
        Homeomorph.symm_apply_apply]
    rw [difference,hu,hx,sub_self]
  have hm : (q,0) ∈ bad :=
    ⟨((q,0),u,u),⟨le_of_eq (dist_self _),by change ‖difference q u‖ ≤ _; rw [hx',norm_zero]; exact dist_nonneg⟩,rfl⟩
  unfold mesh at h
  rw [Metric.infDist_zero_of_mem hm] at h
  norm_num at h

theorem open_free : IsOpen {p | free p} := by
  have e : {p | free p} = {p | 0 < mesh p} :=
    Set.ext fun _ => ⟨mesh_pos,free_of_mesh⟩
  rw [e]
  exact isOpen_lt continuous_const mesh_cont

def vertices (N : ℕ) (q : Pairs) : List Vector :=
  (List.range (N+1)).map (fun k => sample k q)

theorem vertices_add (n : ℕ) (q : Pairs) :
    vertices (n+1) q = vertices n q ++ [sample (n+1) q] := by
  unfold vertices
  rw [List.range_succ,List.map_append,List.map_singleton]

theorem chain (h : free q) (N : ℕ) : (vertices N q).IsChain Adjacent := by
  unfold vertices
  rw [List.isChain_iff_getElem]
  intro k _
  rw [List.getElem_map,List.getElem_map,List.getElem_range,List.getElem_range]
  exact adjacent_of_dist (consecutive h k)

theorem closed_list (h : 0 < n) (hn : 1 ≤ n * mesh q) :
    ∃ l, vertices n q = (sample 0 q :: l) ++ [sample 0 q] := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [vertices_add,full hn,vertices,List.range_succ_eq_map,List.map_cons]
  exact ⟨_,rfl⟩

theorem full_mono (h : free q) (hn : 1 ≤ n * mesh q) (hm : n ≤ m) :
    1 ≤ m * mesh q := hn.trans
  (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (mesh_pos h).le)

theorem duplicate (h : free q) (hn : 1 ≤ n * mesh q) :
    ∃ l, vertices n q = l ++ [sample 0 q] ∧ vertices (n+1) q = l ++ [sample 0 q,sample 0 q] := by
  have hpos : 0 < n := Nat.pos_of_ne_zero (by intro e; norm_num [e] at hn)
  obtain ⟨l,hl⟩ := closed_list hpos hn
  refine ⟨_,hl,?_⟩
  rw [vertices_add,full (full_mono h hn (Nat.le_succ _)),hl,List.append_assoc]
  rfl

/-- The sample count need not be a continuous function. -/
def count (q : Pairs) : ℕ := by
  classical
  exact if h : free q then (uniform_end h).choose else 0

theorem count_spec (h : free q) : 1 ≤ count q * mesh q := by
  simp only [count,dite_eq_left h]
  exact (mem_of_mem_nhds ((uniform_end h).choose_spec.2)).le

end
end WildKnot.Berry
