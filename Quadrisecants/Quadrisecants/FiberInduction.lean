import Quadrisecants.FiberCut
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Order.Zorn

/-! Induction on compact sets admitting cuts by a single point. -/
namespace Quadrisecants.Fiber

open Set
variable {T : Type*} [TopologicalSpace T] [T2Space T] {S : Set T} {x y : T → ℝ}

omit [T2Space T] in
theorem Cut.split (h : Cut S x) (hk : IsCompact S) (c : Continuous x) :
    ∃ A B : Set T, IsCompact A ∧ IsCompact B ∧ A ⊂ S ∧ B ⊂ S ∧
      (A ∩ B).Subsingleton ∧ A ∪ B = S := by
  obtain ⟨a,b,ha,hb,t,lt,gt,ss⟩ := h
  let A := S ∩ (x ⁻¹' Iic t)
  let B := S ∩ (x ⁻¹' Ici t)
  refine ⟨A,B,hk.inter_right (isClosed_Iic.preimage c),hk.inter_right (isClosed_Ici.preimage c),
    ⟨inter_subset_left,fun sub => gt.not_ge (sub hb).2⟩,
    ⟨inter_subset_left,fun sub => lt.not_ge (sub ha).2⟩,?_,?_⟩
  · exact ss.anti fun p hp => ⟨hp.1.1,le_antisymm hp.1.2 hp.2.2⟩
  · exact Subset.antisymm (union_subset inter_subset_left inter_subset_left)
      (fun p hp => (le_total (x p) t).imp (fun h => ⟨hp,h⟩) (fun h => ⟨hp,h⟩))

def Near (P : Set T → Prop) (S : Set T) : Prop :=
  ∃ U, IsOpen U ∧ S ⊆ U ∧ P U

private theorem bad_chain {P : Set T → Prop} (hk : IsCompact S)
    (C : Set (Set T)) (hc : ∀ A ∈ C, A ⊆ S ∧ IsCompact A ∧ ¬ Near P A)
    (h : IsChain (· ⊆ ·) C) (hn : C.Nonempty) :
    ⋂₀ C ⊆ S ∧ IsCompact (⋂₀ C) ∧ ¬ Near P (⋂₀ C) := by
  obtain ⟨A,hA⟩ := hn
  let _ : Nonempty C := ⟨⟨A,hA⟩⟩
  have sub := (sInter_subset_of_mem hA).trans (hc A hA).1
  have cl : ∀ D ∈ C, IsClosed D := fun D hD => (hc D hD).2.1.isClosed
  refine ⟨sub,hk.of_isClosed_subset (isClosed_sInter cl) sub,?_⟩
  rintro ⟨V,vo,cv,hv⟩
  have disj : Disjoint (S ∩ Vᶜ) (⋂ i : C, i.val) := by
    rw [← sInter_eq_iInter]
    exact disjoint_left.mpr fun p hp hq => hp.2 (cv hq)
  have d : DirectedOn (· ⊇ ·) C := by
    intro a ha b hb
    rcases eq_or_ne a b with rfl | hne
    · exact ⟨a,ha,Subset.rfl,Subset.rfl⟩
    rcases h ha hb hne with ab | ba
    · exact ⟨a,ha,Subset.rfl,ab⟩
    · exact ⟨b,hb,ba,Subset.rfl⟩
  obtain ⟨i,di⟩ := (hk.inter_right vo.isClosed_compl).elim_directed_family_closed
    (fun i : C => i.val) (fun i => cl _ i.property) disj d.directed_val
  have hi := hc _ i.property
  exact hi.2.2 ⟨V,vo,fun p hp => by
    by_contra hpn
    exact disjoint_left.mp di ⟨hi.1 hp,hpn⟩ hp,hv⟩

/-- Near a compact set with no corners, it is enough to treat empty sets
and points, and to glue across intersections of cardinality at most one.
The hypotheses only concern compact subsets of the given set. -/
theorem NoCorner.induction (h : NoCorner S x y) (hk : IsCompact S)
    (cx : Continuous x) (cy : Continuous y) {P : Set T → Prop}
    (small : ∀ A ⊆ S, A.Subsingleton → Near P A)
    (join : ∀ A ⊆ S, ∀ B ⊆ S, IsCompact A → IsCompact B →
      (A ∩ B).Subsingleton → Near P A → Near P B → Near P (A ∪ B)) :
    Near P S := by
  by_contra hn
  let D := {A | A ⊆ S ∧ IsCompact A ∧ ¬ Near P A}
  obtain ⟨M,ms,hm⟩ := zorn_superset_nonempty D
    (fun C sub c ne => ⟨⋂₀ C,bad_chain hk C (fun _ hA => sub hA) c ne,
      fun _ hA => sInter_subset_of_mem hA⟩) S ⟨Subset.rfl,hk,hn⟩
  have m : M ∈ D := hm.1
  have less (A) (ka : IsCompact A) (a : A ⊂ M) : Near P A := by
    by_contra bad
    exact a.2 (hm.2 (show A ∈ D from ⟨a.1.trans ms,ka,bad⟩) a.1)
  have cut := (h.mono ms).cut (fun ss => m.2.2 (small M ms ss))
  obtain ⟨A,B,ka,kb,a,b,ss,eq⟩ := cut.elim (fun e => e.split m.2.1 cx)
    (fun e => e.split m.2.1 cy)
  exact m.2.2 (eq ▸ join A (a.1.trans ms) B (b.1.trans ms) ka kb ss (less A ka a) (less B kb b))

end Quadrisecants.Fiber
