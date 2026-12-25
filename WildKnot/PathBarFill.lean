module

public import WildKnot.PathBarAdditive

@[expose] public section

/-!
# Filling an open set with zero holonomy

An additive weight on U which vanishes on all loops in U ∩ V takes
equal values on loops in U freely homotopic through U ∪ V. After changing
gauge to kill all paths in the overlap, assign zero to paths in V. A
Lebesgue grid on the homotopy square makes every cell lie in one open set.
Summing the cell equations cancels the interior edges and the periodic seam.
-/

namespace WildKnot.PathBar.Weight
open Topology Set unitInterval Finset
noncomputable section

variable {X : Type} [TopologicalSpace X] {U V : Set X} (A : Weight U)

def localEdge (A : Weight U) (p : C(I,X)) : ℤ := by
  classical
  exact if h : ∀ t, p t ∈ U then A.edge ⟨fun t => ⟨p t,h t⟩,p.continuous.subtype_mk _⟩ else 0

theorem localEdge_in (p : C(I,X)) (h : ∀ t, p t ∈ U) :
    A.localEdge p = A.edge ⟨fun t => ⟨p t,h t⟩,p.continuous.subtype_mk _⟩ := by
  rw [localEdge,dite_eq_left h]

theorem localEdge_zero (h : (A.pull (overlap U V)).Vanishes) (p : C(I,X))
    (hp : ∀ t, p t ∈ V) : (normalize U V A).localEdge p = 0 := by
  by_cases hu : ∀ t, p t ∈ U
  · let q : C(I,↥(U ∩ V)) := ⟨fun t => ⟨p t,hu t,hp t⟩,p.continuous.subtype_mk _⟩
    rw [localEdge_in _ _ hu]
    exact normalize_zero U V A h (⟨q,rfl,rfl⟩ : Path (q 0) (q 1))
  · rw [localEdge,dite_eq_right hu]

def row (F : C(I × I,X)) (s : I) : C(I,X) := ⟨fun t => F (s,t),by fun_prop⟩
def col (F : C(I × I,X)) (t : I) : C(I,X) := ⟨fun s => F (s,t),by fun_prop⟩

theorem cell (h : (A.pull (overlap U V)).Vanishes) (F : C(I × I,X))
    (hf : (∀ x, F x ∈ U) ∨ (∀ x, F x ∈ V)) :
    (normalize U V A).localEdge (row F 0) + (normalize U V A).localEdge (col F 1) =
      (normalize U V A).localEdge (col F 0) + (normalize U V A).localEdge (row F 1) := by
  rcases hf with hu|hv
  · rw [localEdge_in _ _ (fun t => hu (0,t)),localEdge_in _ _ (fun t => hu (t,1)),
      localEdge_in _ _ (fun t => hu (t,0)),localEdge_in _ _ (fun t => hu (1,t))]
    exact edge_square (normalize U V A) ⟨fun x => ⟨F x,hu x⟩,F.continuous.subtype_mk _⟩
  · rw [localEdge_zero _ h _ (fun t => hv (0,t)),localEdge_zero _ h _ (fun t => hv (t,1)),
      localEdge_zero _ h _ (fun t => hv (t,0)),localEdge_zero _ h _ (fun t => hv (1,t))]

def piece (p : C(I,X)) (a b : I) : C(I,X) :=
  ⟨fun t => p (Icc.convexComb a b t),p.continuous.comp (Icc.continuous_convexComb _ _)⟩

def square (F : C(I × I,X)) (a b c d : I) : C(I × I,X) :=
  ⟨fun p => F (Icc.convexComb a b p.1,Icc.convexComb c d p.2),
    F.continuous.comp (((Icc.continuous_convexComb _ _).comp continuous_fst).prodMk
      ((Icc.continuous_convexComb _ _).comp continuous_snd))⟩

theorem cell_piece (h : (A.pull (overlap U V)).Vanishes) (F : C(I × I,X))
    (a b c d : I) (hf : (∀ x, square F a b c d x ∈ U) ∨ (∀ x, square F a b c d x ∈ V)) :
    (normalize U V A).localEdge (piece (row F a) c d) +
      (normalize U V A).localEdge (piece (col F d) a b) =
    (normalize U V A).localEdge (piece (col F c) a b) +
      (normalize U V A).localEdge (piece (row F b) c d) := by
  have e := A.cell h _ hf
  have h₀ : row (square F a b c d) 0 = piece (row F a) c d :=
    ContinuousMap.ext fun t => by simp [square,piece,row]
  have h₁ : row (square F a b c d) 1 = piece (row F b) c d :=
    ContinuousMap.ext fun t => by simp [square,piece,row]
  have h₂ : col (square F a b c d) 0 = piece (col F c) a b :=
    ContinuousMap.ext fun t => by simp [square,piece,col]
  have h₃ : col (square F a b c d) 1 = piece (col F d) a b :=
    ContinuousMap.ext fun t => by simp [square,piece,col]
  rwa [h₀,h₁,h₂,h₃] at e

def pathTrace {x y : U} (p : Path x y) : C(I,X) :=
  ⟨fun t => (p t).val,continuous_subtypeVal.comp p.continuous⟩

theorem trace_piece {x y : U} (p : Path x y) (a b : I) :
    A.localEdge (piece (pathTrace p) a b) = A.val (p.subpath a b) := by
  rw [localEdge_in _ _ (fun t => (p (Icc.convexComb a b t)).property)]
  exact A.edge_path (p.subpath a b)

def sumRow (t : ℕ → I) (n : ℕ) (p : C(I,X)) :=
  ∑ j ∈ Finset.range n, A.localEdge (piece p (t j) (t (j+1)))

theorem sumRow_trace (t : ℕ → I) (n : ℕ) {x y : U} (p : Path x y) :
    A.sumRow t n (pathTrace p) = A.val (p.subpath (t 0) (t n)) := by
  unfold sumRow
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,trace_piece,← A.trans]
    exact A.congr (Path.Homotopic.subpath_trans_subpath _ _ _ _)

theorem telescope (r : ℕ → ℕ → ℤ) (c : ℕ → ℕ → ℤ) (n : ℕ)
    (h : ∀ i j, r i j + c i (j+1) = c i j + r (i+1) j) (hper : ∀ i, c i 0 = c i n) :
    ∑ j ∈ Finset.range n, r 0 j = ∑ j ∈ Finset.range n, r n j := by
  have row_eq (i m : ℕ) : (∑ j ∈ Finset.range m, r i j) + c i m =
      c i 0 + ∑ j ∈ Finset.range m, r (i+1) j := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,sum_range_succ]
      have := h i m
      omega
  suffices ∀ k, ∑ j ∈ Finset.range n, r 0 j = ∑ j ∈ Finset.range n, r k j from this n
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    have := row_eq k n
    have := hper k
    omega

theorem grid (h : (A.pull (overlap U V)).Vanishes) (F : C(I × I,X))
    (t : ℕ → I) (n : ℕ) (hper : col F (t 0) = col F (t n))
    (hf : ∀ i j, (∀ x, square F (t i) (t (i+1)) (t j) (t (j+1)) x ∈ U) ∨
      (∀ x, square F (t i) (t (i+1)) (t j) (t (j+1)) x ∈ V)) :
    (normalize U V A).sumRow t n (row F (t 0)) = (normalize U V A).sumRow t n (row F (t n)) :=
  telescope (fun i j => (normalize U V A).localEdge (piece (row F (t i)) (t j) (t (j+1))))
    (fun i j => (normalize U V A).localEdge (piece (col F (t j)) (t i) (t (i+1)))) n
    (fun i j => A.cell_piece h F _ _ _ _ (hf i j)) (fun i => by rw [hper])

theorem comb_mem {a b : I} (h : a ≤ b) (s : I) : Icc.convexComb a b s ∈ Set.Icc a b := by
  rw [← Set.uIcc_of_le h,← Path.range_subpathAux]
  exact Set.mem_range_self _

theorem free_homotopy (hu : IsOpen U) (hv : IsOpen V)
    (h : (A.pull (overlap U V)).Vanishes) {x y : U} (p : Path x x) (q : Path y y)
    (F : C(I × I,X)) (h₀ : ∀ t, F (0,t) = (p t).val) (h₁ : ∀ t, F (1,t) = (q t).val)
    (per : ∀ s, F (s,0) = F (s,1)) (hf : ∀ a, F a ∈ U ∪ V) :
    A.val p = A.val q := by
  let S : Bool → Set (I × I) := fun i => if i then F ⁻¹' U else F ⁻¹' V
  have ho : ∀ i, IsOpen (S i) := by
    rintro (_|_)
    · exact hv.preimage F.continuous
    · exact hu.preimage F.continuous
  have hc : Set.univ ⊆ ⋃ i, S i := by
    intro a _
    rcases hf a with h|h
    · exact Set.mem_iUnion.mpr ⟨true,h⟩
    · exact Set.mem_iUnion.mpr ⟨false,h⟩
  obtain ⟨t,ht,hm,⟨n,hn⟩,hs⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval_prod_self ho hc
  have e := hn n le_rfl
  have hg : (normalize U V A).sumRow t n (row F (t 0)) =
      (normalize U V A).sumRow t n (row F (t n)) := by
    apply A.grid h F
    · rw [ht,e]
      exact ContinuousMap.ext per
    · intro i j
      obtain ⟨b,hb⟩ := hs i j
      have main (x : I × I) :
          (Icc.convexComb (t i) (t (i+1)) x.1,Icc.convexComb (t j) (t (j+1)) x.2) ∈ S b :=
        hb ⟨comb_mem (hm (Nat.le_succ i)) x.1,comb_mem (hm (Nat.le_succ j)) x.2⟩
      cases b
      · exact Or.inr main
      · exact Or.inl main
  have h₀' : row F 0 = pathTrace p := ContinuousMap.ext h₀
  have h₁' : row F 1 = pathTrace q := ContinuousMap.ext h₁
  rw [ht,e,h₀',h₁',sumRow_trace,sumRow_trace,ht,e,Path.subpath_zero_one,
    Path.subpath_zero_one,cast_val,cast_val,normalize,gauge_loop,gauge_loop] at hg
  exact hg

end
end WildKnot.PathBar.Weight
