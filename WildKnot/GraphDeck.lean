module

public import WildKnot.Incidence

@[expose] public section

/-!
# A controlled homotopy from the identity to positive deck translation

We work on rational chains relative to a graph in the boundary. In degree one
a cut can have nontrivial meridian classes. After lowering the cut, we only
need to bound the difference of a cycle and its positive translate. In
degrees zero and two ordinary controlled acyclicity suffices.

All bounds are in valuation units. As in `Contraction` a mesh unit is 1/32.
-/

namespace WildKnot.Deck
noncomputable section

variable {ι κ J L : Type} {r : ℕ} {w : ι → ℝ} {v : κ → ℝ} {u : J → ℝ} {z : L → ℝ}

/-- The meridian cancellation required on finite rational one-cycles. -/
def GraphCut (d : Matrix r w v 0) (b : Matrix r v u 0) : Prop :=
  ∀ (a : ℝ) (x : Chain κ), b.act x = 0 → (∀ p ∈ x.support, a < ht r v p) →
    ∃ y, d.act y = x - translate 1 x ∧ High r w (a - 3/32) y

/-- Subtracting the positive translate does not lower height. -/
theorem High.difference {a : ℝ} {x : Chain ι} (hx : High r w a x) :
    High r w a (x - Deck.translate 1 x) :=
  hx.sub ((hx.translate 1).weaken (by simp))

/-- The two geometric inputs to the meridian cancellation are a trivial
action of the deck transformation on global homology, and control of
fillings of globally null cycles. -/
theorem graphCut_of_control {d : Matrix r w v 0} {b : Matrix r v u 0}
    (global : ∀ x, b.act x = 0 → ∃ y, d.act y = x - translate 1 x)
    (control : ∀ (a : ℝ) (x : Chain κ), b.act x = 0 → (∀ p ∈ x.support, a < ht r v p) →
      (∃ y, d.act y = x) → ∃ y, d.act y = x ∧ High r w (a - 3/32) y) :
    GraphCut d b := by
  intro a x hcycle hx
  refine control a _ ?_ ?_ (global x hcycle)
  · rw [map_sub,b.equivariant,hcycle,map_zero,sub_self]
  · have he : ∃ t : ℝ, a < t ∧ High r v t x := by
      by_cases h : x.support.Nonempty
      · obtain ⟨p,hp,hm⟩ := x.support.exists_min_image (ht r v) h
        exact ⟨_,hx p hp,hm⟩
      · exact ⟨a+1,by linarith,fun p hp => (h ⟨p,hp⟩).elim⟩
    obtain ⟨t,ht',hh⟩ := he
    exact fun p hp => ht'.trans_le (hh.difference p hp)

def GraphContracts {a b : ℝ} (d : Matrix r w v 0) (g : Matrix r v u 0)
    (H : Matrix r v w a) (K : Matrix r u v b) : Prop :=
  ∀ x, d.act (H.act x) + K.act (g.act x) = x - translate 1 x

theorem graph_contracts_of_basis {a b : ℝ} (d : Matrix r w v 0) (g : Matrix r v u 0)
    (H : Matrix r v w a) (K : Matrix r u v b)
    (he : ∀ i, d.act (H.col i) = e i 0 - translate 1 (e i 0) - K.act (g.col i)) :
    GraphContracts d g H K := by
  have eq : d.act.comp H.act + K.act.comp g.act = LinearMap.id - translate 1 := by
    apply linear_ext
    intro i n
    simp only [LinearMap.add_apply, LinearMap.comp_apply, Matrix.act_e,
      Matrix.equivariant, he, map_sub, sub_add_cancel, translate_e, add_zero,
      LinearMap.id_apply, LinearMap.sub_apply, add_comm n (1 : ℤ)]
  exact fun x => DFunLike.congr_fun eq x

/-- Apply the positive translation difference to the output of a matrix. -/
def Matrix.difference {a : ℝ} (A : Matrix r w v a) : Matrix r w v a where
  col i := A.col i - translate 1 (A.col i)
  bound i := (A.bound i).difference

theorem Matrix.difference_act {a : ℝ} (A : Matrix r w v a) (x : Chain ι) :
    A.difference.act x = A.act x - translate 1 (A.act x) := by
  have eq : A.difference.act = A.act - (translate 1).comp A.act := by
    apply linear_ext
    intro i n
    simp only [Matrix.act_e, LinearMap.sub_apply, LinearMap.comp_apply,
      Matrix.difference, map_sub, ← translate_add, add_comm n (1 : ℤ)]
  exact DFunLike.congr_fun eq x

/-- Start with paths from the graph to the vertices. For each edge, close
it up relative to the graph before taking the translation difference. -/
theorem graph_degree_one {d : Matrix r w v 0} {g : Matrix r v u 0}
    (hg : Cut g (zero r u emptyWeight 0)) (hd : GraphCut d g) :
    ∃ (H : Matrix r v w (-(2/8))) (K : Matrix r u v (-(1/8))),
      GraphContracts d g H K ∧ ∀ x, g.act (K.act x) = x - translate 1 x := by
  obtain ⟨A,hA⟩ := step_zero hg
  have exists_col (i : κ) : ∃ y, d.act y = e i 0 - translate 1 (e i 0) -
      A.difference.act (g.col i) ∧ High r w (v i + -(2/8)) y := by
    have h : High r u (v i) (g.col i) := by simpa using g.bound i
    have h₀ : High r v (v i + -(1/8)) (e i 0) := (high_base i).weaken (by linarith)
    have hb := h₀.sub (A.shift h)
    have hy : g.act (e i 0 - A.act (g.col i)) = 0 := by
      rw [map_sub,Matrix.act_base,hA,sub_self]
    obtain ⟨y,he,hw⟩ := hd (v i - 1/8 - 1/32) _ hy
      (fun p hp => lt_of_lt_of_le (by linarith) (hb p hp))
    refine ⟨y,?_,hw.weaken (by linarith)⟩
    rw [he,A.difference_act,map_sub]
    abel
  choose col eq bound using exists_col
  refine ⟨⟨col,bound⟩,A.difference,graph_contracts_of_basis _ _ _ _ eq,?_⟩
  intro x
  rw [A.difference_act,map_sub,g.equivariant,hA]

/-- A triangle can now be corrected by the fillings of its edges and the
resulting cycle filled by ordinary controlled vanishing in degree two. -/
theorem graph_step_two {d : Matrix r w v 0} {g : Matrix r v u 0} {f : Matrix r u z 0}
    {K : Matrix r u v (-(2/8))} {M : Matrix r z u (-(1/8))}
    (hc : Cut d g) (hsq : ∀ x, f.act (g.act x) = 0) (prev : GraphContracts g f K M) :
    ∃ H : Matrix r v w (-(3/8)), GraphContracts d g H K := by
  have exists_col (i : κ) : ∃ y, d.act y = e i 0 - translate 1 (e i 0) -
      K.act (g.col i) ∧ High r w (v i + -(3/8)) y := by
    have h : High r u (v i) (g.col i) := by simpa using g.bound i
    have h₀ : High r v (v i + -(2/8)) (e i 0) := (high_base i).weaken (by linarith)
    have hb := h₀.difference.sub (K.shift h)
    have hy := prev (g.act (e i 0))
    rw [hsq,map_zero,add_zero,Matrix.act_base] at hy
    have hz : g.act (e i 0 - translate 1 (e i 0) - K.act (g.col i)) = 0 := by
      rw [map_sub,map_sub,g.equivariant,Matrix.act_base,hy,sub_self]
    obtain ⟨y,he,hw⟩ := hc (v i - 2/8 - 1/32) _ hz
      (fun p hp => lt_of_lt_of_le (by linarith) (hb p hp))
    exact ⟨y,he,hw.weaken (by linarith)⟩
  choose col eq bound using exists_col
  exact ⟨⟨col,bound⟩,graph_contracts_of_basis _ _ _ _ eq⟩

namespace Skeleton
variable (D : Skeleton r)

/-- In degree one the hypothesis only asks for a filling after applying
the translation difference. -/
structure GraphCuts : Prop where
  c₀ : Cut D.d₁ (zero r D.w₀ emptyWeight 0)
  c₁ : GraphCut D.d₂ D.d₁
  c₂ : Cut D.d₃ D.d₂

namespace GraphCuts
variable {D} (C : D.GraphCuts)
include C

/-- One choice of homotopy whose middle operator works in both degrees. -/
theorem homotopy :
    ∃ (H : Matrix r D.w₂ D.w₃ (-(3/8))) (K : Matrix r D.w₁ D.w₂ (-(2/8)))
      (M : Matrix r D.w₀ D.w₁ (-(1/8))),
      GraphContracts D.d₃ D.d₂ H K ∧ GraphContracts D.d₂ D.d₁ K M ∧
      ∀ x, D.d₁.act (M.act x) = x - translate 1 x := by
  obtain ⟨K,M,hK,hM⟩ := graph_degree_one C.c₀ C.c₁
  obtain ⟨H,hH⟩ := graph_step_two C.c₂ (square_upstairs _ _ D.chain₂) hK
  exact ⟨H,K,M,hH,hK,hM⟩

theorem partial_contraction :
    ∃ (H : Matrix r D.w₁ D.w₂ (-(2/8))) (K : Matrix r D.w₀ D.w₁ (-(1/8))),
      GraphContracts D.d₂ D.d₁ H K := by
  obtain ⟨H,K,h,_⟩ := graph_degree_one C.c₀ C.c₁
  exact ⟨H,K,h⟩

theorem top_contraction :
    ∃ (H : Matrix r D.w₂ D.w₃ (-(3/8))) (K : Matrix r D.w₁ D.w₂ (-(2/8))),
      GraphContracts D.d₃ D.d₂ H K := by
  obtain ⟨H,K,_,h,_⟩ := C.homotopy
  exact ⟨H,K,h⟩

end GraphCuts
end Skeleton
end
end WildKnot.Deck
