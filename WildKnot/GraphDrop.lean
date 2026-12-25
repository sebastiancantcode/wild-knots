module

public import WildKnot.GraphPair

@[expose] public section

/-!
# Quotient by graph simplices in a completed chain group

Projection forgets exactly the graph indices. We check commutation with
a differential on finite columns and use density to extend to the
completion. This permits graph and quotient complexes of arbitrary size.
-/
namespace WildKnot.Chains
open Set
noncomputable section

structure Drop {ι κ : Type} (w : ι → ℝ) (v : κ → ℝ) where
  idx : κ ↪ ι
  wt : ∀ i, w (idx i) = v i

namespace Drop
variable {ι κ μ ν : Type} {w : ι → ℝ} {v : κ → ℝ} {u : μ → ℝ} {z : ν → ℝ}
    (f : Drop w v) (g : Drop u z)

def proj : space w →ₗ[Coeff] space v where
  toFun x := ⟨fun j => x.val (f.idx j),fun a => by
    apply ((x.property a).preimage f.idx.injective.injOn).subset
    intro j h
    exact ⟨h.1,by rw [f.wt];exact h.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem surj : Function.Surjective f.proj := by
  classical
  intro x
  let y (i : ι) := if hi : i ∈ range f.idx then x.val hi.choose else 0
  have on (j : κ) : y (f.idx j) = x.val j := by
    unfold y
    rw [dite_eq_left (mem_range_self j)]
    exact congrArg x.val (f.idx.injective (mem_range_self j).choose_spec)
  have mem : y ∈ space w := by
    intro a
    apply ((x.property a).image f.idx).subset
    rintro i ⟨h,h'⟩
    by_cases e : i ∈ range f.idx
    · obtain ⟨j,rfl⟩ := e
      rw [on] at h
      rw [on,f.wt] at h'
      exact ⟨j,⟨h,h'⟩,rfl⟩
    · exact (h (dite_eq_right e)).elim
  exact ⟨⟨y,mem⟩, Subtype.ext (funext on)⟩

theorem shift (x : space w) (a : ℝ) (h : coordinates w x ∈ filtration w a) :
    coordinates v (f.proj x) ∈ filtration v a := by
  rw [mem_filtration_iff] at *
  intro i hi
  rw [← f.wt i]
  exact h _ hi

theorem proj_unit (i : κ) : f.proj (Deck.unit w (f.idx i)) = Deck.unit v i := by
  classical
  apply Subtype.ext
  funext j
  change (Deck.unit _ _).val (f.idx j) = _
  simp only [Deck.unit_val,EmbeddingLike.apply_eq_iff_eq]

theorem proj_zero {i : ι} (h : i ∉ range f.idx) : f.proj (Deck.unit w i) = 0 := by
  classical
  apply Subtype.ext
  funext j
  change (Deck.unit w i).val (f.idx j) = 0
  rw [Deck.unit_val,ite_eq_right (show f.idx j ≠ i from fun e => h ⟨_,e⟩)]

theorem linear_ext {F G : space w →ₗ[Coeff] space u}
    (hf : ∀ x a, coordinates w x ∈ filtration w a →
      coordinates u (F x) ∈ filtration u a)
    (hg : ∀ x a, coordinates w x ∈ filtration w a →
      coordinates u (G x) ∈ filtration u a)
    (h : ∀ i, F (Deck.unit w i) = G (Deck.unit w i)) : F = G := by
  let T (A : space w →ₗ[Coeff] space u) :=
    (coordinates u).toAddMonoidHom.comp (A.toAddMonoidHom.comp
      (coordinates w).symm.toAddMonoidHom)
  have cont (A : space w →ₗ[Coeff] space u) (ha : ∀ x a, coordinates w x ∈ filtration w a →
      coordinates u (A x) ∈ filtration u a) : Continuous (T A) := by
    have hs : Shifts (filtration w) (filtration u) (T A) 0 := by
      intro a x hx
      rw [add_zero]
      exact ha ((coordinates w).symm x) _ (by rw [AddEquiv.apply_symm_apply]; exact hx)
    exact hs.continuous (energy w) (energy u)
  have eq : T F = T G := by
    apply by_gen (cont _ hf) (cont _ hg)
    rintro ⟨i,k⟩
    rw [Deck.gen_base (r := 1), Deck.project_base]
    change coordinates u (F ((coordinates w).symm (scalar w _ (coordinates w _)))) =
      coordinates u (G ((coordinates w).symm (scalar w _ (coordinates w _))))
    simp only [scalar, AddMonoidHom.coe_mk,ZeroHom.coe_mk,AddEquiv.symm_apply_apply,map_smul,h]
  apply LinearMap.ext
  intro x
  apply (coordinates u).injective
  have he := DFunLike.congr_fun eq (coordinates w x)
  change coordinates u (F ((coordinates w).symm (coordinates w x))) =
      coordinates u (G ((coordinates w).symm (coordinates w x))) at he
  simpa using he

theorem comm (A : Operator w u 0) (B : Operator v z 0)
    (on : ∀ i j, A.entry (f.idx i) (g.idx j) = B.entry i j)
    (off : ∀ i, i ∉ range f.idx → ∀ j, A.entry i (g.idx j) = 0)
    (x : space w) : B.linear (f.proj x) = g.proj (A.linear x) := by
  have eq : B.linear.comp f.proj = g.proj.comp A.linear := by
    apply linear_ext
    · intro y a hy
      rw [LinearMap.comp_apply,Operator.coordinates_linear]
      simpa only [add_zero] using B.shift _ _ (f.shift y a hy)
    · intro y a hy
      apply g.shift
      rw [Operator.coordinates_linear]
      simpa only [add_zero] using A.shift _ _ hy
    · intro i
      rw [LinearMap.comp_apply,LinearMap.comp_apply]
      by_cases hi : i ∈ range f.idx
      · obtain ⟨j,rfl⟩ := hi
        rw [f.proj_unit]
        apply Subtype.ext
        funext l
        change _ = (A.linear _).val (g.idx l)
        rw [Deck.unit,Deck.unit,Operator.column,Operator.column,on]
      · rw [f.proj_zero hi,map_zero]
        apply Subtype.ext
        funext l
        change 0 = (A.linear _).val (g.idx l)
        rw [Deck.unit,Operator.column,off _ hi]
  exact DFunLike.congr_fun eq x

end Drop

end
end WildKnot.Chains
