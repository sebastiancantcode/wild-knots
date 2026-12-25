module

public import WildKnot.Filling
public import TauCeti.RingTheory.NovikovModule.Topology
public import TauCeti.RingTheory.NovikovSeries.LaurentSeries

@[expose] public section

/-!
# Completed Laurent chains on an arbitrary index type

The paper's cutoff is imposed on the minimum weight of the nonzero terms of each
Laurent series. Tau Ceti uses one scalar per generator and the opposite sign for
the filtration. Expanding a simplex into pairs (simplex, exponent) relates the two.
No finiteness of the set of simplices is used.
-/

open TauCeti

namespace WildKnot
noncomputable section

abbrev Coeff := LaurentSeries ℚ

namespace Chains

variable {ι : Type*} (w : ι → ℝ)

/-- The simplices whose nonzero coefficients have weight strictly less than `a`. -/
def low (x : ι → Coeff) (a : ℝ) : Set ι :=
  {i | x i ≠ 0 ∧ w i + ((x i).order : ℝ) < a}

/-- An individual monomial has weight equal to its frame weight plus its exponent. -/
def potential (p : ι × ℤ) : ℝ := -(w p.1 + (p.2 : ℝ))

def expand (x : ι → Coeff) (p : ι × ℤ) : ℚ := (x p.1).coeff p.2

theorem low_of_term {x : ι → Coeff} {i : ι} {n : ℤ} {a : ℝ}
    (hn : (x i).coeff n ≠ 0) (hlt : w i + (n : ℝ) < a) : i ∈ low w x a := by
  refine ⟨fun h => hn (by simp [h]), lt_of_le_of_lt ?_ hlt⟩
  exact add_le_add le_rfl (Int.cast_le.mpr (HahnSeries.order_le_of_coeff_ne_zero hn))

/-- The completed chains form a vector space over the entire Laurent field. -/
def space : Submodule Coeff (ι → Coeff) where
  carrier := {x | ∀ a, (low w x a).Finite}
  zero_mem' := by simp [low]
  add_mem' := by
    intro x y hx hy a
    apply ((hx a).union (hy a)).subset
    rintro i ⟨h,hlt⟩
    have hn := HahnSeries.coeff_order_eq_zero.not.mpr h
    change (x i + y i).coeff ((x + y) i).order ≠ 0 at hn
    rw [HahnSeries.coeff_add] at hn
    by_cases h₁ : (x i).coeff ((x + y) i).order = 0
    · rw [h₁, zero_add] at hn
      exact Or.inr (low_of_term w hn hlt)
    · exact Or.inl (low_of_term w h₁ hlt)
  smul_mem' := by
    intro c x hx a
    apply (hx (a - c.order)).subset
    rintro i ⟨h,hlt⟩
    change c * x i ≠ 0 at h
    obtain ⟨hc,hi⟩ := mul_ne_zero_iff.mp h
    change w i + ((c * x i).order : ℝ) < a at hlt
    rw [HahnSeries.order_mul hc hi, Int.cast_add] at hlt
    exact ⟨hi, by linarith⟩

abbrev Expanded := ↥(NovikovModule ℚ (potential w))

/-- Equivalence of the two support conditions, including irrational frame weights. -/
theorem expand_mem_iff (x : ι → Coeff) :
    expand x ∈ NovikovModule ℚ (potential w) ↔ x ∈ space w := by
  rw [NovikovModule.mem_iff]
  constructor
  · intro h a
    apply ((h (-a)).image Prod.fst).subset
    rintro i ⟨hi,hw⟩
    exact ⟨(i,(x i).order), ⟨HahnSeries.coeff_order_eq_zero.not.mpr hi,
      neg_lt_neg hw⟩, rfl⟩
  · intro h C
    let t (i : ι) := {n : ℤ | (x i).coeff n ≠ 0 ∧ (n : ℝ) < -C - w i}
    have ht (i : ι) : (t i).Finite := by
      apply (NovikovSeries.forall_finite_lt_iff_bddBelow_support (x i).coeff).mpr _ (-C - w i)
      exact ⟨(x i).order, fun _ hn => HahnSeries.order_le_of_coeff_ne_zero hn⟩
    apply ((h (-C)).biUnion (t := fun i => Prod.mk i '' (t i))
      (fun i _ => (ht i).image _)).subset
    rintro ⟨i,n⟩ ⟨hn,hp⟩
    change (x i).coeff n ≠ 0 at hn
    change C < -(w i + (n : ℝ)) at hp
    refine Set.mem_biUnion (low_of_term w hn (by linarith)) ?_
    exact ⟨n, ⟨hn, by linarith⟩, rfl⟩

/-- Assemble one Laurent series from a column of a completed combination. -/
def column (x : Expanded w) (i : ι) : NovikovSeries ℚ ℤ (Int.castAddHom ℝ) where
  coeff n := x.val (i,n)
  finite_lt C := by
    apply ((NovikovModule.mem_iff.mp x.property (-(w i + C))).image Prod.snd).subset
    rintro n ⟨hn,hn'⟩
    exact ⟨(i,n), ⟨hn, neg_lt_neg (add_lt_add_right hn' (w i))⟩, rfl⟩

def collect (x : Expanded w) (i : ι) : Coeff :=
  NovikovSeries.toLaurentSeries (column w x i)

@[simp] theorem expand_collect (x : Expanded w) : expand (collect w x) = x.val := by
  funext p
  rw [expand, collect, NovikovSeries.coeff_toLaurentSeries]
  rfl

/-- Coordinates for arbitrary, possibly infinite, sets of simplices. -/
def coordinates : ↥(space w) ≃+ Expanded w where
  toFun x := ⟨expand x.val, (expand_mem_iff w _).mpr x.property⟩
  invFun x := ⟨collect w x, (expand_mem_iff w _).mp (by rw [expand_collect]; exact x.property)⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    apply HahnSeries.ext
    exact NovikovSeries.coeff_toLaurentSeries _
  right_inv x := Subtype.ext (expand_collect w x)
  map_add' x y := by
    apply Subtype.ext
    funext p
    exact HahnSeries.coeff_add

/-- A weight lower bound, in the sign convention of the paper. -/
def filtration (a : ℝ) : AddSubgroup (Expanded w) :=
  NovikovModule.potentialFiltration ℚ (potential w) (-a)

theorem energy : IsEnergyFiltration (filtration w) where
  antitone _ _ h := NovikovModule.monotone_potentialFiltration (neg_le_neg h)
  exists_mem x := by
    obtain ⟨a,ha⟩ := NovikovModule.exists_mem_potentialFiltration x
    exact ⟨-a, by simpa [filtration] using ha⟩
  hasBasis_nhds_zero := by
    refine NovikovModule.hasBasis_nhds_zero.to_hasBasis ?_ ?_
    · intro c _
      exact ⟨-c, trivial, by simp [filtration]⟩
    · intro c _
      exact ⟨-c, trivial, Set.Subset.rfl⟩

theorem mem_filtration_iff (x : space w) (a : ℝ) :
    coordinates w x ∈ filtration w a ↔
      ∀ i, x.val i ≠ 0 → a ≤ w i + ((x.val i).order : ℝ) := by
  rw [filtration, NovikovModule.mem_potentialFiltration]
  constructor
  · intro h i hi
    by_contra! hlt
    exact (HahnSeries.coeff_order_eq_zero.not.mpr hi)
      (h (i,(x.val i).order) (neg_lt_neg hlt))
  · intro h p hp
    by_contra hn
    have hlow := low_of_term w (x := x.val) (i := p.1) (n := p.2) (a := a)
      hn (neg_lt_neg_iff.mp hp)
    exact hlow.2.not_ge (h _ hlow.1)

end Chains
end
end WildKnot
