module

public import WildKnot.Linearity

@[expose] public section
/-!
# Lifting a filling modulo the square of the deck translation

Work in three consecutive degrees of a complex of completed chains. Index sets
can consist only of the simplices retained in a relative quotient. In the
expanded coordinates a finite rational chain is a finitely supported function
on (simplex, lift). The variable q is the monomial of exponent one.

A one-step filling is required only on finite chains for the ordinary
differential. Two differentials agreeing to order two induce the same
maps modulo q². We lift the resulting fillings by a convergent series,
without making the choice of a filling linear or continuous.
-/

open TauCeti Filter Topology
namespace WildKnot.Chains.Lifting
noncomputable section

variable {ι κ ν : Type*} {w : ι → ℝ} {v : κ → ℝ} {u : ν → ℝ}

/-- All terms of this chain have height strictly greater than a. -/
def Above (a : ℝ) (x : Expanded w) : Prop :=
  ∃ b > a, x ∈ filtration w b

variable {a b : ℝ} {x y : Expanded w}

/-- The finiteness condition on the completion makes the strict inequality
uniform over the support, even for real frame weights. -/
theorem above_iff : Above a x ↔ ∀ p, x.val p ≠ 0 → a < w p.1 + (p.2 : ℝ) := by
  constructor
  · rintro ⟨b,hb,hx⟩ p hp
    rw [filtration,NovikovModule.mem_potentialFiltration] at hx
    exact hb.trans_le (le_of_not_gt fun h => hp (hx p (neg_lt_neg h)))
  · intro h
    have hs := NovikovModule.mem_iff.mp x.property (-(a+1))
    by_cases hne : hs.toFinset.Nonempty
    · obtain ⟨p,hp,hm⟩ := hs.toFinset.exists_max_image (potential w) hne
      obtain ⟨hp₁,hp₂⟩ := hs.mem_toFinset.mp hp
      refine ⟨-potential w p,by simpa [potential] using h p hp₁,?_⟩
      rw [filtration,NovikovModule.mem_potentialFiltration,neg_neg]
      intro q hq
      by_contra hn
      exact hq.not_ge (hm q (hs.mem_toFinset.mpr ⟨hn,hp₂.trans hq⟩))
    · refine ⟨a + 1,by linarith,?_⟩
      rw [filtration,NovikovModule.mem_potentialFiltration]
      intro q hq
      by_contra hn
      exact hne ⟨q,hs.mem_toFinset.mpr ⟨hn,hq⟩⟩

theorem Above.mem (hx : Above a x) : x ∈ filtration w a := by
  obtain ⟨_,h,hx⟩ := hx
  exact (energy w).antitone h.le hx

theorem Above.mono (hx : Above a x) (h : b ≤ a) : Above b x := by
  obtain ⟨c,hc,hx⟩ := hx
  exact ⟨c,h.trans_lt hc,hx⟩

theorem Above.sub (hx : Above a x) (hy : Above a y) : Above a (x - y) := by
  obtain ⟨c,hc,hx⟩ := hx
  obtain ⟨d,hd,hy⟩ := hy
  exact ⟨min c d,lt_min hc hd,sub_mem ((energy w).antitone (min_le_left c d) hx)
    ((energy w).antitone (min_le_right c d) hy)⟩

theorem Above.add (hx : Above a x) (hy : Above a y) : Above a (x + y) := by
  obtain ⟨c,hc,hx⟩ := hx
  obtain ⟨d,hd,hy⟩ := hy
  exact ⟨min c d,lt_min hc hd,add_mem ((energy w).antitone (min_le_left c d) hx)
    ((energy w).antitone (min_le_right c d) hy)⟩

theorem Above.act (hx : Above a x) (d : Operator w v 0) : Above a (d.act x) := by
  obtain ⟨c,hc,hx⟩ := hx
  exact ⟨c,hc,by simpa only [add_zero] using d.shift c x hx⟩

/-- Multiplication by q to the nth power. -/
def translate (n : ℤ) : Expanded w →+ Expanded w := scalar w (HahnSeries.single n 1)

@[simp] theorem translate_zero (x : Expanded w) : translate 0 x = x := by
  apply ext_coord
  simp [translate]

theorem translate_add (n m : ℤ) (x : Expanded w) :
    translate n (translate m x) = translate (n + m) x := by
  apply ext_coord
  intro i
  simp only [translate,at_scalar,← mul_assoc,HahnSeries.single_mul_single,one_mul]

theorem translate_act (d : Operator w v 0) (n : ℤ) (x : Expanded w) :
    d.act (translate n x) = translate n (d.act x) := d.commutes _ _

theorem translated_mem (hx : x ∈ filtration w a) (n : ℤ) :
    translate n x ∈ filtration w (a + n) := by
  have h := scalar_shift (HahnSeries.single n 1 : Coeff) a x hx
  rw [HahnSeries.order_single one_ne_zero] at h
  exact h

theorem Above.translate (hx : Above a x) (n : ℤ) :
    Above (a + n) (Lifting.translate n x) := by
  obtain ⟨c,hc,hx⟩ := hx
  exact ⟨_,add_lt_add_left hc _,translated_mem hx n⟩

/-- Inclusion of ordinary finite chains of the lifted complex. -/
abbrev finiteChain (w : ι → ℝ) : ((ι × ℤ) →₀ ℚ) →ₗ[ℚ] Expanded w :=
  NovikovModule.ofFinsupp (potential w)

theorem above_finite_iff (c : (ι × ℤ) →₀ ℚ) :
    Above a (finiteChain w c) ↔ ∀ p ∈ c.support, a < w p.1 + (p.2 : ℝ) := by
  simp only [above_iff,finiteChain,NovikovModule.ofFinsupp_apply_val,Finsupp.mem_support_iff]

/-- Every element of L/q²L has a finite rational representative. -/
theorem finite_mod_square (hx : Above 0 x) :
    ∃ c : (ι × ℤ) →₀ ℚ, Above 0 (finiteChain w c) ∧ Above 2 (x - finiteChain w c) := by
  let c := NovikovModule.trunc (-3) x
  have hc : Above 2 (x - finiteChain w c) :=
    ⟨3,by norm_num,NovikovModule.sub_ofFinsupp_trunc_mem_potentialFiltration _ x⟩
  exact ⟨c,by simpa using hx.sub (hc.mono (show (0 : ℝ) ≤ 2 by norm_num)),hc⟩

/-- On the positive lattice the two boundaries induce the same map modulo q². -/
def Agree (d₀ d : Operator w v 0) : Prop :=
  ∀ x, Above 0 x → Above 2 (d₀.act x - d.act x)

/-- Chain-level q H(L/q²L) = 0. The hypothesis uses the ordinary boundaries
and only finite rational chains on the cover, in any three consecutive degrees. -/
def OneStep (d₀ : Operator w v 0) (b₀ : Operator v u 0) : Prop :=
  ∀ c : (κ × ℤ) →₀ ℚ, Above 0 (finiteChain v c) → Above 2 (b₀.act (finiteChain v c)) →
    ∃ p : (ι × ℤ) →₀ ℚ, Above 0 (finiteChain w p) ∧
      Above 2 (translate 1 (finiteChain v c) - d₀.act (finiteChain w p))

variable {d₀ d : Operator w v 0} {b₀ B : Operator v u 0}

theorem OneStep.lift (hs : OneStep d₀ b₀) (hd : Agree d₀ d) (hb : Agree b₀ B)
    {z : Expanded v} (hz : Above 0 z) (hcycle : B.act z = 0) :
    ∃ p : Expanded w, Above 0 p ∧ Above 2 (translate 1 z - d.act p) := by
  obtain ⟨c,hc,hr⟩ := finite_mod_square hz
  have hcz : Above 2 (b₀.act (finiteChain v c)) := by
    have h := (hb z hz).sub (hr.act b₀)
    simpa only [map_sub,hcycle,sub_zero,sub_sub_cancel] using h
  obtain ⟨p,hp,he⟩ := hs c hc hcz
  refine ⟨finiteChain w p,hp,?_⟩
  have h₁ : Above 2 (translate 1 (z - finiteChain v c)) :=
    (hr.translate 1).mono (by norm_num)
  rw [map_sub] at h₁
  simpa only [sub_add_sub_cancel] using ((h₁.add he).add (hd _ hp))

/-- The cycles in the positive lattice. -/
def Cycles (B : Operator v u 0) := { z : Expanded v // Above 0 z ∧ B.act z = 0 }

theorem OneStep.next (hs : OneStep d₀ b₀) (hd : Agree d₀ d) (hb : Agree b₀ B)
    (sq : ∀ p, B.act (d.act p) = 0) (z : Cycles B) :
    ∃ (p : Expanded w) (r : Cycles B), Above 0 p ∧
      translate 1 z.val - d.act p = translate 2 r.val := by
  obtain ⟨p,hp,he⟩ := hs.lift hd hb z.property.1 z.property.2
  let e := translate 1 z.val - d.act p
  have h₁ : Above 0 (translate (-2) e) := by
    simpa only [Int.cast_neg,Int.cast_ofNat,add_neg_cancel] using he.translate (-2)
  have h₂ : B.act (translate (-2) e) = 0 := by
    simp only [e,translate_act,map_sub,sq,z.property.2,map_zero,sub_zero]
  refine ⟨p,⟨_,h₁,h₂⟩,hp,?_⟩
  change e = translate 2 (translate (-2) e)
  rw [translate_add,add_neg_cancel,translate_zero]

/-- The partial sums of q⁻¹p₀ + p₁ + q p₂ + ⋯ have boundaries converging to z. -/
theorem OneStep.fillPositive (hs : OneStep d₀ b₀) (hd : Agree d₀ d) (hb : Agree b₀ B)
    (sq : ∀ p, B.act (d.act p) = 0) (z : Cycles B) :
    ∃ p : Expanded w, d.act p = z.val := by
  choose p next hp he using hs.next hd hb sq
  let r (n : ℕ) := next^[n] z
  let term (n : ℕ) := translate ((n : ℤ) - 1) (p (r n))
  let err (n : ℕ) := translate n (r n).val
  have step (n : ℕ) : d.act (term n) = err n - err (n+1) := by
    have h := congrArg (translate ((n : ℤ) - 1)) (he (r n))
    rw [map_sub,translate_add,translate_add,sub_add_cancel,
      show (n : ℤ) - 1 + 2 = ((n+1 : ℕ) : ℤ) by omega] at h
    unfold err term
    rw [translate_act,show r (n+1) = next (r n) from Function.iterate_succ_apply' _ _ _]
    rw [← h,sub_sub_cancel]
  have term_mem (n : ℕ) : term n ∈ filtration w (n - 1 : ℝ) := by
    simpa using translated_mem (hp (r n)).mem ((n : ℤ) - 1)
  have err_mem (n : ℕ) : err n ∈ filtration v n := by
    simpa using translated_mem (r n).property.1.mem n
  have conv : Summable term := by
    apply (energy w).summable_of_mem term_mem
    rw [Nat.cofinite_eq_atTop]
    exact tendsto_atTop_add_const_right _ (-1) tendsto_natCast_atTop_atTop
  have decay : Tendsto err atTop (𝓝 0) :=
    (energy v).tendsto_nhds_zero_of_mem err_mem tendsto_natCast_atTop_atTop
  have tel (n : ℕ) : d.act (∑ i ∈ Finset.range n, term i) = z.val - err n := by
    induction n with
    | zero => simp [err,r]
    | succ n ih =>
      rw [Finset.sum_range_succ,map_add,ih,step,sub_add_sub_cancel]
  refine ⟨∑' n, term n,?_⟩
  have lim := d.continuous_act.continuousAt.tendsto.comp conv.hasSum.tendsto_sum_nat
  simp only [Function.comp_def,tel] at lim
  exact tendsto_nhds_unique lim (by simpa using (tendsto_const_nhds (x := z.val)).sub decay)

/-- Every completed cycle can be translated into the positive lattice. -/
theorem OneStep.fill (hs : OneStep d₀ b₀) (hd : Agree d₀ d) (hb : Agree b₀ B)
    (sq : ∀ p, B.act (d.act p) = 0) {z : Expanded v} (hz : B.act z = 0) :
    ∃ p : Expanded w, d.act p = z := by
  obtain ⟨a,ha⟩ := (energy v).exists_mem z
  obtain ⟨n,hn⟩ := exists_nat_gt (-a)
  have h₁ : Above 0 (translate n z) :=
    ⟨_,by rw [Int.cast_natCast]; linarith,translated_mem ha n⟩
  have h₂ : B.act (translate n z) = 0 := by rw [translate_act,hz,map_zero]
  obtain ⟨p,hp⟩ := hs.fillPositive hd hb sq ⟨_,h₁,h₂⟩
  change d.act p = translate n z at hp
  exact ⟨translate (-(n : ℤ)) p,by rw [translate_act,hp,translate_add,neg_add_cancel,translate_zero]⟩

/-- Vanishing in the middle degree of the completed Laurent complex. -/
theorem OneStep.exact (hs : OneStep d₀ b₀) (hd : Agree d₀ d) (hb : Agree b₀ B)
    (sq : ∀ p, B.linear (d.linear p) = 0) : Function.Exact d.linear B.linear := by
  have hsq (p : Expanded w) : B.act (d.act p) = 0 := by
    obtain ⟨p,rfl⟩ := (coordinates w).surjective p
    rw [← Operator.coordinates_linear, ← Operator.coordinates_linear,sq,map_zero]
  intro z
  constructor
  · intro hz
    have h : B.act (coordinates v z) = 0 := by rw [← Operator.coordinates_linear,hz,map_zero]
    obtain ⟨p,hp⟩ := hs.fill hd hb hsq h
    obtain ⟨p,rfl⟩ := (coordinates w).surjective p
    exact ⟨p,(coordinates v).injective (by rw [Operator.coordinates_linear,hp])⟩
  · rintro ⟨p,rfl⟩
    exact sq p

end
end WildKnot.Chains.Lifting
