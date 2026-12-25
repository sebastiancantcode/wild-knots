module

public import WildKnot.Local

@[expose] public section

/-!
# Laurent linearity on the completed chains

Use density twice, once on the space of chains and once on the scalars.
In particular there is no exchange of two infinite sums.
-/

open TauCeti HahnSeries

namespace WildKnot.Chains
noncomputable section

variable {ι κ : Type*} {w : ι → ℝ} {v : κ → ℝ}

/-- Read off the Laurent coefficient at an input simplex. -/
def atIndex (w : ι → ℝ) (i : ι) : Expanded w →+ Coeff where
  toFun x := ((coordinates w).symm x).val i
  map_zero' := by simp
  map_add' x y := by simp

@[simp] theorem at_coord (i : ι) (x : space w) : atIndex w i (coordinates w x) = x.val i := by
  simp [atIndex]

theorem ext_coord {x y : Expanded w} (h : ∀ i, atIndex w i x = atIndex w i y) : x = y :=
  (coordinates w).symm.injective (Subtype.ext (funext h))

theorem at_coeff (x : Expanded w) (i : ι) (n : ℤ) :
    (atIndex w i x).coeff n = x.val (i,n) :=
  congrFun (expand_collect w x) (i,n)

theorem weight_iff (x : Expanded w) (a : ℝ) :
    x ∈ filtration w a ↔ ∀ i, atIndex w i x ≠ 0 →
      a ≤ w i + ((atIndex w i x).order : ℝ) := by
  obtain ⟨x,rfl⟩ := (coordinates w).surjective x
  simp only [mem_filtration_iff,at_coord]

def scalar (w : ι → ℝ) (c : Coeff) : Expanded w →+ Expanded w where
  toFun x := coordinates w (c • (coordinates w).symm x)
  map_zero' := by simp
  map_add' _ _ := by simp [smul_add]

@[simp] theorem at_scalar (i : ι) (c : Coeff) (x : Expanded w) :
    atIndex w i (scalar w c x) = c * atIndex w i x := by
  change atIndex w i (coordinates w _) = _
  rw [at_coord]
  rfl

theorem scalar_shift (c : Coeff) :
    Shifts (filtration w) (filtration w) (scalar w c) c.order := by
  intro a x hx
  rw [weight_iff] at hx ⊢
  intro i hi
  rw [at_scalar] at hi ⊢
  obtain ⟨hc,he⟩ := mul_ne_zero_iff.mp hi
  rw [order_mul hc he, Int.cast_add]
  linarith [hx i he]

theorem scalar_cont (w : ι → ℝ) (c : Coeff) : Continuous (scalar w c) :=
  (scalar_shift c).continuous (energy w) (energy w)

def unitWeight (_ : Unit) : ℝ := 0

def vary (x : Expanded w) : Expanded unitWeight →+ Expanded w where
  toFun a := scalar w (atIndex unitWeight () a) x
  map_zero' := by apply ext_coord; simp
  map_add' a b := by apply ext_coord; simp [add_mul]

theorem vary_cont (x : Expanded w) : Continuous (vary x) := by
  obtain ⟨a,ha⟩ := (energy w).exists_mem x
  have hs : Shifts (filtration unitWeight) (filtration w) (vary x) a := by
    intro b y hy
    by_cases he : atIndex unitWeight () y = 0
    · have hz : y = 0 := ext_coord (fun i => by cases i; simpa using he)
      rw [hz,map_zero]
      exact zero_mem _
    have hb := (weight_iff y b).mp hy () he
    simp [unitWeight] at hb
    exact (energy w).antitone (show b+a ≤ a + (atIndex unitWeight () y).order by linarith)
      (scalar_shift _ a x ha)
  exact hs.continuous (energy _) (energy _)

theorem unit_surj : Function.Surjective (atIndex unitWeight ()) := by
  intro c
  have h : (fun _ : Unit => c) ∈ space unitWeight := fun _ => Set.toFinite _
  exact ⟨coordinates _ ⟨_,h⟩, at_coord _ _⟩

theorem by_gen {f g : Expanded w →+ Expanded v} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ i, f (gen w i) = g (gen w i)) : f = g := by
  let F : Expanded w →ₗ[ℚ] Expanded v := { f with map_smul' := map_rat_smul f }
  let G : Expanded w →ₗ[ℚ] Expanded v := { g with map_smul' := map_rat_smul g }
  have e : F = G := NovikovModule.lhom_ext hf hg h
  exact congrArg LinearMap.toAddMonoidHom e

theorem at_gen [DecidableEq ι] (i j : ι) (n : ℤ) :
    atIndex w j (gen w (i,n)) = if j = i then single n 1 else 0 := by
  apply HahnSeries.ext
  funext m
  rw [at_coeff]
  by_cases he : j = i
  · subst j
    simp [gen, Pi.single_apply, coeff_single]
  · simp [gen, he]

theorem mul_gen (i : ι) (m n : ℤ) :
    scalar w (single m 1) (gen w (i,n)) = gen w (i,m+n) := by
  classical
  apply ext_coord
  intro j
  simp only [at_scalar,at_gen]
  split <;> simp

variable {a : ℝ} (A : Operator w v a)

theorem Operator.on_gen (i : ι) (n : ℤ) (j : κ) :
    atIndex v j (A.act (gen w (i,n))) = single n 1 * A.entry i j := by
  apply HahnSeries.ext
  funext m
  rw [at_coeff]
  simp only [gen, Operator.act, NovikovModule.kernelMap_ofFinsupp_single_val, Operator.matrix]

theorem Operator.vary_gen (i : ι) (n : ℤ) :
    A.act.toAddMonoidHom.comp (vary (gen w (i,n))) = vary (A.act (gen w (i,n))) := by
  apply by_gen (A.continuous_act.comp (vary_cont _)) (vary_cont _)
  rintro ⟨⟨⟩,m⟩
  change A.act (scalar w (atIndex unitWeight () (gen unitWeight ((),m))) _) =
    scalar v (atIndex unitWeight () (gen unitWeight ((),m))) _
  rw [at_gen, ite_eq_left rfl, mul_gen]
  apply ext_coord
  intro j
  rw [at_scalar, A.on_gen, A.on_gen, ← mul_assoc, single_mul_single, one_mul]

theorem Operator.commutes (c : Coeff) (x : Expanded w) :
    A.act (scalar w c x) = scalar v c (A.act x) := by
  have h : A.act.toAddMonoidHom.comp (scalar w c) = (scalar v c).comp A.act.toAddMonoidHom := by
    apply by_gen
    · exact A.continuous_act.comp (scalar_cont w c)
    · exact (scalar_cont v c).comp A.continuous_act
    rintro ⟨i,n⟩
    obtain ⟨y,rfl⟩ := unit_surj c
    exact DFunLike.congr_fun (A.vary_gen i n) y
  exact DFunLike.congr_fun h x

/-- The completed operator on the original Laurent-series spaces. -/
def Operator.linear : space w →ₗ[Coeff] space v where
  toFun x := (coordinates v).symm (A.act (coordinates w x))
  map_add' _ _ := by simp
  map_smul' c x := by
    apply (coordinates v).injective
    have h := A.commutes c (coordinates w x)
    simpa [scalar] using h

@[simp] theorem Operator.coordinates_linear (x : space w) :
    coordinates v (A.linear x) = A.act (coordinates w x) :=
  (coordinates v).apply_symm_apply _

/-- The resulting Laurent-linear map has the original columns. -/
theorem Operator.column (i : ι) (j : κ) :
    (A.linear ((coordinates w).symm (gen w (i,0)))).val j = A.entry i j := by
  change atIndex v j (A.act (coordinates w ((coordinates w).symm (gen w (i,0))))) = _
  rw [AddEquiv.apply_symm_apply, A.on_gen, single_zero_one, one_mul]

/-- Controlled filling in the unexpanded Laurent chains. -/
theorem FillingData.laurent (D : FillingData) (z : space D.v) (a : ℝ)
    (hz : (D.b.twist D.l).linear z = 0)
    (ha : ∀ i, z.val i ≠ 0 → a ≤ D.v i + ((z.val i).order : ℝ)) :
    ∃ p : space D.w, (D.d.twist D.k).linear p = z ∧
      ∀ i, p.val i ≠ 0 → a - 3/8 ≤ D.w i + ((p.val i).order : ℝ) := by
  have h : D.nextMap (coordinates D.v z) = 0 := by
    rw [FillingData.nextMap, ← Operator.coordinates_linear, hz, map_zero]
  obtain ⟨p,hp,hw⟩ := D.fill h ((mem_filtration_iff D.v z a).mpr ha)
  obtain ⟨x,rfl⟩ := (coordinates D.w).surjective p
  refine ⟨x, (coordinates D.v).injective ?_, (mem_filtration_iff _ _ _).mp hw⟩
  rw [Operator.coordinates_linear]
  exact hp

end
end WildKnot.Chains
