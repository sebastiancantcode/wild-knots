module

public import WildKnot.SingularSmall

@[expose] public section

/-!
# Ordinary singular simplices and homogeneous coordinates

Restriction to the sum-one slice is a bijection respecting faces. In particular,
there are neither extra generators from changing an extension nor a regularity
assumption on singular maps. This also defines the pushforward along an arbitrary
continuous map of the ambient spaces.
-/

open Set Topology Filter NNReal

namespace WildKnot.Singular
noncomputable section

variable {n : ℕ} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem mass_cont : Continuous (mass (n := n)) :=
  continuous_finsetSum _ (fun i _ => continuous_apply i)

theorem mass_smul (t : ℝ≥0) (u : Orthant n) : mass (t • u) = t * mass u := by
  simp [mass,Finset.mul_sum]

theorem mass_zero {u : Orthant n} (h : mass u = 0) : u = 0 := by
  funext i
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => zero_le)).mp
    (show ∑ i, u i = 0 from h) i (Finset.mem_univ i)

def normalize (u : Orthant n) (h : mass u ≠ 0) : slice n :=
  ⟨(mass u)⁻¹ • u, show mass _ = 1 by rw [mass_smul,inv_mul_cancel₀ h]⟩

def extend (f : C(↥(slice n), E)) (u : Orthant n) : E :=
  if h : mass u ≠ 0 then (mass u : ℝ) • f (normalize u h) else 0

theorem extend_nonzero (f : C(↥(slice n), E)) (u : Orthant n) (h : mass u ≠ 0) :
    extend f u = (mass u : ℝ) • f (normalize u h) := by
  simp [extend,h]

theorem extend_cont (f : C(↥(slice n), E)) : Continuous (extend f) := by
  have hc := NNReal.continuous_coe.comp (mass_cont (n := n))
  apply continuous_iff_continuousAt.mpr
  intro u
  by_cases h : mass u = 0
  · let : CompactSpace (slice n) := isCompact_iff_compactSpace.mp (slice_compact n)
    obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
    rw [ContinuousAt,show extend f u = 0 by simp [extend,h]]
    apply squeeze_zero_norm (a := fun x => (mass x : ℝ) * B)
    · intro x
      by_cases hx : mass x = 0
      · simp [extend,hx]
      rw [extend_nonzero _ _ hx, norm_smul,Real.norm_of_nonneg (mass x).coe_nonneg]
      exact mul_le_mul_of_nonneg_left (hB _ (mem_univ _)) (mass x).coe_nonneg
    · simpa [Function.comp_def,h] using (hc.mul continuous_const).tendsto u (f := fun x => (mass x : ℝ) * B)
  · let U := {x : Orthant n | mass x ≠ 0}
    have ho : IsOpen U := isOpen_ne_fun mass_cont continuous_const
    apply ContinuousOn.continuousAt _ (ho.mem_nhds h)
    rw [continuousOn_iff_continuous_domRestrict]
    have hr : Continuous (fun x : U => normalize x.val x.property) :=
      Continuous.subtype_mk (((mass_cont.comp continuous_subtypeVal).inv₀
        (fun x : U => x.property)).smul continuous_subtypeVal) _
    have e : U.domRestrict (extend f) =
        fun x : U => (mass x.val : ℝ) • f (normalize x.val x.property) :=
      funext fun x => extend_nonzero _ _ x.property
    rw [e]
    exact (hc.comp continuous_subtypeVal).smul (f.continuous.comp hr)

theorem extend_hom (f : C(↥(slice n), E)) (t : ℝ≥0) (u : Orthant n) :
    extend f (t • u) = (t : ℝ) • extend f u := by
  by_cases ht : t = 0
  · simp [ht,extend,mass]
  by_cases hu : mass u = 0
  · simp [extend,mass_smul,hu]
  have h : mass (t • u) ≠ 0 := by rw [mass_smul]; exact mul_ne_zero ht hu
  have e : normalize (t • u) h = normalize u hu := by
    apply Subtype.ext
    change (mass (t • u))⁻¹ • t • u = (mass u)⁻¹ • u
    rw [mass_smul,mul_inv_rev,mul_smul,inv_smul_smul₀ ht]
  rw [extend_nonzero _ _ hu,extend_nonzero _ _ h,e,mass_smul,NNReal.coe_mul,mul_smul]

def restrict (σ : Simplex E n) : C(↥(slice n), E) :=
  ⟨fun u => σ.val u,σ.cont.comp continuous_subtypeVal⟩

def ordinary : Simplex E n ≃ C(↥(slice n), E) where
  toFun := restrict
  invFun f := ⟨extend f,extend_cont f,extend_hom f⟩
  left_inv σ := by
    apply Simplex.ext
    funext u
    change extend (restrict σ) u = σ.val u
    by_cases h : mass u = 0
    · rw [mass_zero h,σ.zero]
      simp [extend,mass]
    rw [extend_nonzero _ _ h]
    change (mass u : ℝ) • σ.val ((mass u)⁻¹ • u) = σ.val u
    rw [← σ.hom, smul_inv_smul₀ h]
  right_inv f := by
    ext u
    change extend f u.val = f u
    have h : mass u.val = 1 := u.property
    have hn : mass u.val ≠ 0 := h ▸ one_ne_zero
    have he : normalize u.val hn = u := by
      apply Subtype.ext
      change (mass u.val)⁻¹ • u.val = u.val
      rw [h,inv_one,one_smul]
    rw [extend_nonzero _ _ hn,he,h,NNReal.coe_one,one_smul]

def faceMap (i : Fin (n+1)) : C(↥(slice n), ↥(slice (n+1))) where
  toFun u := ⟨ins i u.val, (ins_sum i u.val).trans u.property⟩
  continuous_toFun := Continuous.subtype_mk ((ins_cont i).comp continuous_subtypeVal) _

theorem ordinary_face (σ : Simplex E (n+1)) (i : Fin (n+1)) :
    ordinary (σ.face i) = (ordinary σ).comp (faceMap i) := rfl

theorem within_iff (σ : Simplex E n) (A : Set E) :
    σ.Within A ↔ Set.range (ordinary σ) ⊆ A :=
  ⟨by rintro h _ ⟨u,rfl⟩;exact h _ u.property,
    fun h u hu => h (Set.mem_range_self (f := ordinary σ) ⟨u,hu⟩)⟩

def mapSimplex (f : C(E, F)) (σ : Simplex E n) : Simplex F n :=
  ordinary.symm (f.comp (ordinary σ))

theorem mapSimplex_face (f : C(E, F)) (σ : Simplex E (n+1)) (i : Fin (n+1)) :
    mapSimplex f (σ.face i) = (mapSimplex f σ).face i := by
  apply ordinary.injective
  rw [ordinary_face,mapSimplex,mapSimplex,Equiv.apply_symm_apply,Equiv.apply_symm_apply,
    ordinary_face]
  rfl

def push (f : C(E, F)) (n : ℕ) : Chain E n →ₗ[ℚ] Chain F n :=
  Finsupp.lmapDomain ℚ ℚ (mapSimplex f)

theorem push_gen (f : C(E, F)) (σ : Simplex E n) : push f n (gen σ) = gen (mapSimplex f σ) := by
  simp [push,gen]

theorem push_boundary (f : C(E, F)) (x : Chain E (n+1)) :
    boundary n (push f (n+1) x) = push f n (boundary n x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | single σ q =>
    rw [← Finsupp.smul_single_one,map_smul,map_smul,map_smul,map_smul]
    apply congrArg (q • ·)
    change boundary _ (push f _ (gen σ)) = push f _ (boundary _ (gen σ))
    simp only [push_gen,boundary_gen,map_sum,map_smul,mapSimplex_face]

theorem push_mem (f : C(E, F)) {A : Set E} {B : Set F} (hf : MapsTo f A B)
    {x : Chain E n} (hx : x ∈ onSet n A) : push f n x ∈ onSet n B := by
  apply gen_induction _ _ _ hx
  intro σ hσ
  rw [push_gen]
  apply gen_mem
  rw [within_iff,mapSimplex,Equiv.apply_symm_apply]
  rintro _ ⟨u,rfl⟩
  exact hf (hσ _ u.property)

end
end WildKnot.Singular
