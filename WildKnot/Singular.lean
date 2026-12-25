module

public import WildKnot.CutChains
public import WildKnot.Standard

@[expose] public section

/-!
# Finite augmented singular chains in a real normed space

We use nonnegative barycentric coordinates with the normalization implicit.
A map on the ordinary simplex has a positively homogeneous extension to the
nonnegative orthant. In this model the cone on a simplex σ with vertex p is
the map (t,u) ↦ t • p + σ(u). Supports are tested on the sum-one slice.
The zero-vertex simplex gives the augmentation.
-/

open Set NNReal

namespace WildKnot.Singular
noncomputable section

abbrev Orthant (n : ℕ) := Fin n → ℝ≥0

variable {n : ℕ}

def ins (i : Fin (n+1)) (u : Orthant n) : Orthant (n+1) :=
  Fin.insertNth i 0 u

theorem ins_cont (i : Fin (n+1)) : Continuous (ins i) :=
  Continuous.finInsertNth (A := fun _ => ℝ≥0) i continuous_const continuous_id

theorem ins_smul (i : Fin (n+1)) (u : Orthant n) (t : ℝ≥0) :
    ins i (t • u) = t • ins i u := by
  unfold ins
  rw [Fin.insertNth_eq_iff]
  constructor
  · simp
  · funext k
    simp [Fin.removeNth]

theorem ins_sum (i : Fin (n+1)) (u : Orthant n) :
    ∑ j, ins i u j = ∑ j, u j := by
  rw [ins, Fin.sum_insertNth, zero_add]

theorem ins_zero (u : Orthant n) : ins 0 u = Fin.cons 0 u :=
  Fin.insertNth_zero' 0 u

theorem ins_cons (i : Fin (n+1)) (a : ℝ≥0) (u : Orthant n) :
    ins i.succ (Fin.cons a u) = Fin.cons a (ins i u) :=
  Fin.insertNth_succ_cons i 0 a u

theorem ins_comm (i j : Fin (n+1)) (h : i ≤ j) (u : Orthant n) :
    ins i.castSucc (ins j u) = ins j.succ (ins i u) := by
  induction n with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    rw [Fin.castSucc_zero,ins_zero,ins_zero,ins_cons]
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rw [Fin.castSucc_zero,ins_zero,ins_zero,ins_cons]
    | succ i =>
      cases j using Fin.cases with
      | zero => simp at h
      | succ j =>
        obtain ⟨a,t,rfl⟩ : ∃ (a : ℝ≥0) (t : Orthant n), u = Fin.cons a t :=
          ⟨u 0, Fin.tail u, (Fin.cons_self_tail u).symm⟩
        rw [Fin.castSucc_succ,ins_cons,ins_cons,ins_cons,ins_cons,ih i j (Fin.succ_le_succ_iff.mp h)]

/-- Cancellation along the first row and first column reduces an alternating
double face sum to one of smaller size. -/
theorem cancel {M : Type*} [AddCommGroup M] (f : Fin (n+2) → Fin (n+1) → M)
    (h : ∀ i j, i ≤ j → f i.castSucc j + f j.succ i = 0) :
    ∑ i, ∑ j, f i j = 0 := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_succ]
    simpa using h 0 0 le_rfl
  | succ n ih =>
    have sub : ∑ i : Fin (n+2), ∑ j : Fin (n+1), f i.succ j.succ = 0 := by
      apply ih
      intro i j hij
      simpa [Fin.castSucc_succ] using h i.succ j.succ (Fin.succ_le_succ_iff.mpr hij)
    rw [Fin.sum_univ_succ]
    have row (i : Fin (n+2)) :
        ∑ j, f i.succ j = f i.succ 0 + ∑ j : Fin (n+1), f i.succ j.succ :=
      Fin.sum_univ_succ _
    simp_rw [row]
    rw [Finset.sum_add_distrib, sub, add_zero, ← Finset.sum_add_distrib]
    exact Fintype.sum_eq_zero _ (fun j => by simpa using h 0 j (Fin.zero_le _))

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]

@[ext] structure Simplex (n : ℕ) where
  val : Orthant n → E
  cont : Continuous val
  hom : ∀ t : ℝ≥0, ∀ u, val (t • u) = (t : ℝ) • val u

abbrev Chain (n : ℕ) := Simplex E n →₀ ℚ

variable {E}

namespace Simplex

theorem zero (σ : Simplex E n) : σ.val 0 = 0 := by
  simpa using σ.hom 0 0

def face (σ : Simplex E (n+1)) (i : Fin (n+1)) : Simplex E n where
  val u := σ.val (ins i u)
  cont := σ.cont.comp (ins_cont _)
  hom t u := by rw [ins_smul,σ.hom]

theorem face_comm (σ : Simplex E (n+2)) (i j : Fin (n+1)) (h : i ≤ j) :
    (σ.face i.castSucc).face j = (σ.face j.succ).face i := by
  apply Simplex.ext
  funext u
  exact congrArg σ.val (ins_comm i j h u)

def cone (σ : Simplex E n) (p : E) : Simplex E (n+1) where
  val u := (u 0 : ℝ) • p + σ.val (fun i => u i.succ)
  cont := by
    apply Continuous.add
    · fun_prop
    · exact σ.cont.comp (continuous_pi fun i => continuous_apply i.succ)
  hom t u := by
    have e : (fun i : Fin n => (t • u) i.succ) = t • (fun i : Fin n => u i.succ) := rfl
    rw [e,σ.hom,Pi.smul_apply,smul_eq_mul, NNReal.coe_mul, mul_smul,smul_add]

theorem face_cone_zero (σ : Simplex E n) (p : E) : (σ.cone p).face 0 = σ := by
  apply Simplex.ext
  funext u
  simp [face,cone,ins_zero]

theorem face_cone_succ (σ : Simplex E (n+1)) (i : Fin (n+1)) (p : E) :
    (σ.cone p).face i.succ = (σ.face i).cone p := by
  apply Simplex.ext
  funext u
  obtain ⟨a,t,rfl⟩ : ∃ (a : ℝ≥0) (t : Orthant n), u = Fin.cons a t :=
    ⟨u 0, Fin.tail u, (Fin.cons_self_tail u).symm⟩
  simp [face,cone,ins_cons]

/-- The image of the sum-one slice lies in A. -/
def Within (σ : Simplex E n) (A : Set E) : Prop :=
  ∀ u, (∑ i, u i) = 1 → σ.val u ∈ A

theorem Within.face {σ : Simplex E (n+1)} {A : Set E} (h : σ.Within A) (i : Fin (n+1)) :
    (σ.face i).Within A := fun u hu => h _ ((ins_sum i u).trans hu)

theorem Within.cone {σ : Simplex E n} {A : Set E} (h : σ.Within A)
    (hc : Convex ℝ A) {p : E} (hp : p ∈ A) : (σ.cone p).Within A := by
  intro u hu
  let t : Orthant n := fun i => u i.succ
  let a : ℝ≥0 := ∑ i, t i
  have he : u 0 + a = 1 := (Fin.sum_univ_succ u).symm.trans hu
  change (u 0 : ℝ) • p + σ.val t ∈ A
  by_cases ha : a = 0
  · have h₀ : t = 0 := by
      funext i
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => zero_le)).mp
        (show ∑ i, t i = 0 from ha) i (Finset.mem_univ i)
    rw [ha,add_zero] at he
    simpa [he,h₀,σ.zero]
  · have ha' : ∑ i, (a⁻¹ • t) i = 1 := by
      simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
      exact inv_mul_cancel₀ ha
    have hsum : (u 0 : ℝ) + a = 1 := by exact_mod_cast he
    have hh := hc hp (h _ ha') (u 0).coe_nonneg a.coe_nonneg hsum
    rwa [← σ.hom, smul_inv_smul₀ ha] at hh

end Simplex

def gen (σ : Simplex E n) : Chain E n := Finsupp.single σ 1

def boundary (n : ℕ) : Chain E (n+1) →ₗ[ℚ] Chain E n :=
  Finsupp.linearCombination ℚ fun σ =>
    ∑ i : Fin (n+1), (-1 : ℚ) ^ i.val • gen (σ.face i)

def cone (p : E) (n : ℕ) : Chain E n →ₗ[ℚ] Chain E (n+1) :=
  Finsupp.linearCombination ℚ fun σ => gen (σ.cone p)

theorem boundary_gen (σ : Simplex E (n+1)) :
    boundary n (gen σ) = ∑ i : Fin (n+1), (-1 : ℚ) ^ i.val • gen (σ.face i) := by
  simp [boundary,gen]

theorem cone_gen (σ : Simplex E n) (p : E) : cone p n (gen σ) = gen (σ.cone p) := by
  simp [cone,gen]

theorem square_gen (σ : Simplex E (n+2)) :
    boundary n (boundary (n+1) (gen σ)) = 0 := by
  simp only [boundary_gen,map_sum,map_smul,Finset.smul_sum,smul_smul]
  apply cancel
  intro i j hij
  rw [σ.face_comm i j hij,Fin.val_castSucc,Fin.val_succ,pow_succ]
  rw [show ((-1 : ℚ) ^ j.val * -1) * (-1)^i.val = -((-1)^i.val * (-1)^j.val) by ring]
  rw [neg_smul,add_neg_cancel]

theorem square (x : Chain E (n+2)) :
    boundary n (boundary (n+1) x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
  | single σ q =>
    rw [← Finsupp.smul_single_one,map_smul,map_smul]
    exact (congrArg (q • ·) (square_gen σ)).trans (smul_zero _)

theorem contraction_gen (p : E) (σ : Simplex E (n+1)) :
    boundary (n+1) (cone p (n+1) (gen σ)) + cone p n (boundary n (gen σ)) = gen σ := by
  rw [cone_gen,boundary_gen,Fin.sum_univ_succ,boundary_gen,map_sum]
  simp [Simplex.face_cone_zero,Simplex.face_cone_succ,cone_gen,pow_succ,Finset.sum_neg_distrib]

theorem contraction (p : E) (x : Chain E (n+1)) :
    boundary (n+1) (cone p (n+1) x) + cone p n (boundary n x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add,map_add,map_add,map_add, add_add_add_comm,hx,hy]
  | single σ q =>
    rw [← Finsupp.smul_single_one,map_smul,map_smul,map_smul,map_smul,← smul_add]
    exact congrArg (q • ·) (contraction_gen p σ)

/-- Finite chains supported in a fixed set. -/
def onSet (n : ℕ) (A : Set E) : Submodule ℚ (Chain E n) where
  carrier := {x | ∀ σ ∈ x.support, σ.Within A}
  zero_mem' := by simp
  add_mem' := by
    classical
    intro x y hx hy σ h
    exact (Finset.mem_union.mp (Finsupp.support_add h)).elim (hx σ) (hy σ)
  smul_mem' := by
    intro q x hx σ h
    exact hx σ (Finsupp.support_smul h)

theorem gen_mem {A : Set E} {σ : Simplex E n} (h : σ.Within A) : gen σ ∈ onSet n A := by
  intro τ hτ
  have e : τ = σ := Finset.mem_singleton.mp (Finsupp.support_single_subset hτ)
  exact e.symm ▸ h

theorem gen_induction {A : Set E} {M : Type*} [AddCommGroup M] [Module ℚ M]
    (N : Submodule ℚ M) (F : Chain E n →ₗ[ℚ] M)
    (h : ∀ σ : Simplex E n, σ.Within A → F (gen σ) ∈ N)
    {x : Chain E n} (hx : x ∈ onSet n A) : F x ∈ N := by
  have he : x = ∑ σ ∈ x.support, x σ • gen σ := by
    simpa only [gen,Finsupp.smul_single_one,Finsupp.sum] using x.sum_single.symm
  rw [he,map_sum]
  exact N.sum_mem (fun σ hσ => by rw [map_smul]; exact N.smul_mem _ (h σ (hx σ hσ)))

theorem boundary_mem {A : Set E} {x : Chain E (n+1)} (h : x ∈ onSet (n+1) A) :
    boundary n x ∈ onSet n A := by
  apply gen_induction _ _ _ h
  intro σ hσ
  rw [boundary_gen]
  exact (onSet n A).sum_mem fun i _ => (onSet n A).smul_mem _ (gen_mem (hσ.face i))

theorem cone_mem {A : Set E} {x : Chain E n} (h : x ∈ onSet n A) (hc : Convex ℝ A)
    {p : E} (hp : p ∈ A) : cone p n x ∈ onSet (n+1) A := by
  apply gen_induction _ _ _ h
  intro σ hσ
  rw [cone_gen]
  exact gen_mem (hσ.cone hc hp)

variable {X : Type*}

/-- The ambient chains are in E. Testing supports on the image of each subset
of X allows the model to use a closed disk as a transverse space. -/
def model (e : X ↪ E) : Cut.Supported X where
  C := Chain E
  d n := (boundary n).toAddMonoidHom
  sq _ _ := square _
  onSet n A := (onSet n (e '' A)).toAddSubgroup
  mono _ _ _ h _ hx σ hσ u hu := Set.image_mono h (hx σ hσ u hu)
  inter n A B := by
    rw [Set.image_inter e.injective]
    ext x
    constructor
    · intro h
      exact ⟨fun σ hσ u hu => (h σ hσ u hu).1,fun σ hσ u hu => (h σ hσ u hu).2⟩
    · rintro ⟨ha,hb⟩ σ hσ u hu
      exact ⟨ha σ hσ u hu,hb σ hσ u hu⟩
  boundary _ _ _ h := boundary_mem h

theorem convex_acyclic (e : X ↪ E) {A : Set X} (ha : A.Nonempty)
    (hc : Convex ℝ (e '' A)) (n : ℕ) : (model e).AcyclicAt n A := by
  obtain ⟨p,hp⟩ := ha.image e
  intro x hx hz
  refine ⟨cone p (n+1) x,cone_mem hx hc hp,?_⟩
  change boundary n x = 0 at hz
  have h := contraction p x
  rw [hz,map_zero,add_zero] at h
  exact h

def diskIncl : (ℝ × Standard.Disk) ↪ (ℝ × ℂ) where
  toFun x := (x.1,x.2.val)
  inj' _ _ h := Prod.ext (congrArg (Prod.fst : ℝ × ℂ → ℝ) h) (Subtype.ext (congrArg (Prod.snd : ℝ × ℂ → ℂ) h))

theorem disk_upper (b : ℝ) :
    diskIncl '' Cut.upper b = Set.Ioi b ×ˢ Metric.closedBall (0 : ℂ) 1 := by
  ext ⟨x,z⟩
  constructor
  · rintro ⟨⟨y,w⟩,hw,he⟩
    rw [← he]
    exact ⟨hw,w.property⟩
  · rintro ⟨hx,hz⟩
    exact ⟨(x,⟨z,hz⟩),hx,rfl⟩

/-- Reduced degree zero and every positive degree of the unpunctured region. -/
theorem upper_acyclic (n : ℕ) (b : ℝ) : (model diskIncl).AcyclicAt n (Cut.upper b) := by
  apply convex_acyclic
  · exact ⟨(b+1,Standard.center),show b < b+1 from by linarith⟩
  · rw [disk_upper]
    exact (convex_Ioi b).prod (convex_closedBall _ _)

end
end WildKnot.Singular
