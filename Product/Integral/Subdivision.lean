module

public import Product.Integral.Chains

@[expose] public section

/-!
# Subdivision of integral singular chains

Integral coefficients for the singular chain model in `WildKnot.Singular`.
The underlying simplices, their affine reparametrizations and the ordinary
simplex equivalence are shared with the rational theory.
-/

namespace WildKnot.Integral
noncomputable section

open Set NNReal Topology Filter
open WildKnot.Singular (Simplex Orthant Param cancel ins ins_comm ins_sum mass
  mass_cont mass_smul ordinary ordinary_face slice within_iff mapSimplex mapSimplex_face
  Couple ratio ratio_nonneg eventually_within)

section

namespace Affine
variable {k m n : ℕ}

abbrev C (m n : ℕ) := Param m n →₀ ℤ

def e (p : Param m n) : C m n := Finsupp.single p 1

def d (n : ℕ) : C m (n+1) →ₗ[ℤ] C m n :=
  Finsupp.linearCombination ℤ fun p =>
    ∑ i : Fin (n+1), (-1 : ℤ) ^ i.val • e (p.face i)

def cone (n : ℕ) : C (m+1) n →ₗ[ℤ] C (m+1) (n+1) :=
  Finsupp.lmapDomain ℤ ℤ Singular.Param.cone

def push (p : Param k m) (n : ℕ) : C m n →ₗ[ℤ] C k n :=
  Finsupp.lmapDomain ℤ ℤ p.comp

theorem d_e (p : Param m (n+1)) :
    d n (e p) = ∑ i : Fin (n+1), (-1 : ℤ) ^ i.val • e (p.face i) := by simp [d,e]

theorem cone_e (p : Param (m+1) n) : cone n (e p) = e p.cone := by
  simp [cone,e]

theorem push_e (p : Param k m) (q : Param m n) : push p n (e q) = e (p.comp q) := by
  simp [push,e]

theorem contraction (x : C (m+1) (n+1)) :
    d (n+1) (cone (n+1) x) + cone n (d n x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,add_add_add_comm,hx,hy]
  | single p q =>
    rw [← Finsupp.smul_single_one,map_smul,map_smul,map_smul,map_smul,← smul_add]
    apply congrArg (q • ·)
    change d _ (cone _ (e p)) + cone _ (d _ (e p)) = e p
    rw [cone_e,d_e,Fin.sum_univ_succ,d_e,map_sum]
    simp [Singular.Param.face_cone_zero,Singular.Param.face_cone_succ,cone_e,pow_succ,Finset.sum_neg_distrib]

theorem d_cone_zero (x : C (m+1) 0) : d 0 (cone 0 x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | single p q =>
    rw [← Finsupp.smul_single_one,map_smul,map_smul]
    apply congrArg (q • ·)
    change d 0 (cone 0 (e p)) = e p
    simp [cone_e,d_e,Singular.Param.face_cone_zero]

theorem d_push (p : Param k m) (x : C m (n+1)) :
    d n (push p _ x) = push p _ (d n x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | single q a =>
    rw [← Finsupp.smul_single_one,map_smul,map_smul,map_smul,map_smul]
    apply congrArg (a • ·)
    change d n (push p _ (e q)) = push p _ (d n (e q))
    rw [push_e,d_e,d_e,map_sum]
    simp only [map_smul,push_e]
    rfl

/-- Alternating sum of the affine inclusions of all the faces. -/
def alt (m : ℕ) : C m n →ₗ[ℤ] C (m+1) n :=
  ∑ i : Fin (m+1), (-1 : ℤ) ^ i.val • push (Singular.Param.faceIn i) n

theorem alt_apply (x : C m n) :
    alt m x = ∑ i : Fin (m+1), (-1 : ℤ) ^ i.val • push (Singular.Param.faceIn i) n x := by
  simp [alt,LinearMap.sum_apply]

theorem alt_sq (x : C m n) : alt (m+1) (alt m x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
  | single p q =>
    rw [← Finsupp.smul_single_one,map_smul,map_smul]
    change q • alt (m+1) (alt m (e p)) = 0
    suffices alt (m+1) (alt m (e p)) = 0 by rw [this,smul_zero]
    rw [alt_apply]
    simp only [alt_apply, map_sum, map_smul, Finset.smul_sum, smul_smul,push_e]
    apply cancel
    intro i j hij
    have he : (Singular.Param.faceIn i.castSucc).comp ((Singular.Param.faceIn j).comp p) =
        (Singular.Param.faceIn j.succ).comp ((Singular.Param.faceIn i).comp p) :=
      Singular.Param.ext (funext fun u => ins_comm i j hij (p.val u))
    rw [he,Fin.val_castSucc,Fin.val_succ,pow_succ]
    rw [show ((-1 : ℤ) ^ j.val * -1) * (-1)^i.val = -((-1)^i.val * (-1)^j.val) by ring]
    rw [neg_smul,add_neg_cancel]

theorem d_alt (x : C m (n+1)) :
    d n (alt m x) = alt m (d n x) := by
  simp only [alt_apply,map_sum,map_smul,d_push]

end Affine

end

section

namespace Affine

def whole (n : ℕ) := e (Singular.Param.identity n)

theorem d_whole (n : ℕ) : d n (whole (n+1)) = alt n (whole n) := by
  simp only [whole,d_e,alt_apply,push_e]
  rfl

/-- Universal barycentric subdivision. -/
def sd : ∀ n : ℕ, C n n
  | 0 => whole 0
  | n+1 => cone n (alt n (sd n))

theorem d_sd (n : ℕ) : d n (sd (n+1)) = alt n (sd n) := by
  induction n with
  | zero => exact d_cone_zero _
  | succ n ih =>
    have h := contraction (alt (n+1) (sd (n+1)))
    rw [d_alt,ih,alt_sq,map_zero,add_zero] at h
    exact h

/-- The homotopy from subdivision to the identity. -/
def hom : ∀ n : ℕ, C n (n+1)
  | 0 => 0
  | n+1 => cone (n+1) (whole (n+1) - sd (n+1) - alt n (hom n))

theorem d_hom (n : ℕ) : d (n+1) (hom (n+1)) + alt n (hom n) =
    whole (n+1) - sd (n+1) := by
  induction n with
  | zero =>
    have h := contraction (whole 1 - sd 1 - alt 0 (hom 0))
    have he : d 0 (whole 1 - sd 1 - alt 0 (hom 0)) = 0 := by
      rw [map_sub,map_sub,d_whole 0,d_sd 0,show sd 0 = whole 0 from rfl,
        sub_self,show hom 0 = 0 from rfl,map_zero,map_zero,sub_zero]
    rw [he,map_zero,add_zero] at h
    exact eq_sub_iff_add_eq.mp h
  | succ n ih =>
    have he : d (n+1) (whole (n+2) - sd (n+2) - alt (n+1) (hom (n+1))) = 0 := by
      rw [map_sub,map_sub,d_whole,d_sd,d_alt,← map_sub,← ih,map_add,alt_sq,add_zero,sub_self]
    have h := contraction (whole (n+2) - sd (n+2) - alt (n+1) (hom (n+1)))
    rw [he,map_zero,add_zero] at h
    exact eq_sub_iff_add_eq.mp h

end Affine

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {m n : ℕ}

def realize (σ : Simplex E m) (n : ℕ) : Affine.C m n →ₗ[ℤ] Chain E n :=
  Finsupp.lmapDomain ℤ ℤ σ.param

theorem realize_e (σ : Simplex E m) (p : Param m n) :
    realize σ _ (Affine.e p) = gen (σ.param p) := by
  simp [realize,Affine.e,gen]

theorem realize_whole (σ : Simplex E n) :
    realize σ n (Affine.whole n) = gen σ := by
  rw [Affine.whole,realize_e]
  rfl

theorem realize_push (σ : Simplex E (m+1)) (i : Fin (m+1)) (x : Affine.C m n) :
    realize σ _ (Affine.push (Singular.Param.faceIn i) _ x) = realize (σ.face i) _ x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | single p q =>
    rw [← Finsupp.smul_single_one,map_smul,map_smul,map_smul]
    apply congrArg (q • ·)
    change realize σ _ (Affine.push (Singular.Param.faceIn i) _ (Affine.e p)) =
      realize (σ.face i) _ (Affine.e p)
    rw [Affine.push_e,realize_e,realize_e]
    rfl

theorem realize_d (σ : Simplex E m) (x : Affine.C m (n+1)) :
    boundary n (realize σ (n+1) x) = realize σ n (Affine.d n x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | single p a =>
    rw [← Finsupp.smul_single_one,map_smul,map_smul,map_smul,map_smul]
    apply congrArg (a • ·)
    change boundary n (realize σ _ (Affine.e p)) = realize σ _ (Affine.d _ (Affine.e p))
    rw [realize_e,boundary_gen,Affine.d_e,map_sum]
    simp only [map_smul,realize_e]
    rfl

theorem realize_mem {σ : Simplex E m} {A : Set E} (h : σ.Within A) (x : Affine.C m n) :
    realize σ n x ∈ onSet n A := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | single p q =>
    rw [← Finsupp.smul_single_one,map_smul]
    apply (onSet _ _).smul_mem
    change realize σ _ (Affine.e p) ∈ _
    rw [realize_e]
    exact gen_mem (h.param _)

def op (p : Affine.C m n) : Chain E m →ₗ[ℤ] Chain E n :=
  Finsupp.linearCombination ℤ fun σ => realize σ n p

theorem op_gen (σ : Simplex E m) (p : Affine.C m n) :
    op p (gen σ) = realize σ n p := by simp [op,gen]

theorem op_mem {A : Set E} (p : Affine.C m n) {x : Chain E m} (hx : x ∈ onSet m A) :
    op p x ∈ onSet n A := by
  apply gen_induction _ _ _ hx
  intro σ hσ
  rw [op_gen]
  exact realize_mem hσ p

theorem op_d (σ : Simplex E (m+1)) (p : Affine.C m n) :
    op p (boundary m (gen σ)) = realize σ n (Affine.alt m p) := by
  simp only [boundary_gen,Affine.alt_apply,map_sum,map_smul,op_gen,realize_push]

def subdivide (n : ℕ) : Chain E n →ₗ[ℤ] Chain E n := op (Affine.sd n)
def H (n : ℕ) : Chain E n →ₗ[ℤ] Chain E (n+1) := op (Affine.hom n)

theorem boundary_subdivide (x : Chain E (n+1)) :
    boundary n (subdivide (n+1) x) = subdivide n (boundary n x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | single σ q =>
    rw [← Finsupp.smul_single_one,map_smul,map_smul,map_smul,map_smul]
    apply congrArg (q • ·)
    change boundary _ (op (Affine.sd (n+1)) (gen σ)) = op (Affine.sd n) (boundary _ (gen σ))
    rw [op_gen,realize_d,Affine.d_sd,op_d]

theorem homotopy (x : Chain E (n+1)) :
    boundary (n+1) (H (n+1) x) + H n (boundary n x) = x - subdivide (n+1) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add,map_add,map_add,map_add, add_add_add_comm,hx,hy,map_add]
    abel
  | single σ q =>
    rw [← Finsupp.smul_single_one,map_smul,map_smul,map_smul,map_smul,← smul_add,
      map_smul,← smul_sub]
    apply congrArg (q • ·)
    change boundary _ (H _ (gen σ)) + H _ (boundary _ (gen σ)) = gen σ - subdivide _ (gen σ)
    unfold H subdivide
    rw [op_gen,op_gen,op_d,realize_d,← map_add,Affine.d_hom,map_sub,realize_whole]

end

section

variable {m n : ℕ}

theorem alt_of_mem {x : Affine.C m n} {p : Param (m+1) n}
    (h : p ∈ (Affine.alt m x).support) :
    ∃ i : Fin (m+1), ∃ q ∈ x.support, (Singular.Param.faceIn i).comp q = p := by
  classical
  rw [Finsupp.mem_support_iff,Affine.alt_apply, Finsupp.finsetSum_apply] at h
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hp : p ∈ (Affine.push (Singular.Param.faceIn i) n x).support :=
    Finsupp.support_smul (Finsupp.mem_support_iff.mpr hi)
  exact ⟨i, Finset.mem_image.mp (Finsupp.mapDomain_support hp)⟩

theorem of_mem_sd {p : Param (n+1) (n+1)} (hp : p ∈ (Affine.sd (n+1)).support) :
    ∃ i : Fin (n+1), ∃ q ∈ (Affine.sd n).support, ((Singular.Param.faceIn i).comp q).cone = p := by
  classical
  have h : p ∈ (Finsupp.mapDomain Singular.Param.cone (Affine.alt n (Affine.sd n))).support := hp
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h)
  obtain ⟨i,q,hq,rfl⟩ := alt_of_mem hr
  exact ⟨i,q,hq,rfl⟩

theorem common {p : Param (n+1) (n+1)} (hp : p ∈ (Affine.sd (n+1)).support) :
    ∃ i : Fin (n+1), ∀ x, mass x * ((n:ℝ≥0)+1)⁻¹ ≤ p.val x i := by
  induction n with
  | zero =>
    refine ⟨0, fun x => ?_⟩
    have e := p.mass x
    simp at e
    simp [mass,e]
  | succ n ih =>
    obtain ⟨i,q,hq,rfl⟩ := of_mem_sd hp
    obtain ⟨j,hj⟩ := ih hq
    refine ⟨i.succAbove j,fun x => ?_⟩
    let t : Orthant (n+1) := fun k => x k.succ
    have he : mass x = x 0 + mass t := Fin.sum_univ_succ x
    rw [he,add_mul]
    simp only [Singular.Param.cone,Singular.Param.comp,Singular.Param.faceIn,ins,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,Singular.Param.center,Fin.insertNth_apply_succAbove]
    apply add_le_add le_rfl
    apply le_trans _ (hj t)
    apply mul_le_mul_of_nonneg_left _ zero_le
    apply inv_anti₀ (by positivity)
    rw [Nat.cast_succ]
    exact le_add_of_nonneg_right zero_le

theorem contract {p : Param (n+1) (n+1)} (hp : p ∈ (Affine.sd (n+1)).support)
    {u v : Orthant (n+1)} {a : ℝ} (h : Couple u v a) :
    Couple (p.val u) (p.val v) (ratio n * a) := by
  obtain ⟨i,hi⟩ := common hp
  obtain ⟨z,x,y,rfl,rfl,he,ha⟩ := h
  let c := mass x * ((n:ℝ≥0)+1)⁻¹
  let g : Orthant (n+1) := Pi.single i c
  have mg : mass g = c := by simp [mass,g,Finset.sum_pi_single']
  have le (t : Orthant (n+1)) (ht : mass t = mass x) : g ≤ p.val t := by
    intro j
    by_cases e : j = i
    · subst j
      simpa [g,c,ht] using hi t
    · simp [g,e]
  have rem (t : Orthant (n+1)) (ht : mass t = mass x) : g + (p.val t - g) = p.val t :=
    funext fun j => add_tsub_cancel_of_le (le t ht j)
  have split (t : Orthant (n+1)) (ht : mass t = mass x) :
      p.val (z+t) = p.val z + g + (p.val t - g) := by
    rw [p.add, add_assoc, rem t ht]
  have hm (t : Orthant (n+1)) (ht : mass t = mass x) :
      (mass (p.val t - g) : ℝ) = ratio n * mass x := by
    have hh : g + (p.val t - g) = p.val t := rem t ht
    have H : mass g + mass (p.val t - g) = mass x := by
      rw [← ht, ← show mass (p.val t) = mass t from p.mass t,← hh]
      simp [mass,Finset.sum_add_distrib]
    rw [mg] at H
    have H' := congrArg NNReal.toReal H
    simp only [c,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_inv,NNReal.coe_natCast,
      NNReal.coe_one] at H'
    unfold ratio
    linarith
  exact ⟨p.val z + g,_,_,split x rfl,split y he.symm,
    NNReal.coe_injective ((hm x rfl).trans (hm y he.symm).symm),
    (hm x rfl).le.trans (mul_le_mul_of_nonneg_left ha (ratio_nonneg _))⟩

end

section

variable {m n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem subdivide_support {x : Chain E n} {τ : Simplex E n}
    (h : τ ∈ (subdivide n x).support) :
    ∃ σ ∈ x.support, ∃ p ∈ (Affine.sd n).support, σ.param p = τ := by
  classical
  rw [subdivide,op,Finsupp.linearCombination_apply] at h
  obtain ⟨σ,hσ,hτ⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum h)
  have h' : τ ∈ (realize σ n (Affine.sd n)).support := Finsupp.support_smul hτ
  rw [realize,Finsupp.lmapDomain_apply] at h'
  exact ⟨σ,hσ,Finset.mem_image.mp (Finsupp.mapDomain_support h')⟩

theorem spread (x : Chain E (n+1)) (k : ℕ) {τ : Simplex E (n+1)}
    (h : τ ∈ ((subdivide (n+1))^[k] x).support) :
    ∃ σ ∈ x.support, ∃ p : Param (n+1) (n+1), σ.param p = τ ∧
      ∀ u v a, Couple u v a → Couple (p.val u) (p.val v) (ratio n ^ k * a) := by
  induction k generalizing τ with
  | zero =>
    refine ⟨τ,h,Singular.Param.identity _,rfl,?_⟩
    intro u v a huv
    simpa [Singular.Param.identity] using huv
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at h
    obtain ⟨σ,hσ,p,hp,rfl⟩ := subdivide_support h
    obtain ⟨ρ,hρ,q,rfl,hq⟩ := ih hσ
    refine ⟨ρ,hρ,q.comp p,rfl,fun u v a huv => ?_⟩
    rw [pow_succ,mul_assoc]
    exact hq _ _ _ (contract hp huv)

theorem mesh (x : Chain E (n+1)) (k : ℕ) {τ : Simplex E (n+1)}
    (h : τ ∈ ((subdivide (n+1))^[k] x).support) :
    ∃ σ ∈ x.support, ∃ p : Param (n+1) (n+1), σ.param p = τ ∧
      ∀ u v, mass u = 1 → mass v = 1 → dist (p.val u) (p.val v) ≤ ratio n ^ k := by
  obtain ⟨σ,hσ,p,rfl,hp⟩ := spread x k h
  refine ⟨σ,hσ,p,rfl,fun u v hu hv => ?_⟩
  simpa using (hp _ _ _ (Singular.Couple.base hu hv)).dist_le

variable {X : Type*} [TopologicalSpace X] {e : X ↪ E} {ι : Type*}

theorem eventually_small (he : IsEmbedding e) (U : ι → Set X) (hu : ∀ i, IsOpen (U i))
    (x : Chain E (n+1)) (hx : x ∈ onSet (n+1) (e '' ⋃ i, U i)) :
    ∀ᶠ k : ℕ in atTop, ∀ τ ∈ ((subdivide (n+1))^[k] x).support,
      ∃ i, τ.Within (e '' U i) := by
  have hs : ∀ᶠ k : ℕ in atTop, ∀ σ ∈ x.support, ∀ p : Param (n+1) (n+1),
      (∀ u v, mass u = 1 → mass v = 1 → dist (p.val u) (p.val v) ≤ ratio n ^ k) →
        ∃ i, (σ.param p).Within (e '' U i) :=
    (eventually_all_finset _).mpr fun σ h => eventually_within he U hu σ (hx σ h)
  filter_upwards [hs] with k hk
  intro τ h
  obtain ⟨σ,hσ,p,rfl,hp⟩ := mesh x k h
  exact hk σ hσ p hp

omit [TopologicalSpace X] in
theorem small_of_members {V W : Set X} {x : Chain E n}
    (h : ∀ σ ∈ x.support, σ.Within (e '' V) ∨ σ.Within (e '' W)) :
    x ∈ (model e).small n V W := by
  have he : x = ∑ σ ∈ x.support, x σ • gen σ := by
    simpa only [gen,Finsupp.smul_single_one,Finsupp.sum] using x.sum_single.symm
  rw [he]
  apply AddSubgroup.sum_mem
  intro σ hσ
  rcases h σ hσ with hV | hW
  · exact AddSubgroup.mem_sup_left ((onSet _ _).smul_mem _ (gen_mem hV))
  · exact AddSubgroup.mem_sup_right ((onSet _ _).smul_mem _ (gen_mem hW))

/-- A genuine subdivision with the smallness property used in the cut lemma. -/
def subdivision (he : IsEmbedding e) : (model e).Subdivision where
  subdivide n := (subdivide n).toAddMonoidHom
  H n := (H n).toAddMonoidHom
  homotopy _ _ := homotopy _
  support _ _ _ hx := op_mem _ hx
  shrink := by
    intro n V W hv hw x hx
    cases n with
    | zero =>
      refine ⟨0,small_of_members ?_⟩
      intro σ _
      left
      intro u hu
      simp at hu
    | succ n =>
      let U (i : Bool) := if i then V else W
      have ho : ∀ i, IsOpen (U i) := by rintro (_ | _); exact hw; exact hv
      have hU : ⋃ i, U i = V ∪ W := by
        ext x
        rw [Set.mem_iUnion]
        constructor
        · rintro ⟨_ | _,h⟩
          · exact Or.inr h
          · exact Or.inl h
        · rintro (h | h)
          · exact ⟨true,h⟩
          · exact ⟨false,h⟩
      rw [← hU] at hx
      obtain ⟨k,hk⟩ := (eventually_small he U ho x hx).exists
      refine ⟨k,small_of_members ?_⟩
      intro τ hτ
      obtain ⟨i,hi⟩ := hk τ hτ
      cases i
      · exact Or.inr hi
      · exact Or.inl hi

end

end
end WildKnot.Integral
