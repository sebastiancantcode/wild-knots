module

public import WildKnot.SingularSubdivision

@[expose] public section

/-!
# The mesh of barycentric subdivision

Any top-dimensional simplex in the barycentric subdivision of the n-simplex
has a vertex in common to its defining flag. The barycentric coordinate of
that vertex is at least 1/(n+1) throughout the small simplex. At each step
this couples a fraction of at least 1/(n+1) of any remaining unmatched mass.
This proves the mesh estimate without ordering the vertices of every flag.
-/

open Set NNReal

namespace WildKnot.Singular
noncomputable section

variable {m n : ℕ}

def mass (x : Orthant n) := ∑ i, x i

theorem alt_of_mem {x : Affine.C m n} {p : Param (m+1) n}
    (h : p ∈ (Affine.alt m x).support) :
    ∃ i : Fin (m+1), ∃ q ∈ x.support, (Param.faceIn i).comp q = p := by
  classical
  rw [Finsupp.mem_support_iff,Affine.alt_apply, Finsupp.finsetSum_apply] at h
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hp : p ∈ (Affine.push (Param.faceIn i) n x).support :=
    Finsupp.support_smul (Finsupp.mem_support_iff.mpr hi)
  exact ⟨i, Finset.mem_image.mp (Finsupp.mapDomain_support hp)⟩

theorem of_mem_sd {p : Param (n+1) (n+1)} (hp : p ∈ (Affine.sd (n+1)).support) :
    ∃ i : Fin (n+1), ∃ q ∈ (Affine.sd n).support, ((Param.faceIn i).comp q).cone = p := by
  classical
  have h : p ∈ (Finsupp.mapDomain Param.cone (Affine.alt n (Affine.sd n))).support := hp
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
    simp only [Param.cone,Param.comp,Param.faceIn,ins,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,Param.center,Fin.insertNth_apply_succAbove]
    apply add_le_add le_rfl
    apply le_trans _ (hj t)
    apply mul_le_mul_of_nonneg_left _ zero_le
    apply inv_anti₀ (by positivity)
    rw [Nat.cast_succ]
    exact le_add_of_nonneg_right zero_le

/-- The common mass is z. Each of the two remainders has mass at most a. -/
def Couple (u v : Orthant n) (a : ℝ) : Prop :=
  ∃ z x y : Orthant n, u = z + x ∧ v = z + y ∧ mass x = mass y ∧ (mass x : ℝ) ≤ a

namespace Couple
variable {u v : Orthant n} {a : ℝ}

theorem base (hu : mass u = 1) (hv : mass v = 1) : Couple u v 1 :=
  ⟨0,u,v,(zero_add _).symm,(zero_add _).symm,hu.trans hv.symm,by simp [hu]⟩

theorem dist_le (h : Couple u v a) : dist u v ≤ a := by
  obtain ⟨z,x,y,rfl,rfl,he,ha⟩ := h
  rw [dist_pi_le_iff ((mass x).coe_nonneg.trans ha)]
  intro i
  have aux (p : Orthant n) : (p i : ℝ) ≤ mass p :=
    NNReal.coe_le_coe.mpr (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ _))
  rw [NNReal.dist_eq,Pi.add_apply,Pi.add_apply,NNReal.coe_add,NNReal.coe_add,
    add_sub_add_left_eq_sub,abs_le]
  have heb := NNReal.coe_mono he.ge
  constructor <;> linarith [aux x,aux y,(x i).coe_nonneg,(y i).coe_nonneg]

end Couple

def ratio (n : ℕ) : ℝ := 1 - ((n:ℝ)+1)⁻¹

theorem ratio_nonneg (n : ℕ) : 0 ≤ ratio n :=
  sub_nonneg.mpr (inv_le_one_of_one_le₀ (by simp))

theorem ratio_lt (n : ℕ) : ratio n < 1 := by
  unfold ratio
  exact sub_lt_self _ (by positivity)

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
end WildKnot.Singular
