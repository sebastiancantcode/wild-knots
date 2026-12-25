module

public import WildKnot.CutComparisonOrbit

@[expose] public section

/-!
# Finite rational chains in the relative periodic model

Reading a singular chain discards the side simplices and puts every remaining
generator in its unique deck orbit coordinates. The operation is defined on
all finite chains by discarding generators outside the narrow complement
as well. This extension is used only on chains in the narrow complement.
-/

open Set

namespace WildKnot.Cut.Orbit
open Standard Singular
noncomputable section
variable {η : ℝ} {n : ℕ} {L : Lift η}

def absolute (L : Lift η) (n : ℕ) : Deck.Chain (Index L n) →ₗ[ℚ] Chain E n :=
  Finsupp.linearCombination ℚ fun p => gen (decode p)

def atom (L : Lift η) (σ : Simplex E n) : Deck.Chain (Index L n) := by
  classical
  exact if h : Good L σ ∧ ¬ Side σ then Finsupp.single (encode h.1 h.2) 1 else 0

def read (L : Lift η) (n : ℕ) : Chain E n →ₗ[ℚ] Deck.Chain (Index L n) :=
  Finsupp.linearCombination ℚ (atom L)

theorem abs_e (i : Index L n) (k : ℤ) :
    absolute L n (Deck.e i k) = gen (shift k i.val) := by
  simp [absolute, Deck.e, decode]

theorem read_gen (σ : Simplex E n) : read L n (gen σ) = atom L σ := by
  simp [read, gen]

theorem atom_good {σ : Simplex E n} (hg : Good L σ) (hs : ¬ Side σ) :
    atom L σ = Finsupp.single (encode hg hs) 1 := by simp [atom,hg,hs]

theorem atom_side {σ : Simplex E n} (hs : Side σ) : atom L σ = 0 := by simp [atom,hs]

theorem atom_decode (p : Index L n × ℤ) : atom L (decode p) = Finsupp.single p 1 := by
  rw [atom_good (decode_good p) (decode_notSide p),encode_decode]

theorem abs_atom {σ : Simplex E n} (hg : Good L σ) (hs : ¬ Side σ) :
    absolute L n (atom L σ) = gen σ := by
  rw [atom_good hg hs,absolute,Finsupp.linearCombination_single,decode_encode,one_smul]

theorem read_abs (x : Deck.Chain (Index L n)) : read L n (absolute L n x) = x := by
  have e : (read L n).comp (absolute L n) = LinearMap.id := by
    apply Deck.linear_ext
    intro i k
    rw [LinearMap.comp_apply,abs_e,read_gen]
    exact atom_decode (i,k)
  exact DFunLike.congr_fun e x

theorem atom_shift (k : ℤ) {σ : Simplex E n} (hg : Good L σ) :
    atom L (shift k σ) = Deck.translate k (atom L σ) := by
  by_cases hs : Side σ
  · rw [atom_side hs,atom_side (side_shift k hs),map_zero]
  have h (p : Index L n × ℤ) : atom L (shift k (decode p)) = Deck.translate k (atom L (decode p)) := by
    obtain ⟨i,j⟩ := p
    rw [atom_decode]
    change atom L (shift k (shift j i.val)) = Deck.translate k (Deck.e i j)
    rw [← shift_add,Deck.translate_e]
    exact atom_decode (i,k+j)
  simpa only [decode_encode] using h (encode hg hs)

/-- Projection vanishes on chains lying entirely in the side boundary. -/
theorem read_side {x : Chain E n} (hs : x ∈ onSet n (diskIncl '' (Prod.snd ⁻¹' rim))) :
    read L n x = 0 := by
  rw [read,Finsupp.linearCombination_apply,Finsupp.sum]
  exact Finset.sum_eq_zero (fun σ h => by rw [atom_side (hs σ h),smul_zero])

theorem read_side_above {a : ℝ} {x : Chain E n} (hs : x ∈ diskChains.onSet n (side rim a)) :
    read L n x = 0 :=
  read_side (diskChains.mono n inter_subset_right hs)

theorem sum_gens (x : Chain E n) :
    x = ∑ σ ∈ x.support, x σ • gen σ := by
  simpa only [gen,Finsupp.smul_single_one,Finsupp.sum] using x.sum_single.symm

theorem abs_support {x : Deck.Chain (Index L n)} {σ : Simplex E n}
    (hs : σ ∈ (absolute L n x).support) : ∃ p ∈ x.support, decode p = σ := by
  classical
  by_contra! h
  rw [Finsupp.mem_support_iff,absolute,Finsupp.linearCombination_apply,Finsupp.sum,
    Finsupp.finsetSum_apply] at hs
  exact hs (Finset.sum_eq_zero fun p hp => by simp [gen,Ne.symm (h p hp)])

theorem read_support {x : Chain E n} {p : Index L n × ℤ}
    (hs : p ∈ (read L n x).support) : decode p ∈ x.support := by
  classical
  by_contra h
  rw [Finsupp.mem_support_iff,read,Finsupp.linearCombination_apply,Finsupp.sum,
    Finsupp.finsetSum_apply] at hs
  apply hs
  apply Finset.sum_eq_zero
  intro σ hσ
  by_cases hg : Good L σ ∧ ¬Side σ
  · have hn : encode hg.1 hg.2 ≠ p := by
      intro he
      apply h
      rw [← he,decode_encode]
      exact hσ
    rw [atom_good hg.1 hg.2]
    simp [Ne.symm hn]
  · simp [atom,hg]

def clean (L : Lift η) (x : Chain E n) : Prop := ∀ σ ∈ x.support, Good L σ

theorem clean_abs (x : Deck.Chain (Index L n)) : clean L (absolute L n x) := by
  intro σ hs
  obtain ⟨p,_,rfl⟩ := abs_support hs
  exact decode_good p

theorem short_fine {x : Chain E n} (hf : x ∈ diskChains.fine n η) :
    ∀ σ ∈ x.support, Short η σ := by
  classical
  refine AddSubgroup.iSup_induction _ (C := fun y : Chain E n =>
    ∀ σ ∈ y.support, Short η σ) hf ?_ (by simp) ?_
  · intro A y hy σ hσ u hu v hv
    change y ∈ onSet n (diskIncl '' A.val) at hy
    obtain ⟨p,hp,he⟩ := hy σ hσ u hu
    obtain ⟨q,hq,he'⟩ := hy σ hσ v hv
    rw [← he,← he']
    exact A.property p hp q hq
  · intro y z hy hz σ hσ
    exact (Finset.mem_union.mp (Finsupp.support_add hσ)).elim (hy σ) (hz σ)

theorem fine_abs (x : Deck.Chain (Index L n)) :
    absolute L n x ∈ diskChains.fine n η := by
  rw [absolute,Finsupp.linearCombination_apply,Finsupp.sum]
  apply AddSubgroup.sum_mem
  intro p _
  let A : Set Space := diskIncl ⁻¹' (decode p).val '' slice n
  have ha : Narrow η A := by
    rintro y ⟨u,hu,he⟩ z ⟨v,hv,hf⟩
    have e := (decode_good p).width u hu v hv
    rw [he,hf] at e
    exact e
  apply Supported.fine_of_support ha
  apply (onSet n (diskIncl '' A)).smul_mem
  apply gen_mem
  intro u hu
  obtain ⟨y,_,he⟩ := (decode_good p).inside u hu
  exact ⟨y, ⟨u,hu,he.symm⟩, he⟩

/-- Projection and inclusion differ from the identity only on the side. -/
theorem abs_read {x : Chain E n} (hx : clean L x) :
    x - absolute L n (read L n x) ∈ onSet n (diskIncl '' (Prod.snd ⁻¹' rim)) := by
  rw [sum_gens x,map_sum,map_sum,← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro σ hσ
  rw [map_smul,read_gen,map_smul]
  by_cases hs : Side σ
  · rw [atom_side hs,map_zero,smul_zero,sub_zero]
    exact Submodule.smul_mem _ _ (gen_mem hs)
  · rw [abs_atom (hx σ hσ) hs,sub_self]
    exact zero_mem _

end
end WildKnot.Cut.Orbit
