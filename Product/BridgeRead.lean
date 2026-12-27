module

public import Product.BridgeOrbit

@[expose] public section
variable {WZ : Type} [NormedAddCommGroup WZ] [NormedSpace ℝ WZ]
set_option linter.unusedSectionVars false

/-!
# Reading finite singular chains modulo the slice and subdividing

Relative labels retain every narrow simplex outside G with its deck
coordinate. The filling returned by excision can be arbitrary. We subdivide
it and correct its boundary so that it is narrow while the discrepancy
remains in G. The cover for subdivision lives on the subspace H.
-/

open Set
namespace WildKnot.ProductTrack
noncomputable section
open Standard Singular
open Orbit (shift shift_add shift_val shift_face sum_gens face_of_support)

variable {η : ℝ} {n m r : ℕ} {L : Data (WZ := WZ) η}

def absolute (L : Data (WZ := WZ) η) (n : ℕ) : Deck.Chain (Index L n) →ₗ[ℚ] Chain (E WZ) n :=
  Finsupp.linearCombination ℚ fun p => gen (decode p)

def atom (L : Data (WZ := WZ) η) (σ : Simplex (E WZ) n) : Deck.Chain (Index L n) := by
  classical
  exact if h : Good L σ ∧ ¬ InGraph L σ then Finsupp.single (encode h.1 h.2) 1 else 0

def read (L : Data (WZ := WZ) η) (n : ℕ) : Chain (E WZ) n →ₗ[ℚ] Deck.Chain (Index L n) :=
  Finsupp.linearCombination ℚ (atom L)

theorem abs_e (i : Index L n) (k : ℤ) :
    absolute L n (Deck.e i k) = gen (shift k i.val) := by
  simp [absolute, Deck.e, decode]

theorem read_gen (σ : Simplex (E WZ) n) : read L n (gen σ) = atom L σ := by
  simp [read, gen]

theorem atom_good {σ : Simplex (E WZ) n} (hg : Good L σ) (hs : ¬ InGraph L σ) :
    atom L σ = Finsupp.single (encode hg hs) 1 := by simp [atom,hg,hs]

theorem atom_graph {σ : Simplex (E WZ) n} (hs : InGraph L σ) : atom L σ = 0 := by simp [atom,hs]

theorem atom_decode (p : Index L n × ℤ) : atom L (decode p) = Finsupp.single p 1 := by
  rw [atom_good (decode_good p) (decode_off p),encode_decode]

theorem abs_atom {σ : Simplex (E WZ) n} (hg : Good L σ) (hs : ¬ InGraph L σ) :
    absolute L n (atom L σ) = gen σ := by
  rw [atom_good hg hs,absolute,Finsupp.linearCombination_single,decode_encode,one_smul]

theorem read_abs (x : Deck.Chain (Index L n)) : read L n (absolute L n x) = x := by
  have e : (read L n).comp (absolute L n) = LinearMap.id := by
    apply Deck.linear_ext
    intro i k
    rw [LinearMap.comp_apply,abs_e,read_gen]
    exact atom_decode (i,k)
  exact DFunLike.congr_fun e x

theorem atom_shift (k : ℤ) {σ : Simplex (E WZ) n} (hg : Good L σ) :
    atom L (shift k σ) = Deck.translate k (atom L σ) := by
  by_cases hs : InGraph L σ
  · rw [atom_graph hs,atom_graph (graph_shift k hs),map_zero]
  have h (p : Index L n × ℤ) : atom L (shift k (decode p)) = Deck.translate k (atom L (decode p)) := by
    obtain ⟨i,j⟩ := p
    rw [atom_decode]
    change atom L (shift k (shift j i.val)) = Deck.translate k (Deck.e i j)
    rw [← shift_add,Deck.translate_e]
    exact atom_decode (i,k+j)
  simpa only [decode_encode] using h (encode hg hs)

/-- Projection vanishes on chains lying entirely in the slice. -/
theorem read_graph {x : Chain (E WZ) n} (hs : x ∈ onSet n ((diskIncl (WZ := WZ)) '' L.G)) :
    read L n x = 0 := by
  rw [read,Finsupp.linearCombination_apply,Finsupp.sum]
  exact Finset.sum_eq_zero (fun σ h => by rw [atom_graph (hs σ h),smul_zero])

theorem abs_support {x : Deck.Chain (Index L n)} {σ : Simplex (E WZ) n}
    (hs : σ ∈ (absolute L n x).support) : ∃ p ∈ x.support, decode p = σ := by
  classical
  by_contra! h
  rw [Finsupp.mem_support_iff,absolute,Finsupp.linearCombination_apply,Finsupp.sum,
    Finsupp.finsetSum_apply] at hs
  exact hs (Finset.sum_eq_zero fun p hp => by simp [gen,Ne.symm (h p hp)])

theorem read_support {x : Chain (E WZ) n} {p : Index L n × ℤ}
    (hs : p ∈ (read L n x).support) : decode p ∈ x.support := by
  classical
  by_contra h
  rw [Finsupp.mem_support_iff,read,Finsupp.linearCombination_apply,Finsupp.sum,
    Finsupp.finsetSum_apply] at hs
  apply hs
  apply Finset.sum_eq_zero
  intro σ hσ
  by_cases hg : Good L σ ∧ ¬InGraph L σ
  · have hn : encode hg.1 hg.2 ≠ p := by
      intro he
      apply h
      rw [← he,decode_encode]
      exact hσ
    rw [atom_good hg.1 hg.2]
    simp [Ne.symm hn]
  · simp [atom,hg]

def clean (L : Data (WZ := WZ) η) (x : Chain (E WZ) n) : Prop := ∀ σ ∈ x.support, Good L σ

theorem clean_abs (x : Deck.Chain (Index L n)) : clean L (absolute L n x) := by
  intro σ hs
  obtain ⟨p,_,rfl⟩ := abs_support hs
  exact decode_good p

/-- Projection and inclusion differ from the identity only on the slice. -/
theorem abs_read {x : Chain (E WZ) n} (hx : clean L x) :
    x - absolute L n (read L n x) ∈ onSet n ((diskIncl (WZ := WZ)) '' L.G) := by
  rw [sum_gens x,map_sum,map_sum,← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro σ hσ
  rw [map_smul,read_gen,map_smul]
  by_cases hs : InGraph L σ
  · rw [atom_graph hs,map_zero,smul_zero,sub_zero]
    exact Submodule.smul_mem _ _ (gen_mem hs)
  · rw [abs_atom (hx σ hσ) hs,sub_self]
    exact zero_mem _


def Clean (L : Data (WZ := WZ) η) (n : ℕ) : Submodule ℚ (Chain (E WZ) n) where
  carrier := {x | clean L x}
  zero_mem' := by simp [clean]
  add_mem' := by
    classical
    intro x y hx hy σ h
    exact (Finset.mem_union.mp (Finsupp.support_add h)).elim (hx σ) (hy σ)
  smul_mem' := fun _ _ hx σ h => hx σ (Finsupp.support_smul h)

theorem clean_map (F : Chain (E WZ) n →ₗ[ℚ] Chain (E WZ) m)
    (hs : ∀ (A : Set (E WZ)) (x : Chain (E WZ) n), x ∈ onSet n A → F x ∈ onSet m A)
    {x : Chain (E WZ) n} (hx : clean L x) : clean L (F x) := by
  change F x ∈ Clean L m
  rw [sum_gens x,map_sum]
  apply Submodule.sum_mem
  intro σ hσ
  rw [map_smul]
  apply Submodule.smul_mem
  let A := σ.val '' slice n
  have hc : (gen σ) ∈ onSet n A := gen_mem (fun u hu => ⟨u,hu,rfl⟩)
  intro τ hτ
  have ht : τ.Within A := hs _ _ hc τ hτ
  refine ⟨?_,?_,?_⟩
  · intro u hu
    obtain ⟨v,hv,he⟩ := ht u hu
    rw [← he]
    exact (hx σ hσ).inside v hv
  · intro u hu v hv
    obtain ⟨p,hp,he⟩ := ht u hu
    obtain ⟨q,hq,he'⟩ := ht v hv
    rw [← he,← he']
    exact (hx σ hσ).width _ hp _ hq
  · intro u hu v hv
    obtain ⟨p,hp,he⟩ := ht u hu
    obtain ⟨q,hq,he'⟩ := ht v hv
    rw [← he,← he']
    exact (hx σ hσ).small _ hp _ hq

abbrev Domain (L : Data (WZ := WZ) η) := ↥L.H

def embed (L : Data (WZ := WZ) η) : Domain L ↪ (E WZ) :=
  (Function.Embedding.subtype _).trans (diskIncl (WZ := WZ))

theorem embed_isEmbedding (L : Data (WZ := WZ) η) : Topology.IsEmbedding (embed L) :=
  (diskIncl_embedding (WZ := WZ)).comp Topology.IsEmbedding.subtypeVal

def patch (L : Data (WZ := WZ) η) (i : ℝ × Angle) : Set (Domain L) :=
  ((L.phase ∘ embed L) ⁻¹' Metric.ball i.2 (1/6)) ∩
    (Prod.fst ∘ Subtype.val) ⁻¹' Metric.ball i.1 (η/2)

theorem patch_open (L : Data (WZ := WZ) η) (i : ℝ × Angle) : IsOpen (patch L i) :=
  (Metric.isOpen_ball.preimage (continuousOn_iff_continuous_domRestrict.mp L.continuous)).inter
    (Metric.isOpen_ball.preimage continuous_subtypeVal.fst)

theorem good_patch {i : ℝ × Angle} {σ : Simplex (E WZ) n}
    (h : σ.Within (embed L '' patch L i)) : Good L σ := by
  constructor
  · intro u hu
    obtain ⟨p,_,he⟩ := h u hu
    exact ⟨p.val,p.property,he⟩
  · intro u hu v hv
    obtain ⟨p,hp,he⟩ := h u hu
    obtain ⟨q,hq,he'⟩ := h v hv
    rw [← he,← he']
    have h₁ : dist p.val.1 i.1 < η/2 := hp.2
    have h₂ : dist q.val.1 i.1 < η/2 := hq.2
    change p.val.1 - q.val.1 ≤ η
    rw [Real.dist_eq] at h₁ h₂
    linarith [(abs_lt.mp h₁).2,(abs_lt.mp h₂).1]
  · intro u hu v hv
    obtain ⟨p,hp,he⟩ := h u hu
    obtain ⟨q,hq,he'⟩ := h v hv
    rw [← he,← he']
    have h₁ : dist (L.phase (embed L p)) i.2 < 1/6 := hp.1
    have h₂ : dist (L.phase (embed L q)) i.2 < 1/6 := hq.1
    exact lt_of_le_of_lt (dist_triangle_right _ _ i.2) (by linarith)

theorem subdivide_clean {a : ℝ} {x : Chain (E WZ) (n+1)}
    (hx : x ∈ (diskChains (WZ := WZ)).onSet (n+1) (upper a ∩ L.H)) :
    ∃ k : ℕ, clean L ((subdivide (n+1))^[k] x) := by
  have hsub : x ∈ onSet (n+1) (embed L '' ⋃ i, patch L i) := by
    intro σ hσ u hu
    obtain ⟨p,⟨_,hp'⟩,he⟩ := hx σ hσ u hu
    let q : Domain L := ⟨p,hp'⟩
    refine ⟨q,mem_iUnion.mpr ⟨(p.1,L.phase ((diskIncl (WZ := WZ)) p)),?_⟩,he⟩
    exact ⟨Metric.mem_ball_self (by norm_num : (0:ℝ) < 1/6),
      Metric.mem_ball_self (half_pos L.hη)⟩
  obtain ⟨k,hk⟩ := (eventually_small (embed_isEmbedding L) (patch L) (patch_open L) x hsub).exists
  refine ⟨k,fun σ hσ => ?_⟩
  obtain ⟨i,hi⟩ := hk σ hσ
  exact good_patch hi

/-- Correct on the prescribed boundary during subdivision. -/
theorem clean_relative {A T : Set (E WZ)} (k : ℕ) (x : Chain (E WZ) (n+1)) (y : Chain (E WZ) (n+2))
    (hx : x ∈ (diskChains (WZ := WZ)).onSet (n+1) A) (hf : clean L x)
    (hy : y ∈ (diskChains (WZ := WZ)).onSet (n+2) A)
    (hz : x - boundary (n+1) y ∈ (diskChains (WZ := WZ)).onSet (n+1) T)
    (hk : clean L ((subdivide (n+2))^[k] y)) :
    ∃ z : Chain (E WZ) (n+2), z ∈ (diskChains (WZ := WZ)).onSet (n+2) A ∧ clean L z ∧
      x - boundary (n+1) z ∈ (diskChains (WZ := WZ)).onSet (n+1) T := by
  induction k generalizing x y with
  | zero => exact ⟨y,hy,hk,hz⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hk
    have hs := (diskSubdivision (WZ := WZ)).preserves hz
    change subdivide (n+1) (x - boundary (n+1) y) ∈ (diskChains (WZ := WZ)).onSet (n+1) T at hs
    rw [map_sub,← boundary_subdivide] at hs
    obtain ⟨z,hz',hsmall,he⟩ := ih (subdivide _ x) (subdivide _ y)
      ((diskSubdivision (WZ := WZ)).preserves hx) (clean_map _ (fun _ _ h => op_mem (Affine.sd _) h) hf)
      ((diskSubdivision (WZ := WZ)).preserves hy) hs hk
    have hd : boundary n (x - boundary (n+1) y) ∈ (diskChains (WZ := WZ)).onSet n T :=
      (diskChains (WZ := WZ)).boundary _ _ _ hz
    rw [map_sub,Singular.square,sub_zero] at hd
    have hh : clean L (H (n+1) x) := clean_map _ (fun _ _ h => op_mem (Affine.hom _) h) hf
    refine ⟨H _ x + z, add_mem ((diskSubdivision (WZ := WZ)).support _ _ _ hx) hz',
      (Clean L _).add_mem hh hsmall, ?_⟩
    rw [map_add,eq_sub_of_add_eq (homotopy x),
      show x - (x - subdivide (n+1) x - H n (boundary n x) + boundary (n+1) z) =
        H n (boundary n x) + (subdivide (n+1) x - boundary (n+1) z) by abel]
    exact add_mem ((diskSubdivision (WZ := WZ)).support _ _ _ hd) he

end
end WildKnot.ProductTrack
