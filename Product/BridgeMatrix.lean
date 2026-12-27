module

public import Product.BridgeRead

@[expose] public section
variable {WZ : Type} [NormedAddCommGroup WZ] [NormedSpace ℝ WZ]
set_option linter.unusedSectionVars false

/-!
# The relative slice skeleton

The face matrix, read modulo G, commutes with projection from narrow
singular chains in H. All heights use the minimum of the first
coordinate on the whole simplex. Transport on a repeated face is coherent
because each simplex is narrow in the phase coordinate.
-/

open Set
namespace WildKnot.ProductTrack
noncomputable section
open Standard Singular
open Orbit (shift shift_add shift_val shift_face sum_gens face_of_support
  floorHeight transport cocycle projected_support)

variable {η : ℝ} {n r : ℕ} {L : Data (WZ := WZ) η}

theorem clean_boundary {x : Chain (E WZ) (n+1)} (h : clean L x) :
    clean L (boundary n x) := by
  classical
  intro τ hτ
  rw [Finsupp.mem_support_iff,sum_gens x,map_sum,Finsupp.finsetSum_apply] at hτ
  by_contra hb
  apply hτ
  apply Finset.sum_eq_zero
  intro σ hσ
  rw [map_smul,Finsupp.smul_apply]
  have hz : boundary n (gen σ) τ = 0 := by
    by_contra hn
    obtain ⟨i,rfl⟩ := face_of_support (Finsupp.mem_support_iff.mpr hn)
    exact hb ((h σ hσ).face i)
  rw [hz,smul_zero]

theorem height_face {σ : Simplex (E WZ) (n+1)} (hs : ¬ InGraph L σ) {i}
    (ht : ¬ InGraph L (σ.face i)) : floorHeight σ ≤ floorHeight (σ.face i) := by
  obtain ⟨u,hu,he⟩ := (least ht).1
  exact (least hs).2 ⟨ins i u,(ins_sum i u).trans hu,he⟩

theorem read_boundary_shift {σ : Simplex (E WZ) (n+1)} (hg : Good L σ) (k : ℤ) :
    read L n (boundary n (gen (shift k σ))) =
      Deck.translate k (read L n (boundary n (gen σ))) := by
  simp only [boundary_gen,map_sum,map_smul,read_gen,shift_face]
  exact Finset.sum_congr rfl fun i _ => by rw [atom_shift k (hg.face i)]

/-- The upper simplex has one more vertex than each face. -/
def matrix (L : Data (WZ := WZ) η) (r n : ℕ) :
    Deck.Matrix r (weight r : Index L (n+1) → ℝ) (weight r : Index L n → ℝ) 0 where
  col i := read L n (boundary n (gen i.val))
  bound i p hp := by
    obtain ⟨j,hj⟩ := face_of_support (read_support hp)
    rw [add_zero,height_decode,← hj]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact height_face i.property.2.1 (hj ▸ decode_off p)

theorem act_e (i : Index L (n+1)) (k : ℤ) :
    (matrix L r n).act (Deck.e i k) = read L n (boundary n (gen (shift k i.val))) := by
  rw [Deck.Matrix.act_e,read_boundary_shift i.property.1]
  rfl

theorem act (x : Deck.Chain (Index L (n+1))) :
    (matrix L r n).act x = read L n (boundary n (absolute L (n+1) x)) := by
  have e : (matrix L r n).act =
      (read L n).comp ((boundary n).comp (absolute L (n+1))) := by
    apply Deck.linear_ext
    intro i k
    rw [act_e,LinearMap.comp_apply,LinearMap.comp_apply,abs_e]
  exact DFunLike.congr_fun e x

/-- The relative boundary commutes with projection on every narrow chain. -/
theorem act_read {x : Chain (E WZ) (n+1)} (hx : clean L x) :
    (matrix L r n).act (read L (n+1) x) = read L n (boundary n x) := by
  have h := read_graph (L := L) (boundary_mem (abs_read hx))
  rw [map_sub,map_sub,sub_eq_zero] at h
  exact (act _).trans h.symm

theorem square (x : Deck.Chain (Index L (n+2))) :
    (matrix L r n).act ((matrix L r (n+1)).act x) = 0 := by
  rw [act (r := r) x,act_read (clean_boundary (clean_abs _)),Singular.square,map_zero]

theorem chain (i : Index L (n+2)) :
    (matrix L r n).act ((matrix L r (n+1)).col i) = 0 := by
  rw [← Deck.Matrix.act_base]
  exact square _


theorem absolute_on_cut {a : ℝ} {x : Deck.Chain (Index L n)}
    (hx : ∀ p ∈ x.support, (r : ℝ) * a < Deck.ht r (weight r) p) :
    absolute L n x ∈ (diskChains (WZ := WZ)).onSet n (upper a ∩ L.H) := by
  intro σ hσ u hu
  obtain ⟨p,hp,rfl⟩ := abs_support hσ
  obtain ⟨y,hy,he⟩ := (decode_good p).inside u hu
  refine ⟨y,⟨?_,hy⟩,he⟩
  have ht := hx p hp
  rw [height_decode] at ht
  have hmin := lt_of_mul_lt_mul_left ht (Nat.cast_nonneg _)
  exact hmin.trans_le ((least (decode_off p)).2 ⟨u,hu,congrArg Prod.fst he.symm⟩)

theorem cycle_mod_graph {a : ℝ} {x : Deck.Chain (Index L (n+1))}
    (hx : ∀ p ∈ x.support, (r : ℝ) * a < Deck.ht r (weight r) p)
    (hz : (matrix L r n).act x = 0) :
    boundary n (absolute L (n+1) x) ∈ (diskChains (WZ := WZ)).onSet n (upper a ∩ L.G) := by
  rw [(diskChains (WZ := WZ)).inter]
  refine ⟨(diskChains (WZ := WZ)).mono _ (show upper a ∩ L.H ⊆ upper a from
    fun _ h => h.1) ((diskChains (WZ := WZ)).boundary _ _ _ (absolute_on_cut hx)),?_⟩
  have h := abs_read (clean_boundary (clean_abs x))
  rw [← act (r := r),hz,map_zero,sub_zero] at h
  exact h

theorem high_read {a : ℝ} {x : Chain (E WZ) n}
    (hx : x ∈ (diskChains (WZ := WZ)).onSet n (upper a ∩ L.H)) :
    Deck.High r (weight r) ((r : ℝ) * a) (read L n x) := by
  intro p hp
  obtain ⟨u,hu,he⟩ := (least (decode_off p)).1
  obtain ⟨y,hy,hy'⟩ := hx _ (read_support hp) u hu
  rw [height_decode,← he,Function.comp_apply,← hy']
  exact mul_le_mul_of_nonneg_left (le_of_lt hy.1) (Nat.cast_nonneg _)

def pick (i : Index L n) := ((least i.property.2.1).1).choose

theorem pick_mem (i : Index L n) : pick i ∈ slice n :=
  ((least i.property.2.1).1).choose_spec.1

def angle (i : Index L n) := L.phase (i.val.val (pick i))

def twist (i : Index L (n+1)) (j : Index L n) : ℤ := transport (angle i) (angle j)

theorem incidence {i : Index L (n+1)} {j : Index L n}
    (h : (matrix L r n).down.entry i j ≠ 0)
    (u : Orthant n) (hu : u ∈ slice n) :
    ∃ v ∈ slice (n+1), L.phase (i.val.val v) = L.phase (j.val.val u) := by
  change (Deck.project r (weight r) (read L n (boundary n (gen i.val)))).val j ≠ 0 at h
  obtain ⟨m,hm⟩ := projected_support h
  obtain ⟨k,hk⟩ := face_of_support (read_support hm)
  refine ⟨ins k u,(ins_sum k u).trans hu,?_⟩
  change L.phase ((i.val.face k).val u) = _
  rw [hk,decode,shift_val _ _ hu,L.invariant]

theorem flat : Deck.Flat (matrix L r (n+1)) (matrix L r n) twist twist := by
  intro i h
  refine ⟨transport (angle i) (angle h),fun j hij hjh => ?_⟩
  obtain ⟨v,hv,ev⟩ := incidence hij _ (pick_mem j)
  obtain ⟨w,hw,ew⟩ := incidence hjh _ (pick_mem h)
  obtain ⟨t,ht,et⟩ := incidence hij w hw
  apply cocycle
  · unfold angle
    rw [← ev]
    exact i.property.1.small _ (pick_mem i) _ hv
  · unfold angle
    rw [← ew]
    exact j.property.1.small _ (pick_mem j) _ hw
  · unfold angle
    rw [← ew,← et]
    exact i.property.1.small _ (pick_mem i) _ ht

def skeleton (L : Data (WZ := WZ) η) (r : ℕ) : Deck.Skeleton r where
  I₃ := Index L 4
  I₂ := Index L 3
  I₁ := Index L 2
  I₀ := Index L 1
  w₃ := weight r
  w₂ := weight r
  w₁ := weight r
  w₀ := weight r
  d₃ := matrix L r 3
  d₂ := matrix L r 2
  d₁ := matrix L r 1
  k₃ := twist
  k₂ := twist
  k₁ := twist
  chain₃ := chain
  chain₂ := chain
  flat₃ := flat
  flat₂ := flat

end
end WildKnot.ProductTrack
