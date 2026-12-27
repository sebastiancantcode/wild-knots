module

public import Product.Space
public import WildKnot.CutComparisonFlat

@[expose] public section
variable {WZ : Type} [NormedAddCommGroup WZ] [NormedSpace ℝ WZ]
set_option linter.unusedSectionVars false

/-!
# Relative simplices of a periodic track complement

The ambient set H is the full lifted complement. Its periodic subset G
is the lift of a time slice. We retain those small simplices of H that
do not lie in G, choosing a representative with minimum height in [0,1).
-/

open Set
namespace WildKnot.ProductTrack
noncomputable section
open Standard Singular

abbrev diskIncl : (E WZ) ↪ (E WZ) := Function.Embedding.refl (E WZ)
theorem diskIncl_embedding : Topology.IsEmbedding (diskIncl (WZ := WZ)) := Topology.IsEmbedding.id
abbrev diskChains := model (diskIncl (WZ := WZ))
def diskSubdivision : (model (diskIncl (WZ := WZ))).Subdivision := subdivision (diskIncl_embedding (WZ := WZ))

namespace Orbit

variable {n r : ℕ}

def move (k : ℤ) (p : (E WZ)) : (E WZ) := (p.1 + (k:ℝ),p.2)

theorem undo (k : ℤ) (p : (E WZ)) : move (-k) (move k p) = p := by
  simp [move]

def shift (k : ℤ) (σ : Simplex (E WZ) n) : Simplex (E WZ) n where
  val u := ((σ.val u).1 + ((∑ i, u i : NNReal):ℝ) * k, (σ.val u).2)
  cont := by
    have hs : Continuous (fun u : Orthant n => ∑ i, u i) :=
      continuous_finsetSum _ (fun i _ => continuous_apply i)
    exact (σ.cont.fst.add ((NNReal.continuous_coe.comp hs).mul (continuous_const (y := (k:ℝ))))).prodMk σ.cont.snd
  hom t u := by
    simp only [σ.hom,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,NNReal.coe_mul,
      Prod.smul_fst,Prod.smul_snd,Prod.smul_mk,smul_eq_mul,mul_add,mul_assoc]

@[simp] theorem shift_zero (σ : Simplex (E WZ) n) : shift 0 σ = σ := by
  ext u <;> simp [shift]

theorem shift_add (k j : ℤ) (σ : Simplex (E WZ) n) :
    shift (k+j) σ = shift k (shift j σ) := by
  apply Simplex.ext
  funext u
  apply Prod.ext
  · simp [shift]
    ring
  · rfl

theorem shift_face (k : ℤ) (σ : Simplex (E WZ) (n+1)) (i : Fin (n+1)) :
    (shift k σ).face i = shift k (σ.face i) := by
  apply Simplex.ext
  funext u
  simp only [Simplex.face,shift,ins_sum]

theorem shift_val (k : ℤ) (σ : Simplex (E WZ) n) {u} (hu : u ∈ slice n) :
    (shift k σ).val u = ((σ.val u).1 + (k : ℝ), (σ.val u).2) := by
  simp only [shift,show ∑ i, u i = 1 from hu, NNReal.coe_one, one_mul]

def floorHeight (σ : Simplex (E WZ) n) := sInf ((Prod.fst ∘ σ.val) '' slice n)

def Short (η : ℝ) (σ : Simplex (E WZ) n) : Prop :=
  ∀ u ∈ slice n, ∀ v ∈ slice n, (σ.val u).1 - (σ.val v).1 ≤ η

theorem sum_gens (x : Chain (E WZ) n) :
    x = ∑ σ ∈ x.support, x σ • gen σ := by
  simpa only [gen,Finsupp.smul_single_one,Finsupp.sum] using x.sum_single.symm

theorem face_of_support {σ : Simplex (E WZ) (n+1)} {τ : Simplex (E WZ) n}
    (h : τ ∈ (boundary n (gen σ)).support) : ∃ i, σ.face i = τ := by
  classical
  by_contra! hh
  rw [Finsupp.mem_support_iff,boundary_gen,Finsupp.finsetSum_apply] at h
  exact h (Finset.sum_eq_zero fun i _ => by simp [gen,Ne.symm (hh i)])

export Cut.Orbit (representative representative_coe transport error_eq_dist cocycle projected_support)

end Orbit
open Orbit (move shift shift_zero shift_val shift_add shift_face
  floorHeight Short)

variable {η : ℝ} {n m r : ℕ}

structure Data (η : ℝ) where
  hη : 0 < η
  H : Set (E WZ)
  G : Set (E WZ)
  stableH : ∀ k, MapsTo (move k) H H
  stableG : ∀ k, MapsTo (move k) G G
  phase : (E WZ) → Angle
  continuous : ContinuousOn phase H
  invariant : ∀ k : ℤ, ∀ x : (E WZ), phase (x.1+k,x.2) = phase x

variable {L : Data (WZ := WZ) η} {σ : Simplex (E WZ) n}

/-- Simplices narrow in height and in the meridional phase. -/
structure Good (L : Data (WZ := WZ) η) (σ : Simplex (E WZ) n) : Prop where
  inside : σ.Within ((diskIncl (WZ := WZ)) '' L.H)
  width : Short η σ
  small : ∀ u ∈ slice n, ∀ v ∈ slice n,
    dist (L.phase (σ.val u)) (L.phase (σ.val v)) < 1/3

theorem Good.face {σ : Simplex (E WZ) (n+1)} (h : Good L σ) (i : Fin (n+1)) :
    Good L (σ.face i) :=
  ⟨h.inside.face i,fun u hu v hv => h.width _ ((ins_sum i u).trans hu) _ ((ins_sum i v).trans hv),
    fun u hu v hv => h.small _ ((ins_sum i u).trans hu) _ ((ins_sum i v).trans hv)⟩

theorem Good.shifted (h : Good L σ) (k : ℤ) : Good L (shift k σ) := by
  constructor
  · intro u hu
    obtain ⟨p,hp,he⟩ := h.inside u hu
    refine ⟨move k p,L.stableH k hp,?_⟩
    rw [shift_val k σ hu,← he]
    rfl
  · intro u hu v hv
    rw [shift_val k σ hu,shift_val k σ hv]
    simpa using h.width u hu v hv
  · intro u hu v hv
    rw [shift_val k σ hu,shift_val k σ hv,L.invariant,L.invariant]
    exact h.small u hu v hv

def InGraph (L : Data (WZ := WZ) η) (σ : Simplex (E WZ) n) := σ.Within ((diskIncl (WZ := WZ)) '' L.G)

theorem graph_shift (k : ℤ) (hs : InGraph L σ) : InGraph L (shift k σ) := by
  intro u hu
  obtain ⟨p,hp,he⟩ := hs u hu
  exact ⟨move k p,L.stableG k hp,by rw [shift_val k σ hu,← he]; rfl⟩

theorem off_shift (k : ℤ) (hs : ¬ InGraph L σ) : ¬ InGraph L (shift k σ) := by
  intro h
  have hh := graph_shift (-k) h
  rw [← shift_add,neg_add_cancel,shift_zero] at hh
  exact hs hh

theorem least {σ : Simplex (E WZ) n} (h : ¬ InGraph L σ) :
    IsLeast ((Prod.fst ∘ σ.val) '' slice n) (floorHeight σ) := by
  apply ((slice_compact n).image (continuous_fst.comp σ.cont)).isLeast_sInf
  by_contra hn
  exact h fun u hu => (hn ⟨_,u,hu,rfl⟩).elim

theorem floorHeight_shift {σ : Simplex (E WZ) n} (k : ℤ) (h : ¬ InGraph L σ) :
    floorHeight (shift k σ) = floorHeight σ + k := by
  apply IsLeast.csInf_eq
  constructor
  · obtain ⟨u,hu,he⟩ := (least h).1
    exact ⟨u,hu,by simp only [Function.comp_apply,shift_val k σ hu]; exact congrArg (· + (k:ℝ)) he⟩
  · rintro _ ⟨u,hu,rfl⟩
    simp only [Function.comp_apply,shift_val k σ hu]
    exact add_le_add_left ((least h).2 ⟨u,hu,rfl⟩) _

/-- The disjoint representatives of all relative singular simplices. -/
def Index (L : Data (WZ := WZ) η) (n : ℕ) :=
  {σ : Simplex (E WZ) n // Good L σ ∧ ¬ InGraph L σ ∧ ⌊floorHeight σ⌋ = 0}

instance : IsEmpty (Index L 0) := by
  refine ⟨fun i => i.property.2.1 ?_⟩
  intro u hu
  simp at hu

def encode (h : Good L σ) (hs : ¬ InGraph L σ) : Index L n × ℤ :=
  (⟨shift (-⌊floorHeight σ⌋) σ, h.shifted _, off_shift _ hs, by
     rw [floorHeight_shift _ hs,Int.floor_add_intCast,add_neg_cancel]⟩, ⌊floorHeight σ⌋)

def decode (p : Index L n × ℤ) := shift p.2 p.1.val

theorem decode_good (p : Index L n × ℤ) : Good L (decode p) := p.1.property.1.shifted _
theorem decode_off (p : Index L n × ℤ) : ¬ InGraph L (decode p) :=
  off_shift _ p.1.property.2.1

theorem decode_encode (h : Good L σ) (hs : ¬ InGraph L σ) :
    decode (encode h hs) = σ := by
  simp [decode,encode,← shift_add]

theorem encode_decode (p : Index L n × ℤ) :
    encode (decode_good p) (decode_off p) = p := by
  obtain ⟨i,k⟩ := p
  have e : ⌊floorHeight (decode (i,k))⌋ = k := by
    unfold decode
    rw [floorHeight_shift _ i.property.2.1,Int.floor_add_intCast,i.property.2.2,zero_add]
  apply Prod.ext
  · apply Subtype.ext
    change shift (-⌊floorHeight (decode (i,k))⌋) (decode (i,k)) = i.val
    rw [e,decode,← shift_add,neg_add_cancel,shift_zero]
  · exact e

def representatives (L : Data (WZ := WZ) η) (n : ℕ) :
    Index L n × ℤ ≃ {σ : Simplex (E WZ) n // Good L σ ∧ ¬ InGraph L σ} where
  toFun p := ⟨decode p,decode_good p,decode_off p⟩
  invFun σ := encode σ.property.1 σ.property.2
  left_inv := encode_decode
  right_inv _ := Subtype.ext (decode_encode _ _)

def weight (r : ℕ) (i : Index L n) : ℝ := r * floorHeight i.val

theorem height_decode (r : ℕ) (p : Index L n × ℤ) :
    Deck.ht r (weight r) p = (r:ℝ) * floorHeight (decode p) := by
  rw [decode,floorHeight_shift _ p.1.property.2.1,mul_add]
  rfl


end
end WildKnot.ProductTrack
