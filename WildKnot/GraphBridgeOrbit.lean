module

public import WildKnot.CutComparisonFlat

@[expose] public section

/-!
# Relative orbit representatives for a graph in a placed neighborhood

Here the discarded simplices lie in an arbitrary periodic subspace G of H,
and the only allowed simplices lie in H minus the lifted line. The auxiliary
phase is assumed continuous only on that complement. This allows the phase
of the actual knot to be used without extending it to the whole cylinder.
-/

open Set
namespace WildKnot.Cut.GraphBridge
noncomputable section
open Standard Singular
open Orbit (E Space move shift shift_zero shift_val shift_add shift_face
  floorHeight Short Periodic)

variable {η : ℝ} {n m r : ℕ}

structure Data (η : ℝ) where
  line : Line Disk η
  period : Periodic line
  H : Set Space
  G : Set Space
  stableH : ∀ k, MapsTo (move k) H H
  stableG : ∀ k, MapsTo (move k) G G
  phase : E → Angle
  continuous : ContinuousOn (phase ∘ diskIncl) (H \ range line.curve)
  invariant : ∀ k : ℤ, ∀ x : E, phase (x.1+k,x.2) = phase x

variable {L : Data η} {σ : Simplex E n}

/-- Simplices narrow in height and in the meridional phase. -/
structure Good (L : Data η) (σ : Simplex E n) : Prop where
  inside : σ.Within (diskIncl '' (L.H \ range L.line.curve))
  width : Short η σ
  small : ∀ u ∈ slice n, ∀ v ∈ slice n,
    dist (L.phase (σ.val u)) (L.phase (σ.val v)) < 1/3

theorem Good.face {σ : Simplex E (n+1)} (h : Good L σ) (i : Fin (n+1)) :
    Good L (σ.face i) :=
  ⟨h.inside.face i,fun u hu v hv => h.width _ ((ins_sum i u).trans hu) _ ((ins_sum i v).trans hv),
    fun u hu v hv => h.small _ ((ins_sum i u).trans hu) _ ((ins_sum i v).trans hv)⟩

theorem Good.shifted (h : Good L σ) (k : ℤ) : Good L (shift k σ) := by
  constructor
  · intro u hu
    obtain ⟨p,⟨hp,hn⟩,he⟩ := h.inside u hu
    refine ⟨move k p,⟨L.stableH k hp,fun ha => hn ((L.period _ _).mp ha)⟩,?_⟩
    rw [shift_val k σ hu,← he]
    rfl
  · intro u hu v hv
    rw [shift_val k σ hu,shift_val k σ hv]
    simpa using h.width u hu v hv
  · intro u hu v hv
    rw [shift_val k σ hu,shift_val k σ hv,L.invariant,L.invariant]
    exact h.small u hu v hv

def InGraph (L : Data η) (σ : Simplex E n) := σ.Within (diskIncl '' L.G)

theorem graph_shift (k : ℤ) (hs : InGraph L σ) : InGraph L (shift k σ) := by
  intro u hu
  obtain ⟨p,hp,he⟩ := hs u hu
  exact ⟨move k p,L.stableG k hp,by rw [shift_val k σ hu,← he]; rfl⟩

theorem off_shift (k : ℤ) (hs : ¬ InGraph L σ) : ¬ InGraph L (shift k σ) := by
  intro h
  have hh := graph_shift (-k) h
  rw [← shift_add,neg_add_cancel,shift_zero] at hh
  exact hs hh

theorem least {σ : Simplex E n} (h : ¬ InGraph L σ) :
    IsLeast ((Prod.fst ∘ σ.val) '' slice n) (floorHeight σ) := by
  apply ((compact_slice n).image (continuous_fst.comp σ.cont)).isLeast_sInf
  by_contra hn
  exact h fun u hu => (hn ⟨_,u,hu,rfl⟩).elim

theorem floorHeight_shift {σ : Simplex E n} (k : ℤ) (h : ¬ InGraph L σ) :
    floorHeight (shift k σ) = floorHeight σ + k := by
  apply IsLeast.csInf_eq
  constructor
  · obtain ⟨u,hu,he⟩ := (least h).1
    exact ⟨u,hu,by simp only [Function.comp_apply,shift_val k σ hu]; exact congrArg (· + (k:ℝ)) he⟩
  · rintro _ ⟨u,hu,rfl⟩
    simp only [Function.comp_apply,shift_val k σ hu]
    exact add_le_add_left ((least h).2 ⟨u,hu,rfl⟩) _

/-- The disjoint representatives of all relative singular simplices. -/
def Index (L : Data η) (n : ℕ) :=
  {σ : Simplex E n // Good L σ ∧ ¬ InGraph L σ ∧ ⌊floorHeight σ⌋ = 0}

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

def representatives (L : Data η) (n : ℕ) :
    Index L n × ℤ ≃ {σ : Simplex E n // Good L σ ∧ ¬ InGraph L σ} where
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
end WildKnot.Cut.GraphBridge
