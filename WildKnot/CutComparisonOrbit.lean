module

public import WildKnot.CutComparisonSmall

@[expose] public section

/-!
# Singular simplices in free deck orbits

Choose each lift whose minimum height belongs to [0,1). Narrow singular
simplices in the periodic complement which are not wholly supported on the
side then have explicit orbit coordinates. These coordinates apply even to
degenerate simplices. The augmented degree disappears in the relative pair.
-/

open Set

namespace WildKnot.Cut.Orbit
open Standard Singular
noncomputable section

abbrev E := ℝ × ℂ
abbrev Space := ℝ × Disk
variable {η : ℝ} {n : ℕ}

def move (k : ℤ) (p : Space) : Space := (p.1 + (k:ℝ),p.2)

theorem undo (k : ℤ) (p : Space) : move (-k) (move k p) = p := by
  simp [move]

def Periodic (L : Line Disk η) : Prop :=
  ∀ k p, move k p ∈ range L.curve ↔ p ∈ range L.curve

theorem periodic_ofCircle (f : C(Angle, ℝ)) (z : C(Angle, Disk))
    (he : Topology.IsEmbedding (Lift.base f z)) (hf : ∀ t, |f t| < η) :
    Periodic (Line.ofCircle f z he hf) := by
  intro k p
  change move k p ∈ range (up f z) ↔ p ∈ range (up f z)
  rw [full]
  simp [down,move]

def shift (k : ℤ) (σ : Simplex E n) : Simplex E n where
  val u := ((σ.val u).1 + ((∑ i, u i : NNReal):ℝ) * k, (σ.val u).2)
  cont := by
    have hs : Continuous (fun u : Orthant n => ∑ i, u i) :=
      continuous_finsetSum _ (fun i _ => continuous_apply i)
    exact (σ.cont.fst.add ((NNReal.continuous_coe.comp hs).mul (continuous_const (y := (k:ℝ))))).prodMk σ.cont.snd
  hom t u := by
    simp only [σ.hom,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,NNReal.coe_mul,
      Prod.smul_fst,Prod.smul_snd,Prod.smul_mk,smul_eq_mul,mul_add,mul_assoc]

@[simp] theorem shift_zero (σ : Simplex E n) : shift 0 σ = σ := by
  ext u <;> simp [shift]

theorem shift_add (k j : ℤ) (σ : Simplex E n) :
    shift (k+j) σ = shift k (shift j σ) := by
  apply Simplex.ext
  funext u
  apply Prod.ext
  · simp [shift]
    ring
  · rfl

theorem shift_face (k : ℤ) (σ : Simplex E (n+1)) (i : Fin (n+1)) :
    (shift k σ).face i = shift k (σ.face i) := by
  apply Simplex.ext
  funext u
  simp only [Simplex.face,shift,ins_sum]

theorem shift_val (k : ℤ) (σ : Simplex E n) {u} (hu : u ∈ slice n) :
    (shift k σ).val u = ((σ.val u).1 + (k : ℝ), (σ.val u).2) := by
  simp only [shift,show ∑ i, u i = 1 from hu, NNReal.coe_one, one_mul]

def floorHeight (σ : Simplex E n) := sInf ((Prod.fst ∘ σ.val) '' slice n)

def Side (σ : Simplex E n) := σ.Within (diskIncl '' (Prod.snd ⁻¹' rim))

theorem side_shift {σ : Simplex E n} (k : ℤ) (hs : Side σ) : Side (shift k σ) := by
  intro u hu
  obtain ⟨p,hp,he⟩ := hs u hu
  exact ⟨move k p,hp,by rw [shift_val k σ hu,← he]; rfl⟩

theorem notSide_shift {σ : Simplex E n} (k : ℤ) (hs : ¬Side σ) : ¬Side (shift k σ) := by
  intro h
  have hh := side_shift (-k) h
  rw [← shift_add,neg_add_cancel,shift_zero] at hh
  exact hs hh

theorem least {σ : Simplex E n} (h : ¬Side σ) :
    IsLeast ((Prod.fst ∘ σ.val) '' slice n) (floorHeight σ) := by
  apply ((compact_slice n).image (continuous_fst.comp σ.cont)).isLeast_sInf
  by_contra hn
  exact h fun u hu => (hn ⟨_,u,hu,rfl⟩).elim

theorem floorHeight_shift {σ : Simplex E n} (k : ℤ) (h : ¬Side σ) :
    floorHeight (shift k σ) = floorHeight σ + k := by
  apply IsLeast.csInf_eq
  constructor
  · obtain ⟨u,hu,he⟩ := (least h).1
    exact ⟨u,hu,by simp only [Function.comp_apply,shift_val k σ hu]; exact congrArg (· + (k:ℝ)) he⟩
  · rintro _ ⟨u,hu,rfl⟩
    simp only [Function.comp_apply,shift_val k σ hu]
    exact add_le_add_left ((least h).2 ⟨u,hu,rfl⟩) _

/-- Two open subsets of the ambient solid torus, pulled back to the
cylinder before subdivision. -/
structure OpenPair where
  part : Bool → Set (Angle × Disk)
  isOpen : ∀ i, IsOpen (part i)
  cover : ∀ p, ∃ i, p ∈ part i

def OpenPair.total : OpenPair where
  part _ := univ
  isOpen _ := isOpen_univ
  cover _ := ⟨false,trivial⟩

def OpenPair.lift (U : OpenPair) (i : Bool) := down ⁻¹' U.part i

theorem OpenPair.lift_open (U : OpenPair) (i : Bool) : IsOpen (U.lift i) :=
  (U.isOpen i).preimage (((AddCircle.continuous_mk' _).comp continuous_fst).prodMk continuous_snd)

theorem OpenPair.shifted {U : OpenPair} {i : Bool} {σ : Simplex E n}
    (h : σ.Within (diskIncl '' U.lift i)) (k : ℤ) :
    (shift k σ).Within (diskIncl '' U.lift i) := by
  intro u hu
  obtain ⟨p,hp,he⟩ := h u hu
  refine ⟨move k p,?_,by rw [shift_val _ _ hu,← he]; rfl⟩
  have hs : down (move k p) = down p := by simp [down,move]
  change down (move k p) ∈ U.part i
  rw [hs]
  exact hp

/-- Additional fineness control, used to compare different choices of phase. -/
structure Auxiliary (L : Line Disk η) where
  phase : E → Angle
  continuous : ContinuousOn (phase ∘ diskIncl) (Set.range L.curve)ᶜ
  invariant : ∀ k : ℤ, ∀ x : E, phase (x.1+k,x.2) = phase x

/-- A periodic complement with its auxiliary integral character. The values
of phase away from the complement need not be continuous. -/
structure Lift (η : ℝ) where
  line : Line Disk η
  period : Periodic line
  phase : E → Angle
  continuous : ContinuousOn (phase ∘ diskIncl) (Set.range line.curve)ᶜ
  invariant : ∀ k : ℤ, ∀ x : E, phase (x.1+k,x.2) = phase x
  cover : OpenPair := OpenPair.total
  aux : Auxiliary line := ⟨phase,continuous,invariant⟩

variable {L : Lift η} {σ : Simplex E n}

def rangeOf (L : Lift η) := diskIncl '' (Set.range L.line.curve)ᶜ

def Short (η : ℝ) (σ : Simplex E n) : Prop :=
  ∀ u ∈ slice n, ∀ v ∈ slice n, (σ.val u).1 - (σ.val v).1 ≤ η

structure Good (L : Lift η) (σ : Simplex E n) : Prop where
  inside : σ.Within (rangeOf L)
  width : Short η σ
  small : ∀ u ∈ slice n, ∀ v ∈ slice n, dist (L.phase (σ.val u)) (L.phase (σ.val v)) < 1/3
  fine : ∃ i, σ.Within (diskIncl '' L.cover.lift i)
  other : ∀ u ∈ slice n, ∀ v ∈ slice n, dist (L.aux.phase (σ.val u)) (L.aux.phase (σ.val v)) < 1/3

theorem Good.face {σ : Simplex E (n+1)} (h : Good L σ) (i : Fin (n+1)) :
    Good L (σ.face i) := by
  refine ⟨h.inside.face i,fun u hu v hv => ?_,fun u hu v hv => ?_,?_,fun u hu v hv => ?_⟩
  · exact h.width _ ((ins_sum i u).trans hu) _ ((ins_sum i v).trans hv)
  · exact h.small _ ((ins_sum i u).trans hu) _ ((ins_sum i v).trans hv)
  · obtain ⟨j,hj⟩ := h.fine
    exact ⟨j,hj.face i⟩
  · exact h.other _ ((ins_sum i u).trans hu) _ ((ins_sum i v).trans hv)

theorem Good.shifted (h : Good L σ) (k : ℤ) : Good L (shift k σ) := by
  constructor
  · intro u hu
    obtain ⟨p,hp,he⟩ := h.inside u hu
    refine ⟨move k p, fun ha => hp ((L.period _ _).mp ha), ?_⟩
    rw [shift_val k σ hu,← he]
    rfl
  · intro u hu v hv
    rw [shift_val k σ hu,shift_val k σ hv]
    simpa using h.width u hu v hv
  · intro u hu v hv
    rw [shift_val k σ hu,shift_val k σ hv,L.invariant,L.invariant]
    exact h.small u hu v hv
  · obtain ⟨j,hj⟩ := h.fine
    exact ⟨j,OpenPair.shifted hj k⟩
  · intro u hu v hv
    rw [shift_val k σ hu,shift_val k σ hv,L.aux.invariant,L.aux.invariant]
    exact h.other u hu v hv

/-- The disjoint representatives of all relative singular simplices. -/
def Index (L : Lift η) (n : ℕ) :=
  {σ : Simplex E n // Good L σ ∧ ¬Side σ ∧ ⌊floorHeight σ⌋ = 0}

instance : IsEmpty (Index L 0) := by
  refine ⟨fun i => i.property.2.1 ?_⟩
  intro u hu
  simp at hu

def encode (h : Good L σ) (hs : ¬Side σ) : Index L n × ℤ :=
  (⟨shift (-⌊floorHeight σ⌋) σ, h.shifted _, notSide_shift _ hs, by
     rw [floorHeight_shift _ hs,Int.floor_add_intCast,add_neg_cancel]⟩, ⌊floorHeight σ⌋)

def decode (p : Index L n × ℤ) := shift p.2 p.1.val

theorem decode_good (p : Index L n × ℤ) : Good L (decode p) := p.1.property.1.shifted _
theorem decode_notSide (p : Index L n × ℤ) : ¬Side (decode p) :=
  notSide_shift _ p.1.property.2.1

theorem decode_encode (h : Good L σ) (hs : ¬Side σ) :
    decode (encode h hs) = σ := by
  simp [decode,encode,← shift_add]

theorem encode_decode (p : Index L n × ℤ) :
    encode (decode_good p) (decode_notSide p) = p := by
  obtain ⟨i,k⟩ := p
  have e : ⌊floorHeight (decode (i,k))⌋ = k := by
    unfold decode
    rw [floorHeight_shift _ i.property.2.1,Int.floor_add_intCast,i.property.2.2,zero_add]
  apply Prod.ext
  · apply Subtype.ext
    change shift (-⌊floorHeight (decode (i,k))⌋) (decode (i,k)) = i.val
    rw [e,decode,← shift_add,neg_add_cancel,shift_zero]
  · exact e

def representatives (L : Lift η) (n : ℕ) :
    Index L n × ℤ ≃ {σ : Simplex E n // Good L σ ∧ ¬Side σ} where
  toFun p := ⟨decode p,decode_good p,decode_notSide p⟩
  invFun σ := encode σ.property.1 σ.property.2
  left_inv := encode_decode
  right_inv _ := Subtype.ext (decode_encode _ _)

def weight (r : ℕ) (i : Index L n) : ℝ := r * floorHeight i.val

theorem height_decode (r : ℕ) (p : Index L n × ℤ) :
    Deck.ht r (weight r) p = (r:ℝ) * floorHeight (decode p) := by
  rw [decode,floorHeight_shift _ p.1.property.2.1,mul_add]
  rfl

end
end WildKnot.Cut.Orbit
