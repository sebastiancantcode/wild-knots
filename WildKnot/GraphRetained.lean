module

public import WildKnot.GraphBridge
public import WildKnot.GraphForget

@[expose] public section

/-!
# Retained simplices of the absolute graph model

A simplex survives when it still belongs to the lifted complement and
the two phases agree pointwise on it. The same holds for every face,
including after normalization. The comparison below works before taking
the quotient by graph chains, so all simplices of the graph survive as
soon as the two models agree there.
-/

namespace WildKnot.Cut.GraphBridge
open Standard Singular Set
open Orbit (E shift shift_val shift_add shift_zero transport projected_support face_of_support)
noncomputable section

variable {η : ℝ} {n r : ℕ} {L M : Data η}

/-- Compare entries by projecting each individual face. This includes
degenerate faces, repeated normalized labels and all deck coefficients. -/
def projected (r : ℕ) (j : Index L n) : Chain E n →+ Coeff where
  toFun x := (Deck.project r (weight r) (read L n x)).val j
  map_zero' := by simp
  map_add' _ _ := by simp

theorem projected_gen (hG : L.G = M.G) {j : Index L n} {k : Index M n} (he : j.val = k.val)
    {σ : Simplex E n} (hl : Good L σ) (hm : Good M σ) :
    projected r j (gen σ) = projected r k (gen σ) := by
  classical
  change (Deck.project r (weight r) (read L n _)).val j =
    (Deck.project r (weight r) (read M n _)).val k
  rw [read_gen,read_gen]
  have hg : InGraph L σ ↔ InGraph M σ := by unfold InGraph; rw [hG]
  by_cases hs : InGraph L σ
  · rw [atom_graph hs,atom_graph (hg.mp hs),map_zero,map_zero]; rfl
  have ht := mt hg.mpr hs
  rw [atom_good hl hs,atom_good hm ht]
  change (Deck.project r (weight r) (Deck.e (encode hl hs).1 (encode hl hs).2)).val j =
    (Deck.project r (weight r) (Deck.e (encode hm ht).1 (encode hm ht).2)).val k
  have h : j = (encode hl hs).1 ↔ k = (encode hm ht).1 := by
    erw [Subtype.ext_iff,Subtype.ext_iff,he]
    rfl
  rw [Deck.project_e,Deck.project_e,Submodule.coe_smul,Submodule.coe_smul,Pi.smul_apply,
    Pi.smul_apply,Deck.unit_val,Deck.unit_val,if_congr h rfl rfl]
  rfl

theorem common_entry (hG : L.G = M.G) {i : Index L (n+1)} {k : Index M (n+1)}
    {j : Index L n} {l : Index M n} (hi : i.val = k.val) (hj : j.val = l.val) :
    (matrix L r n).down.entry i j = (matrix M r n).down.entry k l := by
  change projected r j (boundary n (gen i.val)) = projected r l (boundary n (gen k.val))
  rw [← hi,boundary_gen,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hg := k.property.1
  rw [← hi] at hg
  rw [map_rat_smul,map_rat_smul,projected_gen hG hj (i.property.1.face a) (hg.face a)]

theorem common_twisted (hG : L.G = M.G) {i : Index L (n+1)} {k : Index M (n+1)}
    {j : Index L n} {l : Index M n} (hi : i.val = k.val) (hj : j.val = l.val)
    (hai : angle i = angle k) (haj : angle j = angle l) :
    ((matrix L r n).down.twist twist).entry i j =
      ((matrix M r n).down.twist twist).entry k l := by
  change (matrix L r n).down.entry i j * t ^ transport (angle i) (angle j) =
    (matrix M r n).down.entry k l * t ^ transport (angle k) (angle l)
  rw [common_entry hG hi hj,hai,haj]

structure Retained (L M : Data η) (σ : Simplex E n) : Prop where
  good : Good M.full σ
  phase : ∀ u ∈ slice n, L.phase (σ.val u) = M.phase (σ.val u)

namespace Retained
variable {σ : Simplex E n}

theorem of_inside (hl : Good L.full σ)
    (hm : σ.Within (diskIncl '' (M.H \ range M.line.curve)))
    (hp : ∀ u ∈ slice n, L.phase (σ.val u) = M.phase (σ.val u)) :
    Retained L M σ := by
  refine ⟨⟨hm,hl.width,fun u hu v hv => ?_⟩,hp⟩
  change dist (M.phase (σ.val u)) (M.phase (σ.val v)) < 1/3
  rw [← hp u hu,← hp v hv]
  exact hl.small u hu v hv

theorem face {σ : Simplex E (n+1)} (hs : Retained L M σ) (i : Fin (n+1)) :
    Retained L M (σ.face i) :=
  ⟨hs.good.face i,fun u hu => hs.phase _ ((ins_sum i u).trans hu)⟩

theorem shifted (hs : Retained L M σ) (k : ℤ) : Retained L M (shift k σ) := by
  refine ⟨hs.good.shifted k,fun u hu => ?_⟩
  rw [shift_val _ _ hu,L.invariant,M.invariant,hs.phase u hu]

def carry (i : Index L.full n) (hi : Retained L M i.val) : Index M.full n :=
  ⟨i.val,hi.good,i.property.2⟩

theorem reverse (i : Index L.full n) (hi : Retained L M i.val) :
    Retained M L (carry i hi).val :=
  ⟨i.property.1,fun u hu => (hi.phase u hu).symm⟩

theorem carried_angle (i : Index L.full n) (hi : Retained L M i.val) :
    angle i = angle (carry i hi) :=
  hi.phase _ (pick_mem i)

theorem carried_weight (i : Index L.full n) (hi : Retained L M i.val) :
    weight r i = weight r (carry i hi) := rfl

theorem graph (h : L.G = M.G) (i : Index L.full n) (hi : Retained L M i.val) :
    InGraph L i.val ↔ InGraph M (carry i hi).val := by
  unfold InGraph
  rw [h]
  rfl

theorem edge (i : Index L.full (n+1)) (hi : Retained L M i.val)
    (j : Index L.full n) (hj : Retained L M j.val) :
    ((matrix M.full r n).down.twist twist).entry (carry i hi) (carry j hj) =
      ((matrix L.full r n).down.twist twist).entry i j :=
  (common_twisted (L := L.full) (M := M.full) (r := r) (i := i) (k := carry i hi) (j := j) (l := carry j hj)
    rfl rfl rfl (carried_angle i hi) (carried_angle j hj)).symm

theorem retained_face {i : Index L.full (n+1)} {j : Index L.full n}
    (hi : Retained L M i.val) (he : ((matrix L.full r n).down.twist twist).entry i j ≠ 0) :
    Retained L M j.val := by
  have h : (Deck.project r (weight r) (read L.full n (boundary n (gen i.val)))).val j ≠ 0 :=
    left_ne_zero_of_mul he
  obtain ⟨k,hk⟩ := projected_support h
  obtain ⟨a,ha⟩ := face_of_support (read_support hk)
  have hp := hi.face a
  rw [ha,decode] at hp
  have hq := hp.shifted (-k)
  rw [← shift_add,neg_add_cancel,shift_zero] at hq
  exact hq

def rows (L M : Data η) (n : ℕ) := {i : Index L.full n | Retained L M i.val}

def toTarget {S : Set (Index L.full n)} (hs : ∀ i ∈ S, Retained L M i.val) :
    S ↪ Index M.full n where
  toFun i := carry i.val (hs i.val i.property)
  inj' := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun i : Index M.full n => i.val) h))

def row (L M : Data η) (n : ℕ) : rows L M n ↪ Index M.full n :=
  toTarget (fun _ h => h)

theorem row_range {j : Index M.full n} (hj : Retained M L j.val) :
    j ∈ range (row L M n) := ⟨⟨carry j hj,reverse j hj⟩,rfl⟩

theorem outside {i : Index L.full (n+1)} (hi : Retained L M i.val)
    (j : Index L.full n) (hj : j ∉ rows L M n) :
    ((matrix L.full r n).down.twist twist).entry i j = 0 :=
  by_contra fun h => hj (retained_face hi h)

theorem outside' {i : Index L.full (n+1)} (hi : Retained L M i.val)
    (j : Index M.full n) (hj : j ∉ range (row L M n)) :
    ((matrix M.full r n).down.twist twist).entry (carry i hi) j = 0 :=
  by_contra fun h => hj (row_range (retained_face (reverse i hi) h))

end Retained
end
end WildKnot.Cut.GraphBridge
