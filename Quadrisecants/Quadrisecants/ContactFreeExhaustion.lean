import Quadrisecants.ContactFreeOps
import Quadrisecants.ContactFreeUnion
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! Compact exhaustion computes the fundamental group as a sequential colimit.
The only compact domains needed are a path and a path homotopy. -/

namespace Quadrisecants.ContactFree
open Set FundamentalGroup
noncomputable section
universe u

structure Exhaustion (X : Type u) [TopologicalSpace X] (o : X) where
  piece : ℕ → Set X
  base : ∀ n, o ∈ piece n
  mono : Monotone piece
  covers : ∀ K : Set X, IsCompact K → ∃ n, K ⊆ piece n

namespace Exhaustion

variable {X : Type u} [TopologicalSpace X] {o : X} (E : Exhaustion X o)

abbrev pt (n : ℕ) : E.piece n := ⟨o,E.base n⟩

abbrev π (n : ℕ) := FundamentalGroup (E.piece n) (E.pt n)

def inc {m n : ℕ} (h : m ≤ n) : E.π m →* E.π n :=
  FundamentalGroup.map (ContinuousMap.inclusion (E.mono h)) (E.pt m)

abbrev step (n : ℕ) := E.inc (Nat.le_succ n)

def incl (n : ℕ) : E.π n →* FundamentalGroup X o :=
  FundamentalGroup.map (ContinuousMap.subtypeVal _) (E.pt n)

theorem joint (y : FundamentalGroup X o) : ∃ n x, E.incl n x = y := by
  rcases y with ⟨y⟩
  induction y using Path.Homotopic.Quotient.ind with
  | mk p =>
    obtain ⟨n,hn⟩ := E.covers _ (isCompact_range p.continuous)
    let q : Path (E.pt n) (E.pt n) := {
      toFun := fun t => ⟨p t, hn (mem_range_self t)⟩
      continuous_toFun := p.continuous.subtype_mk _
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
    exact ⟨n,fromPath (.mk q),rfl⟩

theorem later_eq (n : ℕ) (u v : E.π n) (h : E.incl n u = E.incl n v) :
    ∃ m, ∃ hnm : n ≤ m, E.inc hnm u = E.inc hnm v := by
  rcases u with ⟨u⟩
  rcases v with ⟨v⟩
  induction u using Path.Homotopic.Quotient.ind with
  | mk p =>
    induction v using Path.Homotopic.Quotient.ind with
    | mk q =>
      let a := ContinuousMap.subtypeVal (E.piece n)
      have he : Path.Homotopic.Quotient.mk (p.map a.continuous) =
          Path.Homotopic.Quotient.mk (q.map a.continuous) :=
        congrArg FundamentalGroup.toPath h
      obtain ⟨H⟩ := Path.Homotopic.Quotient.exact he
      obtain ⟨k,hk⟩ := E.covers _ (isCompact_range H.continuous)
      have hn : n ≤ max n k := le_max_left _ _
      let b := ContinuousMap.inclusion (E.mono hn)
      let H' : (p.map b.continuous).Homotopy (q.map b.continuous) := {
        toFun := fun t => ⟨H t,E.mono (le_max_right n k) (hk (mem_range_self t))⟩
        continuous_toFun := H.continuous.subtype_mk _
        map_zero_left := fun t => Subtype.ext (H.apply_zero t)
        map_one_left := fun t => Subtype.ext (H.apply_one t)
        prop' := fun t s hs => Subtype.ext (H.prop t s hs) }
      exact ⟨_,hn,congrArg FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.eq.mpr ⟨H'⟩)⟩

theorem colimit : IsColimit E.step E.incl := by
  refine IsColimit.of_cover ?_ E.joint ?_
  · intro n
    apply MonoidHom.ext
    rintro ⟨p⟩
    induction p using Path.Homotopic.Quotient.ind
    rfl
  · intro C _ f hf n x y xy
    have later {m} (hn : n ≤ m) (x : E.π n) : f m (E.inc hn x) = f n x := by
      induction m, hn using Nat.le_induction with
      | base =>
        congr 1
        rcases x with ⟨p⟩
        induction p using Path.Homotopic.Quotient.ind
        rfl
      | succ m hm ih =>
        have eq : E.inc (hm.trans (Nat.le_succ m)) x = E.step m (E.inc hm x) := by
          rcases x with ⟨p⟩
          induction p using Path.Homotopic.Quotient.ind
          rfl
        rw [eq]
        exact (DFunLike.congr_fun (hf m) _).trans ih
    obtain ⟨m,hm,eq⟩ := E.later_eq n x y xy
    rw [← later hm x, ← later hm y, eq]

theorem free (initial : Subsingleton (E.π 0)) (h : ∀ n, Adjoins (E.step n)) :
    ∃ T : Type u, Nonempty (FundamentalGroup X o ≃* FreeGroup T) := by
  choose Xs v hv using h
  let T : ℕ → Type u := fun n => Nat.casesOn (motive := fun _ => Type u) n PEmpty Xs
  have e : E.π 0 ≃* FreeGroup PEmpty.{u+1} := by
    apply equivalence (fun x : PEmpty.{u+1} => PEmpty.elim x)
    intro C _ g
    refine ⟨1,fun t => PEmpty.elim t,?_⟩
    intro f _
    apply MonoidHom.ext
    intro x
    rw [initial.elim x 1,map_one,map_one]
  exact ⟨_,⟨E.colimit.free (T := T) e v hv⟩⟩

end Exhaustion
end
end Quadrisecants.ContactFree
