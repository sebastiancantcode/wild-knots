import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Set.Subsingleton

/-! Cutting a set of parameter pairs without axis-parallel corners. -/

namespace Quadrisecants.Fiber
open Set

variable {T : Type*} {S D : Set T} {x y : T → ℝ}

def Alone (S : Set T) (x : T → ℝ) (p : T) : Prop :=
  ∀ q ∈ S, x q = x p → q = p

def NoCorner (S : Set T) (x y : T → ℝ) : Prop :=
  ∀ p ∈ S, Alone S x p ∨ Alone S y p

theorem NoCorner.mono (h : NoCorner S x y) (sub : D ⊆ S) : NoCorner D x y :=
  fun p hp => (h p (sub hp)).imp (fun a q hq => a q (sub hq)) (fun b q hq => b q (sub hq))

theorem NoCorner.swap (h : NoCorner S x y) : NoCorner S y x :=
  fun p hp => (h p hp).symm

def Cut (S : Set T) (x : T → ℝ) : Prop :=
  ∃ a b, a ∈ S ∧ b ∈ S ∧ ∃ t, x a < t ∧ t < x b ∧ {p ∈ S | x p = t}.Subsingleton

private theorem middle {a b c : T} (ha : a ∈ S) (hc : c ∈ S) (hb : Alone S y b)
    (lt : y a < y b) (gt : y b < y c) : Cut S y := by
  refine ⟨a,c,ha,hc,y b,lt,gt,?_⟩
  exact fun p hp q hq => (hb _ hp.1 hp.2).trans (hb _ hq.1 hq.2).symm

private theorem median {a b c : T} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (A : Alone S y a) (B : Alone S y b) (C : Alone S y c)
    (ab : y a < y b) (ac : y a ≠ y c) (bc : y b ≠ y c) : Cut S y := by
  rcases lt_or_gt_of_ne ac with l | r
  · rcases lt_or_gt_of_ne bc with lt | gt
    · exact middle ha hc B ab lt
    · exact middle ha hb C l gt
  · exact middle hc hb A r ab

private theorem repeated (h : NoCorner S x y) {a b : T} (ha : a ∈ S) (hb : b ∈ S)
    (hn : ¬ Cut S x) {t : ℝ} (lt : x a < t) (gt : t < x b) :
    ∃ p ∈ S, ∃ q ∈ S, x p = t ∧ x q = t ∧ p ≠ q ∧ Alone S y p ∧ Alone S y q := by
  have ns : ¬ {p ∈ S | x p = t}.Subsingleton := fun ss => hn ⟨a,b,ha,hb,t,lt,gt,ss⟩
  obtain ⟨p,⟨hp,hpt⟩,q,⟨hq,hqt⟩,ne⟩ := not_subsingleton_iff.mp ns
  have e : x p = x q := hpt.trans hqt.symm
  exact ⟨p,hp,q,hq,hpt,hqt,ne,(h p hp).resolve_left (fun H => ne (H q hq e.symm).symm),
    (h q hq).resolve_left (fun H => ne (H p hp e))⟩

private theorem split_lt (h : NoCorner S x y) {a b : T} (ha : a ∈ S) (hb : b ∈ S)
    (l : x a < x b) : Cut S x ∨ Cut S y := by
  by_cases H : Cut S x
  · exact .inl H
  right
  obtain ⟨u,lu,ug⟩ := exists_between l
  obtain ⟨v,uv,vg⟩ := exists_between ug
  obtain ⟨p,hp,q,hq,pu,qu,ne,P,Q⟩ := repeated h ha hb H lu ug
  obtain ⟨r,hr,_,_,rv,_,_,R,_⟩ := repeated h ha hb H (lu.trans uv) vg
  have pq : y p ≠ y q := fun e => ne (Q p hp e)
  have pr : y p ≠ y r := fun e => uv.ne (pu.symm.trans ((congrArg x (R p hp e)).trans rv))
  have qr : y q ≠ y r := fun e => uv.ne (qu.symm.trans ((congrArg x (R q hq e)).trans rv))
  rcases lt_or_gt_of_ne pq with lt | gt
  · exact median hp hq hr P Q R lt pr qr
  · exact median hq hp hr Q P R gt qr pr

/-- If two vertical cuts both fail, three points on them have singleton
horizontal sections. The middle horizontal section therefore works. -/
theorem NoCorner.cut (h : NoCorner S x y) (hn : ¬ S.Subsingleton) : Cut S x ∨ Cut S y := by
  obtain ⟨a,ha,b,hb,ne⟩ := not_subsingleton_iff.mp hn
  rcases lt_trichotomy (x a) (x b) with lt | eq | gt
  · exact split_lt h ha hb lt
  · have ny : y a ≠ y b := fun e => ne ((h b hb).elim (fun H => H a ha eq) (fun H => H a ha e))
    rcases lt_or_gt_of_ne ny with l | g
    · exact (split_lt h.swap ha hb l).symm
    · exact (split_lt h.swap hb ha g).symm
  · exact split_lt h hb ha gt

end Quadrisecants.Fiber
