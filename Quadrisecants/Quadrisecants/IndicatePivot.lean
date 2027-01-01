import Quadrisecants.IndicateSpine
import Quadrisecants.LiftedSplitCorner

/-! Removing the pivot faces preserves all relations on edge words.
The relation on the lower x-face follows from the other five faces of
a cube. One starts with the cubes of greatest x-coordinate. -/
namespace Quadrisecants.Indicate
open Set LiftedSplit.Grid LiftedSplit.Grid.Twist Axis
noncomputable section

private theorem five {G : Type*} [Group G] (X Y Z Xy Xz Yx Yz Zx Zy Xyz Yxz Zxy : G)
    (a : X * Zx = Z * Xz) (b : Y * Xy = X * Yx)
    (c : Zx * Yxz = Yx * Zxy) (d : Xy * Zxy = Zy * Xyz)
    (e : Yz * Xyz = Xz * Yxz) :
    Z * Yz = Y * Zy := by
  apply mul_right_cancel (b := Xyz)
  rw [mul_assoc,e,← mul_assoc,← a,mul_assoc,c,← mul_assoc,← b,mul_assoc,d,mul_assoc]

variable (T : Region) [Finite T.cubes]

private def label (a : Axis) (p : Cube) := project (spine T) (FreeGroup.of (a,p))

omit [Finite T.cubes] in
private theorem rel {a : Axis} {p : Cube} (h : (a,p) ∈ spine T) :
    label T a.prev p * label T a.next (tip (a.prev,p)) =
    label T a.next p * label T a.prev (tip (a.next,p)) :=
  move_square h

private theorem rel_x (p : Cube) (hp : (x,p) ∈ T.faces) :
    label T z p * label T y (tip (z,p)) = label T y p * label T z (tip (y,p)) := by
  obtain ⟨m,hm⟩ := (Set.finite_range (fun c : T.cubes => c.val.1)).bddAbove
  suffices h : ∀ n : ℕ, ∀ q : Cube, m < q.1 + n → (x,q) ∈ T.faces →
      label T z q * label T y (tip (z,q)) = label T y q * label T z (tip (y,q)) from
    h (m - p.1 + 1).toNat p (by omega) hp
  have above (q : Cube) (hq : q ∈ T.cubes) (a : Axis) :
      (a,tip (a,q)) ∈ T.faces := T.sides _ (Or.inr (by rw [below_tip]; exact hq))
  intro n
  induction n with
  | zero =>
    intro q hq hf
    apply rel T (a := x)
    refine ⟨hf,fun _ hc => ?_⟩
    have : q.1 ≤ m := hm ⟨⟨q,hc⟩,rfl⟩
    omega
  | succ n ih =>
    intro q hq hf
    by_cases hc : q ∈ T.cubes
    · have k := ih (tip (x,q)) (by change m < q.1 + 1 + _; omega) (above q hc x)
      exact five (label T x q) (label T y q) (label T z q)
        (label T x (tip (y,q))) (label T x (tip (z,q)))
        (label T y (tip (x,q))) (label T y (tip (z,q)))
        (label T z (tip (x,q))) (label T z (tip (y,q)))
        (label T x (tip (y,tip (z,q)))) (label T y (tip (x,tip (z,q))))
        (label T z (tip (x,tip (y,q))))
        (rel T (a := y) ⟨T.sides _ (Or.inl hc),by simp⟩)
        (rel T (a := z) ⟨T.sides _ (Or.inl hc),by simp⟩)
        k (rel T (a := y) ⟨above q hc y,by simp⟩)
        (rel T (a := z) ⟨above q hc z,by simp⟩)
    · exact rel T (a := x) ⟨hf,fun _ => hc⟩

theorem relation_spine : relation T.faces = relation (spine T) := by
  have sq (f) (hf : f ∈ T.faces) :
      project (spine T) (first f) = project (spine T) (second f) := by
    obtain ⟨a,p⟩ := f
    by_cases eq : a = x
    · subst a
      rw [first,second,cornerPath,cornerPath,map_mul,map_mul]
      exact rel_x T p hf
    exact project_eq.mpr (.square _ ⟨hf,fun h => (eq h).elim⟩)
  apply Con.ext
  intro u v
  change Moves T.faces u v ↔ Moves (spine T) u v
  exact ⟨fun h => project_eq.mp (h.eval _ sq),fun h =>
    project_eq.mp (h.eval _ (fun f hf => project_eq.mpr (.square f hf.1)))⟩

theorem spine_indicable (h : SupportDrop.LocallyIndicable (Q (spine T))) :
    SupportDrop.LocallyIndicable (Q T.faces) := by
  unfold Q
  rw [relation_spine]
  exact h

end
end Quadrisecants.Indicate
