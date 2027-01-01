import Quadrisecants.LiftedSplitApprox
import Quadrisecants.VanKampenExtend

/-!
# Square moves from continuous homotopies

The local primitive on the parameter square compares two arbitrary
subdivisions of its boundary. This permits a single edge word to be
chosen for each path independently of every homotopy using it.
-/

namespace Quadrisecants.LiftedSplit.Grid.Twist
open Set unitInterval VanKampen
noncomputable section

local instance contractI : ContractibleSpace I :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, le_rfl, zero_le_one⟩

local instance localI : LocallyPathConnectedSpace I where
  path_connected_basis x := by
    rw [Filter.hasBasis_self]
    intro s hs
    obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hs
    refine ⟨Metric.ball x r, Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr), ?_, h⟩
    have hc : ContractibleSpace (Metric.ball x r) := by
      apply (Topology.IsEmbedding.subtypeVal.homeomorphImage (Metric.ball x r)).contractibleSpace_iff.mpr
      rw [Subtype.image_ball]
      exact ((convex_ball x.val r).inter (convex_Icc 0 1)).contractibleSpace
        ⟨x.val, Metric.mem_ball_self hr, x.property⟩
    exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

variable {n : ℕ} {U : Set Face} {v w : Word} {s t : I}

theorem Traces.increment {p : C(I, Space)} {d : I → Q U}
    (tr : Traces n p s t w) (hd : Primitive (rule n U) p d)
    (good : ∀ a, Box U (anchor n (p a))) :
    project U w = d s * (d t)⁻¹ := by
  induction tr with
  | join h k ih ik => rw [map_mul, ih, ik, mul_assoc, inv_mul_cancel_left]
  | short a b le r h =>
    let q : Path (0 : I) 1 := ⟨ContinuousMap.id _, rfl, rfl⟩
    let l := q.subpath a b
    have sub (i : I) : p (l i) ∈ star n (p r) := by
      apply h
      have mem : l i ∈ Set.range (q.subpath a b) := ⟨i,rfl⟩
      rw [Path.range_subpath_of_le _ _ _ le] at mem
      obtain ⟨j,hj,hji⟩ := mem
      rw [← hji]
      exact hj
    have localP : Primitive (rule n U) (p.comp l.toContinuousMap)
        (potential n U (p r) ∘ (p.comp l.toContinuousMap)) := by
      intro i
      exact ⟨univ, Filter.univ_mem, fun β _ =>
        rule_exact (p.comp l.toContinuousMap) (p r) (good r) β (fun j => sub (β j))⟩
    have e := localP.increment (hd.comp l.toContinuousMap) 1 0
    have ha : l 0 = a := l.source
    have hb : l 1 = b := l.target
    simp only [Function.comp_apply, ContinuousMap.comp_apply, Path.coe_toContinuousMap,
      ha, hb, potential, inv_inv] at e
    rw [← e, ← (good r).walk_eq (star_vert (h a (left_mem_Icc.mpr le)))
      (star_vert (h b (right_mem_Icc.mpr le))), inv_mul_cancel_left]
    rfl

theorem Traces.along {Y : Type*} [TopologicalSpace Y]
    {p : I → Space} {f : C(Y, Space)} {d : Y → Q U}
    (tr : Traces n p s t w) (hd : Primitive (rule n U) f d)
    (good : ∀ y, Box U (anchor n (f y))) (j : C(I,Y)) (eq : ∀ a, f (j a) = p a) :
    project U w = d (j s) * (d (j t))⁻¹ := by
  have e : p = ⇑(f.comp j) := funext (fun a => (eq a).symm)
  rw [e] at tr
  exact tr.increment (hd.comp j) (fun a => good (j a))

theorem traces_const (n : ℕ) (x : Space) : Traces n (fun _ => x) 0 1 1 := by
  have h := Traces.short (n := n) (p := fun _ => x) 0 1 zero_le_one 0
    (fun _ _ => mem_star n x)
  simpa only [jump,walk_self] using h

theorem Traces.square {p q : I → Space} {x y : Space}
    (tp : Traces n p 0 1 v) (tq : Traces n q 0 1 w)
    (F : C(I × I, Space)) (good : ∀ z, Box U (anchor n (F z)))
    (left : ∀ a, F (0,a) = p a) (right : ∀ a, F (1,a) = q a)
    (bottom : ∀ a, F (a,0) = x) (top : ∀ a, F (a,1) = y) : Moves U v w := by
  obtain ⟨d,hd⟩ := rule_primitive F good
  have l := tp.along hd good ⟨fun a => (0,a),by fun_prop⟩ left
  have r := tq.along hd good ⟨fun a => (1,a),by fun_prop⟩ right
  have b : d (0,0) = d (1,0) := mul_inv_eq_one.mp
    (((traces_const n x).along hd good ⟨fun a => (a,0),by fun_prop⟩ bottom).symm.trans
      (map_one _))
  have t : d (0,1) = d (1,1) := mul_inv_eq_one.mp
    (((traces_const n y).along hd good ⟨fun a => (a,1),by fun_prop⟩ top).symm.trans
      (map_one _))
  apply project_eq.mp
  exact l.trans ((congrArg₂ (fun a b => a*b⁻¹) b t).trans r.symm)

private def half₁ : C(I,I) where
  toFun t := ⟨t.val/2, by constructor <;> linarith [t.property.1, t.property.2]⟩
  continuous_toFun := by fun_prop

private def half₂ : C(I,I) where
  toFun t := ⟨(t.val + 1)/2, by constructor <;> linarith [t.property.1, t.property.2]⟩
  continuous_toFun := by fun_prop

theorem Traces.concat {x y z : Space} {p : Path x y} {q : Path y z} {a : Word}
    (tp : Traces n p 0 1 v) (tq : Traces n q 0 1 w)
    (ta : Traces n (p.trans q) 0 1 a)
    (good : ∀ t, Box U (anchor n (p.trans q t))) : Moves U a (v*w) := by
  obtain ⟨d,hd⟩ := rule_primitive (p.trans q).toContinuousMap good
  have l := tp.along hd good half₁ (by
    intro t
    change (p.trans q) (half₁ t) = _
    have h : (half₁ t).val ≤ 1/2 := by change t.val/2 ≤ 1/2; linarith [t.property.2]
    rw [Path.trans_apply, dite_eq_left h]
    exact congrArg p (Subtype.ext (show 2 * (t.val/2) = t.val by ring)))
  have r := tq.along hd good half₂ (by
    intro t
    change (p.trans q) (half₂ t) = _
    rw [Path.trans_apply]
    split
    · rename_i h
      have ht : t = 0 := Subtype.ext (show t.val = 0 by
        change (t.val + 1)/2 ≤ 1/2 at h
        linarith [t.property.1])
      subst t
      rw [q.source]
      exact (congrArg p (Subtype.ext (show 2 * (((0:ℝ)+1)/2) = 1 by norm_num))).trans p.target
    · exact congrArg q (Subtype.ext (show 2 * ((t.val+1)/2) - 1 = t.val by ring)))
  have e : project U a = d 0 * (d 1)⁻¹ := Traces.increment (p := (p.trans q).toContinuousMap)
    ta hd good
  have h₁ : half₁ 0 = 0 := Subtype.ext (by change (0:ℝ)/2 = 0; norm_num)
  have h₂ : half₂ 1 = 1 := Subtype.ext (by change ((1:ℝ)+1)/2 = 1; norm_num)
  have h₃ : half₁ 1 = half₂ 0 := Subtype.ext (by change (1:ℝ)/2 = (0+1)/2; norm_num)
  apply project_eq.mp
  rw [map_mul, l, r, e, h₁, h₂, h₃, mul_assoc, inv_mul_cancel_left]

end
end Quadrisecants.LiftedSplit.Grid.Twist
