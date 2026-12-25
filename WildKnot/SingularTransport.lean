module

public import WildKnot.SingularPath

@[expose] public section

/-!
# Transport on a parametrized simplex

Vertices of affine sub-simplices need not have the same sheet and scalar
trivialization as the original simplex. Transport from the original initial
vertex to the new one is canonical on the parametrizing simplex. The
composition law is a consequence of the convex homotopy between any two
paths with fixed endpoints there.
-/

namespace WildKnot.Singular.PathModel
noncomputable section
open Set NNReal unitInterval

variable {X : Type} [TopologicalSpace X] {m n : ℕ}

def a (t : I) : ℝ≥0 := ⟨1-t.val,sub_nonneg.mpr t.property.2⟩
def b (t : I) : ℝ≥0 := ⟨t.val,t.property.1⟩

def blend (t : I) (x y : Δ n) : Δ n := ⟨a t • x.val + b t • y.val,by
  change mass _ = 1
  have add (u v : Orthant n) : mass (u+v) = mass u + mass v := by
    simp [mass,Finset.sum_add_distrib]
  rw [add,mass_smul,mass_smul,show mass x.val = 1 from x.property,
    show mass y.val = 1 from y.property,mul_one,mul_one]
  exact NNReal.eq (sub_add_cancel 1 t.val)⟩

@[simp] theorem blend_zero (x y : Δ n) : blend 0 x y = x := by
  apply Subtype.ext
  have ha : a 0 = 1 := NNReal.eq (sub_zero _)
  have hb : b 0 = 0 := rfl
  simp [blend,ha,hb]

@[simp] theorem blend_one (x y : Δ n) : blend 1 x y = y := by
  apply Subtype.ext
  have ha : a 1 = 0 := NNReal.eq (sub_self _)
  have hb : b 1 = 1 := rfl
  simp [blend,ha,hb]

@[simp] theorem blend_self (t : I) (x : Δ n) : blend t x x = x := by
  apply Subtype.ext
  have h : a t + b t = 1 := NNReal.eq (sub_add_cancel 1 t.val)
  simp [blend,← add_smul,h]

@[fun_prop] theorem continuous_blend {T : Type*} [TopologicalSpace T]
    {t : T → I} {x y : T → Δ n} (ht : Continuous t) (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun u => blend (t u) (x u) (y u)) := by
  unfold blend a b
  fun_prop

def segment (x y : Δ n) : Path x y where
  toFun t := blend t x y
  continuous_toFun := by fun_prop
  source' := blend_zero _ _
  target' := blend_one _ _

def between {x y : Δ n} (p q : Path x y) : p.Homotopy q where
  toFun s := blend s.1 (p s.2) (q s.2)
  continuous_toFun := by fun_prop
  map_zero_left t := blend_zero _ _
  map_one_left t := blend_one _ _
  prop' t i hi := by
    rcases hi with rfl | h
    · simp
    · have : i = 1 := h
      subst i
      simp

variable {x₀ : X} (R : PathBar.Routes x₀)

def route (φ : S X (n+1)) (u : Δ (n+1)) : PathBar.Loops x₀ :=
  R.close ((segment (vertex n) u).map φ.continuous)

theorem route_path (φ : S X (n+1)) (u : Δ (n+1)) (p : Path (vertex n) u) :
    route R φ u = R.close (p.map φ.continuous) :=
  R.close_eq (Path.Homotopic.map ⟨between _ _⟩ φ)

theorem close_refl (x : X) : R.close (Path.refl x) = 1 := by
  have h := R.close_trans (Path.refl x) (Path.refl x)
  rw [R.close_eq (Path.Homotopic.trans_refl _)] at h
  exact (mul_eq_left.mp h.symm)

theorem route_vertex (φ : S X (n+1)) : route R φ (vertex n) = 1 := by
  rw [route_path R φ _ (Path.refl _)]
  exact close_refl _ _

theorem route_comp (φ : S X (m+1)) (g : C(Δ (n+1),Δ (m+1))) (u : Δ (n+1)) :
    route R φ (g u) = route R φ (g (vertex n)) * route R (φ.comp g) u := by
  let p := segment (vertex m) (g (vertex n))
  let q := (segment (vertex n) u).map g.continuous
  rw [route_path R φ _ (p.trans q),Path.map_trans,R.close_trans]
  rfl

theorem vertex_interval : vertex 1 = interval 0 := by
  apply Subtype.ext
  funext i
  apply NNReal.eq
  fin_cases i
  · exact (sub_zero (1:ℝ)).symm
  · rfl

theorem vertex_triangle : vertex 2 = triangle (PathBar.Triangle.e₀₁ 0) := by
  apply Subtype.ext
  funext i
  apply NNReal.eq
  fin_cases i
  · exact (sub_zero (1:ℝ)).symm
  · exact (sub_self (0:ℝ)).symm
  · rfl

theorem close_congr {x y u v : X} {p : Path x y} {q : Path u v} (h : ∀ t, p t = q t) :
    R.close p = R.close q := by
  have hx := p.source.symm.trans ((h 0).trans q.source)
  have hy := p.target.symm.trans ((h 1).trans q.target)
  subst u v
  rw [show p = q by ext;exact h _]

theorem route_edge (φ : S X 2) :
    route R φ (faceMap 0 (vertex 0)) = R.close (edge φ).p := by
  let p : Path (vertex 1) (faceMap (0 : Fin 2) (vertex 0)) :=
    ⟨interval.toContinuousMap,vertex_interval.symm,face_edge₀.symm⟩
  rw [route_path R φ _ p]
  exact close_congr _ (fun _ => rfl)

theorem route_triangle (φ : S X 3) :
    route R φ (faceMap 0 (vertex 1)) = R.close (PathBar.Triangle.p (simplex φ)) := by
  let p : Path (vertex 2) (faceMap (0 : Fin 3) (vertex 1)) :=
    ⟨triangle.toContinuousMap.comp PathBar.Triangle.e₀₁,vertex_triangle.symm,by
      rw [vertex_interval,face_triangle₀]
      rfl⟩
  rw [route_path R φ _ p]
  exact close_congr _ (fun _ => rfl)

theorem first_fixed (i : Fin (n+1)) :
    faceMap i.succ (vertex n) = vertex (n+1) := by
  have e (k : ℕ) : (vertex k).val = Fin.cons 1 (0 : Orthant k) := by
    funext j
    cases j using Fin.cases with
    | zero => simp [vertex]
    | succ j => simp [vertex]
  apply Subtype.ext
  change ins i.succ (vertex n).val = _
  rw [e,ins_cons,e]
  have he : ins i (0 : Orthant n) = 0 :=
    mass_zero ((ins_sum i _).trans (by simp))
  rw [he]

end
end WildKnot.Singular.PathModel
