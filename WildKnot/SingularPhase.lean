module

public import WildKnot.EnergyBoundaries

@[expose] public section

/-!
# Normalizing changes of phase

Equality of holonomy on all loops gives a diagonal change of frame on
each path component. We normalize it at a single point of that component
using a lift of the difference of the two angular maps. The resulting
order at every point is exactly the sheet correction for that point.
-/

namespace WildKnot.Energy
noncomputable section
open PathBar PathBar.Total Chains.AngularChange HahnSeries

variable {X : Type} [TopologicalSpace X]

structure PhaseChange (p q : C(X,Target)) where
  g : C(X,ℝ)
  B : ℝ
  bound : ∀ x, ‖g x‖ ≤ B
  congr : ∀ x, (p x).1 = (q x).1 + (g x : Angle)
  winding : ∀ x (a : Path x x),
    Standard.winding (ContinuousMap.snd.comp p) (Standard.loopClass a) =
    Standard.winding (ContinuousMap.snd.comp q) (Standard.loopClass a)

namespace PhaseChange
variable {p q : C(X,Target)} (A : PhaseChange p q) (r : ℕ)

include A in
theorem agree : Agree p angleRoutes (character r) q angleRoutes (character r) := by
  have ht (u : C(X,Target)) : (ContinuousMap.fst.comp u).prodMk (ContinuousMap.snd.comp u) = u :=
    ContinuousMap.ext fun _ => rfl
  have h := angle_agree t_ne (s_ne r)
    (a := ContinuousMap.fst.comp p) (a' := ContinuousMap.fst.comp q)
    (b := ContinuousMap.snd.comp p) (b' := ContinuousMap.snd.comp q)
    (fun _ a => Standard.winding_corrected (f := ContinuousMap.fst.comp q)
      (g := ContinuousMap.fst.comp p) A.g A.congr (Standard.loopClass a)) A.winding
  rwa [ht,ht] at h

theorem sheet_exists (x : X) :
    ∃ n : ℤ, height (p x) - height (q x) - A.g x = n := by
  have h : ((height (p x) - height (q x) - A.g x : ℝ) : Angle) = 0 := by
    rw [AddCircle.coe_sub,AddCircle.coe_sub,height_coe,height_coe,A.congr]
    abel
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff 1).mp h
  exact ⟨n,by simpa [zsmul_eq_mul] using hn.symm⟩

def sheet (x : X) := (A.sheet_exists x).choose

theorem sheet_eq (x : X) :
    height (p x) - height (q x) - A.g x = A.sheet x :=
  (A.sheet_exists x).choose_spec

theorem difference {Y : Type} [TopologicalSpace Y] [ConnectedSpace Y] (f : C(Y,X))
    (u v : C(Y,ℝ)) (hu : ∀ t, (u t : Angle) = (p (f t)).1)
    (hv : ∀ t, (v t : Angle) = (q (f t)).1) (s t : Y) :
    u t - v t - A.g (f t) = u s - v s - A.g (f s) := by
  let d := u - v - A.g.comp f
  have hd (z : Y) : (d z : Angle) = 0 := by
    change ((u z - v z - A.g (f z) : ℝ) : Angle) = 0
    rw [AddCircle.coe_sub,AddCircle.coe_sub,hu,hv,A.congr]
    abel
  obtain ⟨_,he⟩ := period_exists d hd
  exact (he t).trans (he s).symm

theorem edge_difference {x y : X} (e : Path x y) (t : unitInterval) :
    lift p e t - lift q e t - A.g (e t) = A.sheet x := by
  have h := A.difference e.toContinuousMap (lift p e).toContinuousMap
    (lift q e).toContinuousMap (lifts p e) (lifts q e) 0 t
  change _ = lift p e 0 - lift q e 0 - A.g (e 0) at h
  rw [Path.source,Path.source,Path.source,A.sheet_eq] at h
  exact h

theorem plane_difference (f : C(Δ,X)) (z : Δ) :
    plane p f z - plane q f z - A.g (f z) = A.sheet (f (Triangle.e₀₁ 0)) := by
  let : ConnectedSpace Δ := Triangle.onto.connectedSpace Triangle.collapse.continuous
  have h := A.difference f (plane p f) (plane q f) (plane_lift p f)
    (plane_lift q f) (Triangle.e₀₁ 0) z
  rwa [plane_source,plane_source,A.sheet_eq] at h

theorem turns_change {x y : X} (e : Path x y) :
    (A.sheet y : ℝ) + turns (e.map p.continuous) =
    (A.sheet x : ℝ) + turns (e.map q.continuous) := by
  have h := A.edge_difference e 1
  rw [Path.target,Path.target,Path.target,edgeEnd_eq,edgeEnd_eq] at h
  linarith [A.sheet_eq y]

def scalar (x : X) : Coeff :=
  MV.multiplier r 0 (A.sheet (root x)) *
    factor p angleRoutes (character r) q angleRoutes (character r) x

theorem scalar_ne (x : X) : A.scalar r x ≠ 0 :=
  mul_ne_zero (MV.multiplier_ne _ _ _) (div_ne_zero
    (transport_nonzero _ _ _ (spoke x)) (transport_nonzero _ _ _ (spoke x)))

theorem scalar_transport {x y : X} (e : Path x y) :
    A.scalar r x * transport q angleRoutes (character r) e =
    A.scalar r y * transport p angleRoutes (character r) e := by
  rw [scalar,scalar,root_eq e,mul_assoc,(A.agree r).factor_formula e,mul_assoc,mul_comm
    (transport p angleRoutes (character r) e)]

theorem scalar_order (x : X) : ((A.scalar r x).order : ℝ) = (A.sheet x : ℝ) * r := by
  have he : A.scalar r x * transport p angleRoutes (character r) (spoke x) =
      MV.multiplier r 0 (A.sheet (root x)) * transport q angleRoutes (character r) (spoke x) := by
    rw [scalar,factor,mul_assoc,div_mul_cancel₀ _ (transport_nonzero _ _ _ _)]
  have ho := congrArg (fun z : Coeff => (z.order : ℝ)) he
  simp only [order_mul (A.scalar_ne _ _) (transport_nonzero _ _ _ _),
    order_mul (MV.multiplier_ne _ _ _) (transport_nonzero _ _ _ _),
    Int.cast_add,MV.multiplier_order,Int.cast_mul,Int.cast_natCast,transport_order] at ho
  have ht := congrArg (· * (r : ℝ)) (A.turns_change (spoke x))
  rw [add_mul,add_mul] at ht
  exact add_right_cancel (ho.trans ht.symm)

end PhaseChange
end
end WildKnot.Energy
