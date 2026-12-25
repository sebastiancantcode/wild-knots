module

public import WildKnot.GraphLabelTransport
public import WildKnot.GraphRetained

@[expose] public section

/-!
# Matrix comparison including degenerate faces

The angular covering matrix followed by the frame change agrees with
the twisted path boundary. Comparison is made before summing over
faces, so it is unaffected by identifications among faces.
-/

namespace WildKnot.Cut.GraphBridge.Labels
noncomputable section
open Set WildKnot.Singular.PathModel
open WildKnot.Singular (faceMap)
open PathBar (angleRoutes)
open Chains
variable {η : ℝ} {X : Type} [TopologicalSpace X] {L : Data η}
    {p : C(X,Energy.Target)} (A : Labels L X p) {n : ℕ} (r : ℕ)

theorem one_face (i : Index L.full (n+2)) (k : Fin (n+2))
    (j : Index L.full (n+1)) :
    A.factor r i *
      (Pullback.act p angleRoutes (Energy.character r) (Singular.Param.faceIn k)
        (Pullback.basis (A.base i))) (A.base j) =
    A.factor r j * (projected r j (Singular.gen (i.val.face k)) * t ^ twist i j) := by
  classical
  rw [Pullback.act_face,← A.face,Finsupp.smul_apply,smul_eq_mul]
  change _ = A.factor r j *
    ((Deck.project r (weight r) (read L.full _ (Singular.gen (i.val.face k)))).val j *
      t ^ twist i j)
  rw [read_gen,atom_good (i.property.1.face k) (not_full _)]
  change _ = A.factor r j *
      ((Deck.project r (weight r) (Deck.e (side i k) (sidePair i k).2)).val j * t ^ twist i j)
  rw [Deck.project_e,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,Deck.unit_val]
  by_cases h : j = side i k
  · subst j
    simp only [Pullback.basis,Finsupp.single_eq_same,ite_true,mul_one]
    rw [A.incidence_factor,MV.multiplier,mul_comm (t ^ _)]
  · simp only [Pullback.basis,Finsupp.single_eq_of_ne ((A.injective n).ne h),h,ite_false,
      mul_zero,zero_mul]

theorem all_faces (i : Index L.full (n+2)) (j : Index L.full (n+1)) :
    A.factor r i *
      (Pullback.d p angleRoutes (Energy.character r) n (Pullback.basis (A.base i))) (A.base j) =
    A.factor r j * ((matrix L.full r (n+1)).down.twist twist).entry i j := by
  change _ = A.factor r j *
    (projected r j (Singular.boundary (n+1) (Singular.gen i.val)) * t ^ twist i j)
  rw [Pullback.d_apply,Finsupp.finsetSum_apply,Singular.boundary_gen,map_sum,Finset.sum_mul,
    Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finsupp.smul_apply,map_rat_smul,smul_mul_assoc,mul_smul_comm,mul_smul_comm,A.one_face]

theorem dom_equiv {I J : Type} (e : I ≃ J) (x : I →₀ Coeff) (i : I) :
    (Finsupp.domLCongr e : (I →₀ Coeff) ≃ₗ[Coeff] (J →₀ Coeff)) x (e i) = x i := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,Finsupp.add_apply,Finsupp.add_apply,hx,hy]
  | single j a => simp [Finsupp.single_apply]

theorem vertices (i : Index L.full 2) (j : Index L.full 1) :
    A.factor r i * (Energy.cells p r).d₁.entry (edge (A.base i)) (point (X:=X) (A.base j)) =
    A.factor r j * (skeleton L.full r).cells.d₁.entry i j := by
  have h := A.all_faces r i j
  rw [← dom_equiv point,← show Pullback.verts = Finsupp.domLCongr (point (X:=X)) from rfl,
    Pullback.d₁_comm,Pullback.arrows_basis] at h
  exact h

theorem edges (i : Index L.full 3) (j : Index L.full 2) :
    A.factor r i * (Energy.cells p r).d₂.entry (simplex (A.base i)) (edge (A.base j)) =
    A.factor r j * (skeleton L.full r).cells.d₂.entry i j := by
  have h := A.all_faces r i j
  rw [← dom_equiv edge,← show Pullback.arrows = Finsupp.domLCongr (edge (X:=X)) from rfl,
    Pullback.d₂_comm,Pullback.triangles_basis] at h
  exact h

theorem face_exists {i : Index L.full (n+2)} {j : Index L.full (n+1)}
    (h : ((matrix L.full r (n+1)).down.twist twist).entry i j ≠ 0) :
    ∃ k, j = side i k := by
  have hu : (Deck.project r (weight r)
      (read L.full (n+1) (Singular.boundary (n+1) (Singular.gen i.val)))).val j ≠ 0 :=
    left_ne_zero_of_mul h
  obtain ⟨d,hd⟩ := Orbit.projected_support hu
  obtain ⟨k,hk⟩ := Orbit.face_of_support (read_support hd)
  refine ⟨k,?_⟩
  have he : decode (j,d) = decode (sidePair i k) := hk.symm.trans (side_shift i k).symm
  have h' : (j,d) = sidePair i k := (representatives L.full (n+1)).injective (Subtype.ext he)
  exact congrArg Prod.fst h'

include A in
theorem below {i : Index L.full (n+2)} {j : Index L.full (n+1)}
    (h : ((matrix L.full r (n+1)).down.twist twist).entry i j ≠ 0) :
    range (A.base j) ⊆ range (A.base i) := by
  obtain ⟨k,rfl⟩ := face_exists r h
  rw [A.face]
  rintro _ ⟨u,rfl⟩
  exact ⟨faceMap k u,rfl⟩

end
end WildKnot.Cut.GraphBridge.Labels
