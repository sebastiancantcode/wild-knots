module

public import Product.Examples
public import Product.DiskEuclidean

@[expose] public section

/-!
# Path components of spaces of codimension-two product embeddings

The topology is the subspace topology from the compact-open topology.
All paths consist of topological embeddings. Only the distinguished
examples are required to lie in an open product chart.
-/

namespace WildKnot
noncomputable section
open Topology Cardinal Set unitInterval
open Poles (Sphere E)

namespace Examples

abbrev Emb (k : ℕ) (F : Type) [TopologicalSpace F] :=
  {f : C(Circle × F, Sphere k) // IsEmbedding f}

variable {k : ℕ} {F : Type} [TopologicalSpace F] [CompactSpace F] [T2Space F]
  [PathConnectedSpace F]

omit [PathConnectedSpace F] in
theorem of_joined {a b : Emb k F} (h : Joined a b) :
    Ambient.Rel (E k) (Multiplicity.angular F) a.val b.val := by
  obtain ⟨γ⟩ := h
  let f : C(I,C(Circle × F,Sphere k)) :=
    ⟨fun t => (γ t).val,continuous_subtypeVal.comp γ.continuous⟩
  have he (t : I) : IsEmbedding (f t) := (γ t).property
  have hd : 3 ≤ Module.finrank ℝ (E k) := by simp [Poles.E]
  have e := Ambient.along hd (Multiplicity.angular F) f he
    (fun t => Poles.exists_chart (f t) (he t))
  rw [show f 0 = a.val from congrArg Subtype.val γ.source,
      show f 1 = b.val from congrArg Subtype.val γ.target] at e
  exact e

theorem continuum_lower (j : C((ℂ × ℝ) × F,Sphere k)) (hj : IsOpenEmbedding j) :
    𝔠 ≤ #(ZerothHomotopy (Emb k F)) := by
  obtain ⟨i,d,hi,hd,_⟩ := DiskChart.factor j hj
  obtain ⟨a,ha⟩ := distinguish i d hi hd
  let g : Simple.Words → Emb k F := fun x => ⟨model i d (a x),model_embedding i d hi hd (a x)⟩
  let f := fun x => ZerothHomotopy.mk (g x)
  have inj : Function.Injective f := by
    intro x y h
    have hxy : Joined (g x) (g y) := Quotient.exact h
    exact ha x y (of_joined hxy)
  simpa only [Simple.Words,mk_arrow,mk_bool,mk_nat,lift_id,two_power_aleph0]
    using mk_le_of_injective inj

omit [CompactSpace F] [T2Space F] in
/-- Continuous maps are determined on a countable dense subset. -/
theorem continuum_upper [TopologicalSpace.SeparableSpace F] :
    #(ZerothHomotopy (Emb k F)) ≤ 𝔠 := by
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq (Circle × F)
  let f : Emb k F → ℕ × Fin (k+4) → ℝ := fun K i => (K.val (d i.1)).val i.2
  have inj : Function.Injective f := by
    intro K L h
    apply Subtype.ext
    apply DFunLike.ext'
    apply hd.equalizer K.val.continuous L.val.continuous
    funext n
    exact Subtype.ext (PiLp.ext fun i => congrFun h (n,i))
  have he : #(ℕ × Fin (k+4)) = ℵ₀ := mk_eq_aleph0 _
  refine (mk_le_of_surjective ZerothHomotopy.mk_surjective).trans
    ((mk_le_of_injective inj).trans ?_)
  rw [mk_arrow,mk_real,he,lift_id,lift_id,continuum_power_aleph0]

end Examples

/-- The open-chart form uses no manifold structure on the compact factor. -/
theorem cardinal_path_components_embeddings_product_of_open
    {k : ℕ} {F : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F]
    [PathConnectedSpace F] [TopologicalSpace.SeparableSpace F]
    {j : (ℂ × ℝ) × F → Sphere k} (hj : IsOpenEmbedding j) :
    #(ZerothHomotopy {f : C(Circle × F,Sphere k) // IsEmbedding f}) = 𝔠 :=
  le_antisymm Examples.continuum_upper (Examples.continuum_lower ⟨j,hj.continuous⟩ hj)

/-- For a closed connected topological k-manifold F admitting an embedding
of D³ × F in S^(k+3), the space of embeddings of S¹ × F in that sphere
has exactly continuum many path components. -/
theorem cardinal_path_components_embeddings_circle_prod_sphere
    {k : ℕ} {F : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F]
    [ConnectedSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin k)) F]
    {j : (↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) × F →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (k+4))) 1}
    (hj : IsEmbedding j) :
    #(ZerothHomotopy
      {f : C(Circle × F, Metric.sphere (0 : EuclideanSpace ℝ (Fin (k+4))) 1) //
        Topology.IsEmbedding f}) = 𝔠 := by
  obtain ⟨hP,hS⟩ := DiskChart.factor_properties k F
  obtain ⟨d,hd⟩ := DiskChart.of_embedding hj
  exact cardinal_path_components_embeddings_product_of_open hd

end
end WildKnot
