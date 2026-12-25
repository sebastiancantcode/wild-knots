module

public import WildKnot.EnergyBoundaries
public import WildKnot.SubcomplexGauge

@[expose] public section

/-!
# Subspaces of a completed singular complex

For any embedding, the chains of its source with pulled back phases
are the chains supported in its image. The lifts, heights and coefficient
transports agree exactly. Equality on individual matrix entries yields
the comparison on completed homology by the controlled gauge lemma.
-/

namespace WildKnot.Energy
open PathBar PathBar.Total Chains Topology Set
noncomputable section

namespace Restriction

variable {ι κ : Type} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(Y,X)) (hf : IsEmbedding f)

def index (j : ι → κ) (hj : Function.Injective j) {S : Set κ} (hs : range j = S) :
    (univ : Set ι) ≃ S :=
  Equiv.ofBijective (fun i => ⟨j i.val,hs ▸ mem_range_self _⟩) (by
    constructor
    · exact fun _ _ e => Subtype.ext (hj (congrArg (fun a : S => a.val) e))
    · intro k
      obtain ⟨i,hi⟩ := (show k.val ∈ range j by rw [hs]; exact k.property)
      exact ⟨⟨i,trivial⟩,Subtype.ext hi⟩)

def reindex (w : ι → ℝ) (v : κ → ℝ) (j : ι → κ) (hj : Function.Injective j)
    (S : Set κ) (hs : range j = S) (hw : ∀ i, v (j i) = w i) :
    Gauge w v univ S where
  index := index j hj hs
  factor _ := 1
  nonzero _ := one_ne_zero
  loss := 0
  bound i := by
    change |v (j i.val) + (((1:Coeff).order) : ℝ) - w i.val| ≤ 0
    simp [hw]

def push (a : Arrow Y) : Arrow X := ⟨_,_,a.p.map f.continuous⟩

include hf

theorem push_injective : Function.Injective (push f) := by
  intro a b h
  apply arrowEquiv.injective
  apply ContinuousMap.ext
  intro t
  exact hf.injective (congrArg (fun e : Arrow X => e.p t) h)

theorem lift_into {Z : Type} [TopologicalSpace Z] (g : C(Z,X)) (h : range g ⊆ range f) :
    ∃ u : C(Z,Y), f.comp u = g := by
  choose u hu using (fun z => show ∃ y, f y = g z from h (mem_range_self z))
  have hc : Continuous u := hf.isInducing.continuous_iff.mpr
    (by rw [show f ∘ u = ⇑g from funext hu]; exact g.continuous)
  exact ⟨⟨u,hc⟩,ContinuousMap.ext hu⟩

theorem push_range : range (push f) = {e : Arrow X | range e.p ⊆ range f} := by
  ext e
  constructor
  · rintro ⟨a,rfl⟩ _ ⟨t,rfl⟩
    exact ⟨a.p t,rfl⟩
  · intro h
    obtain ⟨u,hu⟩ := lift_into f hf (arrowEquiv e) h
    exact ⟨arrowEquiv.symm u,arrowEquiv.injective hu⟩

theorem comp_injective : Function.Injective (fun a : C(Δ,Y) => f.comp a) :=
  fun _ _ h => ContinuousMap.ext fun z => hf.injective (ContinuousMap.congr_fun h z)

theorem comp_range : range (fun a : C(Δ,Y) => f.comp a) = {a : C(Δ,X) | range a ⊆ range f} := by
  ext a
  constructor
  · rintro ⟨b,rfl⟩ _ ⟨t,rfl⟩
    exact ⟨b t,rfl⟩
  · exact lift_into f hf a

omit hf in
theorem single (j : ι → κ) (hj : Function.Injective j) (x y : ι) :
    Finsupp.single (j x) (1:Coeff) (j y) = Finsupp.single x 1 y := by
  classical
  simp [Finsupp.single_apply,hj.eq_iff]

variable (p : C(X,Target)) (r : ℕ)

theorem vertices (e : Arrow Y) (z : Y) :
    vertexBd p angleRoutes (character r) (Finsupp.single (push f e) 1) (f z) =
    vertexBd (p.comp f) angleRoutes (character r) (Finsupp.single e 1) z := by
  simp only [vertexBd,Finsupp.linearCombination_single,one_smul,Finsupp.sub_apply,
    Finsupp.smul_apply,push,vertex,single f hf.injective]
  rfl

theorem arrows (g : C(Δ,Y)) (e : Arrow Y) :
    faceBd p angleRoutes (character r) (Finsupp.single (f.comp g) 1) (push f e) =
    faceBd (p.comp f) angleRoutes (character r) (Finsupp.single g 1) e := by
  simp only [faceBd,Finsupp.linearCombination_single,one_smul,Finsupp.add_apply,
    Finsupp.sub_apply,Finsupp.smul_apply,arrow]
  rw [show (⟨_,_,Triangle.p (f.comp g)⟩ : Arrow X) =
      push f ⟨_,_,Triangle.p g⟩ from rfl,
    show (⟨_,_,Triangle.q (f.comp g)⟩ : Arrow X) =
      push f ⟨_,_,Triangle.q g⟩ from rfl,
    show (⟨_,_,Triangle.u (f.comp g)⟩ : Arrow X) =
      push f ⟨_,_,Triangle.u g⟩ from rfl]
  simp only [single (push f) (push_injective f hf)]
  rfl

def gauge (hf : IsEmbedding f) : (cells (p.comp f) r).all.Gauge (part p r (range f)) where
  g₂ := reindex (wt₂ (p.comp f) r) (wt₂ p r) _ (comp_injective f hf) _ (comp_range f hf)
    (fun _ => rfl)
  g₁ := reindex (wt₁ (p.comp f) r) (wt₁ p r) _ (push_injective f hf) _ (push_range f hf)
    (fun _ => rfl)
  g₀ := reindex (wt₀ (p.comp f) r) (wt₀ p r) f hf.injective _ rfl (fun _ => rfl)
  compat₂ a e := congrArg ((1:Coeff) * ·) (arrows f hf p r a.val e.val)
  compat₁ e x := congrArg ((1:Coeff) * ·) (vertices f hf p r e.val x.val)

end Restriction

def embeddingEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p : C(X,Target)) (r : ℕ) (f : C(Y,X)) (hf : IsEmbedding f) :
    (cells (p.comp f) r).all.H₁ ≃ₗ[Coeff] (part p r (range f)).H₁ :=
  (Restriction.gauge f p r hf).equiv

end
end WildKnot.Energy
