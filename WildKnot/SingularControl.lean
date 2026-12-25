module

public import WildKnot.SingularSmall

@[expose] public section

/-!
# Local control on finite singular chains

A control on X is any family of subsets containing a relative neighborhood
of each point. No finiteness or uniform mesh assumption is required.
A simplex is controlled if its entire image is in X and lies in one member.
Controls can be combined to constrain several coordinates at once.
-/

namespace WildKnot.Singular
noncomputable section
open Set Filter Topology

variable {E : Type} {X : Set E}

structure Control [TopologicalSpace E] (X : Set E) where
  allowed : Set E → Prop
  neighborhoods : ∀ x ∈ X, ∃ U, allowed U ∧ U ∈ 𝓝[X] x

namespace Control

section Topology
variable [TopologicalSpace E]

def all (X : Set E) : Control X where
  allowed _ := True
  neighborhoods _ _ := ⟨univ,trivial,univ_mem⟩

def joint (F G : Control X) : Control X where
  allowed W := ∃ U V, F.allowed U ∧ G.allowed V ∧ W = U ∩ V
  neighborhoods x hx := by
    obtain ⟨U,hU,hu⟩ := F.neighborhoods x hx
    obtain ⟨V,hV,hv⟩ := G.neighborhoods x hx
    exact ⟨_,⟨U,V,hU,hV,rfl⟩,inter_mem hu hv⟩

def ofCover {ι : Type*} (U : ι → Set E) (ho : ∀ i, IsOpen (U i)) (hc : X ⊆ ⋃ i, U i) :
    Control X where
  allowed V := ∃ i, V = U i
  neighborhoods x hx := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hc hx)
    exact ⟨_,⟨i,rfl⟩,mem_nhdsWithin_of_mem_nhds ((ho i).mem_nhds hi)⟩

/-- A pointwise bound on the diameter measured by a continuous observable.
Each witness is a ball about a point in the simplex's ambient region. -/
def mesh {Z : Type*} [PseudoMetricSpace Z] (f : E → Z) (hf : ContinuousOn f X)
    (δ : E → ℝ) (hδ : ∀ x ∈ X, 0 < δ x) : Control X where
  allowed U := ∃ x ∈ X, U = f ⁻¹' Metric.ball (f x) (δ x)
  neighborhoods x hx :=
    ⟨_,⟨x,hx,rfl⟩,hf x hx (Metric.ball_mem_nhds _ (hδ x hx))⟩

def Refines (F G : Control X) : Prop :=
  ∀ U, F.allowed U → ∃ V, G.allowed V ∧ U ∩ X ⊆ V

theorem refines_all (F : Control X) : F.Refines (all X) :=
  fun _ _ => ⟨univ,trivial,subset_univ _⟩

theorem joint_left (F G : Control X) : (F.joint G).Refines F := by
  rintro _ ⟨U,V,hU,_,rfl⟩
  exact ⟨U,hU,fun _ hx => hx.1.1⟩

theorem joint_right (F G : Control X) : (F.joint G).Refines G := by
  rintro _ ⟨U,V,_,hV,rfl⟩
  exact ⟨V,hV,fun _ hx => hx.1.2⟩

end Topology

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {m n : ℕ} {F G : Control X}

/-- Only the support matters, so cancellation is harmless. -/
def chains (F : Control X) (n : ℕ) : Submodule ℚ (Chain E n) where
  carrier := {x | ∀ σ ∈ x.support, σ.Within X ∧ ∃ U, F.allowed U ∧ σ.Within U}
  zero_mem' := by simp
  add_mem' := by
    classical
    intro x y hx hy σ h
    exact (Finset.mem_union.mp (Finsupp.support_add h)).elim (hx σ) (hy σ)
  smul_mem' _ _ hx σ h := hx σ (Finsupp.support_smul h)

theorem support (F : Control X) : F.chains n ≤ onSet n X := fun _ hx σ h => (hx σ h).1

theorem all_chains (X : Set E) (n : ℕ) : (all X).chains n = onSet n X := by
  apply le_antisymm (support _)
  exact fun _ hx σ h => ⟨hx σ h,X,trivial,hx σ h⟩

theorem Refines.le (h : F.Refines G) : F.chains n ≤ G.chains n := by
  intro x hx σ hσ
  obtain ⟨hX,U,hU,hu⟩ := hx σ hσ
  obtain ⟨V,hV,hv⟩ := h U hU
  exact ⟨hX,V,hV,fun u hu' => hv ⟨hu _ hu',hX _ hu'⟩⟩

theorem joint_chains (F G : Control X) (n : ℕ) :
    (F.joint G).chains n = F.chains n ⊓ G.chains n := by
  apply le_antisymm (le_inf (F.joint_left G).le (F.joint_right G).le)
  intro x hx σ hσ
  obtain ⟨hX,U,hU,hu⟩ := hx.1 σ hσ
  obtain ⟨_,V,hV,hv⟩ := hx.2 σ hσ
  exact ⟨hX,U ∩ V,⟨U,V,hU,hV,rfl⟩,fun u h => ⟨hu u h,hv u h⟩⟩

theorem chains_map (T : Chain E m →ₗ[ℚ] Chain E n)
    (hT : ∀ A, ∀ x ∈ onSet m A, T x ∈ onSet n A)
    {x : Chain E m} (hx : x ∈ F.chains m) : T x ∈ F.chains n := by
  have e : x = ∑ σ ∈ x.support, x σ • gen σ := by
    simpa only [gen,Finsupp.smul_single_one,Finsupp.sum] using x.sum_single.symm
  rw [e,map_sum]
  apply (F.chains n).sum_mem
  intro σ hσ
  rw [map_smul]
  apply (F.chains n).smul_mem
  obtain ⟨hX,U,hU,hu⟩ := hx σ hσ
  exact fun τ hτ => ⟨hT X _ (gen_mem hX) τ hτ,U,hU,hT U _ (gen_mem hu) τ hτ⟩

theorem chains_op (p : Affine.C m n) {x : Chain E m} (hx : x ∈ F.chains m) :
    op p x ∈ F.chains n :=
  chains_map _ (fun _ _ h => op_mem _ h) hx

theorem chains_boundary {x : Chain E (n+1)} (hx : x ∈ F.chains (n+1)) :
    boundary n x ∈ F.chains n :=
  chains_map _ (fun _ _ h => boundary_mem h) hx

theorem chains_iterate {x : Chain E n} (hx : x ∈ F.chains n) (k : ℕ) :
    (subdivide n)^[k] x ∈ F.chains n := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply'];exact chains_op _ ih

/-- Subdivision is eventually subordinate to any prescribed local control. -/
theorem eventually_chains (F : Control X) {x : Chain E (n+1)} (hx : x ∈ onSet (n+1) X) :
    ∀ᶠ k : ℕ in atTop, (subdivide (n+1))^[k] x ∈ F.chains (n+1) := by
  have local_cover (p : X) :
      ∃ V : Set E, IsOpen V ∧ p.val ∈ V ∧ ∃ U, F.allowed U ∧ V ∩ X ⊆ U := by
    obtain ⟨U,hU,hu⟩ := F.neighborhoods p p.property
    obtain ⟨W,hW,hw⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hu
    obtain ⟨V,hv,ho,hp⟩ := mem_nhds_iff.mp hW
    exact ⟨V,ho,hp,U,hU,fun _ h => hw ⟨hv h.1,h.2⟩⟩
  choose V ho hp hv using local_cover
  have hi : X ⊆ ⋃ i, V i := fun p h => mem_iUnion.mpr ⟨⟨p,h⟩,hp _⟩
  let e := Function.Embedding.refl E
  have he : IsEmbedding e := IsEmbedding.id
  have he' (U : Set E) : e '' U = U := image_id _
  have hc := eventually_small he V ho x (show x ∈ onSet _ (e '' ⋃ i, V i) by
    rw [he']; exact fun σ hσ u hu => hi (hx σ hσ u hu))
  rw [← all_chains] at hx
  filter_upwards [hc] with k hk
  intro σ hσ
  have hX := (all X).support (chains_iterate hx k) σ hσ
  obtain ⟨i,hi⟩ := hk σ hσ
  rw [he'] at hi
  obtain ⟨U,hU,hu⟩ := hv i
  exact ⟨hX,U,hU,fun u h => hu ⟨hi u h,hX u h⟩⟩

end Control
end
end WildKnot.Singular
