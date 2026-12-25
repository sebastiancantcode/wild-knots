module

public import WildKnot.GraphEnergyFinite

@[expose] public section

/-!
# Finiteness of degree zero on the region outside a cut

One can move every point into the overlap with a finite ball family by a path
of bounded angular loss. This gives a surjection on completed zeroth homology,
even if the part outside the ball family has no finite good cover of its own.
-/

namespace WildKnot.Energy
open Set Topology Chains PathBar PathBar.Total
noncomputable section

variable {X : Type} [TopologicalSpace X]

/-- Stop a path just before it first reaches the closed cut. -/
theorem joined_near_cut {C U Z : Set X} (hc : IsPathConnected C) (hz : IsClosed Z)
    (hu : IsOpen U) (hzu : Z ⊆ U) (hne : (C ∩ Z).Nonempty) {x : X} (hx : x ∈ C \ Z) :
    ∃ y ∈ U \ Z, JoinedIn (C \ Z) x y := by
  obtain ⟨z,hzc,hzz⟩ := hne
  obtain ⟨γ,hγ⟩ := hc.joinedIn _ hx.1 _ hzc
  have h1 : (1 : unitInterval) ∈ γ ⁻¹' Z := by simpa using hzz
  obtain ⟨t,ht,hleast⟩ := (hz.preimage γ.continuous).isCompact.exists_isLeast ⟨1,h1⟩
  have h0 : 0 < t := by
    apply unitInterval.pos_iff_ne_zero.mpr
    intro he
    subst t
    exact hx.2 (by simpa using ht)
  obtain ⟨v,hv,hsub⟩ := exists_Ioc_subset_of_mem_nhds
    ((hu.preimage γ.continuous).mem_nhds (show t ∈ γ ⁻¹' U from hzu ht)) ⟨0,h0⟩
  obtain ⟨u,hvu,hut⟩ := exists_between hv
  refine ⟨γ u,⟨hsub ⟨hvu,hut.le⟩,fun h => hut.not_ge (hleast h)⟩,?_,?_⟩
  · exact { toFun s := γ (u * s)
            continuous_toFun := γ.continuous.comp (continuous_const.mul continuous_id)
            source' := by simp
            target' := by simp }
  · intro s
    exact ⟨hγ _,fun h => (unitInterval.mul_le_left.trans_lt hut).not_ge (hleast h)⟩

/-- A short angular path loses at most one unit of height. -/
theorem short_edge_loss (p : C(X,Target)) {x y : X} (e : Path x y)
    (he : ∀ t, dist (p (e t)).1 (p x).1 ≤ 1/8) :
    height (p x) - 1 ≤ edgeMin p e := by
  let a (v : ↥(range e)) := (p v.val).1 - (p x).1
  have ha (v : ↥(range e)) : ‖a v‖ ≤ 1/8 := by
    obtain ⟨t,ht⟩ := v.property
    unfold a
    rw [← ht, ← dist_eq_norm]
    exact he t
  have hcont : Continuous a := (p.continuous.comp continuous_subtypeVal).fst.sub continuous_const
  let g : C(↥(range e),ℝ) := ⟨fun v => height (p x) + Window.diff (a v),
    continuous_iff_continuousAt.mpr fun v =>
      continuousAt_const.add ((Window.diff_cont ((ha v).trans_lt (by norm_num))).comp_of_eq
        hcont.continuousAt rfl)⟩
  have hg (v) : (g v : Angle) = (p v.val).1 := by
    change ((height (p x) + Window.diff (a v) : ℝ) : Angle) = _
    rw [AddCircle.coe_add,height_coe,Window.diff_coe]
    exact add_sub_cancel _ _
  have hb (v w) : g v - g w ≤ 1 := by
    have H (u) := abs_le.mp ((Window.diff_norm (a u)).trans_le (ha u))
    change (height (p x) + Window.diff (a v)) - (height (p x) + Window.diff (a w)) ≤ 1
    linarith [(H v).2,(H w).1]
  exact edge_loss hg hb (Subset.rfl : range e ⊆ range e)

/-- The paths need not vary continuously. The uniform lower bound on height
allows the operator on generators to act on completed chains. -/
theorem reduce_zero_of_paths (p : C(X,Target)) (r : ℕ) {U : Set X} {L : ℝ}
    (h : ∀ x, ∃ y ∈ U, ∃ e : Path x y, height (p x) - L ≤ edgeMin p e) :
    ∀ w : space (wt₀ p r), ∃ b : space (wt₁ p r), w - onArrows p r b ∈ supported (wt₀ p r) U := by
  classical
  choose y hy e he using h
  let f (x : ↥(univ : Set X)) : Arrow X := ⟨x.val,y x.val,e x.val⟩
  have hb (x : ↥(univ : Set X)) : wt₀ p r x.val + -(L * r) ≤ wt₁ p r (f x) := by
    unfold wt₀ wt₁
    rw [← sub_eq_add_neg,← sub_mul]
    exact mul_le_mul_of_nonneg_right (he x.val) (Nat.cast_nonneg r)
  let K : Operator (wt₀ p r) (wt₁ p r) (-(L * r)) := sparseColumn f (-1) (by simp) hb
  have hk (x : X) (j : X) (hj : j ∉ U) :
      (onArrows p r (K.linear (atom (wt₀ p r) x))).val j = (atom (wt₀ p r) x).val j := by
    have hn : j ≠ y x := fun h => hj (h.symm ▸ hy x)
    have ha : K.linear (atom (wt₀ p r) x) =
        -atom (wt₁ p r) (⟨x,y x,e x⟩ : Arrow X) := by
      unfold K
      rw [sparseColumn_atom _ _ _ _ ⟨x,trivial⟩]
      exact neg_one_smul Coeff (atom (wt₁ p r) (f ⟨x,trivial⟩))
    rw [ha,map_neg,vertex_atom,Submodule.coe_neg,Pi.neg_apply,Submodule.coe_sub,Pi.sub_apply,
      Submodule.coe_smul,Pi.smul_apply,atom_val,ite_eq_right hn,smul_zero,zero_sub,neg_neg]
  intro w
  exact ⟨K.linear w, (cells p r).all.reduced_vertex U K (fun i _ => hk i) w
    (fun _ h => (h trivial).elim)⟩

/-- If all vertices can reach a single vertex with uniformly bounded height loss,
and that vertex is a boundary, every completed zero-chain is a boundary. -/
theorem zero_of_paths (p : C(X,Target)) (r : ℕ) (y : X) (L : ℝ)
    (h : ∀ x, ∃ e : Path x y, height (p x) - L ≤ edgeMin p e)
    (hy : ∃ c, onArrows p r c = atom (wt₀ p r) y) :
    Function.Surjective (cells p r).all.complex.d₁ := by
  classical
  intro x
  obtain ⟨b,hb⟩ := reduce_zero_of_paths p r (U := {y}) (L := L)
    (fun i => ⟨y,rfl,h i⟩) x.val
  obtain ⟨c,hc⟩ := hy
  let x₀ : space (wt₀ p r) := x.val
  let w : space (wt₀ p r) := x₀ - onArrows p r b
  have hw : w.val y • atom (wt₀ p r) y = w := by
    apply Subtype.ext
    funext i
    rw [Submodule.coe_smul,Pi.smul_apply,atom_val]
    by_cases hi : i = y
    · simp [hi]
    · rw [ite_eq_right hi,smul_zero]
      exact (hb i hi).symm
  refine ⟨⟨w.val y • c + b,fun _ h => (h trivial).elim⟩,Subtype.ext ?_⟩
  change onArrows p r (w.val y • c + b) = x.val
  rw [map_add,map_smul,hc,hw]
  exact sub_add_cancel x₀ _

theorem surjective_zero_of_paths (p : C(X,Target)) (r : ℕ) {U : Set X} {L : ℝ}
    (h : ∀ x, ∃ y ∈ U, ∃ e : Path x y, height (p x) - L ≤ edgeMin p e) :
    ∃ F : MV.Map (part p r U).complex (cells p r).all.complex, Function.Surjective F.induced₀ := by
  let V := (cells p r).all
  let F : MV.Map (part p r U).complex V.complex := {
    f₂ := Submodule.inclusion (supported_mono _ (subset_univ _))
    f₁ := Submodule.inclusion (supported_mono _ (subset_univ _))
    f₀ := Submodule.inclusion (supported_mono _ (subset_univ _))
    comm₁ _ := rfl
    comm₂ _ := rfl }
  refine ⟨F,?_⟩
  intro z
  obtain ⟨w,rfl⟩ := Submodule.mkQ_surjective (LinearMap.range V.complex.d₁) z
  obtain ⟨c,hw⟩ := reduce_zero_of_paths p r h w.val
  let b : V.complex.C₁ := ⟨c,fun _ h => (h trivial).elim⟩
  let u : (part p r U).complex.C₀ := ⟨_,hw⟩
  refine ⟨Submodule.Quotient.mk u,?_⟩
  rw [MV.Map.induced₀_mk]
  change (LinearMap.range V.complex.d₁).mkQ (w - V.complex.d₁ b) = _
  have hz : (LinearMap.range V.complex.d₁).mkQ (V.complex.d₁ b) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨b,rfl⟩
  rw [map_sub,hz,sub_zero]

theorem finite_zero_of_paths (p : C(X,Target)) (r : ℕ) {U : Set X} {L : ℝ}
    (hf : Module.Finite Coeff (part p r U).complex.H₀)
    (h : ∀ x, ∃ y ∈ U, ∃ e : Path x y, height (p x) - L ≤ edgeMin p e) :
    Module.Finite Coeff (cells p r).all.complex.H₀ := by
  obtain ⟨F,hF⟩ := surjective_zero_of_paths p r h
  exact Module.Finite.of_surjective F.induced₀ hF

theorem subsingleton_zero_of_paths (p : C(X,Target)) (r : ℕ) {U : Set X} {L : ℝ}
    (hf : Subsingleton (part p r U).complex.H₀)
    (h : ∀ x, ∃ y ∈ U, ∃ e : Path x y, height (p x) - L ≤ edgeMin p e) :
    Subsingleton (cells p r).all.complex.H₀ := by
  obtain ⟨F,hF⟩ := surjective_zero_of_paths p r h
  exact hF.subsingleton

theorem chamberH0_adjusted {H Z : Set (ℂ × ℝ)} {s : BallFamily} {q : AngularAxis}
    (hZ : IsClosed Z) (hzs : Z ⊆ s.inner) (hs : s.inner ⊆ H) (cover : ConvexCover Zᶜ)
    (domain : H ⊆ q.domain) (g : C(Ambient,ℝ)) {B : ℝ} (hb : ∀ x, ‖g x‖ ≤ B)
    (rooms : ∀ x ∈ H, ∃ C ⊆ H, x ∈ C ∧ IsPathConnected C ∧ (C ∩ Z).Nonempty ∧
      (∀ y ∈ C, dist (q.angle y + (g y : Angle)) (q.angle x + (g x : Angle)) ≤ 1/8))
    (p : C(↥(H \ Z),Target)) (hp : ∀ x, (p x).1 = q.angle x.val + (g x.val : Angle)) (r : ℕ) :
    Module.Finite Coeff (cells p r).all.complex.H₀ := by
  have hi : s.inner \ Z ⊆ H \ Z := fun _ hx => ⟨hs hx.1,hx.2⟩
  apply finite_zero_of_paths p r (L := 1) (U := Subtype.val ⁻¹' (s.inner \ Z))
  · obtain ⟨T,hT⟩ := ConvexCover.axis q
    obtain ⟨A⟩ := ((hT.refine (ConvexCover.balls s) (hs.trans domain)).inter cover).adjusted g hb
      (p.comp (ContinuousMap.inclusion hi)) (fun _ => hp _)
    have hfin : Module.Finite Coeff (cells (p.comp (ContinuousMap.inclusion hi)) r).all.complex.H₀ :=
      (A.zero_bound r).1
    exact Module.Finite.equiv (inclusionEquiv₀ r p hi)
  · intro x
    obtain ⟨C,hC,hx,hc,hne,hd⟩ := rooms x.val x.property.1
    obtain ⟨y,hy,γ,hγ⟩ := joined_near_cut hc hZ s.isOpen hzs hne ⟨hx,x.property.2⟩
    let z : ↥(H \ Z) := ⟨y,hi hy⟩
    let e : Path x z := {
      toFun t := ⟨γ t,hC (hγ t).1,(hγ t).2⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
    refine ⟨z,hy,e,short_edge_loss p e ?_⟩
    intro t
    rw [hp,hp]
    exact hd _ (hγ t).1

theorem chamberH0 {H Z : Set (ℂ × ℝ)} {s : BallFamily} {q : AngularAxis}
    (hZ : IsClosed Z) (hzs : Z ⊆ s.inner) (hs : s.inner ⊆ H) (cover : ConvexCover Zᶜ)
    (domain : H ⊆ q.domain)
    (rooms : ∀ x ∈ H, ∃ C ⊆ H, x ∈ C ∧ IsPathConnected C ∧ (C ∩ Z).Nonempty ∧
      (∀ y ∈ C, dist (q.angle y) (q.angle x) ≤ 1/8))
    (p : C(↥(H \ Z),Target)) (hp : ∀ x, (p x).1 = q.angle x.val) (r : ℕ) :
    Module.Finite Coeff (cells p r).all.complex.H₀ := by
  refine chamberH0_adjusted hZ hzs hs cover domain 0 (B := 0) (by simp) ?_ p ?_ r
  · simpa using rooms
  · simpa using hp

end
end WildKnot.Energy
