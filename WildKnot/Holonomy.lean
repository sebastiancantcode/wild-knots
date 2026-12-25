module

public import WildKnot.PathBar
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

/-!
# Holonomy from locally constant transitions

Chart labels take values in an arbitrary group. They need not be continuous
individually. On overlaps the quotient of two labels is locally constant.
Their changes along paths therefore give a well-defined holonomy in the
group, with multiplication in traversal order.
-/

open Topology Set Filter unitInterval

namespace WildKnot.Holonomy
noncomputable section

/-- Local labels with locally constant transition functions. -/
structure Atlas (X G J : Type) [TopologicalSpace X] [Group G] where
  U : J → Set X
  f : J → X → G
  isOpen : ∀ i, IsOpen (U i)
  cover : ∀ x, ∃ i, x ∈ U i
  transition : ∀ i j x, x ∈ U i → x ∈ U j →
    ∀ᶠ y in 𝓝 x, f i y * (f j y)⁻¹ = f i x * (f j x)⁻¹

namespace Atlas
variable {X G J : Type} [TopologicalSpace X] [Group G] (A : Atlas X G J)
variable {x y z : X}

/-- A separate type for the fiber, carrying the discrete topology even if
the label group already has a different topology. -/
def Sheet (G : Type) := G

instance : TopologicalSpace (Sheet G) := ⊥
instance : DiscreteTopology (Sheet G) := ⟨rfl⟩

/-- The transition rule is right multiplication by the label quotient. -/
def bundle : FiberBundleCore J X (Sheet G) where
  baseSet := A.U
  isOpen_baseSet := A.isOpen
  indexAt x := (A.cover x).choose
  mem_baseSet_at x := (A.cover x).choose_spec
  coordChange i j x u := (show G from u) * (A.f i x * (A.f j x)⁻¹)
  coordChange_self i x _ v := by unfold Sheet at *; simp
  coordChange_comp i j k x _ v := by unfold Sheet at *; simp [mul_assoc]
  continuousOn_coordChange i j := by
    rintro ⟨x,g⟩ ⟨⟨hi,hj⟩,_⟩
    apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := (show Sheet G from
      (show G from g) * (A.f i x * (A.f j x)⁻¹)))).congr_of_eventuallyEq
    have hg : ∀ᶠ p : X × Sheet G in 𝓝 (x,g), p.2 = g := by
      have hs := continuous_snd.tendsto (x,g)
      rw [nhds_discrete (Sheet G)] at hs
      exact tendsto_pure.mp hs
    filter_upwards [hg,(continuous_fst.tendsto (x,g)).eventually
      (A.transition i j x hi hj)] with p hp he
    change p.2 = g at hp
    change A.f i p.1 * (A.f j p.1)⁻¹ = _ at he
    dsimp
    rw [hp,he]

theorem cov : IsCoveringMap A.bundle.proj := FiberBundle.isCoveringMap

/-- The physical sheet of a point expressed in the preferred local coordinates. -/
def label (e : A.bundle.TotalSpace) : G :=
  (show G from e.snd) * A.f (A.bundle.indexAt e.proj) e.proj

def start (x : X) : ↥(A.bundle.proj ⁻¹' {x}) :=
  ⟨⟨x,show G from (A.f (A.bundle.indexAt x) x)⁻¹⟩,rfl⟩

@[simp] theorem label_start (x : X) : A.label (A.start x).val = 1 :=
  inv_mul_cancel _

theorem chart_value (i : J) (e : A.bundle.TotalSpace) :
    (show G from (A.bundle.localTriv i e).2) = A.label e * (A.f i e.proj)⁻¹ := by
  rw [label,mul_assoc]
  rfl

/-- A continuous path upstairs has locally constant chart coordinates. -/
theorem coordinates (e : C(I,A.bundle.TotalSpace)) (i : J) (t : I)
    (ht : (e t).proj ∈ A.U i) :
    ∀ᶠ u in 𝓝 t, A.label (e u) * (A.f i (e u).proj)⁻¹ =
      A.label (e t) * (A.f i (e t).proj)⁻¹ := by
  simp only [← A.chart_value]
  have ht' : e t ∈ (A.bundle.localTriv i).source := ht
  have hc := (((A.bundle.localTriv i).toOpenPartialHomeomorph.continuousAt ht').comp
    (e.continuousAt (x := t))).snd
  rw [ContinuousAt,nhds_discrete (Sheet G)] at hc
  exact tendsto_pure.mp hc

open Path.Homotopic.Quotient

/-- The physical sheet along a lifted path. -/
def follow (p : Path x y) (e : ↥(A.bundle.proj ⁻¹' {x})) (t : I) : G :=
  A.label (A.cov.liftPath p.toContinuousMap e.val (p.source.trans e.property.symm) t)

@[simp] theorem follow_zero (p : Path x y) (e : ↥(A.bundle.proj ⁻¹' {x})) :
    A.follow p e 0 = A.label e.val := by
  rw [follow,A.cov.liftPath_zero]

theorem follow_one (p : Path x y) (e : ↥(A.bundle.proj ⁻¹' {x})) :
    A.follow p e 1 = A.label (A.cov.monodromy (Path.Homotopic.Quotient.mk p) e).val := rfl

theorem follow_chart (p : Path x y) (e : ↥(A.bundle.proj ⁻¹' {x}))
    (i : J) (t : I) (ht : p t ∈ A.U i) :
    ∀ᶠ u in 𝓝 t, A.follow p e u * (A.f i (p u))⁻¹ =
      A.follow p e t * (A.f i (p t))⁻¹ := by
  let l := A.cov.liftPath p.toContinuousMap e.val (p.source.trans e.property.symm)
  have he : ∀ t, (l t).proj = p t := fun t =>
    congrFun (A.cov.liftPath_lifts _ _ (p.source.trans e.property.symm)) t
  have h := A.coordinates l i t (by rw [he]; exact ht)
  simp only [he] at h
  exact h

/-- Holonomy of a path in traversal order. -/
def travel (p : Path x y) : G := A.follow p (A.start x) 1

/-- To compute transport it suffices to exhibit one locally compatible
sheet function, using any convenient chart at each time. -/
theorem travel_eq (p : Path x y) (v : I → G)
    (h : ∀ t : I, ∃ i, p t ∈ A.U i ∧
      ∀ᶠ u in 𝓝 t, v u * (A.f i (p u))⁻¹ = v t * (A.f i (p t))⁻¹) :
    A.travel p = (v 0)⁻¹ * v 1 := by
  let w := A.follow p (A.start x)
  have hc : IsLocallyConstant fun t => v t * (w t)⁻¹ := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    obtain ⟨i,hi,hv⟩ := h t
    filter_upwards [hv,A.follow_chart p (A.start x) i t hi] with u hu hw
    have hadd (a b c : G) : a * c⁻¹ * (b * c⁻¹)⁻¹ = a * b⁻¹ := by
      simp [mul_assoc]
    exact (hadd (v u) (w u) (A.f i (p u))).symm.trans
      ((congrArg₂ (fun a b : G => a * b⁻¹) hu hw).trans (hadd _ _ _))
  have he := hc.apply_eq_of_preconnectedSpace 0 1
  change v 0 * (w 0)⁻¹ = v 1 * (A.travel p)⁻¹ at he
  have hw : w 0 = 1 := by simp [w]
  rw [hw,inv_one,mul_one] at he
  exact (eq_inv_mul_iff_mul_eq.mpr (eq_mul_inv_iff_mul_eq.mp he))

theorem travel_chart (p : Path x y) (i : J) (hp : range p ⊆ A.U i) :
    A.travel p = (A.f i x)⁻¹ * A.f i y := by
  have h := A.travel_eq p (fun t => A.f i (p t)) (by
    intro t
    exact ⟨i,hp (mem_range_self t),Eventually.of_forall (by simp)⟩)
  simpa using h

theorem monodromy_label (p : Path x y) (e : ↥(A.bundle.proj ⁻¹' {x})) :
    A.label (A.cov.monodromy (Path.Homotopic.Quotient.mk p) e).val = A.label e.val * A.travel p := by
  have h := A.travel_eq p (A.follow p e) (by
    intro t
    obtain ⟨i,hi⟩ := A.cover (p t)
    exact ⟨i,hi,A.follow_chart p e i t hi⟩)
  rw [A.follow_zero,A.follow_one] at h
  exact (eq_inv_mul_iff_mul_eq.mp h).symm

theorem travel_homotopic {p q : Path x y} (hp : p.Homotopic q) :
    A.travel p = A.travel q := by
  rw [travel,travel,follow_one,follow_one,eq.mpr hp]

@[simp] theorem travel_refl (x : X) : A.travel (Path.refl x) = 1 := by
  rw [travel,follow_one,mk_refl,A.cov.monodromy_refl]
  exact A.label_start x

theorem travel_trans (p : Path x y) (q : Path y z) :
    A.travel (p.trans q) = A.travel p * A.travel q := by
  rw [travel,follow_one,mk_trans,A.cov.monodromy_trans_apply,A.monodromy_label q]
  rfl

/-- A genuine homomorphism from the fundamental group with traversal-order
multiplication. -/
def hom (b : X) : PathBar.Loops b →* G where
  toFun g := A.travel (PathBar.rep g)
  map_one' := by
    refine (A.travel_homotopic (q := Path.refl b) ?_).trans (A.travel_refl b)
    apply eq.mp
    rw [PathBar.mk_rep,mk_refl]
    rfl
  map_mul' g h := (A.travel_homotopic (PathBar.rep_mul g h)).symm.trans (A.travel_trans _ _)

@[simp] theorem hom_path (p : Path x x) :
    A.hom x (MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) = A.travel p := by
  apply A.travel_homotopic
  apply eq.mp
  rw [PathBar.mk_rep]
  rfl

@[simp] theorem travel_symm (p : Path x y) : A.travel p.symm = (A.travel p)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← A.travel_trans, A.travel_homotopic (Path.Homotopic.trans_symm p),A.travel_refl]

/-- Every point of a clear region admits a chart that is locally constant
on that region. -/
def Flat (S : Set X) : Prop :=
  ∀ x ∈ S, ∃ i, x ∈ A.U i ∧ ∀ᶠ y in 𝓝 x, y ∈ S → A.f i y = A.f i x

/-- A path across a single wall, with endpoints in the clear region. -/
def SingleWall (S : Set X) (g : G) : Prop :=
  ∃ i x y, x ∈ S ∧ y ∈ S ∧ JoinedIn (A.U i) x y ∧
    ((A.f i x)⁻¹ * A.f i y = g ∨ (A.f i x)⁻¹ * A.f i y = g⁻¹)

theorem travel_clear {S : Set X} (hs : A.Flat S) (p : Path x y)
    (hp : ∀ t, p t ∈ S) : A.travel p = 1 := by
  rw [A.travel_eq p (fun _ => 1) ?_, inv_one, one_mul]
  intro t
  obtain ⟨i,hi,he⟩ := hs _ (hp t)
  refine ⟨i,hi,?_⟩
  filter_upwards [(p.continuous.tendsto t).eventually he] with s h
  rw [h (hp s)]

/-- Connect both ends of the crossing to the basepoint by clear paths.
The resulting loop realizes the wall letter or its inverse. -/
theorem wall_mem {S : Set X} {b : X} (hs : A.Flat S)
    (join : ∀ x ∈ S, JoinedIn S b x) {g : G} (wall : A.SingleWall S g) :
    g ∈ (A.hom b).range := by
  obtain ⟨i,x,y,hx,hy,⟨p,hp⟩,hg⟩ := wall
  obtain ⟨u,hu⟩ := join x hx
  obtain ⟨v,hv⟩ := (join y hy).symm
  have hm : (A.f i x)⁻¹ * A.f i y ∈ (A.hom b).range := by
    refine MonoidHom.mem_range.mpr ⟨MulOpposite.op
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((u.trans p).trans v))),?_⟩
    rw [hom_path,travel_trans,travel_trans,A.travel_clear hs u hu,A.travel_clear hs v hv,
      one_mul,mul_one,A.travel_chart p i (range_subset_iff.mpr hp)]
  rcases hg with rfl | hg
  · exact hm
  · rw [hg] at hm
    exact (A.hom b).range.inv_mem_iff.mp hm

end Atlas
end
end WildKnot.Holonomy
