module

public import Simple.Natural
public import Simple.Region
public import Simple.BridgeInclusion

@[expose] public section

/-!
# The two ends of a track

The end complements embed in the track complement by fixing the time.
Projection to the spatial coordinates recovers the original phases.
For a narrow simplex, support in the lift of an end is exactly support
of its projected label in that end. Ordinary relative fillings therefore
identify the two completed homology groups with one common group.
-/

namespace WildKnot.Track
noncomputable section
open Set Topology unitInterval

variable (f : C(I,Curves)) (q : AngularAxis) {η : ℝ} (hp : 0 < η) (hs : η < 1/4)

private def meridian (p : Base) : Angle := Berry.angle (f (clip p.1),point p)

private theorem meridianAt {p : Base} (h : p ∈ domain f q) :
    ContinuousAt (meridian f) p := by
  have c : Continuous (fun y : Base => (f (clip y.1),point y)) :=
    (f.continuous.comp (clip_cont.comp continuous_fst)).prodMk point_cont
  exact (Berry.angle_cont (q := (f (clip p.1),point p)) h.2.2).comp
    (f := fun y : Base => (f (clip y.1),point y)) (x := p) c.continuousAt

private def phases : C(↥(domain f q),Energy.Target) where
  toFun x := (q.angle (point x.val),meridian f x.val)
  continuous_toFun := continuous_iff_continuousAt.mpr fun x =>
    ((q.continuousAt x.property.2.1).comp (f := fun x : ↥(domain f q) => point x.val)
      (x := x) (point_cont.comp continuous_subtypeVal).continuousAt).prodMk
      ((meridianAt f q x.property).comp (x := x) continuousAt_subtypeVal)

private def place : C(↥(domain f q),Angle × Base) where
  toFun x := (q.angle (point x.val),x.val)
  continuous_toFun := (phases f q).continuous.fst.prodMk continuous_subtypeVal

private theorem stable (k : ℤ) : MapsTo (Orbit.move k) (lifted f q) (lifted f q) := by
  intro p hp'
  refine ⟨hp'.1,?_⟩
  change ((p.1 + (k : ℝ) : ℝ) : Angle) = q.angle (point p.2)
  simpa using hp'.2

private def data (hp : 0 < η) (e : Bool) : Data η where
  hη := hp
  H := lifted f q
  G := liftedEnd f q e
  stableH := stable f q
  stableG k _ h := ⟨stable f q k h.1,h.2⟩
  phase y := meridian f y.2
  continuous _ h := ((meridianAt f q h.1).comp continuousAt_snd).continuousWithinAt
  invariant _ _ := rfl

private def labelMap (hp : 0 < η) (hs : η < 1/4) (e : Bool) :
    LabelMap (data f q hp e) ↥(domain f q) (phases f q) where
  place := place f q
  emb := IsEmbedding.of_comp (place f q).continuous continuous_snd IsEmbedding.subtypeVal
  over y := by
    constructor
    · intro h
      exact ⟨⟨y.2,h.1⟩,Prod.ext h.2.symm rfl⟩
    · rintro ⟨x,h⟩
      have hx : x.val = y.2 := congrArg Prod.snd h
      refine ⟨hx ▸ x.property,?_⟩
      rw [← hx]
      exact (congrArg Prod.fst h).symm
  phase y x h := congrArg (meridian f) (congrArg Prod.snd h).symm
  height _ := rfl
  bound := hs

private def atEnd (e : Bool) : Set ↥(domain f q) := {x | x.val.1 = endpoint e}

private theorem end_support (hp : 0 < η) (hs : η < 1/4) (e : Bool) {n : ℕ}
    (i : Index (data f q hp e).full (n+1)) :
    InGraph (data f q hp e) i.val ↔
      range ((labelMap f q hp hs e).labels.base i) ⊆ atEnd f q e := by
  let F := labelMap f q hp hs e
  have eq (u : Singular.PathModel.Δ (n+1)) : (F.base i u).val = (i.val.val u.val).2 :=
    F.place_snd i u
  constructor
  · rintro h _ ⟨u,rfl⟩
    obtain ⟨p,hp',he⟩ := h u.val u.property
    change (F.base i u).val.1 = endpoint e
    rw [eq,← he]
    exact hp'.2
  · intro h u hu
    let v : Singular.PathModel.Δ (n+1) := ⟨u,hu⟩
    obtain ⟨p,hp',he⟩ := i.property.1.inside u hu
    have hx : (F.base i v).val.1 = endpoint e := h (mem_range_self v)
    rw [eq] at hx
    refine ⟨p,⟨hp',?_⟩,he⟩
    change p = i.val.val u at he
    rw [he]
    exact hx

private theorem endpoint_mem (e : Bool) : endpoint e ∈ Icc (-1 : ℝ) 2 := by
  cases e <;> norm_num [endpoint]

private def endMap (e : Bool) :
    C(↥(Energy.domain (f (clip (endpoint e))) q),↥(domain f q)) where
  toFun x := ⟨(endpoint e,x.val.2,x.val.1),endpoint_mem e,x.property⟩
  continuous_toFun := by
    exact (continuous_const.prodMk
      (continuous_subtypeVal.snd.prodMk continuous_subtypeVal.fst)).subtype_mk _

private theorem end_emb (e : Bool) : IsEmbedding (endMap f q e) :=
  IsEmbedding.of_comp (endMap f q e).continuous
    (point_cont.comp continuous_subtypeVal) IsEmbedding.subtypeVal

private theorem end_range (e : Bool) : range (endMap f q e) = atEnd f q e := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    rfl
  · intro hx
    change x.val.1 = endpoint e at hx
    have h := x.property.2
    unfold free at h
    rw [hx] at h
    exact ⟨⟨point x.val,h⟩,Subtype.ext (Prod.ext hx.symm rfl)⟩

private theorem compare_end (hp : 0 < η) (hs : η < 1/4) (e : Bool) {r : ℕ}
    (T : Thin (data f q hp e) r) :
    Nonempty ((Energy.system (f (clip (endpoint e))) q r).H₁ ≃ₗ[Coeff]
      (Energy.cells (phases f q) r).all.H₁) := by
  let A := (labelMap f q hp hs e).labels
  have h := T.supported_comparison (A.part r (atEnd f q e))
    (end_support f q hp hs e (n := 2)) (end_support f q hp hs e (n := 1))
    (end_support f q hp hs e (n := 0))
  let S := A.sourceEquiv r (Energy.phases (f (clip (endpoint e))) q) (endMap f q e)
    (end_emb f q e) rfl _ (end_range f q e)
  exact ⟨S.trans ((LinearEquiv.ofBijective _ h.1).trans (A.equiv r))⟩

/-- The two endpoint systems have isomorphic completed first homology. -/
theorem compare (f : C(I,Curves)) (q : AngularAxis) {η : ℝ} (hp : 0 < η) (hs : η < 1/4)
    {r : ℕ} (hr : 0 < r) (cost : (r:ℝ)*η ≤ 3/32)
    (fill : ∀ e : Bool, ∀ n ≤ 2, ∀ b : ℝ,
      ∀ x ∈ Singular.onSet (n+1) (upper (b+η) ∩ lifted f q),
      Singular.boundary n x ∈ Singular.onSet n (upper (b+η) ∩ liftedEnd f q e) →
      Singular.BoundsRel (upper b ∩ lifted f q) (upper b ∩ liftedEnd f q e) x) :
    Nonempty ((Energy.system (f 0) q r).H₁ ≃ₗ[Coeff] (Energy.system (f 1) q r).H₁) := by
  have h₀ := compare_end f q hp hs false ⟨hr,cost,fill false⟩
  have h₁ := compare_end f q hp hs true ⟨hr,cost,fill true⟩
  have e₀ : clip (endpoint false) = 0 := Set.projIcc_of_le_left _ (by norm_num [endpoint])
  have e₁ : clip (endpoint true) = 1 := Set.projIcc_of_right_le _ (by norm_num [endpoint])
  rw [e₀] at h₀
  rw [e₁] at h₁
  exact ⟨h₀.some.trans h₁.some.symm⟩

end
end WildKnot.Track
