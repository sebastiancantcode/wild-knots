module

public import WildKnot.Standard

@[expose] public section

/-!
# Lifting and inserting a parametrized tube

A single embedded tube with a real angular correction suffices to construct
all stages. The lift is taken on the whole tube before restricting each
fiber and compressing the image in its parent. We allow a change of framing
by any fiber-preserving homeomorphism fixing the central circle.
-/

open Topology
open Set (range)

namespace WildKnot.TubeLift
open Standard
noncomputable section

abbrev Solid := Angle × Disk

def axis : C(Angle, Solid) := ⟨fun u => (u,center), continuous_id.prodMk continuous_const⟩

theorem axis_emb : IsEmbedding axis :=
  (axis.continuous.isClosedEmbedding fun _ _ e => congrArg Prod.fst e).isEmbedding

def productMap (F : C(Solid, ℝ)) (Z : C(Solid, Disk)) : C(Solid, Solid) :=
  ⟨fun p => (p.1 + (F p : Angle), Z p),
    (continuous_fst.add ((AddCircle.continuous_mk' _).comp F.continuous)).prodMk Z.continuous⟩

/-- Product parametrization of a winding-one tube. The angular correction is
specified on the whole tube. -/
structure Tube where
  F : C(Solid, ℝ)
  Z : C(Solid, Disk)
  emb : IsEmbedding (productMap F Z)

/-- A reparametrization of the fibers, used to select a framing. -/
structure Framing where
  change : Solid ≃ₜ Solid
  first : ∀ p, (change p).1 = p.1
  core : ∀ u, change (axis u) = axis u

def noTwist : Framing := ⟨Homeomorph.refl _, fun _ => rfl, fun _ => rfl⟩

/-- Strict radial compression of the disk. -/
structure Scale where
  g : C(Disk, Disk)
  emb : IsEmbedding g
  fix : g center = center
  radial : ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ x : Disk, (g x).val = a • x.val

def Scale.map (a : Scale) : C(Solid, Solid) :=
  ⟨fun x => (x.1, a.g x.2), continuous_fst.prodMk (a.g.continuous.comp continuous_snd)⟩

theorem Scale.embedding (a : Scale) : IsEmbedding a.map := IsEmbedding.id.prodMap a.emb

theorem Scale.strict (a : Scale) (x : Disk) : dist (a.g x) center < 1 := by
  obtain ⟨s,hs,hu,hv⟩ := a.radial
  have hx := Standard.norm_le x
  change dist (a.g x).val (0 : ℂ) < 1
  rw [dist_zero_right,hv,norm_smul,Real.norm_eq_abs,abs_of_pos hs]
  exact lt_of_le_of_lt (mul_le_of_le_one_right hs.le hx) hu

theorem Scale.small {ε : ℝ} (he : 0 < ε) :
    ∃ a : Scale, ∀ x, dist (a.g x) center < ε := by
  obtain ⟨g,hg,hc,hs,hr⟩ := Standard.shrink ε he
  exact ⟨⟨g,hg,hc,hr⟩,hs⟩

namespace Tube

variable (P : Tube)

abbrev original := productMap P.F P.Z
abbrev f := P.F.comp axis
abbrev z := P.Z.comp axis

theorem pattern : IsEmbedding (Lift.base P.f P.z) := P.emb.comp axis_emb

def lift (r : ℕ) : C(Solid,Solid) where
  toFun p := (p.1 + ((P.F (Lift.cover r p) / (r : ℝ) : ℝ) : Angle), P.Z (Lift.cover r p))
  continuous_toFun := by
    have h : Continuous (Lift.cover (Z := Disk) r) :=
      (continuous_fst.nsmul r).prodMk continuous_snd
    exact (continuous_fst.add ((AddCircle.continuous_mk' _).comp
      ((P.F.continuous.comp h).div_const _))).prodMk (P.Z.continuous.comp h)

theorem projects {r : ℕ} (hr : 0 < r) (p : Solid) :
    Lift.cover r (P.lift r p) = P.original (Lift.cover r p) := by
  apply Prod.ext
  · change r • (p.1 + ((P.F (Lift.cover r p) / (r : ℝ) : ℝ) : Angle)) =
      r • p.1 + (P.F (Lift.cover r p) : Angle)
    rw [smul_add, Lift.cancel hr]
  · rfl

theorem embeds {r : ℕ} (hr : 0 < r) : IsEmbedding (P.lift r) := by
  apply IsClosedEmbedding.isEmbedding
  apply (P.lift r).continuous.isClosedEmbedding
  intro p q he
  have h := congrArg (Lift.cover r) he
  rw [P.projects hr, P.projects hr] at h
  have hp : Lift.cover r p = Lift.cover r q := P.emb.injective h
  apply Prod.ext
  · have h₁ : p.1 + ((P.F (Lift.cover r p) / (r : ℝ) : ℝ) : Angle) =
        q.1 + ((P.F (Lift.cover r q) / (r : ℝ) : ℝ) : Angle) := congrArg Prod.fst he
    rw [hp] at h₁
    exact add_right_cancel h₁
  · exact (congrArg Prod.snd hp : (Lift.cover r p).2 = (Lift.cover r q).2)

theorem full_preimage {r : ℕ} (hr : 0 < r) :
    range (P.lift r) = Lift.cover r ⁻¹' range P.original := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨Lift.cover r q, (P.projects hr q).symm⟩
  · rintro ⟨q,hq⟩
    have ha : q.1 + (P.F q : Angle) = r • p.1 := congrArg Prod.fst hq
    have hb : P.Z q = p.2 := congrArg Prod.snd hq
    let x : Angle := ((P.F q / (r : ℝ) : ℝ) : Angle)
    let y : Solid := (p.1-x, q.2)
    have hx : Lift.cover r y = q := by
      apply Prod.ext
      · change r • (p.1-x) = q.1
        rw [smul_sub, ← ha, show r • x = (P.F q : Angle) from Lift.cancel hr _, add_sub_cancel_right]
      · rfl
    refine ⟨y,?_⟩
    change (y.1 + ((P.F (Lift.cover r y) / (r : ℝ) : ℝ) : Angle), P.Z (Lift.cover r y)) = p
    rw [hx]
    exact Prod.ext (sub_add_cancel p.1 x) hb

theorem on_axis (r : ℕ) (u : Angle) : P.lift r (axis u) = Lift.curve P.f P.z r u := rfl

def insert (r : ℕ) (θ : Framing) (a b : Scale) : C(Solid,Solid) :=
  b.map.comp ((P.lift r).comp (a.map.comp θ.change.toContinuousMap))

theorem insert_emb {r : ℕ} (hr : 0 < r) (θ : Framing) (a b : Scale) :
    IsEmbedding (P.insert r θ a b) :=
  b.embedding.comp ((P.embeds hr).comp (a.embedding.comp θ.change.isEmbedding))

theorem insert_core (r : ℕ) (θ : Framing) (a b : Scale) (u : Angle) :
    P.insert r θ a b (axis u) = b.map (Lift.curve P.f P.z r u) := by
  change b.map (P.lift r (a.map (θ.change (axis u)))) = _
  rw [θ.core, show a.map (axis u) = axis u from Prod.ext rfl a.fix, P.on_axis]

theorem insert_inside (r : ℕ) (θ : Framing) (a b : Scale) (x : Solid) :
    dist (P.insert r θ a b x).2 center < 1 :=
  b.strict _

theorem insert_small (r : ℕ) (θ : Framing) {ε : ℝ} (he : 0 < ε) :
    ∃ a b : Scale, (∀ x, dist (P.insert r θ a b x).1 (Lift.angle P.f r x.1) < ε) ∧
      (∀ x, dist (P.insert r θ a b x).2 center < ε) := by
  obtain ⟨b,hb⟩ := Scale.small he
  have h : Continuous (fun x : Solid => (P.lift r x).1) := (P.lift r).continuous.fst
  obtain ⟨δ,hd,hc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous h) ε he
  obtain ⟨a,ha⟩ := Scale.small hd
  refine ⟨a,b,fun x => ?_,fun _ => hb _⟩
  change dist (P.lift r (a.map (θ.change x))).1 (P.lift r (axis x.1)).1 < ε
  apply hc
  rw [Prod.dist_eq]
  exact max_lt (by change dist (θ.change x).1 x.1 < δ; rwa [θ.first, dist_self]) (ha _)

end Tube

/-- Concrete finite stages are embedded, parametrized solid tori in three-space,
together with the degree used at the last insertion. -/
structure Stage where
  chart : C(Solid, ℂ × ℝ)
  emb : IsEmbedding chart
  degree : ℕ

def start : Stage := ⟨Standard.chart, Standard.chart_emb, 0⟩

variable (P : Tube) (θ : ℕ → Framing)

def step (r : ℕ) (s t : Stage) : Prop :=
  0 < r ∧ t.degree = r ∧ ∃ a b : Scale,
    t.chart = s.chart.comp (P.insert r (θ r) a b)

def placement : Placement Stage Disk where
  center := center
  start := start
  degree := Stage.degree
  chart := Stage.chart
  emb := Stage.emb
  f := P.f
  z := P.z
  pattern := P.pattern
  one := step P θ
  place := by
    intro s r hr _ ε he
    obtain ⟨a,b,ha,hb⟩ := P.insert_small r (θ r) he
    let t : Stage := ⟨s.chart.comp (P.insert r (θ r) a b),
      s.emb.comp (P.insert_emb hr _ _ _), r⟩
    exact ⟨t, P.insert r (θ r) a b, ⟨hr,rfl,a,b,rfl⟩,rfl,fun _ => rfl,ha,hb⟩

/-- Every winding-one product tube gives a limit which is an embedded circle.
Any nontriviality claim needs additional information about the pattern. -/
theorem embedded_limit :
    ∃ (u : ℕ → Stage) (K : Curves), IsEmbedding K ∧ (placement P θ).scheme.Branch u K :=
  (placement P θ).scheme.exists_branch

end
end WildKnot.TubeLift
