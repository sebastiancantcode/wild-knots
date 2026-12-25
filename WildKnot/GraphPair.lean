module

public import WildKnot.GraphPowerTwist
public import WildKnot.GraphPersistence
public import WildKnot.BoundedTest

@[expose] public section

/-!
# A graph in the boundary

We work with the completed chain version of the graph argument. A short
exact sequence of complexes for G ⊂ I has relative term given by the deck
matrices. Controlled rational cutting implies that G → I is an isomorphism
on first homology. The boundary map can then be recovered from any relative
filling. There is no auxiliary ambient manifold.
-/
namespace WildKnot
open Chains
noncomputable section

variable {r m : ℕ}

def Deck.Skeleton.relative (D : Deck.Skeleton r) : MV.Chain where
  C₂ := space D.w₂
  C₁ := space D.w₁
  C₀ := space D.w₀
  d₂ := D.cells.d₂.linear
  d₁ := D.cells.d₁.linear
  sq := D.cells.square

/-- Chain-level data for the pair. The last two fields are just the
degree-three boundary in I and a lift of relative three-chains. -/
structure GraphPair (r : ℕ) (G I : MV.Chain) where
  pos : 0 < r
  D : Deck.Skeleton r
  cuts : D.PowerCuts
  inc : MV.Map G I
  q : MV.Map I D.relative
  short : MV.Short inc q
  lift₃ : space D.w₃ → I.C₂
  cycle₃ : ∀ y, I.d₂ (lift₃ y) = 0
  comm₃ : ∀ y, q.f₂ (lift₃ y) = (D.d₃.down.twist D.k₃).linear y

namespace GraphPair
variable {G I : MV.Chain} (L : GraphPair r G I)

theorem bijective : Function.Bijective L.inc.induced := by
  obtain ⟨_,h₁,h₂⟩ := L.cuts.acyclic L.pos
  apply L.short.bijective_left h₁
  intro x hx
  obtain ⟨y,rfl⟩ := (h₂ x).mp hx
  exact ⟨L.lift₃ y,L.cycle₃ y,L.comm₃ y⟩

/-- The graph lemma for the completed relative incidence model. -/
def equiv : G.H₁ ≃ₗ[Coeff] I.H₁ := LinearEquiv.ofBijective L.inc.induced L.bijective

/-- If the graph inclusion factors through a surface then its map to the
surface is injective and the map from the surface to I is surjective. -/
structure Factor (L : GraphPair r G I) (m : ℕ) where
  surface : Vec m →ₗ[Coeff] I.H₁
  graph : G.H₁ →ₗ[Coeff] Vec m
  factor : ∀ x, surface (graph x) = L.inc.induced x

namespace Factor
variable {L} (B : L.Factor m)

def proj : Vec m →ₗ[Coeff] Vec m :=
  B.graph.comp (L.equiv.symm.toLinearMap.comp B.surface)

theorem surj : Function.Surjective B.surface := by
  intro x
  obtain ⟨y,rfl⟩ := L.bijective.surjective x
  exact ⟨B.graph y,B.factor y⟩

theorem left (v : Vec m) : B.surface (B.proj v) = B.surface v := by
  change B.surface (B.graph (L.equiv.symm (B.surface v))) = _
  rw [B.factor]
  exact L.equiv.apply_symm_apply _

theorem idempotent (v : Vec m) : B.proj (B.proj v) = B.proj v := by
  change B.graph (L.equiv.symm (B.surface (B.proj v))) = _
  rw [B.left]
  rfl

theorem ker_eq : LinearMap.ker B.surface = LinearMap.ker B.proj := by
  ext x
  change B.surface x = 0 ↔ B.proj x = 0
  constructor
  · intro h
    simp [proj,h]
  · intro h
    rw [← B.left x,h,map_zero]

/-- Data used to read graph coordinates. The anchor records the graph
part of the fixed representative. It can be nonzero. The bound need
only hold on the lifted boundaries, not all interior chains. -/
structure Reading (B : L.Factor m) (loss : ℝ) where
  rep : Vec m →ₗ[Coeff] I.C₁
  cycle : ∀ v, I.d₁ (rep v) = 0
  cls : ∀ v, I.cls (rep v) (cycle v) = B.surface v
  lift : space L.D.w₂ →ₗ[Coeff] I.C₂
  section₂ : ∀ x, L.q.f₂ (lift x) = x
  read : I.C₁ →ₗ[Coeff] Vec m
  on_graph : ∀ x hx, read (L.inc.f₁ x) = B.graph (G.cls x hx)
  bound : ∀ (x : space L.D.w₂) (a : ℝ), coordinates L.D.w₂ x ∈ filtration L.D.w₂ a →
    ∀ i, read (I.d₂ (lift x)) i ≠ 0 →
      a - loss ≤ ((read (I.d₂ (lift x)) i).order : ℝ)

namespace Reading
variable {B} {loss : ℝ} (R : B.Reading loss)

def anchor := R.read.comp R.rep

theorem recover (v : Vec m) (x : space L.D.w₂)
    (hx : L.D.relative.d₂ x = L.q.f₁ (R.rep v)) :
    R.read (I.d₂ (R.lift x)) = (R.anchor - B.proj) v := by
  have he : L.q.f₁ (R.rep v - I.d₂ (R.lift x)) = 0 := by
    rw [map_sub,← L.q.comm₂,R.section₂,hx,sub_self]
  obtain ⟨y,hy⟩ := (L.short.exact₁ _).mp he
  have hz : G.d₁ y = 0 := by
    apply L.short.inj₀
    rw [← L.inc.comm₁,hy,map_sub,R.cycle,I.sq,sub_zero,map_zero]
  have eq : L.equiv (G.cls y hz) = B.surface v := by
    change L.inc.induced _ = _
    rw [MV.Map.induced_cls,← R.cls,I.cls_eq]
    refine ⟨-R.lift x,?_⟩
    rw [hy,map_neg]
    abel
  have hp : B.proj v = R.read (R.rep v) - R.read (I.d₂ (R.lift x)) := by
    change B.graph (L.equiv.symm (B.surface v)) = _
    rw [← eq,L.equiv.symm_apply_apply,← R.on_graph y hz,hy,map_sub]
  change _ = R.read (R.rep v) - B.proj v
  rw [hp,sub_sub_cancel]

def test : BoundedTest (R.anchor - B.proj) loss where
  D := L.cuts.filling L.pos
  z v := coordinates L.D.w₁ (L.q.f₁ (R.rep v))
  cycle v := by
    change L.D.cells.d₁.act (coordinates L.D.w₁ _) = _
    erw [← Operator.coordinates_linear]
    change coordinates L.D.w₀ (L.D.relative.d₁ _) = _
    erw [L.q.comm₁,R.cycle,map_zero,map_zero]
    rfl
  readout := ((R.read.comp (I.d₂.comp R.lift)).toAddMonoidHom).comp
    (coordinates L.D.w₂).symm.toAddMonoidHom
  recover v p hp := by
    obtain ⟨x,rfl⟩ := (coordinates L.D.w₂).surjective p
    change L.D.cells.d₂.act (coordinates L.D.w₂ x) = coordinates L.D.w₁ _ at hp
    erw [← Operator.coordinates_linear] at hp
    change R.read (I.d₂ (R.lift ((coordinates _).symm (coordinates _ x)))) = _
    rw [AddEquiv.symm_apply_apply]
    exact R.recover v x ((coordinates _).injective hp)
  read_bound p a hp i :=
    R.bound ((coordinates _).symm p) a (by erw [AddEquiv.apply_symm_apply]; exact hp) i

end Reading
end Factor
end GraphPair
end
end WildKnot
