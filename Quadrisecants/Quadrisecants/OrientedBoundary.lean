import Quadrisecants.BoundaryChart
import Quadrisecants.DiskSides

/-! Orient the transverse coordinate of a spherical boundary chart so
the closed disk occupies the lower half of the square. -/

namespace Quadrisecants.Separator

open Set Realize Metric Filter
open scoped Topology

private noncomputable def reflectY (y : Coord) : Coord :=
  ⟨-(y : ℝ),abs_le.mp ((abs_neg (y : ℝ)).trans_le (abs_le.mpr y.property))⟩

private theorem reflectY_twice : Function.Involutive reflectY :=
  fun y => Subtype.ext (neg_neg (y : ℝ))

private theorem reflectY_zero : reflectY Sided.zero = Sided.zero :=
  Subtype.ext (neg_zero : -(0:ℝ) = 0)

variable {E : Type*} [NormedAddCommGroup E]

private theorem reflected {ψ : Coord → Coord → E} (hc : Cone.Chart ψ) :
    Cone.Chart (fun x y => ψ x (reflectY y)) where
  unit x y := hc.unit x (reflectY y)
  continuous := by
    have cr : Continuous reflectY := continuous_subtype_val.neg.subtype_mk _
    exact hc.continuous.comp (continuous_fst.prodMk (cr.comp continuous_snd))
  injective := by
    rintro ⟨x,y⟩ ⟨s,t⟩ he
    have eq : (x,reflectY y) = (s,reflectY t) := hc.injective he
    obtain ⟨hx,hy⟩ := Prod.mk.inj eq
    exact Prod.ext hx (reflectY_twice.injective hy)
  inside := by
    intro x y hx hy
    have hr : |(reflectY y : ℝ)| < 1 := (abs_neg (y : ℝ)).trans_lt hy
    apply mem_of_superset (hc.inside _ _ hx hr)
    rintro _ ⟨⟨s,t⟩,rfl⟩
    exact ⟨(s,reflectY t),congrArg (ψ s) (reflectY_twice t)⟩

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem oriented_boundary_chart (hd : Module.finrank ℝ E = 3) (hs : Slit.Straightening)
    {a : ℝ → sphere (0:E) 1} {u v : ℝ} (hu : u < v) (hc : ContinuousOn a (Icc u v))
    (hi : InjOn a (Icc u v)) {F C : Set (sphere (0:E) 1)}
    (hf : IsCompact F) (hdis : Disjoint (a '' Ioo u v) F)
    (hk : IsCompact C) (hsub : C ⊆ a '' Ioo u v)
    {D : Set (sphere (0:E) 1)} (hclosed : IsClosed D) (hL : a '' Icc u v ∪ F ⊆ D)
    (hopen : IsOpen (D \ (a '' Icc u v ∪ F))) (hdense : D ⊆ closure (D \ (a '' Icc u v ∪ F)))
    (exterior : ∃ z ∈ C, z ∈ closure Dᶜ) :
    ∃ φ : Coord → Coord → sphere (0:E) 1,
      Cone.Chart (fun x y => (φ x y : E)) ∧
      (∀ z ∈ C, ∃ x : Coord, |(x:ℝ)| < 1 ∧ φ x Sided.zero = z) ∧
      (∀ x y, φ x y ∈ a '' Icc u v ∪ F ↔ y = Sided.zero) ∧
      ∀ x y, φ x y ∈ D ↔ (y:ℝ) ≤ 0 := by
  obtain ⟨φ,hφ,hC,axis⟩ := boundary_chart hd hs hu hc hi hf hdis hk hsub
  obtain ⟨z,hz,hout⟩ := exterior
  obtain ⟨x,hx,rfl⟩ := hC z hz
  have cont : Continuous (Function.uncurry φ) :=
    Topology.IsInducing.subtypeVal.continuous_iff.mpr hφ.continuous
  have near : range (Function.uncurry φ) ∈ 𝓝 (φ x Sided.zero) := by
    have hzero : |(Sided.zero : ℝ)| < 1 := by simp [Sided.zero]
    have hn := (preimage_coe_mem_nhds_subtype (a := φ x Sided.zero)).mpr
      (hφ.inside x Sided.zero hx hzero)
    apply mem_of_superset hn
    rintro w ⟨p,hp⟩
    exact ⟨p,Subtype.ext hp⟩
  rcases disk_sides hclosed hL hopen hdense φ cont axis x near hout with lo | up
  · exact ⟨φ,hφ,hC,axis,lo⟩
  refine ⟨fun x y => φ x (reflectY y),reflected hφ,?_,?_,?_⟩
  · intro w hw
    obtain ⟨s,hs',he⟩ := hC w hw
    exact ⟨s,hs', (congrArg (φ s) reflectY_zero).trans he⟩
  · intro s t
    exact (axis s (reflectY t)).trans
      ⟨fun e => reflectY_twice.injective (e.trans reflectY_zero.symm),fun e => e ▸ reflectY_zero⟩
  · intro s t
    exact (up s (reflectY t)).trans neg_nonneg

end Quadrisecants.Separator
