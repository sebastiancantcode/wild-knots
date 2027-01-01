import Quadrisecants.LiftedSplitLoops
import Quadrisecants.LiftedSplitRoads
import Quadrisecants.LiftedSplitReading

/-!
# From an open cover to the finite cubical realization

Use compatible paths to a common basepoint on the overlap and in
the ambient space. Both label systems are adjusted by the same path
to the rounded basepoint. When a coarse adjustment misses the overlap,
choose its image by the inclusion homomorphism. Only the eventual
values on each fixed loop are used.
-/

namespace Quadrisecants.LiftedSplit.Grid.Twist
open Set Filter VanKampen unitInterval
noncomputable section

universe u
variable {Γ G J S : Type u} [Group Γ] [Group G] [Group J] [Group S]
  {φ : G →* Γ} {ψ : J →* Γ} {i : S →* G} {j : S →* J}
  {U V W : Set Space}

theorem read_compatible {x : U} (sub : U ⊆ W)
    (R : Roads x) (T : Roads (ContinuousMap.inclusion sub x))
    (same : ∀ z, (R.r z).map (ContinuousMap.inclusion sub).continuous =
      T.r (ContinuousMap.inclusion sub z))
    (e : FundamentalGroup U x →* S)
    (f : FundamentalGroup W (ContinuousMap.inclusion sub x) →* Γ) (ω : S →* Γ)
    (comm : ∀ g, f (FundamentalGroup.map (ContinuousMap.inclusion sub) x g) = ω (e g))
    (p : C(I,Space)) (hp : ∀ t, p t ∈ U) :
    (fromRoads T f).read p = ω ((fromRoads R e).read p) := by
  let q := restrict p hp
  have h : f.comp (FundamentalGroup.map (ContinuousMap.inclusion sub) x) =
      ω.comp e := MonoidHom.ext comm
  change read T f p = ω (read R e p)
  rw [read_lift R e q (fun _ => rfl), read_lift T f ((ContinuousMap.inclusion sub).comp q)
    (fun _ => rfl), R.read_map (ContinuousMap.inclusion sub) T same, h, map_inv]
  rfl

theorem forget_range {x y : U} (p : Path x y) : range (forget p) ⊆ U :=
  range_subset_iff.mpr fun t => (p t).property

theorem LoopModel.toPathModel (P : LoopModel φ ψ i j U V W)
    (ou : IsOpen U) (ov : IsOpen V) (cw : IsPathConnected W) (cs : IsPathConnected (U ∩ V)) :
    Nonempty (PathModel φ ψ i j U V) := by
  obtain ⟨R,T,same⟩ := compatible_roads P.sub cs cw P.x
  let A := fromRoads R P.eS
  let B := fromRoads T P.eW
  let ω := φ.comp i
  let c (n : ℕ) := A.read (bridge n P.x.val)
  let τ (n : ℕ) := adjusted B n (ω (c n))
  let κ (n : ℕ) := adjusted A n (c n)
  have compat (p : C(I,Space)) (hp : ∀ t, p t ∈ U ∩ V) : B.read p = ω (A.read p) :=
    read_compatible P.sub R T same P.eS P.eW ω P.commute p hp
  have edges (n : ℕ) (e : Edge) (he : edgeCell n e ⊆ U ∩ V) :
      τ n e = ω (κ n e) := by
    change ω (c n) * B.read (edgeLine n e) * (ω (c n))⁻¹ =
      ω (c n * A.read (edgeLine n e) * (c n)⁻¹)
    rw [compat _ (fun t => he (edgeLine_mem n e t)), map_mul, map_mul, map_inv]
  have ow : IsOpen W := P.cover ▸ ou.union ov
  have bridge_ok : ∀ᶠ n in atTop, B.read (bridge n P.x.val) = ω (c n) := by
    have h : range (Path.refl P.x.val) ⊆ U ∩ V := range_subset_iff.mpr fun _ => P.x.property
    filter_upwards [near_eventually (ou.inter ov) h] with n hn
    exact compat _ (bridge_inside hn 0)
  have ambient (p : Path (ContinuousMap.inclusion P.sub P.x)
      (ContinuousMap.inclusion P.sub P.x)) : ∀ᶠ n in atTop,
      FreeGroup.lift (τ n) (trace n (forget p)) =
        (P.eW (FundamentalGroup.fromPath (.mk p)))⁻¹ := by
    filter_upwards [near_eventually ow (forget_range p), bridge_ok] with n hn hb
    unfold τ
    rw [← hb]
    exact (trace_read B (forget_range p) hn).trans (read_loop T P.eW p)
  let l := fun g => forget (P.left g)
  let r := fun g => forget (P.right g)
  refine ⟨⟨P.x.val, fun s => forget (P.seam s), l, r,
    P.compareLeft, P.compareRight, P.productLeft, P.productRight,
    τ, κ, ?_, ?_, edges, ?_, ?_, ?_⟩⟩
  · intro n f hf
    exact adjusted_square B n (ω (c n)) f (hf.trans P.cover.subset)
  · exact fun n => adjusted_square A n (c n)
  · intro s
    filter_upwards [near_eventually (ou.inter ov) (forget_range (P.seam s))] with n hn
    constructor
    · apply (trace_spec n (forget (P.seam s))).in_group hn
      exact fun e he => Subgroup.subset_closure ⟨e,edges n e he,rfl⟩
    · exact (trace_read A (forget_range (P.seam s)) hn).trans ((read_loop R P.eS (P.seam s)).trans
        ((congrArg Inv.inv (P.seamValue s)).trans (inv_inv _)))
  · intro g
    filter_upwards [ambient (P.left g)] with n hn
    exact hn.trans ((congrArg Inv.inv (P.leftValue g)).trans (inv_inv _))
  · intro g
    filter_upwards [ambient (P.right g)] with n hn
    exact hn.trans ((congrArg Inv.inv (P.rightValue g)).trans (inv_inv _))

theorem LoopModel.realize (P : LoopModel φ ψ i j U V W)
    (ou : IsOpen U) (ov : IsOpen V) (cw : IsPathConnected W) (cs : IsPathConnected (U ∩ V))
    (ex : Exhausts W) (X Y Z) : Nonempty (Realization φ ψ i j X Y Z) := by
  obtain ⟨Q⟩ := P.toPathModel ou ov cw cs
  exact Q.realize ou ov (P.cover.symm ▸ ex) X Y Z

end
end Quadrisecants.LiftedSplit.Grid.Twist
