import Quadrisecants.ComplementLink

/-!
# Integral evaluations from homology of open sets

Point degree, open-set Mayer--Vietoris and the degree-one Hurewicz
comparison are the inputs. No duality assertion about arcs is assumed.
-/

namespace Quadrisecants.Complement
open Set Family
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F G : Groups E} {L : Set E} (A : ParamArc L)

structure Hurewicz (G : Groups E) where
  loop : ∀ {U : Set E} (_op : IsOpen U) (x : U), FundamentalGroup ↥U x → G.H U
  mul : ∀ {U : Set E} (op : IsOpen U) (x : U) g h, loop op x (g*h) = loop op x g + loop op x h
  natural : ∀ {U V : Set E} (op : IsOpen U) (oq : IsOpen V) (s : U ⊆ V) (x : U) g,
    G.map s (loop op x g) =
      loop oq (ContinuousMap.inclusion s x) (FundamentalGroup.map (ContinuousMap.inclusion s) x g)
  onto : ∀ {U : Set E} (op : IsOpen U) (x : U), IsPathConnected U → Function.Surjective (loop op x)
  kernel : ∀ {U : Set E} (op : IsOpen U) (x : U) g, loop op x g = 0 → Group.Abelianization.of g = 1

variable (D : Degrees F) (M : MV F G) (H : Hurewicz G)
    [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E = 3)
include D M H hd

set_option maxHeartbeats 1200000 in
theorem arc_duality : Nonempty (ArcDuality A) := by
  have op (X : ArcRegion A) : IsOpen (X.O \ X.J) := X.op.sdiff X.compact.isClosed
  choose w hw using fun (X : ArcRegion A) (x : ↥(X.O \ X.J)) (g : FundamentalGroup ↥(X.O \ X.J) x) =>
    X.onto M D (H.loop (op X) x g)
  refine ⟨⟨fun X x g => X.degree D (w X x g), ?_, ?_, ?_, ?_⟩⟩
  · intro X x g h
    have e : X.connect M (w X x (g*h)) = X.connect M (w X x g + w X x h) := by
      rw [map_add, hw, hw, hw]
      exact H.mul (op X) x g h
    obtain ⟨c,hc⟩ := X.compare M D _ _ e
    refine ⟨c,fun t => ?_⟩
    exact (hc t).trans (congrArg (· + c)
      (map_add (D.atPoint (A.k t) (mem_image_of_mem A.k t.property)) _ _))
  · intro X x g he
    apply H.kernel (op X) x g
    exact (hw X x g).symm.trans ((X.zero_iff M D _).mpr he)
  · intro X x u
    obtain ⟨v,hv⟩ := D.realize X.compact_exterior (X.continuous.mono X.ext_sub)
      (A.inj.mono (X.ext_sub.trans X.sub)) u
    have pc := path_connected_sdiff hd X.compact_interval X.continuous (A.inj.mono X.sub)
      X.op X.cv.isPreconnected ⟨x.val,x.property.1⟩
    rw [X.image] at pc
    obtain ⟨g,hg⟩ := H.onto (op X) x pc (X.connect M v)
    obtain ⟨c,hc⟩ := X.compare M D _ v ((hw X x g).trans hg)
    exact ⟨g,c,fun t => (hc t).trans (congrArg (· + c) (hv t))⟩
  · intro X Y arc reg x g f
    have sub : Y.J ⊆ X.J :=
      Y.image.symm.subset.trans ((image_mono arc).trans X.image.subset)
    have s : Y.obstacle ⊆ X.obstacle := image_mono (X.restrict Y arc reg)
    have eq : Y.connect M (F.res s (w X x g)) =
        Y.connect M (w Y (f x) (FundamentalGroup.map f x g)) := by
      refine (M.natural X.cover Y.cover reg (compl_subset_compl.mpr sub) s X.op
        X.compact.isClosed.isOpen_compl Y.op Y.compact.isClosed.isOpen_compl _).trans ?_
      exact (congrArg (G.map (X.incl Y arc reg)) (hw X x g)).trans
        ((H.natural (op X) (op Y) (X.incl Y arc reg) x g).trans (hw Y (f x) _).symm)
    obtain ⟨c,hc⟩ := Y.compare M D _ _ eq
    refine ⟨c,fun t => ?_⟩
    exact (D.at_res s (A.k t) (mem_image_of_mem _ t.property) _).symm.trans (hc t)

end
end Quadrisecants.Complement
