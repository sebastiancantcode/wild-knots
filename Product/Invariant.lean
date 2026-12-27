module

public import Product.Local
public import Product.Continue
public import Product.Axis

@[expose] public section

/-! Continuation and invariance in a single Euclidean coordinate chart. -/
namespace WildKnot.ProductTrack
noncomputable section
open Filter Set Topology unitInterval

variable {N Z : Type} [TopologicalSpace N] [CompactSpace N] [T2Space N]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

theorem invariant (u : C(N,Angle)) (f : C(I,C(N,Z))) (h : ∀ t, IsEmbedding (f t))
    (m : C(Complement f,Angle)) {q p : Charts.AngularAxis Z}
    (hq : Charts.AngularAxis.valid u (f 0) q) (hp : Charts.AngularAxis.valid u (f 1) p) :
    Close (Charts.counts (f 0) (mAt f m 0) q) (Charts.counts (f 1) (mAt f m 1) p) := by
  refine interval_of_local_constancy (fun t => Charts.AngularAxis.valid u (f t))
    (fun t => Charts.counts (f t) (mAt f m t)) ?_ ?_ ?_ hq hp
  · intro t
    obtain ⟨a,ha⟩ := Charts.AngularAxis.cover u _ (h t)
    exact ⟨a,(f.continuous.tendsto t).eventually ha⟩
  · exact fun t _ _ => Charts.change (h t) _
  · intro t a ha n
    filter_upwards [local_equivalence f m h t a ha.1 (n+1) (Nat.succ_pos n)] with s hs
    exact hs.some.finrank_eq

theorem propagate (u : C(N,Angle)) (f : C(I,C(N,Z))) (h : ∀ t, IsEmbedding (f t)) :
    ∀ m : C(↥((range (f 0))ᶜ),Angle), ∃ m' : C(↥((range (f 1))ᶜ),Angle),
      ∀ {q p : Charts.AngularAxis Z}, Charts.AngularAxis.valid u (f 0) q →
        Charts.AngularAxis.valid u (f 1) p →
        Close (Charts.counts (f 0) m q) (Charts.counts (f 1) m' p) := by
  rw [← delay_zero f,← delay_one f]
  intro m
  obtain ⟨g,hg⟩ := continuation f h m
  refine ⟨mAt (delay f) g 1,fun hq hp => ?_⟩
  rw [← hg]
  exact invariant u (delay f) (fun t => h _) g hq hp

end
end WildKnot.ProductTrack
