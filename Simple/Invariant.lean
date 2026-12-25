module

public import Simple.Local
public import Simple.Axis

@[expose] public section

/-!
# Isotopy invariance modulo bounded sequences

Within an axis neighborhood use the two inclusions of the track.
Only a change of axis incurs a bounded error.
-/

namespace WildKnot.Simple
open Filter Topology Module TauCeti unitInterval
noncomputable section

theorem invariant {K L : Curves} {q p : AngularAxis}
    (hq : AngularAxis.valid K q) (hp : AngularAxis.valid L p) (e : Isotopic K L) :
    Close (counts K q) (counts L p) := by
  obtain ⟨F⟩ := isotopic_def.mp e
  let f := F.toHomotopy.curry
  have emb (t : I) : IsEmbedding (f t) := F.isEmbedding_apply t
  have hz : f 0 = K := F.toHomotopy.curry_zero
  have ho : f 1 = L := F.toHomotopy.curry_one
  rw [← hz,← ho]
  refine interval_of_local_constancy (fun t => AngularAxis.valid (f t))
    (fun t => counts (f t)) ?_ ?_ ?_ (hz ▸ hq : AngularAxis.valid (f 0) q)
    (ho ▸ hp : AngularAxis.valid (f 1) p)
  · intro t
    obtain ⟨a,ha⟩ := AngularAxis.cover _ (emb t)
    exact ⟨a,(f.continuous.tendsto t).eventually ha⟩
  · exact fun t _ _ => change (emb t)
  · intro t a ha n
    filter_upwards [Track.local_equivalence f emb t a ha (n+1) (Nat.succ_pos n)] with s hs
    obtain ⟨E⟩ := hs
    exact E.finrank_eq

end
end WildKnot.Simple
