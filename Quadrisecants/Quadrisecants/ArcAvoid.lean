import Quadrisecants.ConePatchPaths
import Quadrisecants.PolygonGroupChart

/-! Surjectivity on fundamental groups after deleting a compact embedded
set of real parameters. Adjacent chart paths are rerouted through a
point of their overlap outside the set. The two short segments added
at this point cancel in the ambient path class. -/

namespace Quadrisecants.Family
open Set PolygonGroup Path.Homotopic.Quotient
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V K : Set E}

namespace ArcAvoid

abbrev incl (V K : Set E) := ContinuousMap.inclusion (show V \ K ⊆ V from sdiff_subset)

variable {x y z : V}

def Reroute (K : Set E) (p : Path.Homotopic.Quotient x y) : Prop :=
  ∃ i j : PolygonGroup.Chart V, ∃ hx : x.val ∈ i.V, ∃ hy : y.val ∈ j.V,
    ∀ a b : ↥(V \ K), ∀ ha : a.val ∈ i.V, ∀ hb : b.val ∈ j.V,
      let l : Edge (incl V K a) x := Edge.of_convex i.cv i.sub ha hx
      let r : Edge y (incl V K b) := Edge.of_convex j.cv j.sub hy hb
      ∃ q : Path a b, mk (q.map (incl V K).continuous) =
        ((mk l.path).trans p).trans (mk r.path)

omit [InnerProductSpace ℝ E] in
private theorem stays_trans {W : Set E} (p : Path x y) (q : Path y z)
    (hp : ∀ t, (p t).val ∈ W) (hq : ∀ t, (q t).val ∈ W) :
    ∀ t, (p.trans q t).val ∈ W := by
  intro t
  have h := mem_range_self (f := p.trans q) t
  rw [Path.trans_range] at h
  rcases h with ⟨s,e⟩|⟨s,e⟩
  · rw [← e]
    exact hp s
  · rw [← e]
    exact hq s

def Avoids (K : Set E) : Prop :=
  ∀ W : Set E, IsOpen W → Convex ℝ W → W.Nonempty → IsPathConnected (W \ K)

theorem Reroute.chart (h : Avoids K) (i : PolygonGroup.Chart V) (p : Path x y)
    (hx : x.val ∈ i.V) (hy : y.val ∈ i.V) (hp : ∀ t, (p t).val ∈ i.V) :
    Reroute K (mk p) := by
  refine ⟨i,i,hx,hy,?_⟩
  intro a b ha hb l r
  have pc := h i.V i.op i.cv ⟨x.val,hx⟩
  have ja := pc.joinedIn a.val ⟨ha,a.property.2⟩ b.val ⟨hb,b.property.2⟩
  obtain ⟨q⟩ := ja.joined_subtype
  let sub : i.V \ K ⊆ V \ K := fun _ hz => ⟨i.sub hz.1,hz.2⟩
  let u : Path a b := q.map (ContinuousMap.inclusion sub).continuous
  refine ⟨u,eq_of_convex i.cv i.sub _ ((l.path.trans p).trans r.path) ?_ ?_⟩
  · exact fun t => (q t).property.1
  · exact stays_trans _ _ (stays_trans _ _ (l.stays i.cv ha hx) hp) (r.stays i.cv hy hb)

theorem Reroute.trans (h : Avoids K) {p : Path.Homotopic.Quotient x y}
    {q : Path.Homotopic.Quotient y z} (hp : Reroute K p) (hq : Reroute K q) :
    Reroute K (p.trans q) := by
  obtain ⟨i,j,hx,hy,P⟩ := hp
  obtain ⟨k,l,hy',hz,Q⟩ := hq
  have c := h _ (j.op.inter k.op) (j.cv.inter k.cv) ⟨y.val,hy,hy'⟩
  obtain ⟨w,⟨hw,hw'⟩,off⟩ := c.nonempty
  let m : ↥(V \ K) := ⟨w,j.sub hw,off⟩
  refine ⟨i,l,hx,hz,?_⟩
  intro a b ha hb s t
  obtain ⟨u,hu⟩ := P a m ha hw
  obtain ⟨v,hv⟩ := Q m b hw' hb
  let e : Edge y (incl V K m) := Edge.of_convex j.cv j.sub hy hw
  have back : (mk e.path).trans (mk e.symm.path) = refl y :=
    Moves.sound (.backtrack e)
  refine ⟨u.trans v,?_⟩
  rw [Path.map_trans,mk_trans,hu,hv]
  change (((mk s.path).trans p).trans (mk e.path)).trans
    (((mk e.symm.path).trans q).trans (mk t.path)) = _
  rw [trans_assoc,← trans_assoc (mk e.path),← trans_assoc (mk e.path),back,refl_trans,
    ← trans_assoc,trans_assoc (mk s.path)]

theorem reroute (h : Avoids K) (op : IsOpen V) (p : Path.Homotopic.Quotient x y) :
    Reroute K p := by
  obtain ⟨i,hi⟩ := PolygonGroup.Chart.cover op x
  obtain ⟨j,hj⟩ := PolygonGroup.Chart.cover op y
  refine Trace.chart_induction PolygonGroup.Chart.opens (PolygonGroup.Chart.cover op)
    (fun {_ _} r {_ _} _ _ => Reroute K r) ?_ ?_ ?_ p hi hj
  · intro a i j ha _
    exact Reroute.chart h i (Path.refl a) ha ha (fun _ => ha)
  · intro a b q i ha hb hq
    exact Reroute.chart h i q ha hb hq
  · intro a b c s t i j k _ _ _ hs ht
    exact Reroute.trans h hs ht

theorem path_surjective (h : Avoids K) (op : IsOpen V) (a b : ↥(V \ K)) :
    Function.Surjective (fun q : Path.Homotopic.Quotient a b => q.map (incl V K)) := by
  intro p
  obtain ⟨i,j,ha,hb,P⟩ := reroute h op p
  obtain ⟨q,hq⟩ := P a b ha hb
  have sta (z : V) : mk (Edge.refl z).path = refl z := Moves.sound (.stationary z)
  refine ⟨mk q,?_⟩
  change mk (q.map (incl V K).continuous) = p
  rw [hq,sta,sta,refl_trans,trans_refl]

end ArcAvoid

variable [FiniteDimensional ℝ E] {T : Set ℝ} {k : ℝ → E}

theorem surjective_sdiff (hd : Module.finrank ℝ E = 3) (hT : IsCompact T)
    (hc : ContinuousOn k T) (hi : InjOn k T) (im : k '' T = K) (op : IsOpen V)
    (x : ↥(V \ K)) :
    Function.Surjective (FundamentalGroup.map
      (ContinuousMap.inclusion (show V \ K ⊆ V from sdiff_subset)) x) := by
  have h : ArcAvoid.Avoids K := by
    rw [← im]
    exact fun _ ow cw ne => path_connected_sdiff hd hT hc hi ow cw.isPreconnected ne
  intro g
  obtain ⟨q,hq⟩ := ArcAvoid.path_surjective h op x x (FundamentalGroup.toPath g)
  exact ⟨FundamentalGroup.fromPath q,congrArg FundamentalGroup.fromPath hq⟩

end
end Quadrisecants.Family

