module

public import Product.Extension
public import Product.Invariant
public import Product.APoles

@[expose] public section

/-!
# Comparing characters in changing ambient coordinates

Keep a global circle-valued function on the complement. We may modify it
away from the compact chart used to measure the ranks. This allows us to
pass across the point at infinity, even when the pole has to change.
-/

namespace WildKnot.Ambient
open Set Topology unitInterval
noncomputable section

variable {N S : Type} [TopologicalSpace N] [CompactSpace N] [T2Space N]
  [TopologicalSpace S] [T2Space S]
  (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

def Represents (u : C(N,Angle)) (K : C(N,S)) (m : Character K) (w : ℕ → ℕ) : Prop :=
  ∃ (i : C(Z,S)) (L : C(N,Z)) (n : Character L) (q : Charts.AngularAxis Z),
    IsOpenEmbedding i ∧ IsEmbedding L ∧ (∀ x, i (L x) = K x) ∧
    (∀ (x : ↥((range L)ᶜ)) (h : i x.val ∉ range K), n x = m ⟨i x.val,h⟩) ∧
    Charts.AngularAxis.valid u L q ∧ w = Charts.counts L n q

def Rel (u : C(N,Angle)) (K L : C(N,S)) : Prop :=
  ∀ (m : Character K) (w : ℕ → ℕ), Represents Z u K m w →
    ∃ (n : Character L) (v : ℕ → ℕ), Represents Z u L n v ∧ Close w v

variable {Z} {u : C(N,Angle)}

omit [CompactSpace N] [T2Space N] [T2Space S] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] in
theorem represents {K : C(N,Z)} (he : IsEmbedding K)
    (i : C(Z,S)) (hi : IsOpenEmbedding i) (m : Character (i.comp K))
    {q : Charts.AngularAxis Z} (hq : Charts.AngularAxis.valid u K q) :
    Represents Z u (i.comp K) m (Charts.counts K (restrict i hi m) q) :=
  ⟨i,K,restrict i hi m,q,hi,he,fun _ => rfl,fun _ _ => rfl,hq,rfl⟩

omit [T2Space S] in
theorem unique {K : C(N,S)} {m : Character K} {v w : ℕ → ℕ}
    (a : Represents Z u K m v) (b : Represents Z u K m w) : Close v w := by
  obtain ⟨i,L,n,q,hi,he,ei,hn,hq,rfl⟩ := a
  obtain ⟨j,P,t,p,hj,hp,ej,ht,hp',rfl⟩ := b
  refine Charts.transition_open i j hi hj (fun x => (ei x).trans (ej x).symm)
    he hp n t ?_ hq hp'
  intro x y e
  have hx : i x.val ∉ range K :=
    fun ⟨z,h⟩ => x.property ⟨z,hi.injective ((ei z).trans h)⟩
  have hy : j y.val ∉ range K := e ▸ hx
  rw [ht y hy,hn x hx]
  exact congrArg m (Subtype.ext e.symm)

theorem rel_chart (hd : 3 ≤ Module.finrank ℝ Z) (u : C(N,Angle))
    (i : C(Z,S)) (hi : IsOpenEmbedding i) (g : C(I,C(N,Z))) (he : ∀ t, IsEmbedding (g t)) :
    Rel Z u (i.comp (g 0)) (i.comp (g 1)) := by
  intro m w hw
  obtain ⟨q,hq⟩ := Charts.AngularAxis.exists_valid u _ (he 0)
  obtain ⟨p,hp⟩ := Charts.AngularAxis.exists_valid u _ (he 1)
  obtain ⟨n,hn⟩ := ProductTrack.propagate u g he (restrict i hi m)
  have hc := (unique hw (represents (he 0) i hi m hq)).trans (hn hq hp)
  obtain ⟨n',_,T,hT,_,same,off⟩ := Cutoff.cutoff hd (g 1) n p.s.compact.isBounded
  obtain ⟨M,hM⟩ := extend (g 1) i hi n' hT off
  refine ⟨M,_,represents (he 1) i hi M hp,?_⟩
  rw [hM]
  have eq : Charts.phases (g 1) n' p = Charts.phases (g 1) n p :=
    ContinuousMap.ext fun x => Prod.ext rfl (same _ (p.s.inside x.property.1))
  unfold Charts.counts Charts.system
  rw [eq]
  exact hc

theorem along (hd : 3 ≤ Module.finrank ℝ Z) (u : C(N,Angle)) (f : C(I,C(N,S)))
    (he : ∀ t, IsEmbedding (f t))
    (hc : ∀ t, ∃ i : C(Z,S), IsOpenEmbedding i ∧ range (f t) ⊆ range i) :
    Rel Z u (f 0) (f 1) := by
  refine Poles.subdivide f he hc (Rel Z u)
    (fun _ _ m w hw => ⟨m,w,hw,Close.refl _⟩) ?_ (rel_chart hd u)
  intro K L M _ _ _ h₁ h₂ m w hw
  obtain ⟨n,v,hv,h⟩ := h₁ m w hw
  obtain ⟨o,t,ht,h'⟩ := h₂ n v hv
  exact ⟨o,t,ht,h.trans h'⟩

end
end WildKnot.Ambient
