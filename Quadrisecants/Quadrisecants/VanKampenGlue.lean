import Quadrisecants.VanKampenRoads

/-!
# Existence and uniqueness for compatible homomorphisms

Based paths chosen in the overlap make the two rules agree on every
path in the overlap, including paths whose ends differ. The primitive
of any candidate extension therefore computes the same increments.
-/

namespace Quadrisecants.VanKampen
open Set unitInterval
open scoped Topology
noncomputable section

variable {X G : Type*} [TopologicalSpace X] [Group G] {A B : Set X} {x : X}
    {w : C(I, X) → G}

def Matches (w : C(I, X) → G) {T : Set X} {z : T} (R : Roads z)
    (h : FundamentalGroup T z →* G) : Prop :=
  ∀ p : C(I, T), w ((ContinuousMap.subtypeVal T).comp p) = R.read h p

private def restrictMap {Y : Type*} [TopologicalSpace Y] (p : C(Y, X)) (hp : ∀ t, p t ∈ A) :
    C(Y, A) := ⟨fun t => ⟨p t, hp t⟩, p.continuous.subtype_mk _⟩

theorem Matches.exact {z : A} {R : Roads z} {h : FundamentalGroup A z →* G}
    (m : Matches w R h) {Y : Type*} [TopologicalSpace Y] [SimplyConnectedSpace Y]
    (f : C(Y, X)) (hf : ∀ y, f y ∈ A) : ∃ d, ExactOn w f d univ := by
  obtain ⟨d, hd⟩ := R.exact h (restrictMap f hf)
  refine ⟨d, fun p hp => ?_⟩
  have hw : w (f.comp p) = R.read h ((restrictMap f hf).comp p) :=
    m ((restrictMap f hf).comp p)
  rw [hw]
  exact hd p hp

theorem LocalRule.restrict {z : A} {R : Roads z} {h : FundamentalGroup A z →* G}
    (H : LocalRule A B w) (m : Matches w R h) :
    (H.desc z.val).comp (FundamentalGroup.map (ContinuousMap.subtypeVal A) z) = h := by
  apply MonoidHom.ext
  rintro ⟨u⟩
  induction u using Path.Homotopic.Quotient.ind with | mk p =>
  change H.value ((ContinuousMap.subtypeVal A).comp p.toContinuousMap) =
    h (FundamentalGroup.fromPath (.mk p))
  rw [H.value_small _ (.inl fun t => (p t).property), m, R.read_loop]

theorem LocalRule.restrict_right {z : B} {R : Roads z} {h : FundamentalGroup B z →* G}
    (H : LocalRule A B w) (m : Matches w R h) :
    (H.desc z.val).comp (FundamentalGroup.map (ContinuousMap.subtypeVal B) z) = h := by
  apply MonoidHom.ext
  rintro ⟨u⟩
  induction u using Path.Homotopic.Quotient.ind with | mk p =>
  change H.value ((ContinuousMap.subtypeVal B).comp p.toContinuousMap) =
    h (FundamentalGroup.fromPath (.mk p))
  rw [H.value_small _ (.inr fun t => (p t).property), m, R.read_loop]

variable (R : Roads x) (xa : x ∈ A) (xb : x ∈ B) (ha : R.Within A) (hb : R.Within B)

theorem exists_matches (u : FundamentalGroup A ⟨x,xa⟩ →* G)
    (v : FundamentalGroup B ⟨x,xb⟩ →* G)
    (e : u.comp (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left)
        (⟨x,xa,xb⟩ : ↥(A ∩ B))) =
      v.comp (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right)
        (⟨x,xa,xb⟩ : ↥(A ∩ B)))) :
    ∃ w, Matches w (R.restrict xa ha) u ∧ Matches w (R.restrict xb hb) v := by
  classical
  let T := R.restrict (show x ∈ A ∩ B from ⟨xa, xb⟩)
    (fun z hz t => ⟨ha z hz.1 t, hb z hz.2 t⟩)
  let a := R.restrict xa ha
  let b := R.restrict xb hb
  let i : C(↥(A ∩ B), A) := ContinuousMap.inclusion inter_subset_left
  let j : C(↥(A ∩ B), B) := ContinuousMap.inclusion inter_subset_right
  have agree (p : C(I, ↥(A ∩ B))) : a.read u (i.comp p) = b.read v (j.comp p) := by
    exact (T.read_map i a (fun _ => rfl) u p).trans
      ((congrArg (fun k => T.read k p) e).trans (T.read_map j b (fun _ => rfl) v p).symm)
  refine ⟨fun p => if h : ∀ t, p t ∈ A then a.read u (restrictMap p h)
    else if k : ∀ t, p t ∈ B then b.read v (restrictMap p k) else 1, ?_, ?_⟩
  · intro p
    exact dite_eq_left (fun t => (p t).property)
  · intro p
    let q := (ContinuousMap.subtypeVal B).comp p
    by_cases h : ∀ t, q t ∈ A
    · refine (dite_eq_left h).trans ?_
      exact agree (restrictMap q (A := A ∩ B) (fun t => ⟨h t, (p t).property⟩))
    · exact (dite_eq_right h).trans (dite_eq_left (fun t => (p t).property))

private theorem agree_with_extension (z : FundamentalGroup X x →* G)
    (m : Matches w (R.restrict xa ha)
      (z.comp (FundamentalGroup.map (ContinuousMap.subtypeVal A) ⟨x,xa⟩)))
    (p : C(I, X)) (hp : ∀ t, p t ∈ A) : w p = R.read z p := by
  let q := restrictMap p hp
  exact (m q).trans (((R.restrict xa ha).read_map (ContinuousMap.subtypeVal A)
    R (fun _ => rfl) z q).symm)

theorem extension_unique (H : LocalRule A B w) (z : FundamentalGroup X x →* G)
    (ma : Matches w (R.restrict xa ha)
      (z.comp (FundamentalGroup.map (ContinuousMap.subtypeVal A) ⟨x,xa⟩)))
    (mb : Matches w (R.restrict xb hb)
      (z.comp (FundamentalGroup.map (ContinuousMap.subtypeVal B) ⟨x,xb⟩))) :
    z = H.desc x := by
  let _ : ContractibleSpace I := contractI
  apply MonoidHom.ext
  rintro ⟨u⟩
  induction u using Path.Homotopic.Quotient.ind with | mk p =>
  change z (FundamentalGroup.fromPath (.mk p)) = H.value p.toContinuousMap
  obtain ⟨d, hd⟩ := R.exact z p.toContinuousMap
  have prim : Primitive w p.toContinuousMap d := by
    intro t
    have sides : p t ∈ interior A ∪ interior B := H.cover.symm ▸ mem_univ _
    rcases sides with ht | ht
    · refine ⟨p ⁻¹' A, p.continuous.continuousAt.preimage_mem_nhds
        (mem_interior_iff_mem_nhds.mp ht), fun q hq => ?_⟩
      rw [agree_with_extension R xa ha z ma _ hq]
      exact hd q (fun _ => mem_univ _)
    · refine ⟨p ⁻¹' B, p.continuous.continuousAt.preimage_mem_nhds
        (mem_interior_iff_mem_nhds.mp ht), fun q hq => ?_⟩
      rw [agree_with_extension R xb hb z mb _ hq]
      exact hd q (fun _ => mem_univ _)
  have e : R.read z p.toContinuousMap * d 0 = d 1 := hd (.id I) (fun _ => mem_univ _)
  rw [H.value_eq prim, ← e, mul_inv_cancel_right, R.read_loop]

end
end Quadrisecants.VanKampen
