module

public import WildKnot.SingularSingle
public import WildKnot.CutComparisonOrbit
public import WildKnot.Window

@[expose] public section

/-!
# Excision of a placed neighborhood above a cut

First apply the single-line theorem in the whole cylinder. The vertical
prism removes the side error after subtracting the positive translate.
Subdivision then returns the filling to a neighborhood of the line.
Only the unpunctured pair requires input from a graph. All calculations
are on finite rational chains, before choosing a coefficient system.
-/

open Set
namespace WildKnot.Cut.GraphExcision
noncomputable section
open Singular Orbit
open Standard (Disk)

variable {η a b : ℝ} {n : ℕ} {L : Line Disk η} {A B H G : Set Space}

def vertical : C(ℝ × E,E) :=
  ⟨fun p => (p.2.1+p.1,p.2.2),(continuous_snd.fst.add continuous_fst).prodMk continuous_snd.snd⟩

def T (n : ℕ) : Chain E n →ₗ[ℚ] Chain E n := push (atTime vertical 1) n

theorem T_gen (σ : Simplex E n) : T n (gen σ) = gen (shift 1 σ) := by
  rw [T,push_gen]
  apply congrArg gen
  apply ordinary.injective
  rw [mapSimplex,Equiv.apply_symm_apply]
  apply ContinuousMap.ext
  intro u
  change ((σ.val u.val).1+1,(σ.val u.val).2) = (shift 1 σ).val u.val
  rw [shift_val 1 σ u.property,Int.cast_one]

theorem T_boundary (x : Chain E (n+1)) :
    boundary n (T (n+1) x) = T n (boundary n x) :=
  push_boundary _ _

theorem T_mem (h : MapsTo (move 1) A B) {x : Chain E n}
    (hx : x ∈ diskChains.onSet n A) : T n x ∈ diskChains.onSet n B := by
  apply push_mem _ _ (show x ∈ onSet n (diskIncl '' A) from hx)
  rintro _ ⟨p,hp,rfl⟩
  refine ⟨move 1 p,h hp,?_⟩
  change (p.1 + ((1:ℤ):ℝ),p.2.val) = (p.1+1,p.2.val)
  rw [Int.cast_one]

theorem diff_mem (h : MapsTo (move 1) A A) {x : Chain E n}
    (hx : x ∈ diskChains.onSet n A) : x - T n x ∈ diskChains.onSet n A :=
  sub_mem hx (T_mem h hx)

theorem up_move (a : ℝ) : MapsTo (move 1) (upper (Z := Disk) a) (upper a) := by
  intro p hp
  change a < p.1 + ((1:ℤ):ℝ)
  exact lt_add_of_lt_of_nonneg hp (by simp)

theorem complement_move (hL : Periodic L) (a : ℝ) :
    MapsTo (move 1) (L.complement a) (L.complement a) :=
  fun p hp => ⟨up_move _ hp.1, fun h => hp.2 ((hL 1 p).mp h)⟩

theorem rim_fill {s : Chain E (n+1)} (hs : s ∈ diskChains.onSet (n+1) (side rim b))
    (hz : boundary n s = 0) :
    ∃ p ∈ diskChains.onSet (n+2) (side rim b), boundary (n+1) p = s - T (n+1) s := by
  have hi : atTime vertical 0 = ContinuousMap.id E := by
    apply ContinuousMap.ext
    intro p
    change (p.1 + 0,p.2) = p
    rw [add_zero]
  have he := prism_identity vertical s
  rw [hi,push_id,hz,map_zero,add_zero] at he
  refine ⟨-prism vertical (n+1) s,neg_mem ?_,by rw [map_neg,he,neg_sub];rfl⟩
  apply prism_mem _ _ (show s ∈ onSet (n+1) (diskIncl '' side rim b) from hs)
  rintro t ht _ ⟨p,hp,rfl⟩
  exact ⟨(p.1+t,p.2),⟨lt_add_of_lt_of_nonneg hp.1 ht.1,hp.2⟩,rfl⟩

/-- An absolute cycle in the full complement bounds after losing two
angular error units and subtracting its positive translate. -/
theorem cylinder (hL : Periodic L) {d : ℝ} (hd : 0 ≤ d) (hd' : d < 1)
    (hy : ∀ u, ‖(L.curve u).2.val‖ ≤ d)
    {x : Chain E (n+1)} (hx : x ∈ diskChains.onSet (n+1) (L.complement (b+2*η)))
    (hz : boundary n x = 0) :
    ∃ p ∈ diskChains.onSet (n+2) (L.complement b), boundary (n+1) p = x - T (n+1) x := by
  have hside : side rim b ⊆ L.complement b := by
    rintro p hp
    refine ⟨hp.1,?_⟩
    rintro ⟨u,rfl⟩
    exact (hy u).not_gt (hd'.trans_eq (show ‖(L.curve u).2.val‖ = 1 from hp.2).symm)
  have hcut := L.relative_cut b diskSubdivision n
    (show side rim (b+2*η) ⊆ upper (b+2*η) from inter_subset_left)
    (side_mono rim (show b ≤ b+2*η by linarith [L.positive]))
    (upper_acyclic _ _) (upper_acyclic _ _) (L.singleLine d hd hd' hy n b)
  obtain ⟨(p : Chain E (n+2)),hp,hs⟩ := hcut x hx (show boundary n x ∈ diskChains.onSet n _ by
    rw [hz];exact zero_mem _)
  have hz' : boundary n (x - boundary (n+1) p) = 0 := by rw [map_sub,hz,square,sub_zero]
  obtain ⟨(q : Chain E (n+2)),hq,he⟩ := rim_fill (s := x - boundary (n+1) p) hs hz'
  refine ⟨p - T (n+2) p + q,add_mem (diff_mem (complement_move hL _) hp)
    (diskChains.mono _ hside hq),?_⟩
  rw [map_add,he,map_sub,T_boundary,map_sub]
  abel

/-- Make a chain small while changing it by a boundary in its original
support. Its boundary is already small for the open cover. -/
private theorem trim_aux {V W : Set Space} (k : ℕ) (x : Chain E (n+1))
    (hx : x ∈ diskChains.onSet (n+1) A)
    (hd : boundary n x ∈ diskChains.small n V W)
    (hk : (subdivide (n+1))^[k] x ∈ diskChains.small (n+1) V W) :
    ∃ q ∈ diskChains.onSet (n+2) A, x - boundary (n+1) q ∈ diskChains.small (n+1) V W := by
  induction k generalizing x with
  | zero =>
    refine ⟨0,zero_mem _,?_⟩
    change x - boundary (n+1) (0 : Chain E (n+2)) ∈ _
    rw [map_zero,sub_zero]
    exact hk
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hk
    have hd' : boundary n (subdivide (n+1) x) ∈ diskChains.small n V W := by
      rw [boundary_subdivide]
      obtain ⟨(v : Chain E n),hv,(w : Chain E n),hw,he⟩ := AddSubgroup.mem_sup.mp hd
      change v + w = boundary n x at he
      rw [← he,map_add]
      exact AddSubgroup.mem_sup.mpr ⟨_,op_mem _ hv,_,op_mem _ hw,rfl⟩
    obtain ⟨(p : Chain E (n+2)),hp,he⟩ := ih _ (op_mem _ hx) hd' hk
    refine ⟨Singular.H (n+1) x + p,add_mem (op_mem _ hx) hp,?_⟩
    have he' : x - boundary (n+1) (Singular.H (n+1) x + p) =
        Singular.H n (boundary n x) + (subdivide (n+1) x - boundary (n+1) p) := by
      rw [map_add,eq_sub_iff_add_eq.mpr (homotopy x)]
      abel
    rw [he']
    exact add_mem (diskSubdivision.small_H hd) he

theorem trim {V W : Set Space} (hv : IsOpen V) (hw : IsOpen W)
    (ha : A ⊆ V ∪ W) {x : Chain E (n+1)}
    (hx : x ∈ diskChains.onSet (n+1) A)
    (hd : boundary n x ∈ diskChains.small n V W) :
    ∃ q ∈ diskChains.onSet (n+2) A, x - boundary (n+1) q ∈ diskChains.small (n+1) V W := by
  obtain ⟨k,hk⟩ := diskSubdivision.shrink (n+1) V W hv hw x (diskChains.mono _ ha hx)
  exact trim_aux k x hx hd hk

/-- Injectivity in relative excision. The neighborhood A need not be open.
Its interior need only contain the part outside V. -/
theorem excision {V W : Set Space} (hv : IsOpen V) (hw : IsOpen W)
    (ha : A ⊆ V ∪ W) (hwa : W ⊆ A)
    (hac : diskChains.AcyclicAt n (V ∪ W))
    {x y : Chain E (n+1)}
    (hx : x ∈ diskChains.onSet (n+1) A) (hy : y ∈ diskChains.onSet (n+1) V)
    (he : boundary n x = boundary n y) :
    ∃ q ∈ diskChains.onSet (n+2) A, x - boundary (n+1) q ∈ diskChains.onSet (n+1) (V ∩ A) := by
  have hd : boundary n x ∈ diskChains.small n V W := by
    rw [he]
    exact AddSubgroup.mem_sup_left (boundary_mem hy)
  obtain ⟨(t : Chain E (n+2)),ht,hs⟩ := trim hv hw ha hx hd
  have hc : x - boundary (n+1) t - y ∈ diskChains.small (n+1) V W :=
    sub_mem hs (AddSubgroup.mem_sup_left hy)
  have hz : boundary n (x - boundary (n+1) t - y) = 0 := by
    rw [map_sub,map_sub,square,sub_zero,he,sub_self]
  obtain ⟨(v : Chain E (n+2)),hv',(w : Chain E (n+2)),hw',he'⟩ :=
    diskSubdivision.small_fill hv hw hac _ hc hz
  change boundary (n+1) v + boundary (n+1) w = x - boundary (n+1) t - y at he'
  have ht' : t + w ∈ diskChains.onSet (n+2) A := add_mem ht (diskChains.mono _ hwa hw')
  refine ⟨t + w,ht',?_⟩
  rw [diskChains.inter]
  refine ⟨?_,(diskChains.onSet _ A).sub_mem hx (boundary_mem ht')⟩
  have heq : x - boundary (n+1) (t+w) = boundary (n+1) v + y := by
    rw [map_add]
    calc
      _ = (x - boundary (n+1) t - y) - boundary (n+1) w + y := by abel
      _ = _ := by rw [← he',add_sub_cancel_right]
  rw [heq]
  exact add_mem (boundary_mem hv') hy

/-- The positive deck transformation fixes the augmentation. -/
theorem T_augmentation (x : Chain E 0) : T 0 x = x := by
  have he (σ : Simplex E 0) : shift 1 σ = σ := by
    apply ordinary.injective
    apply ContinuousMap.ext
    intro u
    have h : ∑ i, u.val i = 1 := u.property
    simp at h
  induction x using Finsupp.induction_linear with
  | zero => exact map_zero _
  | add x y hx hy => rw [map_add,hx,hy]
  | single σ q =>
    rw [← Finsupp.smul_single_one,map_smul]
    change q • T 0 (gen σ) = q • gen σ
    rw [T_gen,he]

/-- If the boundary of a chain in a neighborhood lies in the complement,
its translation difference is homologous there to a chain avoiding the
line. This is the controlled calculation for the relative complex of the
neighborhood modulo its complement. It makes no assumption on its homology. -/
theorem relative_cut (hL : Periodic L) {d : ℝ} (hd : 0 ≤ d) (hd' : d < 1)
    (hy : ∀ u, ‖(L.curve u).2.val‖ ≤ d)
    (hH : MapsTo (move 1) H H) (hi : range L.curve ⊆ interior H)
    {p : Chain E (n+1)} (hp : p ∈ diskChains.onSet (n+1) (upper (b+2*η) ∩ H))
    (hz : boundary n p ∈ diskChains.onSet n (L.complement (b+2*η))) :
    ∃ q ∈ diskChains.onSet (n+2) (upper b ∩ H),
      p - T (n+1) p - boundary (n+1) q ∈ diskChains.onSet (n+1) (L.complement b ∩ H) := by
  let V := L.complement b
  let W := upper b ∩ interior H
  have hv : IsOpen V := (upper_open b).sdiff L.closed.isClosed_range
  have hw : IsOpen W := (upper_open b).inter isOpen_interior
  have hu : V ∪ W = upper b := by
    apply Subset.antisymm (union_subset sdiff_subset inter_subset_left)
    intro a ha
    by_cases h : a ∈ range L.curve
    · exact Or.inr ⟨ha,hi h⟩
    · exact Or.inl ⟨ha,h⟩
  have hsub : upper (b+2*η) ∩ H ⊆ upper b ∩ H := by
    intro a ha
    exact ⟨lt_trans (show b < b+2*η by linarith [L.positive]) ha.1,ha.2⟩
  have hx : p - T (n+1) p ∈ diskChains.onSet (n+1) (upper b ∩ H) :=
    diff_mem (A := upper b ∩ H) (fun _ h => ⟨up_move b h.1,hH h.2⟩) (diskChains.mono _ hsub hp)
  have exist : ∃ y ∈ diskChains.onSet (n+1) V,
      boundary n (p - T (n+1) p) = boundary n y := by
    rw [map_sub,T_boundary]
    cases n with
    | zero =>
      refine ⟨(0 : Chain E 1),zero_mem _,?_⟩
      change boundary 0 p - T 0 (boundary 0 p) = boundary 0 (0 : Chain E 1)
      rw [T_augmentation,sub_self,map_zero]
    | succ n =>
      obtain ⟨(y : Chain E (n+2)),hvy,he⟩ := cylinder hL hd hd' hy hz (square p)
      exact ⟨y,hvy,he.symm⟩
  obtain ⟨y,hvy,eq⟩ := exist
  have ha : upper b ∩ H ⊆ V ∪ W := by rw [hu];exact inter_subset_left
  have hac : diskChains.AcyclicAt n (V ∪ W) := by rw [hu];exact upper_acyclic _ _
  obtain ⟨q,hq,hr⟩ := excision hv hw ha (inter_subset_inter (Subset.refl _) interior_subset)
    hac hx hvy eq
  exact ⟨q,hq,diskChains.mono _ (show V ∩ (upper b ∩ H) ⊆ L.complement b ∩ H from fun _ h => ⟨h.1,h.2.2⟩) hr⟩

/-- Positive degrees, with the index of the bounding chain explicit. -/
theorem hole_cut (hL : Periodic L) {d : ℝ} (hd : 0 ≤ d) (hd' : d < 1)
    (hy : ∀ u, ‖(L.curve u).2.val‖ ≤ d)
    (hH : MapsTo (move 1) H H) (hi : range L.curve ⊆ interior H)
    {p : Chain E (n+2)} (hp : p ∈ diskChains.onSet (n+2) (upper (b+2*η) ∩ H))
    (hz : boundary (n+1) p ∈ diskChains.onSet (n+1) (L.complement (b+2*η))) :
    ∃ q ∈ diskChains.onSet (n+3) (upper b ∩ H),
      p - T (n+2) p - boundary (n+2) q ∈ diskChains.onSet (n+2) (L.complement b ∩ H) :=
  relative_cut hL hd hd' hy hH hi hp hz

/-- An unpunctured filling may first lose some height. From its target
level, returning to the complement costs precisely two error units. -/
theorem graph_cut_slack (ha : b+2*η ≤ a) (hL : Periodic L) {d : ℝ} (hd : 0 ≤ d) (hd' : d < 1)
    (hy : ∀ u, ‖(L.curve u).2.val‖ ≤ d)
    (hH : MapsTo (move 1) H H) (hG : MapsTo (move 1) G G)
    (hi : range L.curve ⊆ interior H) (hgh : G ⊆ H) (havoid : G ⊆ (range L.curve)ᶜ)
    (hfill : diskChains.Kills n (upper a ∩ H) (upper a ∩ G)
      (upper (b+2*η) ∩ H) (upper (b+2*η) ∩ G))
    {x : Chain E (n+1)} (hx : x ∈ diskChains.onSet (n+1) (L.complement a ∩ H))
    (hz : boundary n x ∈ diskChains.onSet n (upper a ∩ G)) :
    ∃ p ∈ diskChains.onSet (n+2) (L.complement b ∩ H),
      x - T (n+1) x - boundary (n+1) p ∈ diskChains.onSet (n+1) (upper b ∩ G) := by
  have hm : L.complement a ∩ H ⊆ upper a ∩ H :=
    inter_subset_inter sdiff_subset (Subset.refl _)
  obtain ⟨(p : Chain E (n+2)),hp,hg⟩ := hfill _ (diskChains.mono _ hm hx) hz
  change x - boundary (n+1) p ∈ diskChains.onSet (n+1) (upper (b+2*η) ∩ G) at hg
  have hsub : upper (b+2*η) ∩ G ⊆ L.complement (b+2*η) ∩ H :=
    fun _ h => ⟨⟨h.1,havoid h.2⟩,hgh h.2⟩
  have hs : L.complement a ∩ H ⊆ L.complement (b+2*η) ∩ H :=
    fun _ h => ⟨⟨ha.trans_lt h.1.1,h.1.2⟩,h.2⟩
  have hdpx : boundary (n+1) p ∈ diskChains.onSet (n+1) (L.complement (b+2*η) ∩ H) := by
    have h : x - (x - boundary (n+1) p) ∈ diskChains.onSet (n+1) (L.complement (b+2*η) ∩ H) :=
      sub_mem (diskChains.mono _ hs hx) (diskChains.mono _ hsub hg)
    rwa [sub_sub_cancel] at h
  obtain ⟨(q : Chain E (n+3)),_,hr⟩ := hole_cut hL hd hd' hy hH hi hp
    (diskChains.mono _ inter_subset_left hdpx)
  refine ⟨_,hr,?_⟩
  have hmove : MapsTo (move 1) (upper (b+2*η) ∩ G) (upper (b+2*η) ∩ G) :=
    fun _ h => ⟨up_move _ h.1,hG h.2⟩
  have hlow : upper (b+2*η) ∩ G ⊆ upper b ∩ G :=
    fun _ h => ⟨lt_trans (show b < b+2*η by linarith [L.positive]) h.1,h.2⟩
  have he : x - T (n+1) x - boundary (n+1) (p - T (n+2) p - boundary (n+2) q) =
      (x - boundary (n+1) p) - T (n+1) (x - boundary (n+1) p) := by
    rw [map_sub,map_sub,square,T_boundary,map_sub]
    abel
  rw [he]
  exact diskChains.mono _ hlow (diff_mem hmove hg)

/-- Relative to a graph, the only additional input is a filling at the
original cut in the unpunctured neighborhood. -/
theorem graph_cut (hL : Periodic L) {d : ℝ} (hd : 0 ≤ d) (hd' : d < 1)
    (hy : ∀ u, ‖(L.curve u).2.val‖ ≤ d)
    (hH : MapsTo (move 1) H H) (hG : MapsTo (move 1) G G)
    (hi : range L.curve ⊆ interior H) (hgh : G ⊆ H) (havoid : G ⊆ (range L.curve)ᶜ)
    (hfill : diskChains.Kills n (upper (b+2*η) ∩ H) (upper (b+2*η) ∩ G)
      (upper (b+2*η) ∩ H) (upper (b+2*η) ∩ G))
    {x : Chain E (n+1)} (hx : x ∈ diskChains.onSet (n+1) (L.complement (b+2*η) ∩ H))
    (hz : boundary n x ∈ diskChains.onSet n (upper (b+2*η) ∩ G)) :
    ∃ p ∈ diskChains.onSet (n+2) (L.complement b ∩ H),
      x - T (n+1) x - boundary (n+1) p ∈ diskChains.onSet (n+1) (upper b ∩ G) :=
  graph_cut_slack le_rfl hL hd hd' hy hH hG hi hgh havoid hfill hx hz

end
end WildKnot.Cut.GraphExcision
