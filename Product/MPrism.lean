module

public import Product.MLinear

@[expose] public section

/-!
# Prisms in a product

A pair of paths determines a square. If the angular phase is pulled
back from the first factor, both triangles have filtration at least that
of the diagonal. The meridional phase may be arbitrary.
-/

namespace WildKnot.Multiplicity
open PathBar PathBar.Total Energy Chains Chains.AngularChange unitInterval
noncomputable section

variable {X F : Type} [TopologicalSpace X] [TopologicalSpace F]
    (q : C(X × F,Target)) (r : ℕ)
    {x y : X} {u v : F} (d : Path x y) (b : Path u v)

abbrev base (p : C(X,Target)) (F : Type) [TopologicalSpace F] : C(X × F,Target) :=
  p.comp ContinuousMap.fst

def slice (c : F) : C(X,X × F) :=
  (ContinuousMap.id X).prodMk (ContinuousMap.const _ c)

abbrev tr {Z : Type} [TopologicalSpace Z] (q : C(Z,Target)) (n : ℕ) {i j : Z} (a : Path i j) :=
  transport q angleRoutes (character n) a

abbrev hor (t : F) := d.prod (Path.refl t)
abbrev vert (z : X) := (Path.refl z).prod b

def lo : C(Δ,X × F) := ⟨fun z => (d (Prism.fst z),b (Prism.snd z)),
  (d.continuous.comp Prism.fst_cont).prodMk (b.continuous.comp Prism.snd_cont)⟩

def hi : C(Δ,X × F) := ⟨fun z => (d (Prism.snd z),b (Prism.fst z)),
  (d.continuous.comp Prism.snd_cont).prodMk (b.continuous.comp Prism.fst_cont)⟩

def box := simplex (lo d b) - simplex (hi d b)

theorem lo_p (t : I) : Triangle.p (lo d b) t = hor d u t :=
  Prod.ext rfl b.source

theorem lo_q (t : I) : Triangle.q (lo d b) t = vert b y t :=
  Prod.ext d.target rfl

theorem hi_p (t : I) : Triangle.p (hi d b) t = vert b x t :=
  Prod.ext d.source rfl

theorem hi_q (t : I) : Triangle.q (hi d b) t = hor d v t :=
  Prod.ext rfl b.target

theorem lo_u (t : I) : Triangle.u (lo d b) t = d.prod b t := rfl

theorem bd_lo :
    faceBd q angleRoutes (character r) (simplex (lo d b)) =
      tr q r (hor d u) • arrow (vert b y) - arrow (d.prod b) + arrow (hor d u) := by
  have h := path_eq q angleRoutes (character r) (lo_p d b)
  rw [faceBd_simplex,h.1,h.2,(path_eq q angleRoutes (character r) (lo_q d b)).1,
    (path_eq q angleRoutes (character r) (lo_u d b)).1]

theorem hi_u (t : I) : Triangle.u (hi d b) t = d.prod b t := rfl

theorem bd_hi :
    faceBd q angleRoutes (character r) (simplex (hi d b)) =
      tr q r (vert b x) • arrow (hor d v) - arrow (d.prod b) + arrow (vert b x) := by
  have h := path_eq q angleRoutes (character r) (hi_p d b)
  rw [faceBd_simplex,h.1,h.2,(path_eq q angleRoutes (character r) (hi_q d b)).1,
    (path_eq q angleRoutes (character r) (hi_u d b)).1]

theorem bd_box :
    faceBd q angleRoutes (character r) (box d b) =
      tr q r (hor d u) • arrow (vert b y) - arrow (vert b x) +
        (arrow (hor d u) - tr q r (vert b x) • arrow (hor d v)) := by
  rw [box,map_sub,bd_lo,bd_hi]
  abel

theorem tr_lo : tr q r (d.prod b) = tr q r (hor d u) * tr q r (vert b y) := by
  have h := flat q angleRoutes (character r) (lo d b)
  rw [(path_eq q angleRoutes (character r) (lo_p d b)).2,
    (path_eq q angleRoutes (character r) (lo_q d b)).2,
    (path_eq q angleRoutes (character r) (lo_u d b)).2] at h
  exact h

theorem tr_hi : tr q r (d.prod b) = tr q r (vert b x) * tr q r (hor d v) := by
  have h := flat q angleRoutes (character r) (hi d b)
  rw [(path_eq q angleRoutes (character r) (hi_p d b)).2,
    (path_eq q angleRoutes (character r) (hi_q d b)).2,
    (path_eq q angleRoutes (character r) (hi_u d b)).2] at h
  exact h

theorem tr_ne (a : Path (x,u) (y,v)) : tr q r a ≠ 0 :=
  by
    let a' := angleRoutes.close (a.map q.continuous)
    change character r a' ≠ 0
    intro ha
    have ee := map_mul (character r) a' a'⁻¹
    simp [ha] at ee

include b in
theorem tr_loop (e : Path x x) : tr q r (hor e u) = tr q r (hor e v) := by
  apply mul_right_cancel₀ (tr_ne q r (vert b x))
  rw [← tr_lo,tr_hi,mul_comm]

variable (c : F) (h : ∀ i j, (q (i,j)).1 = (q (i,c)).1)

include h

theorem path_height (a : Path (x,u) (y,v)) (t : I) :
    lift q a t - height (q (x,u)) =
    lift (q.comp (slice c)) (a.map continuous_fst) t - height (q (x,c)) := by
  let L := lift (q.comp (slice c)) (a.map continuous_fst)
  let k := (lift q a).toContinuousMap - L.toContinuousMap
  have hk (s) : (k s : Angle) = 0 := by
    change ((lift q a s - lift (q.comp (slice c)) (a.map continuous_fst) s : ℝ) : Angle) = 0
    rw [AddCircle.coe_sub,lifts,lifts]
    exact sub_eq_zero.mpr (h _ _)
  obtain ⟨_,he⟩ := period_exists k hk
  have h' := (he t).trans (he 0).symm
  change lift q a t - L t = lift q a 0 - L 0 at h'
  rw [Path.source,Path.source] at h'
  change lift q a t - L t = height (q (x,u)) - height (q (x,c)) at h'
  change lift q a t - height (q (x,u)) = L t - height (q (x,c))
  linarith

theorem prism_weight (a : C(Δ,X × F)) (g : C(Δ,I)) (hg : g (Triangle.e₀₁ 0) = 0)
    (ha : ∀ z, (a z).1 = d (g z)) (hs : a (Triangle.e₀₁ 0) = (x,u)) :
    edgeMin (q.comp (slice c)) d - height (q (x,c)) + height (q (x,u)) ≤ Energy.floor q a := by
  let : ConnectedSpace Δ := Triangle.onto.connectedSpace Triangle.collapse.continuous
  let L := lift (q.comp (slice c)) d
  let k := plane q a - L.toContinuousMap.comp g
  have hk (z) : (k z : Angle) = 0 := by
    change ((plane q a z - lift (q.comp (slice c)) d (g z) : ℝ) : Angle) = 0
    rw [AddCircle.coe_sub,plane_lift,lifts]
    apply sub_eq_zero.mpr
    exact (h (a z).1 (a z).2).trans (by rw [ha];rfl)
  obtain ⟨_,he⟩ := period_exists k hk
  let z := (triangle_min (plane q a)).choose
  have h' := (he z).trans (he (Triangle.e₀₁ 0)).symm
  change plane q a z - L (g z) = plane q a (Triangle.e₀₁ 0) - L (g (Triangle.e₀₁ 0)) at h'
  rw [plane_source,hg,Path.source,hs] at h'
  change plane q a z - L (g z) = height (q (x,u)) - height (q (x,c)) at h'
  have he' : edgeMin (q.comp (slice c)) d ≤ L (g z) := edge_le _ _ _
  change _ ≤ plane q a z
  linarith

theorem vert_weight (z : X) : height (q (z,u)) ≤ edgeMin q (vert b z) := by
  let l := lift q (vert b z)
  have hc : ∀ t s, (l t : Angle) = (l s : Angle) := by
    intro t s
    unfold l
    rw [lifts,lifts]
    exact (h _ _).trans (h _ _).symm
  obtain ⟨t,ht⟩ := min_attained l.toContinuousMap
  have hh := (AddCircle.isCoveringMap_coe (1:ℝ)).const_of_comp l.continuous hc 0 t
  exact le_of_eq (l.source.symm.trans (hh.trans ht.symm))

omit h in
theorem scale {ι : Type} {w : ι → ℝ} {z : ι →₀ Coeff} {a c : ℝ} {k : Coeff}
    (h : Good a w (fun _ => True) z) (hc : c ≤ a + (k.order : ℝ)) :
    Good c w (fun _ => True) (k • z) := by
  intro j hj
  rw [Finsupp.smul_apply,smul_eq_mul] at hj ⊢
  have hh := (h j (right_ne_zero_of_mul hj)).2
  rw [HahnSeries.order_mul (left_ne_zero_of_mul hj) (right_ne_zero_of_mul hj), Int.cast_add]
  exact ⟨trivial,by linarith⟩

theorem good_lo {a : ℝ}
    (ha : a ≤ (edgeMin (q.comp (slice c)) d - height (q (x,c)) + height (q (x,u))) * r) :
    Good a (wt₂ q r) (fun _ => True) (simplex (lo d b)) :=
  Good.single trivial (ha.trans (mul_le_mul_of_nonneg_right
    (prism_weight q d c h (lo d b) ⟨Prism.fst,Prism.fst_cont⟩ rfl (fun _ => rfl)
      (Prod.ext d.source b.source))
    (Nat.cast_nonneg r)))

theorem good_box {a : ℝ}
    (ha : a ≤ (edgeMin (q.comp (slice c)) d - height (q (x,c)) + height (q (x,u))) * r) :
    Good a (wt₂ q r) (fun _ => True) (box d b) :=
  (good_lo q r d b c h ha).sub (Good.single trivial (ha.trans (mul_le_mul_of_nonneg_right
    (prism_weight q d c h (hi d b) ⟨Prism.snd,Prism.snd_cont⟩ rfl (fun _ => rfl)
      (Prod.ext d.source b.source))
    (Nat.cast_nonneg r))))

end
end WildKnot.Multiplicity
