import Quadrisecants.EndCollarCylinder

/-!
# Choosing the parameter interval between the cuts

A parameter strictly outside the original interval records a missing
cut at an endpoint. Only the other parameters index actual chart
balls. Thus the same construction deals with one cut and two.
-/

namespace Quadrisecants.EndCollar
open Set Metric Filter
open scoped Topology
noncomputable section

variable {Y : Type*} [MetricSpace Y] {f : ℝ → Y} {a b p : ℝ} {U : Set Y}

structure Window (a b p : ℝ) where
  c : ℝ
  d : ℝ
  left : c < p
  right : p < d
  start : (p = a ∧ c < a) ∨ a < c
  stop : (p = b ∧ b < d) ∨ d < b

namespace Window

variable (W : Window a b p)

def sites := ({W.c,W.d} : Set ℝ) ∩ Icc a b

instance sitesFinite : Finite ↥W.sites :=
  ((finite_singleton W.d).insert W.c |>.inter_of_left (Icc a b)).to_subtype

theorem interior_sites (t : W.sites) : t.val ∈ Ioo a b := by
  obtain ⟨t,h,h'⟩ := t
  change t ∈ Ioo a b
  rcases h with (eq|eq)
  · change t = W.c at eq
    subst t
    exact ⟨W.start.resolve_left (fun g => h'.1.not_gt g.2),W.left.trans_le
      (W.stop.elim (fun g => g.1.le) (fun g => (W.right.trans g).le))⟩
  change t = W.d at eq
  subst t
  exact ⟨lt_of_le_of_lt (W.start.elim (fun g => g.1.symm.le) (fun g => (g.trans W.left).le))
    W.right,W.stop.resolve_left (fun g => h'.2.not_gt g.2)⟩

theorem site_ne (t : W.sites) : t.val ≠ p := by
  rintro e
  have h := t.property.1
  rw [e] at h
  exact h.elim W.left.ne' W.right.ne

theorem nonempty_sites (hab : a < b) : W.sites.Nonempty := by
  rcases W.start with x|x
  · have stop := W.stop.resolve_left (fun g => hab.ne (x.1.symm.trans g.1))
    exact ⟨W.d,Or.inr rfl,(x.1.symm.le.trans W.right.le),stop.le⟩
  have pb : p ≤ b := W.stop.elim (fun g => g.1.le) (fun g => (W.right.trans g).le)
  exact ⟨W.c,Or.inl rfl,x.le,W.left.le.trans pb⟩

theorem two_sites (hab : a < b) : ∃ i j : W.sites, ∀ k : W.sites, k = i ∨ k = j := by
  obtain ⟨t,ht⟩ := W.nonempty_sites hab
  by_cases c : W.c ∈ W.sites
  · by_cases d : W.d ∈ W.sites
    · exact ⟨⟨W.c,c⟩,⟨W.d,d⟩,fun k => k.property.1.imp Subtype.ext Subtype.ext⟩
    refine ⟨⟨W.c,c⟩,⟨t,ht⟩,fun k => Or.inl (Subtype.ext ?_)⟩
    exact k.property.1.resolve_right (fun e => d ((show k.val = W.d from e) ▸ k.property))
  refine ⟨⟨t,ht⟩,⟨t,ht⟩,fun k => Or.inl (Subtype.ext ?_)⟩
  have k' : k.val = W.d := k.property.1.resolve_left fun e => c
    ((show k.val = W.c from e) ▸ k.property)
  have t' : t = W.d := ht.1.resolve_left fun e => c ((show t = W.c from e) ▸ ht)
  exact k'.trans t'.symm

end Window

def DenseCharts (f : ℝ → Y) (a b : ℝ) : Prop :=
  ∀ u v : ℝ, a ≤ u → v ≤ b → u < v →
    ∃ t ∈ Ioo u v, NormalChart (f '' Icc a b)ᶜ (f t) univ

theorem window_of_dense (dense : DenseCharts f a b) (hf : ContinuousOn f (Icc a b))
    (hp : p ∈ Icc a b) (near : U ∈ 𝓝 (f p)) :
    ∃ W : Window a b p, f '' (Icc a b ∩ Icc W.c W.d) ⊆ U ∧
      ∀ t : W.sites, NormalChart (f '' Icc a b)ᶜ (f t) univ := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhdsWithin_iff.mp
    (show f ⁻¹' U ∈ 𝓝[Icc a b] p from hf p hp near)
  have l : ∃ c : ℝ, c < p ∧ ((p = a ∧ c < a) ∨ a < c) ∧ p - r < c ∧
      (a ≤ c → NormalChart (f '' Icc a b)ᶜ (f c) univ) := by
    rcases hp.1.eq_or_lt with h|h
    · obtain ⟨c,lc,cp⟩ := exists_between (sub_lt_self p hr)
      exact ⟨c,cp,Or.inl ⟨h.symm,cp.trans_eq h.symm⟩,lc,fun hc =>
        (cp.not_ge (h.symm.le.trans hc)).elim⟩
    obtain ⟨c,hc,flat⟩ := dense (max a (p-r)) p (le_max_left _ _) hp.2
      (max_lt h (sub_lt_self p hr))
    exact ⟨c,hc.2,Or.inr (max_lt_iff.mp hc.1).1,(max_lt_iff.mp hc.1).2,fun _ => flat⟩
  have u : ∃ d : ℝ, p < d ∧ ((p = b ∧ b < d) ∨ d < b) ∧ d < p + r ∧
      (d ≤ b → NormalChart (f '' Icc a b)ᶜ (f d) univ) := by
    rcases hp.2.eq_or_lt with h|h
    · obtain ⟨d,pd,du⟩ := exists_between (lt_add_of_pos_right p hr)
      exact ⟨d,pd,Or.inl ⟨h,h.symm.trans_lt pd⟩,du,fun hd => (pd.not_ge (hd.trans h.symm.le)).elim⟩
    obtain ⟨d,hd,flat⟩ := dense p (min b (p+r)) hp.1 (min_le_left _ _)
      (lt_min h (lt_add_of_pos_right p hr))
    exact ⟨d,hd.1,Or.inr (lt_min_iff.mp hd.2).1,(lt_min_iff.mp hd.2).2,fun _ => flat⟩
  obtain ⟨c,cp,start,lc,left⟩ := l
  obtain ⟨d,pd,stop,du,right⟩ := u
  let W : Window a b p := ⟨c,d,cp,pd,start,stop⟩
  refine ⟨W,?_,?_⟩
  · rintro _ ⟨t,⟨ht,hcd⟩,rfl⟩
    apply sub
    refine ⟨?_,ht⟩
    rw [Real.ball_eq_Ioo]
    exact ⟨lc.trans_le hcd.1,hcd.2.trans_lt du⟩
  · rintro ⟨t,h,ht⟩
    change NormalChart _ (f t) _
    rcases h with e|e
    · change t = c at e
      subst t
      exact left ht.1
    change t = d at e
    subst t
    exact right ht.2

end
end Quadrisecants.EndCollar
