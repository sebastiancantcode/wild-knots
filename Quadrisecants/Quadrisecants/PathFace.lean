import Quadrisecants.FaceTest
import Quadrisecants.Matching

/-! A path with at most two visits cannot move between faces of its
earlier part if every admissible rectangle admits a boundary argument. -/

namespace Quadrisecants.Face

open Set Matching

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  {o : S} {σ : S → ℂ} {h : ℝ → S} {K : Set S} {T : Set ℝ} {a b c d : ℝ}

theorem one_face (hσ : Plane o σ) (hab : a ≤ b) (hbc : b < c)
    (hA : Icc a b ⊆ T) (hB : Icc c d ⊆ T) (hc : ContinuousOn h T)
    (htwo : ∀ z, {s ∈ T | h s = z}.encard ≤ 2)
    (hk : IsCompact K) (ha : h a ∈ K) (hd : Disjoint (h '' Ioo c d) K)
    (hp : o ∉ (h '' Icc a b ∪ K) ∪ h '' Icc c d)
    (hz : ∀ u ∈ Ioo c d, ∀ v ∈ Ioo c d, u < v → ZeroBoxes σ h h a b u v)
    (u : ℝ) (hu : u ∈ Ioo c d) (v : ℝ) (hv : v ∈ Ioo c d)
    (hu' : h u ∉ h '' Icc a b) (hv' : h v ∉ h '' Icc a b) :
    h v ∈ connectedComponentIn (h '' Icc a b ∪ K)ᶜ (h u) := by
  have miss {t} (ht : t ∈ Ioo c d) : h t ∉ K :=
    disjoint_left.mp hd (mem_image_of_mem h ht)
  have off {t} (ht : t ∈ Ioo c d) (ht' : h t ∉ h '' Icc a b) :
      h t ∉ h '' Icc a b ∪ K := fun hm => hm.elim ht' (miss ht)
  have ordered {s t : ℝ} (hs : s ∈ Ioo c d) (ht : t ∈ Ioo c d) (hst : s < t)
      (hs' : h s ∉ h '' Icc a b) (ht' : h t ∉ h '' Icc a b) :
      h t ∈ connectedComponentIn (h '' Icc a b ∪ K)ᶜ (h s) := by
    have sub : Icc s t ⊆ Ioo c d :=
      fun _ hx => ⟨hs.1.trans_le hx.1,hx.2.trans_lt ht.2⟩
    have sub' := sub.trans Ioo_subset_Icc_self
    have pole : o ∉ (h '' Icc a b ∪ K) ∪ h '' Icc s t :=
      fun ho => hp (ho.elim Or.inl (fun hmem => Or.inr (image_mono sub' hmem)))
    refine face_test hσ hab hst.le hk (hc.mono hA) ha (hc.mono (sub'.trans hB))
      pole (off hs hs') (off ht ht') (fun _ hx => miss (sub hx)) ?_ (hz s hs t ht hst)
    rintro x hx y hy hxy he ⟨r,hr,her⟩
    have hpair {z} (hz' : z ∈ Icc a b) (e : h z = h r) : (z,r) ∈ pairs h T :=
      ⟨⟨hA hz',hB (sub' hr)⟩,(hz'.2.trans_lt hbc).trans (sub hr).1,e⟩
    have eq := unique_pair htwo (hpair hx her.symm) (hpair hy (he.symm.trans her.symm)) he
    exact hxy.ne (Prod.mk.inj eq).1
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · exact ordered hu hv hlt hu' hv'
  · exact mem_connectedComponentIn (off hu hu')
  · rw [← connectedComponentIn_eq (ordered hv hu hgt hv' hu')]
    exact mem_connectedComponentIn (off hv hv')

end Quadrisecants.Face
