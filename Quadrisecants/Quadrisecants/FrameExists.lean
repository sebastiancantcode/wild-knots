import Quadrisecants.FrameCut
import Quadrisecants.FacePathJoin
import Quadrisecants.PoleWindows

/-!
# An enclosing path in place of an enclosing Jordan domain

The common values in the two enlarged time intervals form an injective
image of a compact subset of the real line. Their complement, punctured
at a spare pole, contains a path through the four endpoint images.
Cut back to the first hits of that path on each side of each projection.
-/

namespace Quadrisecants.Face

open Set Matching

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  {k : ℝ → S} {T : Set ℝ} {p : ℝ × ℝ} {C : Set (ℝ × ℝ)}

theorem frame_exists (charts : ∀ w : S, Nonempty (({w}ᶜ : Set S) ≃ₜ ℂ))
    (ho : IsOpen T) (hc : ContinuousOn k T) (htwo : ∀ v, {s ∈ T | k s = v}.encard ≤ 2)
    (hp : p ∈ pairs k T) (he : C = connectedComponentIn (pairs k T) p) (hk : IsCompact C) :
    Nonempty (Frame k T C) := by
  obtain ⟨a,b,c,d,o,hab,hbc,hcd,ha,hb,sl,sr,dis,pole⟩ :=
    Separator.pole_windows_of_pairs ho hc htwo hp he hk
  let X := k '' Icc a b ∩ k '' Icc c d
  have hX : IsCompact X := (isCompact_Icc.image_of_continuousOn (hc.mono ha)).inter
    (isCompact_Icc.image_of_continuousOn (hc.mono hb))
  obtain ⟨D,hD,cD,iD,eD⟩ := cross_times hc htwo isCompact_Icc isCompact_Icc ha hb
    (fun _ hs _ ht => (hs.2.trans_lt hbc).trans_le ht.1)
  let L : Set S := {k a,k b,k c,k d}
  have miss (z) (hz : z ∈ L) : z ∉ X := fun h => disjoint_left.mp dis h hz
  have ne (z) (hz : z ∈ L) : z ≠ o := by
    intro h
    apply pole
    rw [← h]
    rcases hz with rfl|rfl|rfl|rfl
    · exact .inl (mem_image_of_mem _ (left_mem_Icc.mpr hab.le))
    · exact .inl (mem_image_of_mem _ (right_mem_Icc.mpr hab.le))
    · exact .inr (mem_image_of_mem _ (left_mem_Icc.mpr hcd.le))
    · exact .inr (mem_image_of_mem _ (right_mem_Icc.mpr hcd.le))
  have join (x) (hx : x ∈ L) (y) (hy : y ∈ L) : JoinedIn (X ∪ {o})ᶜ x y :=
    joined_compl_extra charts hX hD k cD iD eD (miss x hx) (miss y hy)
      (fun h => pole (.inl h.1)) (ne x hx) (ne y hy)
  have a' : k a ∈ L := by simp [L]
  have b' : k b ∈ L := by simp [L]
  have c' : k c ∈ L := by simp [L]
  have d' : k d ∈ L := by simp [L]
  obtain ⟨P,hP,eb,ec⟩ := through_four (join _ a' _ b') (join _ b' _ c') (join _ c' _ d')
  have con : IsConnected C := he ▸ isConnected_connectedComponentIn_iff.mpr hp
  have sub : C ⊆ pairs k T := he ▸ connectedComponentIn_subset _ _
  exact cut_frame hc htwo con hk sub hbc ha hb sl sr pole P eb ec hP

end Quadrisecants.Face
