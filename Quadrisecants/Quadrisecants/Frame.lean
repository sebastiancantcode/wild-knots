import Quadrisecants.PathFace

/-!
# Two trimmed paths with a common connected boundary

We use the image of one continuous path as the external set. No polygonal
approximation, transverse intersection or prescribed Jordan domain is needed.
-/

namespace Quadrisecants.Face

open Set

variable {S : Type*} [TopologicalSpace S]

structure Frame (k : ℝ → S) (T : Set ℝ) (C : Set (ℝ × ℝ)) where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  ab : a < b
  bc : b < c
  cd : c < d
  left : Icc a b ⊆ T
  right : Icc c d ⊆ T
  covers : ∀ q ∈ C, q.1 ∈ Ioo a b ∧ q.2 ∈ Ioo c d
  K : Set S
  path : ∃ x y : S, ∃ p : Path x y, range p = K
  ea : k a ∈ K
  eb : k b ∈ K
  ec : k c ∈ K
  ed : k d ∈ K
  missA : Disjoint (k '' Ioo a b) K
  missB : Disjoint (k '' Ioo c d) K
  miss : Disjoint (k '' Icc a b ∩ k '' Icc c d) K
  o : S
  pole : o ∉ (k '' Icc a b ∪ K) ∪ k '' Icc c d

variable {k : ℝ → S} {T : Set ℝ} {C : Set (ℝ × ℝ)} (F : Frame k T C)

theorem Frame.compact : IsCompact F.K := by
  obtain ⟨x,y,p,hp⟩ := F.path
  rw [← hp]
  exact isCompact_range p.continuous

def Frame.SingleFace : Prop :=
  ∀ u ∈ Ioo F.c F.d, ∀ v ∈ Ioo F.c F.d,
    k u ∉ k '' Icc F.a F.b → k v ∉ k '' Icc F.a F.b →
    k v ∈ connectedComponentIn (k '' Icc F.a F.b ∪ F.K)ᶜ (k u)

/-- For each pole there is a plane coordinate in which every rectangle
away from the pole, with edges missing zero, admits a boundary lift. -/
def Zero (k : ℝ → S) (T : Set ℝ) : Prop :=
  ∀ o : S, ∃ σ : S → ℂ, Plane o σ ∧
    ∀ a b u v : ℝ, a < b → b < u → u < v → Icc a b ⊆ T → Icc u v ⊆ T →
      o ∉ k '' Icc a b ∪ k '' Icc u v → ZeroBoxes σ k k a b u v

theorem Frame.same [CompactSpace S] [T2Space S] (hc : ContinuousOn k T)
    (htwo : ∀ z, {s ∈ T | k s = z}.encard ≤ 2) (hz : Zero k T) :
    F.SingleFace := by
  obtain ⟨σ,hσ,h⟩ := hz F.o
  apply one_face hσ F.ab.le F.bc F.left F.right hc htwo F.compact F.ea F.missB F.pole
  intro u hu v hv huv
  have sub : Icc u v ⊆ Icc F.c F.d := Icc_subset_Icc hu.1.le hv.2.le
  apply h _ _ _ _ F.ab (F.bc.trans hu.1) huv F.left (sub.trans F.right)
  exact fun ho => F.pole (ho.elim (fun e => .inl (.inl e)) (fun e => .inr (image_mono sub e)))

end Quadrisecants.Face
