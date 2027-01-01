import Quadrisecants.Frame
import Quadrisecants.Visits

/-!
# Visits from a frame

After the second path is trimmed, it misses the external set. All common
values are attained in the interiors of the two parameter intervals.
-/

namespace Quadrisecants.Face

open Set Metric

variable {T : Set ℝ} {C : Set (ℝ × ℝ)} {u v : ℝ}

theorem Frame.meet_trim {S : Type*} [TopologicalSpace S] {k : ℝ → S} (F : Frame k T C)
    (hcu : F.c < u) (hvd : v < F.d) :
    (k '' Icc u v) ∩ (k '' Icc F.a F.b ∪ F.K) ⊆ k '' Icc F.a F.b := by
  have sub : Icc u v ⊆ Ioo F.c F.d := fun _ ht ↦ ⟨hcu.trans_le ht.1, ht.2.trans_lt hvd⟩
  exact fun _ hz ↦ hz.2.resolve_right (disjoint_left.mp F.missB (image_mono sub hz.1))

theorem Frame.visits {E : Type*} [NormedAddCommGroup E] {k : ℝ → sphere (0 : E) 1}
    (F : Frame k T C) (hC : C ⊆ Matching.pairs k T)
    (hcu : F.c < u) (_huv : u < v) (hvd : v < F.d)
    (htrim : ∀ t ∈ Icc F.c F.d, k t ∈ k '' Icc F.a F.b → t ∈ Ioo u v) :
    ∃ W : Separator.Visits k T C, W.A = Icc F.a F.b ∧ W.B = Icc u v := by
  have sub : Icc u v ⊆ Icc F.c F.d := Icc_subset_Icc hcu.le hvd.le
  refine ⟨⟨Icc F.a F.b, Icc u v, isCompact_Icc, isCompact_Icc, isPreconnected_Icc,
    F.left, sub.trans F.right, ?_, ?_, ?_⟩, rfl, rfl⟩
  · intro s hs t ht
    exact (hs.2.trans_lt F.bc).trans_le (sub ht).1
  · intro q hq
    obtain ⟨ha, hb⟩ := F.covers q hq
    have ha' := Ioo_subset_Icc_self ha
    exact ⟨ha', Ioo_subset_Icc_self (htrim _ (Ioo_subset_Icc_self hb) ⟨q.1,ha',(hC hq).2.2⟩)⟩
  · rintro z ⟨⟨s, hs, rfl⟩, ⟨t, ht, he⟩⟩
    have hm : k s ∉ F.K := disjoint_left.mp F.miss ⟨⟨s,hs,rfl⟩,t,sub ht,he⟩
    have hs' : s ∈ Ioo F.a F.b :=
      ⟨hs.1.lt_of_ne fun e ↦ hm (e ▸ F.ea), hs.2.lt_of_ne fun e ↦ hm (e.symm ▸ F.eb)⟩
    rw [interior_Icc, interior_Icc]
    exact ⟨⟨s,hs',rfl⟩, t, htrim t (sub ht) ⟨s,hs,he.symm⟩, he⟩

end Quadrisecants.Face
