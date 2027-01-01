import Mathlib.Data.Set.Card

/-!
# Crossing edges of a two-colored triangular mesh

Vertices of the walk are unordered pairs of opposite colors in a face.
A mixed triangle has two such edges. The boundary crossing has one
incident triangle, and at every subsequent crossing the other triangle
determines the unique continuation without backtracking.
-/

namespace Quadrisecants.Crossings

open Set

variable {P F : Type*}

/-- A pair with distinct colors necessarily has two distinct endpoints. -/
def Mixed (col : P → Bool) (u : Set P) : Prop :=
  ∃ a b, col a ≠ col b ∧ u = {a,b}

structure Mesh (P F : Type*) where
  face : F → Set P
  triangle : ∀ f, (face f).ncard = 3
  injective : Function.Injective face
  col : P → Bool
  o : Set P
  mixed : Mixed col o
  one : ∃! f, o ⊆ face f
  two : ∀ u, Mixed col u → u ≠ o → (∃ f, u ⊆ face f) →
    ∃ f g, f ≠ g ∧ ∀ k, u ⊆ face k ↔ k = f ∨ k = g

section Triangle

variable {col : P → Bool} {u v s : Set P}

theorem Mixed.ncard (h : Mixed col u) : u.ncard = 2 := by
  obtain ⟨a,b,hne,rfl⟩ := h
  exact ncard_pair (fun he => hne (congrArg col he))

theorem Mixed.finite (h : Mixed col u) : u.Finite :=
  finite_of_ncard_ne_zero (by rw [h.ncard]; decide)

private theorem fill_triangle (hu : Mixed col u) (ht : s.ncard = 3)
    (hs : u ⊆ s) {c : P} (hc : c ∈ s) (hn : c ∉ u) : insert c u = s := by
  refine eq_of_subset_of_ncard_le (insert_subset_iff.mpr ⟨hc,hs⟩) ?_
    (finite_of_ncard_ne_zero (by rw [ht]; decide))
  rw [ht, ncard_insert_of_notMem hn hu.finite, hu.ncard]

/-- Once the third vertex has the color of the first endpoint, the
other mixed edge joins it to the second endpoint. -/
private theorem companion {a b c : P} (hab : col a ≠ col b) (hca : col c = col a)
    (hc : c ∉ ({a,b} : Set P)) :
    ∃! v : Set P, Mixed col v ∧ v ⊆ insert c {a,b} ∧ v ≠ {a,b} := by
  have hcb : col c ≠ col b := fun he => hab (hca.symm.trans he)
  refine ⟨{c,b}, ⟨⟨c,b,hcb,rfl⟩,?_,?_⟩,?_⟩
  · exact pair_subset_iff.mpr ⟨by simp,by simp⟩
  · intro he
    exact hc (he ▸ (show c ∈ ({c,b} : Set P) by simp))
  rintro _ ⟨⟨x,y,hxy,rfl⟩,hs,hn⟩
  obtain ⟨hx,hy⟩ := pair_subset_iff.mp hs
  simp only [mem_insert_iff,mem_singleton_iff] at hx hy
  rcases hx with h | h | h <;> rcases hy with k | k | k <;> subst x <;> subst y
  · exact (hxy rfl).elim
  · exact (hxy hca).elim
  · rfl
  · exact (hxy hca.symm).elim
  · exact (hxy rfl).elim
  · exact (hn rfl).elim
  · exact pair_comm b c
  · exact (hn (pair_comm b a)).elim
  · exact (hxy rfl).elim

/-- Every triangle containing a mixed edge contains exactly one other
mixed edge. No global finiteness of the mesh is required. -/
theorem Mixed.other (hu : Mixed col u) (ht : s.ncard = 3) (hs : u ⊆ s) :
    ∃! v : Set P, Mixed col v ∧ v ⊆ s ∧ v ≠ u := by
  have hlt : u.ncard < s.ncard := by rw [hu.ncard,ht]; decide
  obtain ⟨c,hc,hn⟩ := exists_mem_notMem_of_ncard_lt_ncard hlt hu.finite
  rw [← fill_triangle hu ht hs hc hn]
  obtain ⟨a,b,hab,rfl⟩ := hu
  have hcol : col c = col a ∨ col c = col b := by
    cases ha : col a <;> cases hb : col b <;> cases hd : col c <;> simp_all
  rcases hcol with h | h
  · exact companion hab h hn
  rw [pair_comm a b] at hn ⊢
  exact companion hab.symm h hn

end Triangle

variable (M : Mesh P F)

abbrev Vert := {u : Set P // Mixed M.col u ∧ ∃ f, u ⊆ M.face f}

def origin : Vert M := ⟨M.o,M.mixed,M.one.exists⟩

def R (u v : Vert M) : Prop :=
  u ≠ v ∧ ∃ f, u.val ⊆ M.face f ∧ v.val ⊆ M.face f

theorem symm {u v : Vert M} (h : R M u v) : R M v u := by
  obtain ⟨hne,f,hu,hv⟩ := h
  exact ⟨hne.symm,f,hv,hu⟩

theorem irrefl (u : Vert M) : ¬ R M u u := fun h => h.1 rfl

/-- Two distinct crossing edges in a common triangle determine the face. -/
theorem face_unique {u v : Vert M} {f g : F} (hne : u ≠ v)
    (huf : u.val ⊆ M.face f) (hvf : v.val ⊆ M.face f)
    (hug : u.val ⊆ M.face g) (hvg : v.val ⊆ M.face g) : f = g := by
  have hn : ¬v.val ⊆ u.val := by
    intro h
    have he := eq_of_subset_of_ncard_le h
      (le_of_eq (u.property.1.ncard.trans v.property.1.ncard.symm)) u.property.1.finite
    exact hne (Subtype.ext he.symm)
  obtain ⟨c,hc,hc'⟩ := not_subset.mp hn
  have hf := fill_triangle u.property.1 (M.triangle f) huf (hvf hc) hc'
  have hg := fill_triangle u.property.1 (M.triangle g) hug (hvg hc) hc'
  exact M.injective (hf.symm.trans hg)

theorem next_in {u : Vert M} {f : F} (hu : u.val ⊆ M.face f) :
    ∃! v : Vert M, u ≠ v ∧ v.val ⊆ M.face f := by
  obtain ⟨v,⟨hm,hv,hne⟩,hun⟩ := u.property.1.other (M.triangle f) hu
  let w : Vert M := ⟨v,hm,f,hv⟩
  refine ⟨w,⟨fun h => hne (congrArg Subtype.val h.symm),hv⟩,?_⟩
  rintro z ⟨hz,hzf⟩
  exact Subtype.ext (hun z.val ⟨z.property.1,hzf,fun he => hz (Subtype.ext he.symm)⟩)

/-- The unique incident triangle at the distinguished crossing chooses
the first step. -/
theorem first : ∃! v, R M (origin M) v := by
  obtain ⟨f,hf,honly⟩ := M.one
  obtain ⟨v,⟨hne,hv⟩,hun⟩ := next_in M (u := origin M) hf
  refine ⟨v,⟨hne,f,hf,hv⟩,?_⟩
  rintro w ⟨hw,g,hg,hwg⟩
  rw [honly g hg] at hwg
  exact hun w ⟨hw,hwg⟩

private theorem across {v : Vert M} {f : F} (hf : v.val ⊆ M.face f)
    (hv : v ≠ origin M) :
    ∃ g, g ≠ f ∧ v.val ⊆ M.face g ∧ ∀ k, v.val ⊆ M.face k → k = f ∨ k = g := by
  have hne : v.val ≠ M.o := fun h => hv (Subtype.ext h)
  obtain ⟨i,j,hij,hi⟩ := M.two v.val v.property.1 hne ⟨f,hf⟩
  rcases (hi f).mp hf with rfl | rfl
  · exact ⟨j,hij.symm,(hi j).mpr (.inr rfl),fun k => (hi k).mp⟩
  exact ⟨i,hij,(hi i).mpr (.inl rfl),fun k hk => ((hi k).mp hk).symm⟩

/-- After entering a crossing other than the distinguished one, exit
through its other incident triangle. -/
theorem step {u v : Vert M} (h : R M u v) (hv : v ≠ origin M) :
    ∃! w, R M v w ∧ w ≠ u := by
  obtain ⟨hne,f,huf,hvf⟩ := h
  obtain ⟨g,hgf,hvg,honly⟩ := across M hvf hv
  obtain ⟨w,⟨hvw,hwg⟩,hun⟩ := next_in M hvg
  refine ⟨w,⟨⟨hvw,g,hvg,hwg⟩,?_⟩,?_⟩
  · rintro rfl
    exact hgf (face_unique M hne hwg hvg huf hvf)
  rintro z ⟨⟨hvz,k,hvk,hzk⟩,hzu⟩
  rcases honly k hvk with hk | hk
  · rw [hk] at hzk
    exact (hzu ((next_in M hvf).unique ⟨hvz,hzk⟩ ⟨hne.symm,huf⟩)).elim
  rw [hk] at hzk
  exact hun z ⟨hvz,hzk⟩

end Quadrisecants.Crossings
