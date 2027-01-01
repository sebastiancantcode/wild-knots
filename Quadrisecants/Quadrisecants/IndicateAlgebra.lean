import Quadrisecants.LocalIndicable
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.RingTheory.PrincipalIdealDomain

/-! A finite list of relators tests descent of every integral character.
Only the images of the relators in the abelianization matter. -/
namespace Quadrisecants.Indicate
open Set SupportDrop
noncomputable section
universe u

private theorem sub_fg {A : Type*} [CommGroup A] [Group.FG A]
    (N : Subgroup A) : N.FG := by
  let _ : Module.Finite ℤ (Additive A) :=
    Module.Finite.iff_addGroup_fg.mpr (GroupFG.iff_add_fg.mp inferInstance)
  rw [N.fg_iff_add_fg, ← AddSubgroup.toIntSubmodule_toAddSubgroup N.toAddSubgroup,
    ← Submodule.fg_iff_addSubgroup_fg]
  exact IsNoetherian.noetherian _

theorem relators {F H : Type*} [Group F] [Group H] [Group.FG F] (p : F →* H) :
    ∃ R : Set F, R.Finite ∧ R ⊆ p.ker ∧
      ∀ c : F →* Multiplicative ℤ, R ⊆ c.ker → p.ker ≤ c.ker := by
  let a : F →* Group.Abelianization F := Group.Abelianization.of
  let _ : Group.FG (Group.Abelianization F) :=
    Group.fg_of_surjective (Group.Abelianization.surjective_of F)
  obtain ⟨S,hS,fin⟩ := (p.ker.map a).fg_iff.mp (sub_fg _)
  have lift (s : S) : ∃ x ∈ p.ker, a x = s.val := by
    change s.val ∈ p.ker.map a
    rw [← hS]
    exact Subgroup.subset_closure s.2
  choose w hw ha using lift
  let _ : Finite S := fin
  refine ⟨range w,finite_range _,range_subset_iff.mpr hw,?_⟩
  intro c hc
  have sub : p.ker.map a ≤ (Group.Abelianization.lift c).ker := by
    rw [← hS,Subgroup.closure_le]
    intro s hs
    have e : a (w ⟨s,hs⟩) = s := ha _
    rw [← e]
    exact hc (show w ⟨s,hs⟩ ∈ range w from mem_range_self _)
  intro x hx
  exact sub (show a x ∈ p.ker.map a from ⟨x,hx,rfl⟩)

/-- Every finite list of generators and true relators can be lifted to
a locally indicable group mapping to the given one. -/
def Lifts (G : Type u) [Group G] : Prop :=
  ∀ {ι : Type} [Finite ι] (p : FreeGroup ι →* G) (R : Set (FreeGroup ι)),
    R.Finite → R ⊆ p.ker → ∃ (A : Type u) (_ : Group A), LocallyIndicable A ∧
      ∃ (q : FreeGroup ι →* A) (j : A →* G), j.comp q = p ∧ R ⊆ q.ker

theorem Lifts.indicable {G : Type u} [Group G] (h : Lifts G) : LocallyIndicable G := by
  intro H fg hn
  obtain ⟨ι,fin,p,hp⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp
    ((Group.fg_iff_subgroup_fg H).mpr fg)
  obtain ⟨R,fr,sub,test⟩ := relators p
  have ker : R ⊆ (H.subtype.comp p).ker := by
    intro x hx
    change H.subtype (p x) = 1
    rw [MonoidHom.mem_ker.mp (sub hx),map_one]
  obtain ⟨A,_,ind,q,j,eq,kill⟩ := h (H.subtype.comp p) R fr ker
  have nq : Nontrivial q.range := by
    obtain ⟨y,hy⟩ := exists_ne (1 : H)
    obtain ⟨x,rfl⟩ := hp y
    refine ⟨⟨q.rangeRestrict x,1,fun e => hy (H.subtype_injective ?_)⟩⟩
    have he : q x = 1 := congrArg Subtype.val e
    change (H.subtype.comp p) x = H.subtype 1
    rw [← eq,MonoidHom.comp_apply,he,map_one,map_one]
  have fq : q.range.FG := (Group.fg_iff_subgroup_fg _).mp
    (Group.fg_of_surjective q.rangeRestrict_surjective)
  obtain ⟨d,hd⟩ := ind q.range fq nq
  let c := d.comp q.rangeRestrict
  have ker' : p.ker ≤ c.ker := by
    apply test
    intro x hx
    have e : q.rangeRestrict x = 1 := Subtype.ext (MonoidHom.mem_ker.mp (kill hx))
    change d (q.rangeRestrict x) = 1
    exact (congrArg d e).trans (map_one d)
  refine ⟨p.liftOfSurjective hp ⟨c,ker'⟩,?_⟩
  intro z
  obtain ⟨x,hx⟩ := (hd.comp q.rangeRestrict_surjective) z
  exact ⟨p x,(p.liftOfRightInverse_comp_apply _ _ ⟨c,ker'⟩ x).trans hx⟩

end
end Quadrisecants.Indicate
