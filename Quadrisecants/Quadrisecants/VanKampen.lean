import Quadrisecants.VanKampenGlue
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# The two-set based van Kampen theorem

The four maps are induced by actual inclusions. The theorem uses the
same square as Tau Ceti's based van Kampen theorem. Here the proof
constructs primitives on the interval and square using the covering
space transport from this project.
-/

namespace Quadrisecants.VanKampen
open Set CategoryTheory CategoryTheory.Limits GrpCat

universe u

private theorem pushout_of_extensions {S L R P : Type u}
    [Group S] [Group L] [Group R] [Group P] {i : S →* L} {j : S →* R}
    {a : L →* P} {b : R →* P} (comm : a.comp i = b.comp j)
    (glue : ∀ {G : Type u} [Group G] (f : L →* G) (g : R →* G),
      f.comp i = g.comp j → ∃! w : P →* G, w.comp a = f ∧ w.comp b = g) :
    IsPushout (ofHom i) (ofHom j) (ofHom a) (ofHom b) := by
  have extensions (c : PushoutCocone (ofHom i) (ofHom j)) :
      ∃! w : P →* c.pt, w.comp a = c.inl.hom ∧ w.comp b = c.inr.hom :=
    glue _ _ (congrArg GrpCat.Hom.hom c.condition)
  choose d hd using fun c => (extensions c).exists
  have sq : ofHom i ≫ ofHom a = ofHom j ≫ ofHom b := GrpCat.hom_ext comm
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk sq (fun c => ofHom (d c))
    (fun c => GrpCat.hom_ext (hd c).1) (fun c => GrpCat.hom_ext (hd c).2) ?_)
  intro c m l r
  exact GrpCat.hom_ext ((extensions c).unique
    ⟨congrArg GrpCat.Hom.hom l, congrArg GrpCat.Hom.hom r⟩ (hd c))

variable {X : Type u} [TopologicalSpace X] {A B : Set X} {x : X}
    (cover : interior A ∪ interior B = univ)
    (hA : IsPathConnected A) (hB : IsPathConnected B) (hAB : IsPathConnected (A ∩ B))
    (hxA : x ∈ A) (hxB : x ∈ B)

private abbrev meetPoint : ↥(A ∩ B) := ⟨x, hxA, hxB⟩

local notation "oAB" => meetPoint hxA hxB
local notation "oA" => (Subtype.mk x hxA : A)
local notation "oB" => (Subtype.mk x hxB : B)
local notation "iA" => FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left) oAB
local notation "iB" => FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right) oAB
local notation "aX" => FundamentalGroup.map (ContinuousMap.subtypeVal A) oA
local notation "bX" => FundamentalGroup.map (ContinuousMap.subtypeVal B) oB

include cover hA hB hAB

/-- The target group can be in any universe. -/
theorem existsUnique_extension {G : Type*} [Group G]
    (u : FundamentalGroup A oA →* G) (v : FundamentalGroup B oB →* G)
    (agreement : u.comp iA = v.comp iB) :
    ∃! z : FundamentalGroup X x →* G, z.comp aX = u ∧ z.comp bX = v := by
  obtain ⟨R, ha, hb⟩ := exists_roads cover hA hB hAB hxA hxB
  obtain ⟨w, ma, mb⟩ := exists_matches R hxA hxB ha hb u v agreement
  have H : LocalRule A B w := by
    refine ⟨cover, ?_⟩
    intro Y _ _ f sides
    exact sides.elim (ma.exact f) (mb.exact f)
  refine ⟨H.desc x, ⟨H.restrict ma, H.restrict_right mb⟩, ?_⟩
  rintro z ⟨rfl, rfl⟩
  exact extension_unique R hxA hxB ha hb H z ma mb

/-- Seifert--van Kampen for a cover by interiors, at a basepoint of
the path-connected intersection. -/
theorem isPushout_fundamentalGroup :
    IsPushout (ofHom iA) (ofHom iB) (ofHom aX) (ofHom bX) := by
  apply pushout_of_extensions
  · apply MonoidHom.ext
    rintro ⟨g⟩
    induction g using Path.Homotopic.Quotient.ind
    rfl
  · exact fun u v => existsUnique_extension cover hA hB hAB hxA hxB u v

end Quadrisecants.VanKampen
