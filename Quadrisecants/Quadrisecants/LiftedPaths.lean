import Quadrisecants.BasedFrame

/-!
# The full preimage groupoid in based coordinates

Fix one family of reference paths from the basepoint. A point above y
has a sheet label h, and a path acts on that label by left multiplication
by the image of its based word. Deck changes act on the right by the
inverse. No transitivity of the monodromy on the sheets is assumed.
-/

namespace Quadrisecants.LiftedPaths
open CategoryTheory Trace Path.Homotopic.Quotient
noncomputable section

variable {Y ι Γ : Type*} [TopologicalSpace Y] {o : Y} {U : ι → Set Y}
  [Group Γ] (F : BasedFrame o U) (k : ι) (φ : FundamentalGroup Y o →* Γ)

structure Point (_F : BasedFrame o U) (_k : ι) (_φ : FundamentalGroup Y o →* Γ) where
  y : Y
  h : Γ

/-- A lifted arrow is a homotopy class together with its endpoint condition. -/
abbrev Arrow (x y : Point F k φ) :=
  {p : Path.Homotopic.Quotient x.y y.y // φ (F.word p k k) * x.h = y.h}

def identity (x : Point F k φ) : Arrow F k φ x x :=
  ⟨.refl x.y, by
    change φ (F.change k k x.y) * x.h = _
    rw [F.change_self, map_one, one_mul]⟩

variable {F k φ} {x y z : Point F k φ}

def compose (p : Arrow F k φ x y) (r : Arrow F k φ y z) : Arrow F k φ x z :=
  ⟨p.val.trans r.val, by rw [F.word_trans _ _ k k k, map_mul, mul_assoc, p.property, r.property]⟩

def reverse (p : Arrow F k φ x y) : Arrow F k φ y x := by
  obtain ⟨p, hp⟩ := p
  refine ⟨p.symm, ?_⟩
  have e := F.word_trans p p.symm k k k
  rw [trans_symm] at e
  change F.change k k _ = _ at e
  rw [F.change_self] at e
  rw [← hp, ← mul_assoc, ← map_mul, ← e, map_one, one_mul]

instance (F : BasedFrame o U) (k : ι) (φ : FundamentalGroup Y o →* Γ) :
    Groupoid (Point F k φ) where
  Hom := Arrow F k φ
  id := identity F k φ
  comp := compose
  inv := reverse
  id_comp p := Subtype.ext (refl_trans p.val)
  comp_id p := Subtype.ext (trans_refl p.val)
  assoc p r t := Subtype.ext (trans_assoc p.val r.val t.val)
  inv_comp p := Subtype.ext (symm_trans p.val)
  comp_inv p := Subtype.ext (trans_symm p.val)

def path (p : x ⟶ y) : Path.Homotopic.Quotient x.y y.y := p.val

theorem comp_path (p : x ⟶ y) (r : y ⟶ z) :
    path (p ≫ r) = (path p).trans (path r) := rfl

theorem endpoint (p : x ⟶ y) : φ (F.word (path p) k k) * x.h = y.h := p.property

theorem ext (p r : x ⟶ y) (e : path p = path r) : p = r := Subtype.ext e

variable (F k φ)

/-- Prepending the inverse loop to the path from the ambient basepoint. -/
def deck (a : Γ) : Point F k φ ⥤ Point F k φ where
  obj x := ⟨x.y, x.h * a⁻¹⟩
  map p := ⟨p.val, by change _ * (_ * _) = _ * _; rw [← mul_assoc, p.property]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem deck_path (a : Γ) {x y : Point F k φ} (p : x ⟶ y) :
    path ((deck F k φ a).map p) = path p := rfl

theorem cast_path {y : Y} {h h' : Γ}
    (e : (⟨y, h⟩ : Point F k φ) = ⟨y, h'⟩) :
    path (eqToHom e) = .refl y := by
  have eh : h = h' := congrArg Point.h e
  subst h'
  rfl

end
end Quadrisecants.LiftedPaths
