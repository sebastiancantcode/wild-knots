import Quadrisecants.GridComplex
import Quadrisecants.GridPolygon

/-!
# From dyadic cycles to polygonal homology

The value of a cycle is the stable class of its polygonal realizations.
Equality of germs only requires comparison at one sufficiently fine level.
-/
namespace Quadrisecants.LiftedSplit.Grid.Polygon
open Mesh Filter Set
noncomputable section

abbrev P := PolygonGroup.model Space
abbrev G := complex.one

variable {U V : Set Space}

def Presents (x : G.groups.H U) (y : P.groups.H U) : Prop :=
  ∃ (z : G.Z U) (f : edgeSeq), G.mk U z = x ∧ Germ.ofFun f = z.val ∧
    ∀ᶠ n in atTop, ∃ h : realize n (f n) ∈ P.Z U, P.mk U ⟨realize n (f n),h⟩ = y

theorem stages (z : G.Z U) :
    ∃ f : edgeSeq, Germ.ofFun f = z.val ∧ ∀ᶠ n in atTop,
      f (n+1) = refineEdge (f n) ∧ SupportedIn (edgeCell n) U (f n) ∧ edgeBoundary (f n) = 0 := by
  obtain ⟨f,fe,hf⟩ := (edges _ _).mp (complex.supported₁ z)
  have hz := complex.closed₁ z
  rw [← fe,d₁] at hz
  have ev : ∀ᶠ n in atTop, edgeBoundary (f n) = 0 :=
    Germ.coe_eq.mp (show Germ.ofFun (fun i => edgeBoundary (f i)) =
      (Germ.ofFun (fun _ : ℕ => (0 : Cube →₀ ℤ)) : Mesh.Limit _) from hz)
  refine ⟨f,fe,?_⟩
  filter_upwards [hf,ev] with n h e
  exact ⟨h.1,h.2,e⟩

theorem presents_exists (x : G.groups.H U) : ∃ y, Presents x y := by
  obtain ⟨z,rfl⟩ := G.mk_surjective U x
  obtain ⟨f,fe,hf⟩ := stages z
  obtain ⟨m,hm⟩ := eventually_atTop.mp hf
  have closed (n) (hn : m ≤ n) : realize n (f n) ∈ P.Z U :=
    cycle (hm n hn).2.1 (hm n hn).2.2
  refine ⟨P.mk U ⟨_,closed m le_rfl⟩,z,f,rfl,fe,?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn
  refine ⟨closed n hn,(P.mk_eq_iff _ _).mpr ?_⟩
  apply (PolygonGroup.reduce_eq (U := U) _ _).mp
  change PolygonGroup.reduce U (realize n (f n)) = PolygonGroup.reduce U (realize m (f m))
  induction n,hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [(hm n hn).1,reduce_refinement (hm n hn).2.1,ih]

namespace Presents
variable {x x' : G.groups.H U} {y y' : P.groups.H U}

theorem unique (h : Presents x y) (k : Presents x y') : y = y' := by
  obtain ⟨z,f,rfl,ef,hf⟩ := h
  obtain ⟨w,g,ew,eg,hg⟩ := k
  obtain ⟨u,hu,eq⟩ := complex.bound₁.mp ((G.mk_eq_iff z w).mp ew.symm)
  obtain ⟨b,eb,hb⟩ := (dyadic.faces _ _).mp hu
  rw [← eb,dyadic.d₂,← ef,← eg] at eq
  have ev : ∀ᶠ n in atTop, faceBoundary (b n) = f n - g n := Germ.coe_eq.mp eq
  obtain ⟨n,⟨h₁,rfl⟩,⟨h₂,rfl⟩,⟨_,hs⟩,e⟩ := (hf.and (hg.and (hb.and ev))).exists
  apply (P.mk_eq_iff _ _).mpr
  change realize n (f n) - realize n (g n) ∈ PolygonGroup.boundaries U
  rw [← map_sub,← e]
  exact realizes_boundary hs

theorem add (h : Presents x y) (k : Presents x' y') : Presents (x+x') (y+y') := by
  obtain ⟨z,f,rfl,ef,hf⟩ := h
  obtain ⟨w,g,rfl,eg,hg⟩ := k
  refine ⟨z+w,f+g,map_add _ _ _,congrArg₂ (· + ·) ef eg,?_⟩
  filter_upwards [hf,hg] with n hf hg
  obtain ⟨hs,rfl⟩ := hf
  obtain ⟨ht,rfl⟩ := hg
  simp only [Pi.add_apply,map_add]
  exact ⟨(P.Z U).add_mem hs ht, map_add (P.mk U) ⟨_,hs⟩ ⟨_,ht⟩⟩

end Presents

def forward (U : Set Space) : G.groups.H U →+ P.groups.H U where
  toFun x := (presents_exists x).choose
  map_zero' := by
    have h := (presents_exists (0 : G.groups.H U)).choose_spec
    have e := h.add h
    rw [zero_add] at e
    exact add_left_cancel ((h.unique e).symm.trans (add_zero _).symm)
  map_add' x y := (presents_exists (x+y)).choose_spec.unique
    ((presents_exists x).choose_spec.add (presents_exists y).choose_spec)

theorem presents_forward (x : G.groups.H U) : Presents x (forward U x) :=
  (presents_exists x).choose_spec

theorem forward_natural (s : U ⊆ V) (x : G.groups.H U) :
    P.groups.map s (forward U x) = forward V (G.groups.map s x) := by
  refine Presents.unique ?_ (presents_forward _)
  obtain ⟨z,f,ex,ef,hf⟩ := presents_forward x
  refine ⟨⟨z.val,G.monoZ s z.property⟩,f,(G.map_mk s z).symm.trans (congrArg _ ex),ef,?_⟩
  filter_upwards [hf] with n hn
  obtain ⟨h,eq⟩ := hn
  exact ⟨P.monoZ s h,(P.map_mk s ⟨_,h⟩).symm.trans (congrArg _ eq)⟩

end
end Quadrisecants.LiftedSplit.Grid.Polygon
