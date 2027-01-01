import Quadrisecants.LiftedPathsTransport
import Quadrisecants.PeriodChartsGlue
import Quadrisecants.SlideOriginMap
import Quadrisecants.SlideRegion

/-!
# Sheets and deck labels from two contractions

On each component of a side choose a starting point. Transport the
identity sheet along source paths. Triviality of the images of loops
ensures that the result does not depend on the path. On the overlap
the ratio of the two labels is constant along each path.
-/

namespace Quadrisecants.LiftedPaths
open CategoryTheory Trace Projective AffinePeriod Set
noncomputable section

variable {X Y Z ι Γ : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {o : Y} {U : ι → Set Y} [Group Γ]
  (F : BasedFrame o U) (k : ι) (φ : FundamentalGroup Y o →* Γ)
  {f : X → Y} (hf : Continuous f)

structure Routes where
  side : Bool → Set X
  op : ∀ s, IsOpen (side s)
  cover : ∀ x, ∃ s, x ∈ side s
  h : Bool → X → Γ
  along : ∀ s {x y : X} (p : Path x y), (∀ t, p t ∈ side s) →
    φ (F.word (.mk (p.map hf)) k k) * h s x = h s y

/-- Trivialized loops give a section of the sheets, on a possibly
disconnected source domain. Values off the domain are arbitrary. -/
theorem route_of_loops (S : Set X)
    (loops : ∀ (x : S) (p : Path x x), φ (F.slideWord hf p k k) = 1) :
    ∃ h : X → Γ, ∀ {x y : X} (p : Path x y), (∀ t, p t ∈ S) →
      φ (F.word (.mk (p.map hf)) k k) * h x = h y := by
  classical
  let b (x : S) := (Quotient.mk (pathSetoid S) x).out
  have hb (x : S) : Joined (b x) x := @Quotient.mk_out' S (pathSetoid S) x
  let r (x : S) := (hb x).somePath
  let w {x y : S} (p : Path x y) := φ (F.slideWord hf p k k)
  have trans {x y z : S} (p : Path x y) (q : Path y z) : w (p.trans q) = w q * w p := by
    unfold w
    rw [F.slideWord_trans _ _ _ k k k, map_mul]
  have same {x y z : S} (e : x = y) (p : Path x z) (q : Path y z) : w p = w q := by
    subst y
    apply mul_left_cancel (a := w q.symm)
    rw [← trans, ← trans]
    exact (loops _ _).trans (loops _ _).symm
  refine ⟨fun x => if hx : x ∈ S then w (r ⟨x, hx⟩) else 1, ?_⟩
  intro x y p hp
  have hx : x ∈ S := p.source ▸ hp 0
  have hy : y ∈ S := p.target ▸ hp 1
  let a : S := ⟨x, hx⟩
  let d : S := ⟨y, hy⟩
  let t : Path a d :=
    { toFun := fun s => ⟨p s, hp s⟩
      continuous_toFun := p.continuous.subtype_mk _
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  have e : b a = b d := congrArg Quotient.out (ZerothHomotopy.sound t)
  simp only [dite_eq_left hx, dite_eq_left hy]
  exact (trans (r a) t).symm.trans (same e ((r a).trans t) (r d))

theorem routes_of_contractions (e : C(Y,Z)) (S : Bool → Set X)
    (op : ∀ s, IsOpen (S s)) (cv : ∀ x, ∃ s, x ∈ S s)
    (hc : ∀ s, Slides.ContractsAfter hf e (S s)) :
    Nonempty (Routes F k (FundamentalGroup.map e o) hf) := by
  choose h hh using fun s => route_of_loops F k (FundamentalGroup.map e o) hf (S s)
    (fun x p => F.slideWord_map_eq_one hf e (hc s) x p k)
  exact ⟨⟨S, op, cv, h, fun s _ _ p hp => hh s p hp⟩⟩

namespace Routes
variable {F k φ hf} (r : Routes F k φ hf)

def point (s : Bool) (x : X) : Point F k φ := ⟨f x, r.h s x⟩

def move (s : Bool) {x y : X} (p : Path x y) (hp : ∀ t, p t ∈ r.side s) :
    r.point s x ⟶ r.point s y := ⟨.mk (p.map hf), r.along s p hp⟩

def label (x : X) := (r.h true x)⁻¹ * r.h false x

theorem label_along {x y : X} (p : Path x y)
    (h : ∀ t, p t ∈ r.side false) (j : ∀ t, p t ∈ r.side true) :
    r.label y = r.label x := by
  rw [label, label, ← r.along false p h, ← r.along true p j,
    mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem label_point (x : X) :
    (deck F k φ (r.label x)).obj (r.point false x) = r.point true x := by
  change (⟨f x, r.h false x * (r.label x)⁻¹⟩ : Point F k φ) = ⟨f x, r.h true x⟩
  rw [label, mul_inv_rev, inv_inv, mul_inv_cancel_left]

variable {R E M : Type*} [Ring R] [AddCommGroup E] [Module R E] [Module ℚ E]
  [AddCommGroup M] [Module R M] [Module ℚ M] (L : Γ →* R) (q : E →ₗ[R] M)
  {u : FundamentalGroup Y o → M} (hu : Crossed (L.comp φ) u)

/-- This is the geometric comparison on the two-set overlap. After
forgetting the sheet, both lifts are the same path in the target. -/
def sheets : Sheets (action F k φ L q hu) X where
  side := r.side
  point := r.point
  move := r.move
  label := r.label
  agree {x y} p h j := by
    have e := r.label_along p h j
    have hy := r.label_point y
    rw [e] at hy
    refine ⟨r.label x, rfl, e, r.label_point x, hy, ?_⟩
    apply LiftedPaths.ext
    rw [comp_path, comp_path]
    have cx : path (eqToHom (r.label_point x)) = .refl (f x) :=
      cast_path F k φ (y := f x) (h := r.h false x * (r.label x)⁻¹) (h' := r.h true x)
        (r.label_point x)
    have cy : path (eqToHom hy) = .refl (f y) :=
      cast_path F k φ (y := f y) (h := r.h false y * (r.label x)⁻¹) (h' := r.h true y) hy
    change (Path.Homotopic.Quotient.mk (p.map hf)).trans (path (eqToHom hy)) =
      (path (eqToHom (r.label_point x))).trans (.mk (p.map hf))
    rw [cx, cy]
    exact (Path.Homotopic.Quotient.trans_refl (.mk (p.map hf))).trans
      (Path.Homotopic.Quotient.refl_trans (.mk (p.map hf))).symm

end Routes
end
end Quadrisecants.LiftedPaths
