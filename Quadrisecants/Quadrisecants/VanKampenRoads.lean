import Quadrisecants.VanKampenExtend
import Quadrisecants.BasedFrame

/-!
# Evaluating paths by closing them at the basepoint

The same paths to the basepoint serve on both sides and on the overlap.
Every map from a simply connected space pulls a rule of this form back
to one with a primitive.
-/

namespace Quadrisecants.VanKampen
open Set unitInterval
noncomputable section

variable {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G]
  {x : X} {y : Y} {A B : Set X}

/-- A choice of paths based at x, normalized at x itself. -/
structure Roads (x : X) where
  r : ∀ z : X, Path x z
  based : r x = Path.refl x

def Roads.Within (R : Roads x) (A : Set X) : Prop :=
  ∀ z ∈ A, ∀ t, R.r z t ∈ A

theorem exists_roads (cover : interior A ∪ interior B = univ)
    (a : IsPathConnected A) (b : IsPathConnected B) (ab : IsPathConnected (A ∩ B))
    (xa : x ∈ A) (xb : x ∈ B) : ∃ R : Roads x, R.Within A ∧ R.Within B := by
  have reach (z : X) : ∃ p : Path x z, (z = x → ∀ t, p t = x) ∧
      (z ∈ A → ∀ t, p t ∈ A) ∧ (z ∈ B → ∀ t, p t ∈ B) := by
    by_cases hz : z = x
    · subst z
      exact ⟨Path.refl x, fun _ _ => rfl, fun _ _ => xa, fun _ _ => xb⟩
    by_cases h : z ∈ A
    · by_cases k : z ∈ B
      · obtain ⟨p, hp⟩ := ab.joinedIn _ ⟨xa, xb⟩ _ ⟨h, k⟩
        exact ⟨p, fun e => (hz e).elim, fun _ t => (hp t).1, fun _ t => (hp t).2⟩
      obtain ⟨p, hp⟩ := a.joinedIn _ xa _ h
      exact ⟨p, fun e => (hz e).elim, fun _ => hp, fun e => (k e).elim⟩
    have k : z ∈ interior A ∪ interior B := cover.symm ▸ mem_univ z
    obtain ⟨p, hp⟩ := b.joinedIn _ xb _
      (interior_subset (k.resolve_left (fun hz' => h (interior_subset hz'))))
    exact ⟨p, fun e => (hz e).elim, fun e => (h e).elim, fun _ => hp⟩
  choose r norm ha hb using reach
  exact ⟨⟨r, Path.ext (funext (norm x rfl))⟩, ha, hb⟩

namespace Roads

variable (R : Roads x)

def restrict (hx : x ∈ A) (h : R.Within A) : Roads (⟨x,hx⟩ : A) where
  r z :=
    { toFun := fun t => ⟨R.r z.val t, h _ z.property t⟩
      continuous_toFun := (R.r z.val).continuous.subtype_mk _
      source' := Subtype.ext (R.r _).source
      target' := Subtype.ext (R.r _).target }
  based := by
    apply Path.ext
    exact funext fun t => Subtype.ext (congrArg (fun p : Path x x => p t) R.based)

private def frame : Trace.BasedFrame x (fun _ : Unit => (∅ : Set X)) where
  r _ z := .mk (R.r z)
  based _ := by rw [R.based]; rfl
  along _ _ _ _ h := (h 0).elim

def word {a b : X} (p : Path.Homotopic.Quotient a b) : FundamentalGroup X x :=
  R.frame.word p () ()

theorem word_trans {a b c : X} (p : Path.Homotopic.Quotient a b)
    (q : Path.Homotopic.Quotient b c) : R.word (p.trans q) = R.word q * R.word p :=
  R.frame.word_trans p q () () ()

def read (h : FundamentalGroup X x →* G) (p : C(I, X)) : G :=
  h (R.word (.mk (⟨p, rfl, rfl⟩ : Path (p 0) (p 1))))

theorem read_path (h : FundamentalGroup X x →* G) {a b : X} (p : Path a b) :
    R.read h p.toContinuousMap = h (R.word (.mk p)) := by
  have same {a' b' : X} (q : Path a' b') (e : ∀ t, q t = p t) :
      h (R.word (.mk q)) = h (R.word (.mk p)) := by
    have ha : a' = a := q.source.symm.trans ((e 0).trans p.source)
    have hb : b' = b := q.target.symm.trans ((e 1).trans p.target)
    subst a' b'
    rw [Path.ext (funext e)]
  exact same (⟨p.toContinuousMap, rfl, rfl⟩ : Path (p 0) (p 1)) (fun _ => rfl)

theorem read_loop (h : FundamentalGroup X x →* G) (p : Path x x) :
    R.read h p.toContinuousMap = h (FundamentalGroup.fromPath (.mk p)) := by
  rw [R.read_path]
  exact congrArg h (R.frame.word_loop (FundamentalGroup.fromPath (.mk p)) () ())

/-- A compatible choice of paths commutes with evaluating a path. -/
theorem read_map (f : C(X, Y)) (T : Roads (f x))
    (same : ∀ z, (R.r z).map f.continuous = T.r (f z))
    (h : FundamentalGroup Y (f x) →* G) (p : C(I, X)) :
    T.read h (f.comp p) = R.read (h.comp (FundamentalGroup.map f x)) p := by
  let q : Path (p 0) (p 1) := ⟨p, rfl, rfl⟩
  change T.read h (q.map f.continuous).toContinuousMap = R.read _ q.toContinuousMap
  rw [T.read_path, R.read_path, MonoidHom.comp_apply]
  apply congrArg h
  change FundamentalGroup.fromPath (.mk (((T.r (f (p 0))).trans
      (q.map f.continuous)).trans (T.r (f (p 1))).symm)) =
    FundamentalGroup.fromPath (.mk ((((R.r (p 0)).trans q).trans
      (R.r (p 1)).symm).map f.continuous))
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm, same, same]

theorem exact [SimplyConnectedSpace Y] (h : FundamentalGroup X x →* G) (f : C(Y, X)) :
    ∃ d, ExactOn (R.read h) f d univ := by
  let o := Classical.arbitrary Y
  let r (z : Y) := PathConnectedSpace.somePath o z
  refine ⟨fun z => h (R.word (.mk ((r z).map f.continuous))), ?_⟩
  intro p _
  let q : Path (p 0) (p 1) := ⟨p, rfl, rfl⟩
  have e : Path.Homotopic.Quotient.mk ((r (p 0)).trans q) = .mk (r (p 1)) :=
    Subsingleton.elim _ _
  have t := congrArg (fun a : Path.Homotopic.Quotient o (p 1) => a.map f) e
  change Path.Homotopic.Quotient.mk (((r (p 0)).trans q).map f.continuous) =
    .mk ((r (p 1)).map f.continuous) at t
  rw [Path.map_trans, Path.Homotopic.Quotient.mk_trans] at t
  change R.read h (q.map f.continuous).toContinuousMap * _ = _
  rw [R.read_path, ← map_mul, ← R.word_trans, t]

end Roads
end
end Quadrisecants.VanKampen
