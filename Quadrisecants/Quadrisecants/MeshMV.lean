import Quadrisecants.MeshSequence
import Quadrisecants.MeshDegree
import Quadrisecants.ComplementMV

/-! From chains with compact supports to both exactness assertions
used in the arc argument. Empty and one-point computations for H₁
can also be obtained from the Hurewicz comparison. -/

namespace Quadrisecants.Mesh.Complex
open Set Quadrisecants.Complement
noncomputable section

variable {E P M N L : Type*} [NormedAddCommGroup E]
  [AddCommGroup P] [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
  (C : Complex E P M N L)

open scoped Classical in
def bd {U V K : Set E} (h : Kᶜ = U ∪ V) :
    C.two.groups.H Kᶜ →+ C.one.groups.H (U ∩ V) :=
  if ho : IsOpen U ∧ IsOpen V then C.delta h ho.1 ho.2 else 0

theorem bd_eq {U V K : Set E} (h : Kᶜ = U ∪ V) (ou : IsOpen U) (ov : IsOpen V) :
    C.bd h = C.delta h ou ov := dite_eq_left ⟨ou,ov⟩

def mv [NormedSpace ℝ E]
    (pt : ∀ p : E, Subsingleton (C.one.groups.H {p}ᶜ))
    (cv₁ : ∀ {U : Set E}, IsOpen U → Convex ℝ U → Subsingleton (C.one.groups.H U))
    (cv₂ : ∀ {U : Set E}, IsOpen U → Convex ℝ U → Subsingleton (C.two.groups.H U)) :
    MV C.two.groups C.one.groups where
  bd := C.bd
  natural := by
    intro U V K U' V' K' h h' s t r ou ov ou' ov' x
    rw [C.bd_eq h ou ov,C.bd_eq h' ou' ov']
    exact C.natural h ou ov h' ou' ov' s t (compl_subset_compl.mpr r) x
  exact₁ := by
    intro U V K h ou ov y p q
    rw [C.bd_eq h ou ov]
    exact C.exact₁ h ou ov y p q
  exact₂ := by
    intro U V K h ou ov x
    rw [C.bd_eq h ou ov]
    exact C.exact₂ h ou ov x
  empty₁ := by
    rw [compl_empty]
    exact cv₁ isOpen_univ convex_univ
  point₁ := pt
  localZero := model_localZero C.faces C.edges C.d₂ C.d₁
  convex₁ := cv₁
  convex₂ := cv₂

def degrees [NormedSpace ℝ E]
    (pt : ∀ x : E, C.two.groups.H {x}ᶜ ≃+ ℤ)
    (big : ∀ {K : Set E}, IsCompact K → ∃ w : C.two.groups.H Kᶜ, ∀ x (hx : x ∈ K),
      pt x (C.two.groups.res (singleton_subset_iff.mpr hx) w) = 1)
    (inj : Function.Injective C.d₃)
    (cv₂ : ∀ {U : Set E}, IsOpen U → Convex ℝ U → Subsingleton (C.two.groups.H U)) :
    Degrees C.two.groups where
  point := pt
  big := big
  localZero := model_localZero C.cubes C.faces C.d₃ C.d₂
  sep := C.separated inj
  empty := by
    rw [compl_empty]
    exact cv₂ isOpen_univ convex_univ
  glue := C.glue

end
end Quadrisecants.Mesh.Complex
