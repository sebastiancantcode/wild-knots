module

public import WildKnot.PathBar

@[expose] public section

/-!
# Singular triangles as concatenation homotopies

Use the triangular region 0 ≤ y ≤ x ≤ 1 with vertices (0,0), (1,0), (1,1).
The square collapses onto it by collapsing the sides t = 0 and t = 1.
The lower edge s = 0 traverses sides 01 and 12 in equal times, while s = 1
traverses side 02. A continuous map out of the square factors through this
collapse precisely when it is constant on each of the two collapsed sides.
-/

open unitInterval Topology
namespace WildKnot.PathBar
noncomputable section

def region : Set (ℝ × ℝ) := {z | 0 ≤ z.2 ∧ z.2 ≤ z.1 ∧ z.1 ≤ 1}

abbrev Δ := ↥region

namespace Triangle

def width (t : I) : ℝ := min (t : ℝ) (1-(t:ℝ))

theorem width_nonneg (t : I) : 0 ≤ width t :=
  le_min t.property.1 (sub_nonneg.mpr t.property.2)

def offset (s t : I) : ℝ := (1 - (s:ℝ)) * width t

theorem offset_bounds (s t : I) : 0 ≤ offset s t ∧ offset s t ≤ width t :=
  ⟨mul_nonneg (sub_nonneg.mpr s.property.2) (width_nonneg t),
    mul_le_of_le_one_left (width_nonneg t) (sub_le_self _ s.property.1)⟩

/-- At fixed t, run along the diagonal-perpendicular segment between the
broken path and the diagonal. -/
def collapse : C(I × I, Δ) where
  toFun st :=
    ⟨((st.2:ℝ) + offset st.1 st.2, (st.2:ℝ) - offset st.1 st.2), by
      obtain ⟨h,h'⟩ := offset_bounds st.1 st.2
      obtain ⟨hu,hv⟩ := le_min_iff.mp h'
      change 0 ≤ (st.2:ℝ) - _ ∧ (st.2:ℝ) - _ ≤ (st.2:ℝ) + _ ∧ (st.2:ℝ) + _ ≤ 1
      constructor
      · exact sub_nonneg.mpr hu
      constructor <;> linarith⟩
  continuous_toFun := by
    unfold offset width
    fun_prop

theorem collapse_left (s : I) : (collapse (s,0)).val = ((0:ℝ),0) := by
  simp [collapse,offset,width]

theorem collapse_right (s : I) : (collapse (s,1)).val = ((1:ℝ),1) := by
  simp [collapse,offset,width]

theorem offset_exists (t : I) (d : ℝ) (h : 0 ≤ d) (h' : d ≤ width t) :
    ∃ s : I, offset s t = d := by
  by_cases he : width t = 0
  · exact ⟨0,by rw [offset,he,mul_zero]; linarith⟩
  have hp := lt_of_le_of_ne (width_nonneg t) (Ne.symm he)
  have hd : d / width t ∈ I :=
    ⟨div_nonneg h hp.le, (div_le_one hp).mpr h'⟩
  refine ⟨⟨1 - d / width t, sub_nonneg.mpr hd.2, sub_le_self _ hd.1⟩,?_⟩
  change (1-(1-d/width t))*width t = d
  rw [sub_sub_cancel,div_mul_cancel₀ _ he]

theorem onto : Function.Surjective collapse := by
  rintro ⟨⟨x,y⟩,hy,hxy,hx⟩
  change 0 ≤ y at hy
  change y ≤ x at hxy
  change x ≤ 1 at hx
  let t : I := ⟨(x+y)/2,by constructor <;> linarith⟩
  have hd : (x-y)/2 ≤ width t := by
    apply le_min <;> dsimp [t] <;> linarith
  obtain ⟨s,he⟩ := offset_exists t ((x-y)/2) (by linarith) hd
  refine ⟨(s,t),Subtype.ext (Prod.ext ?_ ?_)⟩
  · change (x+y)/2 + offset s t = x
    rw [he]
    ring
  · change (x+y)/2 - offset s t = y
    rw [he]
    ring

theorem quotient : IsQuotientMap collapse :=
  collapse.continuous.isClosedMap.isQuotientMap collapse.continuous onto

theorem fibers {s t u v : I} (he : collapse (s,t) = collapse (u,v)) :
    t = v ∧ (s = u ∨ t = 0 ∨ t = 1) := by
  have h₁ : (t:ℝ)+offset s t = (v:ℝ)+offset u v := congrArg (fun p => p.val.1) he
  have h₂ : (t:ℝ)-offset s t = (v:ℝ)-offset u v := congrArg (fun p => p.val.2) he
  have ht : t = v := Subtype.ext (by linarith)
  subst v
  refine ⟨rfl,?_⟩
  by_cases h : width t = 0
  · right
    unfold width at h
    rcases min_choice (t:ℝ) (1-(t:ℝ)) with he'|he'
    · exact Or.inl (Subtype.ext (he'.symm.trans h))
    · exact Or.inr (Subtype.ext (show (t:ℝ) = 1 by linarith))
  · left
    have h' : 1-(s:ℝ) = 1-(u:ℝ) := mul_right_cancel₀ h (add_left_cancel h₁)
    exact Subtype.ext (sub_right_injective h')

def e₀₁ : C(I, Δ) where
  toFun t := ⟨(t,0),le_rfl,t.property.1,t.property.2⟩
  continuous_toFun := by fun_prop

def e₁₂ : C(I, Δ) where
  toFun t := ⟨(1,t),t.property.1,t.property.2,le_rfl⟩
  continuous_toFun := by fun_prop

def e₀₂ : C(I, Δ) where
  toFun t := ⟨(t,t),t.property.1,le_rfl,t.property.2⟩
  continuous_toFun := by fun_prop

theorem top (t : I) : collapse (1,t) = e₀₂ t := by
  apply Subtype.ext
  simp [collapse,offset,e₀₂]

theorem lower₁ (t : I) (h : (t : ℝ) ≤ 1/2) :
    collapse (0,t) = e₀₁ ⟨2*(t:ℝ),by constructor <;> linarith [t.property.1]⟩ := by
  apply Subtype.ext
  have he : width t = t := min_eq_left (by linarith)
  simp [collapse,offset,e₀₁,he,two_mul]

theorem lower₂ (t : I) (h : 1/2 ≤ (t:ℝ)) :
    collapse (0,t) = e₁₂ ⟨2*(t:ℝ)-1,by constructor <;> linarith [t.property.2]⟩ := by
  apply Subtype.ext
  have he : width t = 1-(t:ℝ) := min_eq_right (by linarith)
  simp [collapse,offset,e₁₂,he]
  ring


variable {X : Type} [TopologicalSpace X]

def p (F : C(Δ,X)) : Path (F (e₀₁ 0)) (F (e₀₁ 1)) :=
  ⟨F.comp e₀₁,rfl,rfl⟩

def q (F : C(Δ,X)) : Path (F (e₀₁ 1)) (F (e₁₂ 1)) :=
  ⟨F.comp e₁₂,rfl,rfl⟩

def u (F : C(Δ,X)) : Path (F (e₀₁ 0)) (F (e₁₂ 1)) :=
  ⟨F.comp e₀₂,rfl,rfl⟩

def fill (F : C(Δ,X)) : ((p F).trans (q F)).Homotopy (u F) where
  toFun st := F (collapse st)
  continuous_toFun := F.continuous.comp collapse.continuous
  map_zero_left t := by
    change F (collapse (0,t)) = ((p F).trans (q F)) t
    rw [Path.trans_apply]
    split
    next h => rw [lower₁ t h]; rfl
    next h => rw [lower₂ t (le_of_not_ge h)]; rfl
  map_one_left t := by rw [top]; rfl
  prop' s a ha := by
    rcases ha with rfl|h
    · change F (collapse (s,0)) = ((p F).trans (q F)) 0
      rw [Path.source]
      exact congrArg F (Subtype.ext (collapse_left _))
    · have he : a = 1 := h
      subst a
      change F (collapse (s,1)) = ((p F).trans (q F)) 1
      rw [Path.target]
      exact congrArg F (Subtype.ext (collapse_right _))

def face (F : C(Δ,X)) : Face X := ⟨_,_,_,p F,q F,u F,fill F⟩

def square (f : Face X) : C(I × I, X) := ⟨f.fill,f.fill.continuous⟩

theorem factors (f : Face X) : Function.FactorsThrough (square f) collapse := by
  rintro ⟨s,t⟩ ⟨v,w⟩ h
  obtain ⟨rfl,h'⟩ := fibers h
  change f.fill (s,t) = f.fill (v,t)
  rcases h' with rfl|rfl|rfl
  · rfl
  · rw [Path.Homotopy.source,Path.Homotopy.source]
  · rw [Path.Homotopy.target,Path.Homotopy.target]

def singular (f : Face X) : C(Δ,X) := quotient.lift (square f) (factors f)

theorem sing_collapse (f : Face X) (s t : I) :
    singular f (collapse (s,t)) = f.fill (s,t) :=
  DFunLike.congr_fun (quotient.lift_comp (square f) (factors f)) (s,t)

theorem on₀₂ (f : Face X) (t : I) : singular f (e₀₂ t) = f.u t := by
  rw [← top,sing_collapse]
  exact f.fill.toHomotopy.apply_one t

theorem on₀₁ (f : Face X) (t : I) : singular f (e₀₁ t) = f.p t := by
  let a : I := ⟨(t:ℝ)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩
  have h : (a:ℝ) ≤ 1/2 := by dsimp [a];linarith [t.property.2]
  have he : collapse (0,a) = e₀₁ t := by
    rw [lower₁ a h]
    exact congrArg e₀₁ (Subtype.ext (show 2 * ((t:ℝ)/2) = t by ring))
  rw [← he,sing_collapse]
  have hf : f.fill (0,a) = (f.p.trans f.q) a := f.fill.toHomotopy.apply_zero a
  rw [hf,Path.trans_apply,dite_eq_left h]
  exact congrArg f.p (Subtype.ext (show 2 * ((t:ℝ)/2) = t by ring))

theorem on₁₂ (f : Face X) (t : I) : singular f (e₁₂ t) = f.q t := by
  by_cases h₀ : (t:ℝ) = 0
  · have e : t = 0 := Subtype.ext h₀
    rw [e,Path.source]
    change singular f (e₀₁ 1) = _
    rw [on₀₁,Path.target]
  let a : I := ⟨((t:ℝ)+1)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩
  have h : 1/2 < (a:ℝ) := by dsimp [a];linarith [lt_of_le_of_ne t.property.1 (Ne.symm h₀)]
  have he : collapse (0,a) = e₁₂ t := by
    rw [lower₂ a h.le]
    exact congrArg e₁₂ (Subtype.ext (show 2 * (((t:ℝ)+1)/2) - 1 = t by ring))
  rw [← he,sing_collapse]
  have hf : f.fill (0,a) = (f.p.trans f.q) a := f.fill.toHomotopy.apply_zero a
  rw [hf,Path.trans_apply,dite_eq_right h.not_ge]
  exact congrArg f.q (Subtype.ext (show 2 * (((t:ℝ)+1)/2) - 1 = t by ring))


theorem face_ext {f g : Face X} (hp : ∀ t, f.p t = g.p t)
    (hq : ∀ t, f.q t = g.q t) (hu : ∀ t, f.u t = g.u t)
    (he : ∀ s t, f.fill (s,t) = g.fill (s,t)) : f = g := by
  obtain ⟨a,b,c,p,q,u,h⟩ := f
  obtain ⟨x,y,z,p',q',u',h'⟩ := g
  change ∀ t, p t = p' t at hp
  change ∀ t, q t = q' t at hq
  change ∀ t, u t = u' t at hu
  change ∀ s t, h (s,t) = h' (s,t) at he
  have ha : a = x := by simpa using hp 0
  have hb : b = y := by simpa using hp 1
  have hc : c = z := by simpa using hq 1
  subst x y z
  have h1 := Path.ext (funext hp)
  have h2 := Path.ext (funext hq)
  have h3 := Path.ext (funext hu)
  subst p' q' u'
  have eq : h = h' := Path.Homotopy.coeFn_injective (funext fun st => he st.1 st.2)
  subst h'
  rfl

theorem face_singular (f : Face X) : face (singular f) = f :=
  face_ext (on₀₁ f) (on₁₂ f) (on₀₂ f) (sing_collapse f)

theorem singular_face (F : C(Δ,X)) : singular (face F) = F := by
  apply ContinuousMap.ext
  intro p
  obtain ⟨⟨s,t⟩,rfl⟩ := onto p
  exact sing_collapse (face F) s t

/-- A singular simplex is equivalent to its three edge paths together with
the homotopy filling that particular triangle. -/
def realization : C(Δ,X) ≃ Face X :=
  ⟨face,singular,singular_face,face_singular⟩

end Triangle

namespace Singular
variable {X : Type} [TopologicalSpace X] {b : X} {r : ℕ}
    (R : Routes b) (D : Fox.System (Loops b) r)

abbrev Simplices (X : Type) [TopologicalSpace X] (r : ℕ) :=
  (Fin r × C(Δ,X)) →₀ Coeff

/-- The orientation of the simplex gives boundary 12 − 02 + 01. -/
def toFaces : Simplices X r ≃ₗ[Coeff] T X r :=
  (Finsupp.domLCongr ((Equiv.refl (Fin r)).prodCongr Triangle.realization)).trans
    (LinearEquiv.neg Coeff)

def boundary : Simplices X r →ₗ[Coeff] E X r :=
  (d₂ R D).comp toFaces.toLinearMap

/-- The first side transports both the sheet index and the scalar to vertex 1.
The other two edges have their initial vertex at vertex 0. -/
theorem boundary_formula (j : Fin r) (F : C(Δ,X)) :
    boundary R D (Finsupp.single (j,F) 1) =
    D.χ (R.close (Triangle.p F)) • edge (D.act j (R.close (Triangle.p F))) (Triangle.q F)
      - edge j (Triangle.u F) + edge j (Triangle.p F) := by
  simp [boundary,toFaces,d₂,triangle,Triangle.realization,Triangle.face]
  abel

abbrev complex : MV.Chain where
  C₂ := Simplices X r
  C₁ := E X r
  C₀ := V X r
  d₂ := boundary R D
  d₁ := d₁ R D
  sq c := sq R D (toFaces c)

theorem boundaries :
    LinearMap.range (boundary R D) = LinearMap.range (d₂ R D) := by
  exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr toFaces.surjective)

def pathEquiv : (complex R D).H₁ ≃ₗ[Coeff] (PathBar.complex R D).H₁ := by
  refine Submodule.quotEquivOfEq _ _ ?_
  unfold MV.Chain.boundaries
  change (LinearMap.range (boundary R D)).comap _ = (LinearMap.range (d₂ R D)).comap _
  rw [boundaries]

/-- In degree one, twisted singular chains with sheet labels compute the
action groupoid bar homology. This is proved for arbitrary path-connected
spaces and arbitrary finite sheet systems. -/
def barEquiv : (complex R D).H₁ ≃ₗ[Coeff] D.bar.H₁ :=
  (pathEquiv R D).trans (PathBar.equiv R D)

def matrixEquiv {perm : Equiv.Perm (Fin r)} {t₀ s₀ : Coeff}
    (P : Fox.Presents D perm t₀ s₀) :
    (complex R D).H₁ ≃ₗ[Coeff] Cover.H₁ perm t₀ s₀ :=
  (barEquiv R D).trans P.matrixEquiv

end Singular
end
end WildKnot.PathBar
