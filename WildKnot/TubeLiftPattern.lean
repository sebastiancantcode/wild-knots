module

public import WildKnot.TubeLiftDiagram
public import WildKnot.TubeLiftWinding

@[expose] public section

/-!
# An explicit embedded tube on a winding-one clasp

Take twelve copies of a closed interval times a disk. Their parameter map
onto the solid torus is a quotient map. The real longitudinal correction
and the transverse coordinates agree at the endpoints, including the seam.
Collisions after wrapping are covered by the finite strip certificate.
-/

open Topology unitInterval

namespace WildKnot.Clasp
open Miter Standard TubeLift
noncomputable section

abbrev Patches := Fin 12 × I × Disk

def wrap : C(Patches,Solid) where
  toFun x := ((time x.1 x.2.1 : Angle), x.2.2)
  continuous_toFun := by
    apply continuous_prod_of_discrete_left.mpr
    intro i
    have h : Continuous fun x : I × Disk => time i x.1 := by unfold time; fun_prop
    exact ((AddCircle.continuous_mk' _).comp h).prodMk continuous_snd

theorem wrap_surj : Function.Surjective wrap := by
  rintro ⟨u,p⟩
  let a := (AddCircle.equivIco (1:ℝ) 0) u
  have ha : (a.val : Angle) = u := (AddCircle.equivIco (1:ℝ) 0).symm_apply_apply u
  have hn : 0 ≤ 12 * a.val := mul_nonneg (by norm_num) a.property.1
  have hu : ⌊12*a.val⌋₊ < 12 := (Nat.floor_lt hn).mpr (by
    norm_num
    linarith [a.property.2])
  let i : Fin 12 := ⟨_,hu⟩
  let t : I := ⟨12*a.val - i.val, sub_nonneg.mpr (Nat.floor_le hn),
    by change 12*a.val - ↑⌊12*a.val⌋₊ ≤ 1; linarith [Nat.lt_floor_add_one (12*a.val)]⟩
  have ht : time i t = a.val := by unfold time t; simp only; ring
  exact ⟨(i,t,p),Prod.ext (show (time i t : Angle) = u by rw [ht,ha]) rfl⟩

theorem quotient : IsQuotientMap wrap :=
  wrap.continuous.isClosedMap.isQuotientMap wrap.continuous wrap_surj

theorem angle_eq (x y : ℝ) : (x : Angle) = (y : Angle) ↔ ∃ k : ℤ, x = y + k := by
  rw [← sub_eq_zero,← AddCircle.coe_sub,AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul,mul_one]
  exact exists_congr fun k => ⟨fun h => by linarith,fun h => by linarith⟩

/-- The real vertex data at the last endpoint differ from the initial data
by one period, which is one hundred units in the strip. -/
theorem joint (i j : Fin 12) (k : ℤ) (h : (i.val : ℤ)+1 = j.val + 12*k) :
    (edge i).t = (slide (edge j) k).s := by
  have cases : (k = 0 ∧ i.val+1 = j.val) ∨ (k = 1 ∧ i = 11 ∧ j = 0) := by
    have hi : (11 : Fin 12).val = 11 := rfl
    have hj : (0 : Fin 12).val = 0 := rfl
    omega
  rcases cases with ⟨rfl,he⟩ | ⟨rfl,rfl,rfl⟩
  · simp [edge,slide,moved,he]
  · rfl

def yz (a : Point) : ℂ := (a.y / 50 : ℝ) + (a.z / 50 : ℝ) * Complex.I

@[simp] theorem yz_re (a : Point) : (yz a).re = a.y / 50 := by simp [yz]
@[simp] theorem yz_im (a : Point) : (yz a).im = a.z / 50 := by simp [yz]

theorem yz_small (i : Fin 12) (t : I) (p : Disk) :
    ‖yz ((edge i).atDisk t p)‖ ≤ 27 / 50 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [yz_re,yz_im,abs_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<50)]
  have hy : |((edge i).atDisk t p).y| ≤ 21 := abs_le.mpr (box i t p).2.1
  have hz : |((edge i).atDisk t p).z| ≤ 6 := abs_le.mpr (box i t p).2.2
  linarith

def transverse (i : Fin 12) (t : I) (p : Disk) : Disk :=
  ⟨yz ((edge i).atDisk t p), by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (yz_small _ _ _).trans (by norm_num)⟩

def patch (i : Fin 12) (t : I) (p : Disk) : ℝ × Disk :=
  (((edge i).atDisk t p).x / 100 - time i t, transverse i t p)

theorem patch_next (i j : Fin 12) (k : ℤ) (h : (i.val : ℤ) + 1 = j.val + 12*k)
    (p : Disk) : patch i 1 p = patch j 0 p := by
  have he : (edge i).atDisk 1 p =
      { (edge j).atDisk 0 p with x := ((edge j).atDisk 0 p).x + 100*(k:ℝ) } := by
    rw [← slide_eq,Edge.at_one,Edge.at_zero,joint i j k h]
  have hi : (i.val : ℝ) + 1 = j.val + 12*(k:ℝ) := by exact_mod_cast h
  apply Prod.ext
  · simp only [patch, he, time, Set.Icc.coe_one, Set.Icc.coe_zero]
    linarith
  · apply Subtype.ext
    simp only [patch,transverse,he,yz]

theorem patch_eq (i j : Fin 12) (t u : I) (p : Disk)
    (h : (time i t : Angle) = (time j u : Angle)) : patch i t p = patch j u p := by
  obtain ⟨k,hk⟩ := (angle_eq _ _).mp h
  unfold time at hk
  have hl : (i.val : ℤ) - 1 ≤ j.val + 12*k := by
    have h' : (i.val : ℝ) - 1 ≤ j.val + 12*(k:ℝ) := by linarith [t.2.1,u.2.2]
    exact_mod_cast h'
  have hh : (j.val : ℤ) + 12*k ≤ i.val+1 := by
    have h' : (j.val : ℝ) + 12*(k:ℝ) ≤ i.val+1 := by linarith [u.2.1,t.2.2]
    exact_mod_cast h'
  have cases : (i=j ∧ k=0) ∨ (i.val:ℤ)+1=j.val+12*k ∨ (j.val:ℤ)+1=i.val+12*(-k) := by omega
  rcases cases with ⟨rfl,rfl⟩ | he | he
  · have he : t = u := Subtype.ext (by simp only [Int.cast_zero] at hk; linarith)
    rw [he]
  · have ha : (i.val : ℝ) + 1 = j.val + 12*(k:ℝ) := by exact_mod_cast he
    have ht : t = 1 := Subtype.ext (by rw [Set.Icc.coe_one]; linarith [u.2.1,t.2.2])
    have hu : u = 0 := Subtype.ext (by rw [Set.Icc.coe_zero]; linarith [u.2.1,t.2.2])
    rw [ht,hu,patch_next i j k he]
  · have ha : (j.val : ℝ) + 1 = i.val + 12*(-(k:ℝ)) := by exact_mod_cast he
    have ht : t = 0 := Subtype.ext (by rw [Set.Icc.coe_zero]; linarith [t.2.1,u.2.2])
    have hu : u = 1 := Subtype.ext (by rw [Set.Icc.coe_one]; linarith [t.2.1,u.2.2])
    rw [ht,hu,patch_next j i (-k) he]


def patches : C(Patches, ℝ × Disk) where
  toFun x := patch x.1 x.2.1 x.2.2
  continuous_toFun := by
    apply continuous_prod_of_discrete_left.mpr
    intro i
    apply Continuous.prodMk
    · simp only [time,Edge.atDisk,interp,Vertex.atDisk,blend]
      fun_prop
    · apply Continuous.subtype_mk
      simp only [yz,Edge.atDisk,interp,Vertex.atDisk,blend]
      fun_prop

theorem compatible : Function.FactorsThrough patches wrap := by
  rintro ⟨i,t,p⟩ ⟨j,u,q⟩ h
  have he : p = q := congrArg Prod.snd h
  subst q
  exact patch_eq i j t u p (congrArg Prod.fst h)

/-- Coordinates on the quotient. The first is the real correction, the
second is measured inside the closed transverse disk. -/
def coordinates : C(Solid, ℝ × Disk) := quotient.lift patches compatible

theorem coordinates_patch (i : Fin 12) (t : I) (p : Disk) :
    coordinates (wrap (i,t,p)) = patch i t p :=
  DFunLike.congr_fun (quotient.lift_comp patches compatible) (i,t,p)

def F : C(Solid, ℝ) := ⟨fun x => (coordinates x).1,coordinates.continuous.fst⟩

def Z : C(Solid, Disk) := ⟨fun x => (coordinates x).2,coordinates.continuous.snd⟩

theorem eval_patch (i : Fin 12) (t : I) (p : Disk) :
    productMap F Z (wrap (i,t,p)) =
      (((((edge i).atDisk t p).x / 100 : ℝ) : Angle), transverse i t p) := by
  change ((time i t : Angle) + ((coordinates (wrap (i,t,p))).1 : Angle),
    (coordinates (wrap (i,t,p))).2) = _
  rw [coordinates_patch]
  simp [patch]

theorem collision {i j : Fin 12} {t u : I} {p q : Disk}
    (he : productMap F Z (wrap (i,t,p)) = productMap F Z (wrap (j,u,q))) :
    wrap (i,t,p) = wrap (j,u,q) := by
  rw [eval_patch,eval_patch] at he
  obtain ⟨k,hk⟩ := (angle_eq _ _).mp (congrArg Prod.fst he)
  have hz : yz ((edge i).atDisk t p) = yz ((edge j).atDisk u q) :=
    congrArg Subtype.val (congrArg Prod.snd he)
  have hy := congrArg Complex.re hz
  have hz' := congrArg Complex.im hz
  rw [yz_re,yz_re] at hy
  rw [yz_im,yz_im] at hz'
  have ex : ((edge i).atDisk t p).x = ((edge j).atDisk u q).x + 100*(k:ℝ) := by linarith
  have ey : ((edge i).atDisk t p).y = ((edge j).atDisk u q).y := by linarith
  have ez : ((edge i).atDisk t p).z = ((edge j).atDisk u q).z := by linarith
  have hx : (edge i).atDisk t p = (slide (edge j) k).atDisk u q := by
    rw [slide_eq]
    dsimp only
    rw [← ex,← ey,← ez]
  have hb := (box i t p).1
  have hc := (box j u q).1
  have lower : -2 < k := by
    have : (-2:ℝ) < k := by linarith
    exact_mod_cast this
  have upper : k < 2 := by
    have : (k:ℝ) < 2 := by linarith
    exact_mod_cast this
  obtain ⟨ha,hp⟩ := coincidence (by omega) (by omega) hx
  exact Prod.ext ((angle_eq _ _).mpr ⟨k,ha⟩) hp

theorem injective : Function.Injective (productMap F Z) := by
  intro x y
  obtain ⟨⟨i,t,p⟩,rfl⟩ := wrap_surj x
  obtain ⟨⟨j,u,q⟩,rfl⟩ := wrap_surj y
  exact collision

/-- An explicit nondegenerate winding-one pattern tube. -/
def tube : TubeLift.Tube :=
  ⟨F,Z,((productMap F Z).continuous.isClosedEmbedding injective).isEmbedding⟩

theorem inside (x : Solid) : ‖(tube.original x).2.val‖ ≤ 27 / 50 := by
  obtain ⟨⟨i,t,p⟩,rfl⟩ := wrap_surj x
  change ‖(productMap F Z (wrap (i,t,p))).2.val‖ ≤ 27 / 50
  rw [eval_patch]
  exact yz_small _ _ _

theorem embedded (θ : ℕ → Framing) :
    ∃ (u : ℕ → Stage) (K : Curves), IsEmbedding K ∧ (placement tube θ).scheme.Branch u K :=
  embedded_limit tube θ

end
end WildKnot.Clasp
