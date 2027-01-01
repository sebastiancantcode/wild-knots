import Quadrisecants.Source
import Quadrisecants.ScalarDescent

/-!
# Lifting a scalar period on the two slide regions

On D a parallel scalar origin gives a lift with a parallel origin.
On L a parallel vector of augmentation one lifts scalar displacements.
Use a copy of every chart on each region. On the intersection the two
rules agree after translating the origins.
-/

namespace Quadrisecants.Trace
open Set
noncomputable section

universe u v t m
variable {X : Type u} {Y : Type v} {ι : Type t} {M : Type m}
  [TopologicalSpace X] [TopologicalSpace Y] {U : ι → Set Y}
  {f : X → Y} {W : Set Y} {D L : Set X}

namespace Tail

private theorem smaller {A B : Set X} {r : X → M} (h : Parallel A r) (k : B ⊆ A) :
    IsLocallyConstant (fun x : B => r x.val) :=
  IsLocallyConstant.comp_continuous (g := fun x : A => r x.val) h (continuous_inclusion k)

private theorem pull {A : Set Y} {B : Set X} {r : Y → M}
    (hf : Continuous f) (h : IsLocallyConstant (fun y : A => r y.val)) (k : B ⊆ f ⁻¹' A) :
    IsLocallyConstant (fun x : B => r (f x.val)) :=
  h.comp_continuous ((hf.comp continuous_subtype_val).subtype_mk (fun x => k x.property))

variable [AddCommGroup M] [Module ℚ M] [One M]

private theorem source_of_data (g : ι → ι → Y → (M →ₗ[ℚ] M))
    (q : M →ₗ[ℚ] ℚ) (d : ι → ι → Y → ℚ)
    (op : ∀ i, IsOpen (U i)) (hf : Continuous f)
    (pg : ∀ i j, IsLocallyConstant (fun y : ↥(U i ∩ U j) => g i j y.val))
    (pd : ∀ i j, IsLocallyConstant (fun y : ↥(U i ∩ U j) => d i j y.val))
    (cg : ∀ i j k y v, g i j y (g j k y v) = g i k y v)
    (cd : ∀ i j k y, d i k y = d i j y + d j k y)
    (q1 : q 1 = 1) (qg : ∀ i j y v, q (g i j y v) = q v)
    (oD : IsOpen D) (oL : IsOpen L) (cv : ∀ x, x ∈ D ∨ x ∈ L)
    (hw : f ⁻¹' W ⊆ D)
    (s : ι → X → ℚ) (hs : (∀ i, Parallel (D ∩ f ⁻¹' U i) (s i)) ∧
      ∀ i j x, x ∈ D → f x ∈ U i → f x ∈ U j → s i x = d i j (f x) + s j x)
    (σ : ι → X → M) (hσ : (∀ i, Parallel (L ∩ f ⁻¹' U i) (σ i)) ∧
      (∀ i x, x ∈ L → f x ∈ U i → q (σ i x) = 1) ∧
      ∀ i j x, x ∈ L → f x ∈ U i → f x ∈ U j → σ i x = g i j (f x) (σ j x)) :
    ∃ A : Source.{u,v,t,m,0,t} f U g q d, A.SectionOn W := by
  let V (a : ι × Bool) := (if a.2 then L else D) ∩ f ⁻¹' U a.1
  let E (a : ι × Bool) (x : X) := if a.2 then σ a.1 x else (1 : M)
  let r (a : ι × Bool) (x : X) := s a.1 x • E a x
  let b (a c : ι × Bool) (x : X) :=
    if a.2 = true ∧ c.2 = true then d a.1 c.1 (f x) • σ a.1 x
    else r a x - g a.1 c.1 (f x) (r c x)
  have onL (a : ι × Bool) {x} (ha : x ∈ V a) (h : a.2 = true) : x ∈ L := by
    simpa only [h, ite_true] using ha.1
  have onlyL (a : ι × Bool) {x} (ha : x ∈ V a) (h : x ∉ D) : a.2 = true := by
    by_contra e
    exact h (by simpa only [ite_eq_right e] using ha.1)
  have qr (a : ι × Bool) {x} (ha : x ∈ V a) : q (r a x) = s a.1 x := by
    have h : q (E a x) = 1 := by
      by_cases e : a.2 = true
      · simpa only [E, ite_eq_left e] using hσ.2.1 a.1 x (onL a ha e) ha.2
      · simpa only [E, ite_eq_right e] using q1
    simp only [r, map_smul, h, smul_eq_mul, mul_one]
  have pr (a : ι × Bool) {S : Set X} (ha : S ⊆ V a) (hD : S ⊆ D) :
      IsLocallyConstant (fun x : S => r a x.val) := by
    have p : IsLocallyConstant (fun x : S => E a x.val) := by
      by_cases e : a.2 = true
      · simp only [E, ite_eq_left e]
        exact smaller (hσ.1 a.1) (fun _ hx => ⟨onL a (ha hx) e, (ha hx).2⟩)
      · simp only [E, ite_eq_right e]
        exact IsLocallyConstant.const 1
    exact (smaller (hs.1 a.1) (B := S) (fun _ hx => ⟨hD hx,(ha hx).2⟩)).comp₂ p (· • ·)
  -- On D all transitions are differences of the same lifted section.
  have onD (a c : ι × Bool) {x} (ha : x ∈ V a) (hc : x ∈ V c) (h : x ∈ D) :
      b a c x = r a x - g a.1 c.1 (f x) (r c x) := by
    unfold b
    split
    · rename_i e
      have he := hσ.2.2 a.1 c.1 x (onL a ha e.1) ha.2 hc.2
      simp only [r,E,e.1,e.2,ite_true,map_smul,← he,hs.2 a.1 c.1 x h ha.2 hc.2,
        add_smul,add_sub_cancel_right]
    · rfl
  have lifts : Lifts id V (fun a c x => g a.1 c.1 (f x)) q
      (fun a c x => d a.1 c.1 (f x)) b := by
    constructor
    · intro a c
      change IsLocallyConstant (fun x : ↥(V a ∩ V c) => b a c x.val)
      have sub : V a ∩ V c ⊆ f ⁻¹' (U a.1 ∩ U c.1) := fun _ hx => ⟨hx.1.2,hx.2.2⟩
      by_cases e : a.2 = true ∧ c.2 = true
      · simp only [b,ite_eq_left e]
        exact (pull hf (pd a.1 c.1) sub).comp₂ (smaller (hσ.1 a.1)
          (fun _ hx => ⟨onL a hx.1 e.1,hx.1.2⟩)) (· • ·)
      · have k : V a ∩ V c ⊆ D := by
          intro x hx
          by_contra h
          exact e ⟨onlyL a hx.1 h,onlyL c hx.2 h⟩
        simp only [b,ite_eq_right e]
        exact (pr a inter_subset_left k).comp₂
          ((pull hf (pg a.1 c.1) sub).comp₂ (pr c inter_subset_right k) (fun l v => l v))
          (· - ·)
    · intro a c x ha hc
      simp only [id_eq] at ha hc ⊢
      by_cases h : x ∈ D
      · rw [onD a c ha hc h, map_sub, qg, qr a ha, qr c hc,
          hs.2 a.1 c.1 x h ha.2 hc.2, add_sub_cancel_right]
      · have e := onlyL a ha h
        simp only [b,e,onlyL c hc h,and_self,ite_true,map_smul,
          hσ.2.1 a.1 x (onL a ha e) ha.2,smul_eq_mul,mul_one]
    · intro a c k x ha hc hk
      simp only [id_eq] at ha hc hk ⊢
      by_cases h : x ∈ D
      · rw [onD a k ha hk h,onD a c ha hc h,onD c k hc hk h,map_sub,cg]
        exact (sub_add_sub_cancel _ _ _).symm
      · have e := onlyL a ha h
        have he := hσ.2.2 a.1 c.1 x (onL a ha e) ha.2 hc.2
        simp only [b,e,onlyL c hc h,onlyL k hk h,and_self,ite_true,map_smul,← he,
          cd a.1 c.1 k.1 (f x),add_smul]
  have ov (a : ι × Bool) : IsOpen (V a) := by
    refine IsOpen.inter ?_ ((op _).preimage hf)
    split <;> assumption
  have cover (i : ι) (x : X) (h : f x ∈ U i) : ∃ a, a.1 = i ∧ x ∈ V a := by
    rcases cv x with e|e
    · exact ⟨(i,false),rfl,e,h⟩
    · exact ⟨(i,true),rfl,e,h⟩
  refine ⟨⟨ι × Bool,Prod.fst,V,b,ov,fun _ _ h => h.2,cover,lifts⟩,r,?_,?_⟩
  · intro a
    exact pr a (S := V a ∩ f ⁻¹' W) inter_subset_left (inter_subset_right.trans hw)
  · intro a c x ha hc hx
    exact (sub_add_cancel _ _).symm.trans
      (congrArg (· + g a.1 c.1 (f x) (r c x)) (onD a c ha hc (hw hx)).symm)

end Tail

namespace BasedFrame
open Projective Rank SupportDrop

variable {o : Y} {H : Type*} [Group H] [LocallyPathConnectedSpace Y]
  (F : BasedFrame o U) (φ : FundamentalGroup Y o →* H)

local notation "G" => FundamentalGroup Y o
local notation "R" => MonoidAlgebra ℚ H
local notation "ε" => (augmentation (k := ℚ) (P := H))
local notation "ρ" => (MonoidHom.comp (MonoidAlgebra.of ℚ H) φ)

/-- The two parallel sections supplied by the opposite slides give a
source lift of the scalar period with a section over the smaller set. -/
theorem tail_source {u : G → ℚ} (op : ∀ i, IsOpen (U i)) (hf : Continuous f)
    (hu : Crossed (1 : G →* ℚ) u)
    (oD : IsOpen D) (oL : IsOpen L) (cv : ∀ x, x ∈ D ∨ x ∈ L)
    (hw : f ⁻¹' W ⊆ D)
    (s : ι → X → ℚ) (hs : (∀ i, Parallel (D ∩ f ⁻¹' U i) (s i)) ∧
      ∀ i j x, x ∈ D → f x ∈ U i → f x ∈ U j → s i x = F.offset u i j (f x) + s j x)
    (σ : ι → X → R) (hσ : (∀ i, Parallel (L ∩ f ⁻¹' U i) (σ i)) ∧
      (∀ i x, x ∈ L → f x ∈ U i → ε (σ i x) = 1) ∧
      ∀ i j x, x ∈ L → f x ∈ U i → f x ∈ U j → σ i x = F.linear ρ R i j (f x) (σ j x)) :
    ∃ A : Source.{u,v,t,_,0,t} f U (F.linear ρ R) (ε).toLinearMap (F.offset u), A.SectionOn W := by
  refine Tail.source_of_data _ _ _ op hf
    (fun i j => F.locally op i j (fun a => linearAction R (ρ a)))
    (fun i j => F.locally op i j u) ?_ ?_ (map_one ε) ?_ oD oL cv hw s hs σ hσ
  · intro i j k y v
    simp only [linear,linearAction_apply,← mul_smul,← map_mul,F.change_mul]
  · intro i j k y
    unfold offset
    rw [← F.change_mul i j k y,hu,MonoidHom.one_apply,one_smul]
  · intro i j y v
    change (ε).toRingHom (ρ (F.change i j y) * v) = (ε).toRingHom v
    rw [map_mul,augmentation_action φ,one_mul]

end BasedFrame
end
end Quadrisecants.Trace
