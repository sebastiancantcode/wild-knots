import Quadrisecants.ArcIntegral

/-! Natural integral duality with the exterior parameters modulo constants.
The quotient works equally for empty exteriors, and no point on the
parameter interval is chosen when comparing two regions. -/

namespace Quadrisecants.Family
open Set
noncomputable section

/-- Pointwise addition on integer-valued locally constant functions. -/
scoped instance intLocallyConstant (S : Type*) [TopologicalSpace S] :
    AddCommGroup (LocallyConstant S ℤ) := by
  letI : Zero (LocallyConstant S ℤ) := ⟨LocallyConstant.const S 0⟩
  letI : Add (LocallyConstant S ℤ) :=
    ⟨fun u v => ⟨(u : S → ℤ) + (v : S → ℤ), u.isLocallyConstant.add v.isLocallyConstant⟩⟩
  letI : Neg (LocallyConstant S ℤ) := ⟨fun u => u.map Neg.neg⟩
  letI : Sub (LocallyConstant S ℤ) :=
    ⟨fun u v => ⟨(u : S → ℤ) - (v : S → ℤ), u.isLocallyConstant.sub v.isLocallyConstant⟩⟩
  letI : SMul ℕ (LocallyConstant S ℤ) := ⟨fun n u => u.map (n • ·)⟩
  letI : SMul ℤ (LocallyConstant S ℤ) := ⟨fun n u => u.map (n • ·)⟩
  exact Function.Injective.addCommGroup DFunLike.coe DFunLike.coe_injective rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

def constants (S : Type*) [TopologicalSpace S] : AddSubgroup (LocallyConstant S ℤ) where
  carrier := {u | ∃ c : ℤ, ∀ a, u a = c}
  zero_mem' := ⟨0,fun _ => rfl⟩
  add_mem' := by
    rintro u v ⟨c,hc⟩ ⟨d,hd⟩
    exact ⟨c+d,fun a => congrArg₂ (· + ·) (hc a) (hd a)⟩
  neg_mem' := by
    rintro u ⟨c,hc⟩
    exact ⟨-c,fun a => congrArg Neg.neg (hc a)⟩

abbrev ExteriorClass (S : Type*) [TopologicalSpace S] := LocallyConstant S ℤ ⧸ constants S

namespace ExteriorClass

variable {S T V : Type*} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace V]

def mk : LocallyConstant S ℤ →+ ExteriorClass S := QuotientAddGroup.mk' _

theorem mk_surjective : Function.Surjective (mk (S := S)) := QuotientAddGroup.mk_surjective

theorem mk_zero (u : LocallyConstant S ℤ) : mk u = 0 ↔ ∃ c : ℤ, ∀ a, u a = c :=
  QuotientAddGroup.eq_zero_iff _

theorem mk_eq (u v : LocallyConstant S ℤ) : mk u = mk v ↔ ∃ c : ℤ, ∀ a, u a = v a + c := by
  rw [← sub_eq_zero,← map_sub,mk_zero]
  refine exists_congr fun c => forall_congr' fun a => ?_
  change u a - v a = c ↔ _
  rw [sub_eq_iff_eq_add,add_comm]

def pull (f : C(T,S)) : ExteriorClass S →+ ExteriorClass T :=
  QuotientAddGroup.map _ _ (⟨⟨LocallyConstant.comap f,rfl⟩,fun _ _ => rfl⟩ :
      LocallyConstant S ℤ →+ LocallyConstant T ℤ) (by
    rintro _ ⟨c,h⟩
    exact ⟨c,fun a => h (f a)⟩)

theorem pull_mk (f : C(T,S)) (u : LocallyConstant S ℤ) :
    pull f (mk u) = mk (LocallyConstant.comap f u) := rfl

theorem pull_id (u : ExteriorClass S) : pull (ContinuousMap.id S) u = u := by
  obtain ⟨u,rfl⟩ := mk_surjective u
  rfl

theorem pull_comp (f : C(T,S)) (g : C(V,T)) (u : ExteriorClass S) :
    pull (f.comp g) u = pull g (pull f u) := by
  obtain ⟨u,rfl⟩ := mk_surjective u
  rfl

end ExteriorClass

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Set E} {A : ParamArc L}

namespace ArcDuality
open ExteriorClass
variable (D : ArcDuality A) (X Y : ArcRegion A) (x : ↥(X.O \ X.J))

def abelianMap : Group.Abelianization (FundamentalGroup ↥(X.O \ X.J) x) →*
    Multiplicative (ExteriorClass X.exterior) :=
  Group.Abelianization.lift (MonoidHom.mk'
    (fun g => Multiplicative.ofAdd (ExteriorClass.mk (D.eval X x g))) (fun g h => by
      have e := (mk_eq (D.eval X x (g*h)) (D.eval X x g + D.eval X x h)).mpr (D.add X x g h)
      rw [map_add] at e
      exact congrArg Multiplicative.ofAdd e))

theorem abelianMap_bijective : Function.Bijective (D.abelianMap X x) := by
  constructor
  · apply (injective_iff_map_eq_one _).mpr
    intro g e
    obtain ⟨a,rfl⟩ := Group.Abelianization.surjective_of _ g
    exact D.inj X x a ((mk_zero (D.eval X x a)).mp (congrArg Multiplicative.toAdd e))
  · intro z
    obtain ⟨u,hu⟩ := mk_surjective z.toAdd
    obtain ⟨g,hg⟩ := D.surj X x u
    exact ⟨Group.Abelianization.of g,congrArg Multiplicative.ofAdd
      (((mk_eq (D.eval X x g) u).mpr hg).trans hu)⟩

def abelianEquiv : Group.Abelianization (FundamentalGroup ↥(X.O \ X.J) x) ≃*
    Multiplicative (ExteriorClass X.exterior) :=
  MulEquiv.ofBijective (D.abelianMap X x) (D.abelianMap_bijective X x)

theorem abelianEquiv_of (g : FundamentalGroup ↥(X.O \ X.J) x) :
    (D.abelianEquiv X x (Group.Abelianization.of g)).toAdd = ExteriorClass.mk (D.eval X x g) := rfl

theorem abelianEquiv_natural (arc : Y.I ⊆ X.I) (region : X.O ⊆ Y.O)
    (g : Group.Abelianization (FundamentalGroup ↥(X.O \ X.J) x)) :
    let f := ContinuousMap.inclusion (X.incl Y arc region)
    pull (ContinuousMap.inclusion (X.restrict Y arc region)) (D.abelianEquiv X x g).toAdd =
      (D.abelianEquiv Y (f x) (Group.Abelianization.map (FundamentalGroup.map f x) g)).toAdd := by
  obtain ⟨a,rfl⟩ := Group.Abelianization.surjective_of _ g
  dsimp only
  rw [Group.Abelianization.map_of,abelianEquiv_of,abelianEquiv_of,pull_mk,mk_eq]
  exact D.natural X Y arc region x a

end ArcDuality

namespace ArcRegion
variable [FiniteDimensional ℝ E] (X Y : ArcRegion A) (hd : Module.finrank ℝ E = 3)
    (x : ↥(X.O \ X.J))

/-- The canonical form of integral arc duality, with constants quotiented out. -/
def abelianEquiv : Group.Abelianization (FundamentalGroup ↥(X.O \ X.J) x) ≃*
    Multiplicative (ExteriorClass X.exterior) :=
  (A.duality hd).some.abelianEquiv X x

theorem abelianEquiv_natural (arc : Y.I ⊆ X.I) (region : X.O ⊆ Y.O)
    (g : Group.Abelianization (FundamentalGroup ↥(X.O \ X.J) x)) :
    let f := ContinuousMap.inclusion (X.incl Y arc region)
    ExteriorClass.pull (ContinuousMap.inclusion (X.restrict Y arc region))
      (X.abelianEquiv hd x g).toAdd =
      (Y.abelianEquiv hd (f x) (Group.Abelianization.map (FundamentalGroup.map f x) g)).toAdd :=
  (A.duality hd).some.abelianEquiv_natural X Y x arc region g

end ArcRegion
end
end Quadrisecants.Family

