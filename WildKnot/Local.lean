module

public import WildKnot.Operators
public import WildKnot.Gluing

@[expose] public section

/-!
# Finite truncation, comparison and local constancy

The transport hypothesis only concerns finitely many simplices at a time.
A comparison may change the triangulation of the target. No common infinite
triangulation or continuous choice of a filling is required.
-/

open TauCeti Filter Topology Module

namespace WildKnot
namespace Chains

noncomputable section

/-- Truncation by whole simplices. All Laurent coefficients on a prescribed finite
set are retained, including the infinitely many high order terms there. -/
theorem cut {ι : Type*} (w : ι → ℝ) (p : Expanded w)
    (E : Set ι) (hE : E.Finite) (a : ℝ) :
    ∃ c : Expanded w, (Function.support (collect w c)).Finite ∧
      Set.EqOn (collect w c) (collect w p) E ∧ p - c ∈ filtration w a := by
  obtain ⟨x,rfl⟩ := (coordinates w).surjective p
  let S := E ∪ low w x.val a
  have hS : S.Finite := hE.union (x.property a)
  have hf : (Function.support (S.indicator x.val)).Finite := by
    apply hS.subset
    exact fun i hi => by_contra fun he => hi (Set.indicator_of_notMem he _)
  let y : space w := ⟨S.indicator x.val, fun _ => hf.subset fun _ h => h.1⟩
  have eq (u : space w) : collect w (coordinates w u) = u.val :=
    congrArg Subtype.val ((coordinates w).symm_apply_apply u)
  refine ⟨coordinates w y, by rw [eq]; exact hf, ?_, ?_⟩
  · rw [eq,eq]
    exact fun i hi => Set.indicator_of_mem (show i ∈ S from Or.inl hi) _
  · rw [← map_sub, mem_filtration_iff]
    intro i hi
    change x.val i - S.indicator x.val i ≠ 0 at hi
    change a ≤ w i + ((x.val i - S.indicator x.val i).order : ℝ)
    have h : i ∉ S := fun e => hi (by rw [Set.indicator_of_mem e, sub_self])
    rw [Set.indicator_of_notMem h,sub_zero] at hi ⊢
    exact le_of_not_gt fun e => h (Or.inr ⟨hi,e⟩)

def gen {ι : Type*} (w : ι → ℝ) (p : ι × ℤ) : Expanded w := by
  classical
  exact NovikovModule.ofFinsupp (potential w) (Finsupp.single p 1)

/-- All chain identities need only be supplied on Laurent monomials. -/
structure FillingData where
  upper : Type
  middle : Type
  lower : Type
  w : upper → ℝ
  v : middle → ℝ
  u : lower → ℝ
  d : Operator w v 0
  b : Operator v u 0
  H : Operator v w (-(3/8))
  K : Operator u v (-(3/8))
  k : upper → middle → ℤ
  l : middle → lower → ℤ
  sq : ∀ i, (b.twist l).act ((d.twist k).act (gen w i)) = 0
  contract : ∀ i, d.act (H.act (gen v i)) + K.act (b.act (gen v i)) = gen v i

namespace FillingData

variable (D : FillingData)

abbrev boundary := (D.d.twist D.k).act
abbrev nextMap := (D.b.twist D.l).act

theorem square (x : Expanded D.w) : D.nextMap (D.boundary x) = 0 := by
  have e : D.nextMap.comp D.boundary = 0 :=
    NovikovModule.lhom_ext ((D.b.twist D.l).continuous_act.comp
      (D.d.twist D.k).continuous_act) continuous_const D.sq
  exact DFunLike.congr_fun e x

theorem contraction (x : Expanded D.v) : D.d.act (D.H.act x) + D.K.act (D.b.act x) = x := by
  have e : D.d.act.comp D.H.act + D.K.act.comp D.b.act = LinearMap.id :=
    NovikovModule.lhom_ext ((D.d.continuous_act.comp D.H.continuous_act).add
      (D.K.continuous_act.comp D.b.continuous_act)) continuous_id D.contract
  exact DFunLike.congr_fun e x

theorem fill {z : Expanded D.v} (hz : D.nextMap z = 0) {a : ℝ} (ha : z ∈ filtration D.v a) :
    ∃ p, D.boundary p = z ∧ p ∈ filtration D.w (a - 3/8) :=
  controlled_filling D.d D.b D.H D.K D.k D.l D.square D.contraction hz ha

end FillingData
end
end Chains

open Chains

/-- A relative chain complex and its exterior readout in fixed boundary coordinates. -/
structure TestComplex {m : ℕ} (P : Vec m →ₗ[Coeff] Vec m) (loss : ℝ) where
  D : FillingData
  z : Vec m → Expanded D.v
  cycle : ∀ v, D.nextMap (z v) = 0
  readout : Expanded D.w →+ Vec m
  recover : ∀ v p, D.boundary p = z v → readout p = P v
  read_bound : ∀ p a, p ∈ filtration D.w a → ∀ i, readout p i ≠ 0 →
    a - loss ≤ ((readout p i).order : ℝ)
  E : Set D.upper
  finite : E.Finite
  depends : ∀ p c, Set.EqOn (collect D.w c) (collect D.w p) E → readout c = readout p

namespace TestComplex

variable {m : ℕ} {P : Vec m →ₗ[Coeff] Vec m} {loss : ℝ} (M : TestComplex P loss)

theorem truncate (v : Vec m) (a : ℝ) :
    ∃ c, (Function.support (collect M.D.w c)).Finite ∧ M.readout c = P v ∧
      M.z v - M.D.boundary c ∈ filtration M.D.v a := by
  obtain ⟨_,hz⟩ := (energy M.D.v).exists_mem (M.z v)
  obtain ⟨p,hp,_⟩ := M.D.fill (M.cycle v) hz
  obtain ⟨c,hc,he,ha⟩ := cut M.D.w p M.E M.finite a
  refine ⟨c,hc,(M.depends p c he).trans (M.recover v p hp),?_⟩
  rw [← hp, ← map_sub]
  simpa only [add_zero] using (M.D.d.twist M.D.k).shift a (p-c) ha

theorem correct (v : Vec m) (c : Expanded M.D.w) {a : ℝ}
    (ha : M.z v - M.D.boundary c ∈ filtration M.D.v a) (i : Fin m)
    (hne : P v i - M.readout c i ≠ 0) :
    a - 3/8 - loss ≤ ((P v i - M.readout c i).order : ℝ) := by
  have hz : M.D.nextMap (M.z v - M.D.boundary c) = 0 := by
    rw [map_sub, M.cycle, M.D.square, sub_zero]
  obtain ⟨b,hb,hw⟩ := M.D.fill hz ha
  have h := M.recover v (b+c) (by rw [map_add,hb,sub_add_cancel])
  rw [map_add] at h
  have he : P v i - M.readout c i = M.readout b i := by
    rw [← h, Pi.add_apply, add_sub_cancel_right]
  rw [he] at hne ⊢
  exact M.read_bound b _ hw i hne

end TestComplex

/-- The input from the two decompositions and the comparison on compact sets.
The target complex in 'transport' may depend on the chosen finite chain. -/
structure LocalModel {T : Type*} [TopologicalSpace T] (n : T → ℕ) (x : T) where
  patch : Set T
  near : patch ∈ 𝓝 x
  connected : IsPreconnected patch
  dim : ℕ
  exterior : ℕ
  j : Vec dim →ₗ[Coeff] Vec exterior
  proj : patch → Vec dim →ₗ[Coeff] Vec dim
  exactness : ∀ y : patch, ∃ (m : ℕ) (i : Vec dim →ₗ[Coeff] Vec m)
      (q : Vec exterior × Vec m →ₗ[Coeff] Vec (n y.val)),
    Function.Surjective i ∧ Function.Exact (j.prod i) q ∧ Function.Surjective q ∧
      LinearMap.ker i = LinearMap.ker (proj y)
  loss : ℝ
  model : ∀ y, TestComplex (proj y) loss
  transport : ∀ y v c, (Function.support (collect (model y).D.w c)).Finite →
    ∀ a, (model y).z v - (model y).D.boundary c ∈ filtration (model y).D.v a →
      ∀ᶠ u in 𝓝 y, ∃ (M : TestComplex (proj u) loss) (b : Expanded M.D.w),
        M.readout b = (model y).readout c ∧ M.z v - M.D.boundary b ∈ filtration M.D.v a

def LocalModel.chart {T : Type*} [TopologicalSpace T] {n : T → ℕ} {x : T}
    (L : LocalModel n x) : BoundaryChart n x where
  patch := L.patch
  near := L.near
  connected := L.connected
  dim := L.dim
  exterior := L.exterior
  j := L.j
  proj := L.proj
  rank := by
    intro y
    obtain ⟨m,i,q,hi,he,hq,hk⟩ := L.exactness y
    obtain ⟨e⟩ := exterior_quotient L.j i q hi he hq
    rw [← hk, e.finrank_eq]
    simp [Vec]
  approx := by
    intro y v i N
    obtain ⟨c,hc,hr,ha⟩ := (L.model y).truncate v (N + L.loss)
    filter_upwards [L.transport y v c hc _ ha] with u hu
    obtain ⟨M,b,hb,hw⟩ := hu
    rw [← hr, ← hb, show (N : ℝ) - 3/8 = N + L.loss - 3/8 - L.loss by ring]
    exact M.correct v b hw i

end WildKnot
