module

public import Product.BridgeMatrix
public import WildKnot.GraphDrop

@[expose] public section
variable {WZ : Type} [NormedAddCommGroup WZ] [NormedSpace ℝ WZ]
set_option linter.unusedSectionVars false

/-!
# The quotient by slice simplices on the actual lifted complement

The differential after deleting the slice terms is the relative
differential. The assertion includes repeated faces and the twisting
by the local meridional phase.
-/

namespace WildKnot.ProductTrack
open Set Singular
open Orbit (shift)
noncomputable section

variable {η : ℝ} {n r : ℕ} {L : Data (WZ := WZ) η}

def Data.full (L : Data (WZ := WZ) η) : Data (WZ := WZ) η :=
  { L with G := ∅, stableG := fun _ _ h => h.elim }

theorem good_full {σ : Simplex (E WZ) n} : Good L.full σ ↔ Good L σ :=
  ⟨fun h => ⟨h.inside,h.width,h.small⟩,fun h => ⟨h.inside,h.width,h.small⟩⟩

theorem inGraph_full {σ : Simplex (E WZ) n} (h : InGraph L.full σ) : InGraph L σ := by
  intro u hu
  obtain ⟨p,hp,_⟩ := h u hu
  exact hp.elim

def into (L : Data (WZ := WZ) η) (n : ℕ) : Index L n ↪ Index L.full n where
  toFun i := ⟨i.val,good_full.mpr i.property.1,
    fun h => i.property.2.1 (inGraph_full h),i.property.2.2⟩
  inj' _ _ h := Subtype.ext (congrArg (fun a : Index L.full n => a.val) h)

theorem graph_iff (i : Index L.full n) :
    InGraph L i.val ↔ i ∉ range (into L n) := by
  constructor
  · rintro h ⟨j,rfl⟩
    exact j.property.2.1 h
  · intro h
    by_contra hn
    exact h ⟨⟨i.val,good_full.mp i.property.1,hn,i.property.2.2⟩,rfl⟩

def drop (L : Data (WZ := WZ) η) (r n : ℕ) :
    Chains.Drop (weight r : Index L.full n → ℝ) (weight r : Index L n → ℝ) :=
  ⟨into L n,fun _ => rfl⟩

theorem abs_drop (x : Deck.Chain (Index L.full n)) :
    (drop L r n).proj (Deck.project r (weight r) x) =
      Deck.project r (weight r) (read L n (absolute L.full n x)) := by
  have he :
      ((drop L r n).proj.restrictScalars ℚ).comp (Deck.project r (weight r)) =
      (Deck.project r (weight r)).comp ((read L n).comp (absolute L.full n)) := by
    apply Deck.linear_ext
    intro i k
    change (drop L r n).proj (Deck.project r (weight r) (Deck.e i k)) =
      Deck.project r (weight r) (read L n (absolute L.full n (Deck.e i k)))
    rw [Deck.project_e,map_smul,abs_e,read_gen]
    by_cases hi : i ∈ range (into L n)
    · obtain ⟨j,rfl⟩ := hi
      have ej : (drop L r n).proj (Deck.unit (weight r) (into L n j)) =
          Deck.unit (weight r) j := (drop L r n).proj_unit j
      rw [ej]
      change _ = Deck.project r (weight r) (atom L (decode (j,k)))
      rw [atom_decode]
      exact (Deck.project_e j k).symm
    · rw [atom_graph (graph_shift k ((graph_iff _).mpr hi)),map_zero,
        (drop L r n).proj_zero hi,smul_zero]
  exact DFunLike.congr_fun he x

theorem read_drop {x : Chain (E WZ) n} (hx : clean L.full x) :
    (drop L r n).proj (Deck.project r (weight r) (read L.full n x)) =
      Deck.project r (weight r) (read L n x) := by
  rw [abs_drop]
  have h : read L n (x - absolute L.full n (read L.full n x)) = 0 := by
    apply read_graph
    intro σ hσ
    exact inGraph_full (abs_read hx σ hσ)
  rw [map_sub,sub_eq_zero] at h
  rw [h]

theorem drop_commute (x : Chains.space (weight r : Index L.full (n+1) → ℝ)) :
    ((matrix L r n).down.twist twist).linear ((drop L r (n+1)).proj x) =
    (drop L r n).proj (((matrix L.full r n).down.twist twist).linear x) := by
  apply Chains.Drop.comm
  · intro i j
    have he := read_drop (r := r) (L := L)
      (clean_boundary (clean_abs (Deck.e (into L (n+1) i) 0)))
    rw [abs_e,Orbit.shift_zero] at he
    have hh := congrArg (fun c => c.val j) he
    change (matrix L.full r n).down.entry (into L _ i) (into L _ j) *
        t ^ twist (into L _ i) (into L _ j) =
      (matrix L r n).down.entry i j * t ^ twist i j
    exact congrArg (fun x => x * t ^ twist i j) hh
  · intro i hi j
    have hg : InGraph L i.val := (graph_iff _).mpr hi
    have he := read_drop (r := r) (L := L) (clean_boundary (clean_abs (Deck.e i 0)))
    rw [abs_e,Orbit.shift_zero,read_graph (boundary_mem (gen_mem hg)),map_zero] at he
    have hzero : (matrix L.full r n).down.entry i (into L _ j) = 0 :=
      congrArg (fun c => c.val j) he
    exact mul_eq_zero_of_left hzero _

def quotientMap (L : Data (WZ := WZ) η) (r : ℕ) :
    MV.Map (skeleton L.full r).relative (skeleton L r).relative where
  f₂ := (drop L r 3).proj
  f₁ := (drop L r 2).proj
  f₀ := (drop L r 1).proj
  comm₂ := drop_commute
  comm₁ := drop_commute

/-- A chain in the kernel has support on the slice and conversely. -/
theorem supported_iff (x : Chains.space (weight r : Index L.full n → ℝ)) :
    (drop L r n).proj x = 0 ↔ ∀ i, x.val i ≠ 0 → InGraph L i.val := by
  constructor
  · intro h i hi
    apply (graph_iff i).mpr
    rintro ⟨j,rfl⟩
    exact hi (congrArg (fun y => y.val j) h)
  · intro h
    apply Subtype.ext
    funext i
    by_contra he
    exact i.property.2.1 (h (into L n i) he)

end
end WildKnot.ProductTrack
