import Quadrisecants.EndCollarContainment
import Quadrisecants.VanKampen

/-!
# Finite covers by stars

For a finite cover by open simply connected sets with path-connected
nonempty pairwise intersections, two-set van Kampen controls each
pair. The finite-cover argument then gives finite generation at all
basepoints, including in disconnected spaces.
-/

namespace Quadrisecants.EndCollar
open Set Topology Trace
noncomputable section

variable {X : Type*} [TopologicalSpace X] {A B : Set X}

theorem trivial_of_cover (op : IsOpen A) (oq : IsOpen B) (cov : A ∪ B = univ)
    (ha : IsSimplyConnected A) (hb : IsSimplyConnected B) (meet : IsPathConnected (A ∩ B))
    (o : X) : Subsingleton (FundamentalGroup X o) := by
  let _ := ha.simplyConnectedSpace
  let _ := hb.simplyConnectedSpace
  obtain ⟨x,hx,hx'⟩ := meet.nonempty
  have pc := ha.isPathConnected.union hb.isPathConnected meet.nonempty
  rw [cov] at pc
  let _ := pathConnectedSpace_iff_univ.mpr pc
  have cover : interior A ∪ interior B = univ := by rwa [op.interior_eq,oq.interior_eq]
  have eq : MonoidHom.id (FundamentalGroup X x) = 1 := by
    apply (VanKampen.existsUnique_extension (G := FundamentalGroup X x) cover
      ha.isPathConnected hb.isPathConnected meet hx hx' 1 1 rfl).unique
    · constructor <;> apply MonoidHom.ext <;> intro g <;> rw [Subsingleton.elim g 1,map_one,map_one]
    · exact ⟨rfl,rfl⟩
  have one (g : FundamentalGroup X x) : g = 1 := DFunLike.congr_fun eq g
  let f := FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath o x)
  exact ⟨fun g k => f.injective ((one _).trans (one _).symm)⟩

theorem trivial_of_union (op : IsOpen A) (oq : IsOpen B)
    (ha : IsSimplyConnected A) (hb : IsSimplyConnected B) (meet : IsPathConnected (A ∩ B))
    (o : ↥(A ∪ B)) : Subsingleton (FundamentalGroup ↥(A ∪ B) o) := by
  let v := (Subtype.val : ↥(A ∪ B) → X)
  have sc {U : Set X} (sub : U ⊆ A ∪ B) (h : IsSimplyConnected U) :
      IsSimplyConnected (v ⁻¹' U) := by
    rw [← IsEmbedding.subtypeVal.isSimplyConnected_image,Subtype.image_preimage_coe,
      inter_eq_right.mpr sub]
    exact h
  apply trivial_of_cover (op.preimage continuous_subtype_val) (oq.preimage continuous_subtype_val)
    _ (sc subset_union_left ha) (sc subset_union_right hb)
  · rw [← preimage_inter]
    exact meet.preimage_coe (inter_subset_left.trans subset_union_left)
  · rw [← preimage_union]
    exact eq_univ_of_forall fun x => x.property

theorem small_of_fg {S : Set X} (fg : ∀ o : S, Group.FG (FundamentalGroup S o)) :
    FiniteCover.Small S := by
  apply Contained.small
  apply Contained.of_range
  exact fun x => Group.fg_of_surjective (hG := fg x)
    (FundamentalGroup.map (ContinuousMap.subtypeVal S) x).rangeRestrict_surjective

theorem finite_of_stars {ι : Type*} [Finite ι] {U : ι → Set X}
    (op : ∀ i, IsOpen (U i)) (cov : ∀ x, ∃ i, x ∈ U i)
    (sc : ∀ i, IsSimplyConnected (U i))
    (meet : ∀ i j, (U i ∩ U j).Nonempty → IsPathConnected (U i ∩ U j)) :
    Finite (ZerothHomotopy X) ∧ ∀ o, Group.FG (FundamentalGroup X o) := by
  have pc (i : ι) := (sc i).isPathConnected
  constructor
  · choose a ha using fun i => (pc i).nonempty
    apply Finite.of_surjective (fun i => ZerothHomotopy.mk (a i))
    intro z
    obtain ⟨x,rfl⟩ := ZerothHomotopy.mk_surjective z
    obtain ⟨i,hx⟩ := cov x
    exact ⟨i,Quotient.sound ((pc i).joinedIn _ (ha i) _ hx).joined⟩
  · intro o
    apply FiniteCover.fg_of_pairs o op cov pc
    intro i j h
    apply small_of_fg
    intro x
    let _ := trivial_of_union (op i) (op j) (sc i) (sc j) (meet i j h) x
    infer_instance

end
end Quadrisecants.EndCollar
