import Quadrisecants.PolygonGroupHurewicz
import Quadrisecants.PolygonGroupPoint

/-!
# Comparing open-set homology with polygonal chains

A natural comparison on open sets gives a Hurewicz map for the
original theory. Injectivity alone suffices for the vanishing results.
-/

namespace Quadrisecants.PolygonGroup
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (G : Complement.Groups E)
  (f : ∀ {U : Set E}, IsOpen U → G.H U →+ (model E).groups.H U)

theorem transfer_convex_zero
    (inj : ∀ {U} (op : IsOpen U), Function.Injective (f op))
    {U : Set E} (op : IsOpen U) (cv : Convex ℝ U) : Subsingleton (G.H U) :=
  ⟨fun _ _ => inj op ((convex_zero cv).elim _ _)⟩

theorem transfer_point_zero
    (inj : ∀ {U} (op : IsOpen U), Function.Injective (f op))
    (hd : Module.finrank ℝ E = 3) (p : E) : Subsingleton (G.H ({p}ᶜ)) :=
  ⟨fun _ _ => inj isClosed_singleton.isOpen_compl ((point_zero hd p).elim _ _)⟩

def transfer
    (bij : ∀ {U} (op : IsOpen U), Function.Bijective (f op))
    (nat : ∀ {U V} (op : IsOpen U) (ov : IsOpen V) (s : U ⊆ V) (x : G.H U),
      f ov (G.map s x) = (model E).groups.map s (f op x)) : Complement.Hurewicz G := by
  let e {U : Set E} (op : IsOpen U) := AddEquiv.ofBijective (f op) (bij op)
  have roundtrip {U : Set E} (op : IsOpen U) (a : (model E).groups.H U) :
      f op ((e op).symm a) = a := (e op).apply_symm_apply a
  refine {
    loop := fun op x g => (e op).symm (loop op x g)
    mul := ?_
    natural := ?_
    onto := ?_
    kernel := ?_ }
  · intro U op x g h
    rw [loop_mul, map_add]
  · intro U V op ov s x g
    apply (bij ov).injective
    rw [nat op ov, roundtrip, roundtrip, loop_natural]
  · intro U op x pc
    exact (e op).symm.surjective.comp (loop_onto op x pc)
  · intro U op x g h
    apply loop_kernel op x g
    exact (roundtrip op _).symm.trans ((congrArg (f op) h).trans (map_zero _))

end
end Quadrisecants.PolygonGroup
