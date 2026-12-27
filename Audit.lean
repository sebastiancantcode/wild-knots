import Lean
import Product
import Simple
import WildKnot

#print axioms WildKnot.cardinal_path_components_embeddings_product_of_open
#print axioms WildKnot.cardinal_path_components_embeddings_circle_prod_sphere
#print axioms WildKnot.Rolfsen.cardinal_path_components_embeddings_circle_sphere
#print axioms WildKnot.Rolfsen.not_pathConnectedSpace_embeddings_circle_sphere
#print axioms WildKnot.cardinal_path_components_embeddings_torus_four_sphere

#print axioms WildKnot.ProductTrack.propagate
#print axioms WildKnot.Integral.track_relative
#print axioms WildKnot.ProductTrack.continuation
#print axioms WildKnot.Ambient.along
#print axioms WildKnot.Multiplicity.branches
#print axioms WildKnot.Examples.distinguish
#print axioms WildKnot.DiskChart.of_embedding

#print axioms WildKnot.cardinal_path_components_embeddings_circle_sphere
#print axioms WildKnot.Simple.not_pathConnectedSpace_embeddings_circle_sphere
#print axioms WildKnot.Track.short_equivalence
#print axioms WildKnot.Simple.tube_vanish
#print axioms WildKnot.Simple.outerBound
#print axioms WildKnot.Clasp.branch_injection
#print axioms WildKnot.Simple.branches
#print axioms WildKnot.Slides.Track.shift_zero
#print axioms WildKnot.Slides.Tube.shift_zero
#print axioms WildKnot.Chains.Lifting.OrdinaryStep.exact
#print axioms WildKnot.Layers.layer_dimension

open Lean

/- Inspect all loaded declarations owned by this library, including generated
and private auxiliary declarations. Fail if any uses an additional axiom. -/
run_cmd do
  let header := (← getEnv).header
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut total : Nat := 0
  let mut count : Nat := 0
  for mod in header.moduleNames, data in header.moduleData do
    if (`WildKnot).isPrefixOf mod || (`Simple).isPrefixOf mod || (`Product).isPrefixOf mod then
      count := count + 1
      for decl in data.constNames do
        total := total + 1
        for ax in ← collectAxioms decl do
          unless allowed.contains ax do
            throwError "{decl} in {mod} depends on unexpected axiom {ax}"
  if count != 380 then throwError "Unexpected module count {count}, expected 380"
  if total == 0 then throwError "No WildKnot declarations found"
  logInfo m!"PASS. Checked {total} declarations in {count} project modules against the axiom allowlist."
