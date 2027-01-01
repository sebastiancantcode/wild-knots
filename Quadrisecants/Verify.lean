import Quadrisecants

/-!
# Public statements and their dependencies
Run with `lake env lean Verify.lean` after building the library.
-/

open Quadrisecants

#check LineModel.closed_embedding
#check LineModel.exactly_two
#check LineModel.alternating_four_hits
#check LineModel.no_three
#check Axis.unique_alternating_line
#check Axis.three_markings
#check Heptagon.alternating_count
#check Local.infinite_marked
#check Local.infinite_supportingLines
#check Straighten.radial_arc
#check Repeated.flat_of_injOn
#check Repeated.infinite_hits
#check Repeated.infinite_directions
#check Star.dichotomy
#check Star.exact_of_finite
#check Wild.infinite_of_straightening

#print axioms LineModel.closed_embedding
#print axioms LineModel.exactly_two
#print axioms LineModel.alternating_four_hits
#print axioms LineModel.no_three
#print axioms Axis.unique_alternating_line
#print axioms Axis.three_markings
#print axioms Axis.only_axial_times
#print axioms Axis.nonconstant_fox_coloring
#print axioms Heptagon.general_position
#print axioms Heptagon.all_solves_checked
#print axioms Heptagon.alternating_count
#print axioms Secant.radial_zero_iff
#print axioms Secant.chart_zero_iff
#print axioms Secant.box_graph_and_clearance
#print axioms Rank.linking_injective
#print axioms Local.infinite_marked
#print axioms Local.infinite_supportingLines
#print axioms Height.height_extension
#print axioms Radius.lift_punctured
#print axioms Turns.moving_poles
#print axioms Midpoint.bijOn_F
#print axioms Polar.exists_radial_homeomorph
#print axioms Straighten.radial_arc
#print axioms Prescription.prescribe_radius
#print axioms Regrade.of_fixed_faces
#print axioms Repeated.flat_of_injOn
#print axioms Repeated.infinite_hits
#print axioms Repeated.infinite_directions
#print axioms Star.dichotomy
#print axioms Star.exact_of_finite
#print axioms Limits.infinite_composition
#print axioms Limits.agreement
#print axioms Angular.fiber_encard_le_two
#print axioms Angular.straighten_orderedZeros
#print axioms Columns.boxes_of_remote_parameters
#print axioms Slides.common_neighborhood
#print axioms Slides.opposite_slides
#print axioms Projective.projective_iff_lifts
#print axioms Projective.exists_section
#print axioms Projective.adjoinedForms_vanish
#print axioms Projective.adjoinedForms_inl
#print axioms Projective.adjoinedForms_inr
#print axioms Projective.exists_nonzero_coordinate
#print axioms Rank.common_kernel_rank_le
#print axioms Rank.augmented_kernel_of_projection
#print axioms Rank.containment_of_augmented_kernel
#print axioms Rank.coordinate_relation_of_augmented_kernel
#print axioms Ends.localize_deformation
#print axioms Wild.shrink_arc
#print axioms Wild.local_of_straightening
#print axioms Wild.infinite_of_straightening

