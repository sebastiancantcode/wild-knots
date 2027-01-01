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
#check Branches.feasible_iff
#check Branches.flat_of_order
#check Obstruction.strict_link
#check Obstruction.small_witness
#check Families.infinite_components
#check Recurrence.local_alternatives
#check Families.flat_of_opens
#check Pipeline.flat_of_patches
#check Stages.flat_two_phases
#check Ambient.opening
#check Patch.open_arc
#check Windows.Window.delete
#check FoldTails.shorten_current
#check Approach.incoming
#check Tip.Horizontal.window
#check Planar.after_compacts
#check Planar.compact_recurs
#check Planar.infinite_compacts
#check StripArc.Fine.arc
#check OpeningData.Paths.realize
#check Boxes.orderedZeros_small_boxes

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
#print axioms Polar.continuousOn_inverse
#print axioms Prescription.prescribe_ordered
#print axioms Repeated.flat_ordered
#print axioms Scale.asymmetric
#print axioms Branches.reparameterize
#print axioms Branches.positive_inner
#print axioms Branches.extend_positive
#print axioms Barrier.separate
#print axioms Branches.compact_constraints
#print axioms Branches.no_conflict
#print axioms Branches.feasible_iff
#print axioms Branches.flat_of_order
#print axioms Branches.wild_order
#print axioms Obstruction.strict_link
#print axioms Obstruction.small_witness
#print axioms Matching.pair_homeomorph
#print axioms Matching.angular_homeomorph
#print axioms Matching.radial_order
#print axioms Matching.limit_mem_component
#print axioms Fold.classify
#print axioms Fold.IsFold.closed_homeomorph
#print axioms Fold.IsFold.simple_arc
#print axioms Fold.IsFold.disjoint
#print axioms EndsOfPairs.exceptional_encard_le_four
#print axioms EndsOfPairs.both_tails
#print axioms EndsOfPairs.near_origin
#print axioms CompactPairs.point_or_arc
#print axioms CompactPairs.locate
#print axioms CompactPairs.compact_component_cover
#print axioms Families.visits_of_empty
#print axioms Families.avoids_origin
#print axioms Families.avoid_finite
#print axioms Families.locate
#print axioms Families.infinite_components
#print axioms Families.flat_of_opens
#print axioms Recurrence.recurring
#print axioms Recurrence.local_alternatives
#print axioms FoldCover.folds_countable
#print axioms FoldCover.open_except_bases
#print axioms FoldCover.reversedFolds_schedule
#print axioms Schedule.recurrent_schedule
#print axioms Schedule.compact_schedule
#print axioms Limits.inverse_tolerance_of_uniform
#print axioms Limits.infinite_composition_complete
#print axioms Pipeline.opens_of_steps
#print axioms Pipeline.flat_of_patches
#print axioms Pipeline.realize_steps
#print axioms Stages.compact_phase
#print axioms Stages.combine
#print axioms Stages.flat_two_phases
#print axioms Glue.uniformContinuous_of_fixed_compl
#print axioms Glue.glue_graph
#print axioms Glue.of_compact_graph
#print axioms Cone.compact_region
#print axioms Cone.unique
#print axioms Cone.boundary
#print axioms Sector.compact_graph
#print axioms Sector.exists_input
#print axioms Sector.exists_output
#print axioms Sector.input_unique
#print axioms Sector.output_unique
#print axioms Sector.bound
#print axioms Sector.fixed
#print axioms Motion.uniform_motion
#print axioms Ambient.compact_physical
#print axioms Ambient.unique_projections
#print axioms Ambient.fixes_frontier
#print axioms Ambient.extend
#print axioms Ambient.opening
#print axioms Patch.direction_eq_iff
#print axioms Patch.open_arc
#print axioms Opening.value_eq_iff_taper
#print axioms Opening.continuousOn_value_taper
#print axioms OpeningData.Track.opened_eq_iff_taper
#print axioms OpeningData.Mask.tip_pos
#print axioms OpeningData.Paths.active_iff
#print axioms ChartTrack.compact_times
#print axioms ChartTrack.exists_data
#print axioms ChartTrack.Data.positive_embedding
#print axioms ChartTrack.Data.covered
#print axioms Sided.Layout.split_iff
#print axioms Sided.Layout.deform
#print axioms Footprint.compact
#print axioms Footprint.axis
#print axioms Windows.full_fiber
#print axioms Windows.Window.fits
#print axioms Windows.Window.active_iff
#print axioms Windows.Window.cuts_iff
#print axioms Windows.Window.delete
#print axioms FoldTails.endpoint_cuts
#print axioms FoldTails.whole_interval
#print axioms FoldTails.current_two_visits
#print axioms FoldTails.current_simple_arc
#print axioms FoldTails.current_separation
#print axioms FoldTails.tip_unique
#print axioms FoldTails.shorten
#print axioms FoldTails.shorten_current
#print axioms FoldState.current_whole
#print axioms FoldState.live
#print axioms FoldState.two_visits
#print axioms Approach.incoming
#print axioms Tip.Horizontal.window
#print axioms Peel.Good.trans
#print axioms Peel.canOpen
#print axioms Peel.Good.keeps
#print axioms Peel.flat_of_moves
#print axioms TailMoves.history
#print axioms TailMoves.outside_iff
#print axioms TailMoves.canOpen_inner
#print axioms TailMoves.flat_of_moves
#print axioms Planar.delete_whole
#print axioms Planar.fold_move
#print axioms Planar.fold_phase
#print axioms Planar.after_compacts
#print axioms Planar.compact_recurs
#print axioms Planar.infinite_compacts
#print axioms StripSigns.extend
#print axioms StripSigns.clearance
#print axioms Crossings.Mixed.other
#print axioms Crossings.face_unique
#print axioms Crossings.first
#print axioms Crossings.step
#print axioms RayWalk.exists_walk
#print axioms RayWalk.tendsto_rank
#print axioms Escaping.join_continuous
#print axioms Escaping.join_injective
#print axioms Escaping.join_image
#print axioms Escaping.exists_arc
#print axioms Escaping.exists_path
#print axioms Route.Drawing.chain
#print axioms Route.Drawing.arc
#print axioms Route.mesh_arc
#print axioms StripArc.choose_sizes
#print axioms StripArc.Fine.mixed_clear
#print axioms StripArc.Fine.trace
#print axioms StripArc.Fine.arc
#print axioms Collar.separator_disk
#print axioms Opening.value_lt_value
#print axioms Opening.continuousOn_value
#print axioms Opening.value_eq_iff
#print axioms Opening.image_punctured_Icc
#print axioms Clamp.height_extension
#print axioms Realize.realize
#print axioms Realize.Realizes.fixes_center
#print axioms Realize.Realizes.fixes_faces
#print axioms Realize.Realizes.angular_bounds
#print axioms OpeningData.Track.admissible
#print axioms OpeningData.Paths.angular_eq_iff
#print axioms OpeningData.Paths.split
#print axioms OpeningData.Paths.realize
#print axioms Rectangles.exists_thin_rectangles
#print axioms Rectangles.exists_small_rectangles
#print axioms Boxes.boxHomeomorph
#print axioms Boxes.BoxCover.avoids_frontier
#print axioms Boxes.BoxCover.clearance
#print axioms Boxes.orderedZeros_boxes
#print axioms Boxes.orderedZeros_disconnected_of_projection
#print axioms Boxes.orderedZeros_small_boxes

