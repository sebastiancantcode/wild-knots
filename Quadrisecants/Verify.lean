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

/- Adaptive triangulation, the slit disk, and separated components. -/
#check Slit.between
#check Slit.Cut.cross
#check Slit.Pair.separate
#print Slit.ArcTheorem
#check Slit.reindex
#check Slit.separates
#check Scales.planar
#check Scales.confined
#print Scales.Separated
#check Scales.separated
#check Scales.local_alternatives

#print axioms Recurrence.local_arc
#print axioms Spacing.exists_grid
#print axioms Zipper.path
#print axioms Zipper.rows
#print axioms Zipper.Path.sum
#print axioms Zipper.Path.mono
#print axioms Zipper.Path.left_unique
#print axioms Zipper.Path.right_unique
#print axioms Zipper.triangle
#print axioms Zipper.classify
#print axioms Zipper.rung_iff
#print axioms Zipper.face_injective
#print axioms Zipper.rung_two
#print axioms Zipper.wall_iff
#print axioms Zipper.wall_bound
#print axioms Zipper.wall_one
#print axioms Zipper.wall_two
#print axioms Zipper.edge_type
#print axioms Zipper.mesh
#print axioms Zipper.marking
#print axioms Zipper.size
#print axioms Zipper.cell_fst
#print axioms Zipper.bounded
#print axioms Zipper.level_strict
#print axioms Zipper.rung_unique
#print axioms Zipper.region_disjoint
#print axioms Zipper.region_bounds
#print axioms Zipper.isOpen_region
#print axioms Zipper.center_lineMap
#print axioms Zipper.interior_mem
#print axioms Zipper.mid_inj
#print axioms Zipper.mid_front
#print axioms Zipper.mid_strip
#print axioms Zipper.start_between
#print axioms Chords.pair_unique
#print axioms Chords.meet
#print axioms Chords.drawing
#print axioms Zipper.open_chord
#print axioms Zipper.chord_front
#print axioms Zipper.layout
#print axioms Zipper.fine
#print axioms Slit.liftSets
#print axioms Slit.sizes
#print axioms Slit.between
#print axioms Slit.entrance
#print axioms Slit.trim
#print axioms Slit.injOn_polar
#print axioms Slit.polar_avoids
#print axioms Slit.polar_small
#print axioms Slit.trimmed
#print axioms Slit.polar_chart
#print axioms Slit.cut
#print axioms Slit.pair
#print axioms Slit.lift_argument
#print axioms Slit.halfplane
#print axioms Slit.left_halfplane
#print axioms Slit.boundary_turn
#print axioms Slit.continuousOn_angle
#print axioms Slit.shorten
#print axioms Slit.Cut.cross
#print axioms Slit.join_intervals
#print axioms Slit.Pair.separate
#print axioms Slit.half_ball
#print axioms Slit.Cut.injOn_extension
#print axioms Slit.Cut.chart
#print axioms Slit.Pair.opposite
#print axioms Slit.sides
#print axioms Slit.aff_left_tail
#print axioms Slit.aff_right_tail
#print axioms Slit.normalize
#print axioms Slit.plane_signs
#print axioms Slit.sphere_plane
#print axioms Slit.spherical_arc
#print axioms Slit.chartSquare_chart
#print axioms Slit.horizontal
#print axioms Slit.separates
#print axioms Slit.extend_index
#print axioms Slit.reindex
#print axioms Families.confine
#print axioms Families.annuli
#print axioms Scales.planar
#print axioms Scales.confined
#print axioms Scales.separated
#print axioms Scales.local_alternatives

#check Face.one_face
#check OriginalCharts.flat
#check Separator.visits_exist
#check Separator.Visits.chart
#check Obstructions.wild_alternatives

#print axioms Families.annuli_with
#print axioms Separator.boundary_chart
#print axioms Face.BoundaryLift.increment
#print axioms Face.BoundaryLift.eq_ends
#print axioms Separator.circle_arc
#print axioms ClopenPairs.Blocks.empty
#print axioms ClopenPairs.Blocks.union
#print axioms ClopenPairs.Blocks.compactRel
#print axioms ClopenPairs.Blocks.clopen
#print axioms ClopenPairs.Blocks.diff
#print axioms ClopenPairs.Blocks.components
#print axioms ClopenPairs.saturate
#print axioms ClopenPairs.disjoint_used
#print axioms Face.common_angle
#print axioms ContactChart.Chart.window
#print axioms Separator.contact_injective
#print axioms Separator.contact_exterior
#print axioms CompactPairs.Windows.cross_gaps
#print axioms Obstructions.Resistant.noDisk
#print axioms Obstructions.disks
#print axioms Obstructions.wild_alternatives
#print axioms Separator.disk_sides
#print axioms Separator.disk_facts
#print axioms Separator.collar_facts
#print axioms Face.exterior_increment
#print axioms Face.same_face
#print axioms Face.descend
#print axioms Face.face_domain
#print axioms Face.paste
#print axioms Face.path_lift
#print axioms Face.path_unique
#print axioms Separator.Filling.region
#print axioms Face.Plane.cont
#print axioms Face.Plane.inj
#print axioms Face.face_test
#print axioms Agreement.make_move
#print axioms Agreement.State.next
#print axioms Agreement.whole
#print axioms Agreement.State.open_window
#print axioms Agreement.keeps
#print axioms Agreement.can_open
#print axioms Face.inversion_chart
#print axioms LocalPhase.flat
#print axioms Agreement.on_directions
#print axioms Agreement.avoid_axis
#print axioms Agreement.on_times
#print axioms Agreement.identity
#print axioms Agreement.used_mono
#print axioms Agreement.Matches.next
#print axioms Agreement.earlier_eq
#print axioms Agreement.at_most_two
#print axioms Separator.missing_point
#print axioms Separator.no_plane_angle
#print axioms Obstructions.recurring
#print axioms Obstructions.local_alternatives
#print axioms Separator.oriented_boundary_chart
#print axioms OriginalCharts.flat
#print axioms Separator.parametrized_separator
#print axioms Face.one_face
#print axioms PositiveWidth.regularize
#print axioms Face.ratio_chart
#print axioms Separator.region_chart
#print axioms Separator.lift_sphere
#print axioms Separator.outside_contacts
#print axioms Separator.visit_outside_contacts
#print axioms Transport.transport
#print axioms UnitAction.extend
#print axioms Separator.Visits.chart
#print axioms Separator.visits_exist
#print axioms Windows.Window.open_pairs
#print axioms Windows.Window.compact_pairs

#check Face.frame_exists
#check Face.flat_of_zero
#check Face.wild_rectangle
#check Face.BadBox.realized

#print axioms Face.through_four
#print axioms Face.cross_times
#print axioms Face.bad_of_not_zero
#print axioms Face.plane_exists
#print axioms Face.box_hit
#print axioms Face.box_hit_interior
#print axioms Face.compact_lift
#print axioms Face.contact_ends
#print axioms Face.chart_of_zero
#print axioms Face.flat_of_zero
#print axioms Face.closure_of_path
#print axioms Face.Frame.fill
#print axioms Face.filling_of_closure
#print axioms Face.joined_compl
#print axioms Face.joined_compl_extra
#print axioms Face.first_exit
#print axioms Face.sphere_puncture
#print axioms Face.sphere_locally_path_connected
#print axioms Face.Frame.compact
#print axioms Face.Frame.same
#print axioms Face.cut_frame
#print axioms Face.Frame.domain
#print axioms Face.Frame.nocuts
#print axioms Face.frame_exists
#print axioms Face.Frame.ordConnected_preimage
#print axioms Face.Frame.no_cut_set
#print axioms Face.Frame.no_cut
#print axioms Face.Frame.obstacle_path
#print axioms Face.Frame.inj_right
#print axioms Face.trim_second
#print axioms Face.Frame.meet_trim
#print axioms Face.Frame.visits
#print axioms Separator.pole_windows_of_pairs
#print axioms Face.rectangle
#print axioms Face.wild_rectangle
#print axioms Face.BadBox.realized

#check LaurentDescent.difference_coeff
#check LaurentDescent.bound_preimage
#check LaurentDescent.difference_regular
#check LaurentDescent.zero_of_divisible
#check LaurentDescent.atOne_C
#check LaurentDescent.atOne_T
#check LaurentDescent.factor_atOne
#check LaurentDescent.vector_factor
#check LaurentDescent.kernel_zero
#check LaurentDescent.kill_line
#check LaurentDescent.kernel_zero_of_constant_boundary
#check LocalImage.zero_of_augmented_injective
#check LocalImage.rank_adjoined
#check LocalImage.trivial_of_rank_zero
#check LocalImage.height_injective
#check LocalImage.height_injective_of_lifts
#check LocalImage.of_mem_heightZero
#check Twist.weighted_single
#check Twist.weighted_map
#check Twist.factor_coeff
#check Twist.telescope
#check Twist.augmentation_zero
#check Twist.twist_single
#check Twist.untwist

#print axioms LaurentDescent.difference_coeff
#print axioms LaurentDescent.bound_preimage
#print axioms LaurentDescent.difference_regular
#print axioms LaurentDescent.zero_of_divisible
#print axioms LaurentDescent.atOne_C
#print axioms LaurentDescent.atOne_T
#print axioms LaurentDescent.factor_atOne
#print axioms LaurentDescent.vector_factor
#print axioms LaurentDescent.kernel_zero
#print axioms LaurentDescent.kill_line
#print axioms LaurentDescent.kernel_zero_of_constant_boundary
#print axioms LocalImage.zero_of_augmented_injective
#print axioms LocalImage.rank_adjoined
#print axioms LocalImage.trivial_of_rank_zero
#print axioms LocalImage.height_injective
#print axioms LocalImage.height_injective_of_lifts
#print axioms LocalImage.of_mem_heightZero
#print axioms Twist.weighted_single
#print axioms Twist.weighted_map
#print axioms Twist.factor_coeff
#print axioms Twist.telescope
#print axioms Twist.augmentation_zero
#print axioms Twist.twist_single
#print axioms Twist.untwist

-- Angular localization, cyclic covers and local images

#check Quadrisecants.Double.arc_domain
#check Quadrisecants.Double.arc_sector
#check Quadrisecants.Face.Lifts.change
#check Quadrisecants.Face.Edge.lift
#check Quadrisecants.Face.Edge.attach
#check Quadrisecants.Face.Edge.add
#check Quadrisecants.Face.turn_vertical
#check Quadrisecants.Face.turn_horizontal
#check Quadrisecants.Face.BoundaryLift.turn_zero
#check Quadrisecants.AxisCover.exists_intervals_and_rectangles
#check Quadrisecants.AxisCover.exists_intervals
#check Quadrisecants.AxisCover.exists_rectangles
#check Quadrisecants.Face.band_lift
#check Quadrisecants.Face.bandTurn_zero
#check Quadrisecants.Jordan.chord_inter
#check Quadrisecants.Jordan.boundary_collapse
#check Quadrisecants.Jordan.joined_fiber
#check Quadrisecants.Jordan.single_fiber
#check Quadrisecants.Double.arc_theorem
#check Quadrisecants.Jordan.chord_half
#check Quadrisecants.Reclock.clock
#check Quadrisecants.Reclock.continuous_θ
#check Quadrisecants.Reclock.norm_θ
#check Quadrisecants.Reclock.θ_zero
#check Quadrisecants.Reclock.θ_one
#check Quadrisecants.Reclock.range_θ
#check Quadrisecants.Reclock.θ_eq_iff
#check Quadrisecants.Reclock.clock_disk
#check Quadrisecants.Reclock.clock_fiber
#check Quadrisecants.Reclock.clock_light
#check Quadrisecants.Reclock.surjective_of_clock
#check Quadrisecants.Reclock.no_open_collapse
#check Quadrisecants.Double.move_center
#check Quadrisecants.Double.extend_boundary
#check Quadrisecants.CosetRetract.reps_complement
#check Quadrisecants.CosetRetract.one_mem_reps
#check Quadrisecants.CosetRetract.residue_mul
#check Quadrisecants.CosetRetract.residue_mul_rep
#check Quadrisecants.CosetRetract.residue_subtype
#check Quadrisecants.CosetRetract.r_single
#check Quadrisecants.CosetRetract.r_single_mul_rep
#check Quadrisecants.CosetRetract.augmentation_r
#check Quadrisecants.CosetRetract.inclusion_single
#check Quadrisecants.CosetRetract.r_inclusion
#check Quadrisecants.CosetRetract.r_inclusion_mul
#check Quadrisecants.CosetRetract.inclusion_r
#check Quadrisecants.CosetRetract.coeff_r_of_supported
#check Quadrisecants.CosetRetract.r_mul_of_supported
#check Quadrisecants.Face.Crossing.intervals
#check Quadrisecants.Face.Crossing.cover
#check Quadrisecants.Face.Crossing.edges
#check Quadrisecants.LocalImage.onto_of_unit
#check Quadrisecants.LocalImage.cyclic_image
#check Quadrisecants.Jordan.two_paths
#check Quadrisecants.Face.disk_data
#check Quadrisecants.Face.DiskData.unique
#check Quadrisecants.Face.DiskTheorem.extension
#check Quadrisecants.Face.DiskTheorem.arc_boundary
#check Quadrisecants.Reclock.disk_factor
#check Quadrisecants.Double.presentation_equiv
#check Quadrisecants.Double.two_arcs
#check Quadrisecants.Face.Crossing.focus
#check Quadrisecants.Face.graph_tube
#check Quadrisecants.SupportDrop.Reps.extraBlocks_detect
#check Quadrisecants.LocalImage.height_rows
#check Quadrisecants.LocalImage.height_test
#check Quadrisecants.SupportDrop.Reps.slice_heightZero
#check Quadrisecants.SupportDrop.Reps.stack_heightZero
#check Quadrisecants.SupportDrop.Reps.extraBlocks_zero
#check Quadrisecants.Jordan.domain_bounds
#check Quadrisecants.Jordan.arc_boundary
#check Quadrisecants.Jordan.both_front
#check Quadrisecants.Jordan.path_of_poles
#check Quadrisecants.Jordan.cut_lift
#check Quadrisecants.Jordan.no_radial_lift
#check Quadrisecants.Jordan.split_of_lifts
#check Quadrisecants.Jordan.side_of_partition
#check Quadrisecants.Jordan.Side.contain
#check Quadrisecants.Jordan.free_side
#check Quadrisecants.Jordan.trace
#check Quadrisecants.Jordan.mid_time
#check Quadrisecants.Jordan.other
#check Quadrisecants.Jordan.open_split
#check Quadrisecants.Jordan.split
#check Quadrisecants.Face.jump_support
#check Quadrisecants.LaurentBlocks.augmented_kernel_iff
#check Quadrisecants.LaurentBlocks.blocks_kernel
#check Quadrisecants.LaurentBlocks.detects_of_rows
#check Quadrisecants.LaurentBlocks.rows_of_detects
#check Quadrisecants.LaurentLine.boundary_apply
#check Quadrisecants.LaurentLine.boundary_specializes
#check Quadrisecants.LaurentLine.test
#check Quadrisecants.LaurentLine.nonzero_coordinate
#check Quadrisecants.LaurentLine.specialize_kernel
#check Quadrisecants.LaurentLine.test_of_rank
#check Quadrisecants.LaurentMatrix.row_apply
#check Quadrisecants.LaurentMatrix.map_row
#check Quadrisecants.LaurentMatrix.forms_apply
#check Quadrisecants.LaurentMatrix.zero_of_tests
#check Quadrisecants.LaurentMatrix.zero_of_atOne
#check Quadrisecants.LaurentMatrix.row_injective
#check Quadrisecants.LaurentMatrix.augmented_zero
#check Quadrisecants.LaurentMatrix.zero_of_augmented
#check Quadrisecants.LaurentMatrix.detects_atOne
#check Quadrisecants.LaurentMatrix.pack_coeff
#check Quadrisecants.LaurentMatrix.pack_row_coeff
#check Quadrisecants.LaurentMatrix.stacked_zero
#check Quadrisecants.LaurentMatrix.byHeight_single
#check Quadrisecants.LaurentMatrix.atOne_byHeight
#check Quadrisecants.LaurentMatrix.zero_byHeight
#check Quadrisecants.LaurentMatrix.stacked_byHeight
#check Quadrisecants.Reclock.light_disk
#check Quadrisecants.SupportDrop.LocallyIndicable.of_injective
#check Quadrisecants.SupportDrop.LocallyIndicable.subgroup
#check Quadrisecants.SupportDrop.LocallyIndicable.closure_height
#check Quadrisecants.SupportDrop.LocallyIndicable.closure_heights
#check Quadrisecants.Face.Crossing.thin_turn
#check Quadrisecants.Face.Crossing.local_winding
#check Quadrisecants.Jordan.loop_split
#check Quadrisecants.Double.match_arcs
#check Quadrisecants.Double.opposite_sector
#check Quadrisecants.Double.Sheets.matching
#check Quadrisecants.Face.bandTurn_split
#check Quadrisecants.Face.Crossing.middle_turn
#check Quadrisecants.Double.disk_off
#check Quadrisecants.Double.sector_disjoint
#check Quadrisecants.Double.halves_inj
#check Quadrisecants.Angular.mem_swap_orderedZeros
#check Quadrisecants.Face.BadBox.oriented_zeros
#check Quadrisecants.Face.Crossing.phase_on
#check Quadrisecants.Face.Crossing.vertical
#check Quadrisecants.Face.jump_interval
#check Quadrisecants.LocalImage.spans_kernel
#check Quadrisecants.LocalImage.adjoined_line
#check Quadrisecants.LocalImage.unit_height_boundary
#check Quadrisecants.Face.disk_boundary
#check Quadrisecants.Double.reindex_half
#check Quadrisecants.Double.tails
#check Quadrisecants.Double.tail_zero
#check Quadrisecants.Double.tail_one
#check Quadrisecants.Double.reconnect
#check Quadrisecants.RestrictTests.eval_sum
#check Quadrisecants.RestrictTests.eval_entries
#check Quadrisecants.RestrictTests.restrict_kernel
#check Quadrisecants.RestrictTests.finite_tests
#check Quadrisecants.Face.Crossing.select_strip
#check Quadrisecants.Shear.shear_apply
#check Quadrisecants.Shear.shear_symm_apply
#check Quadrisecants.Shear.mem_image_shear_iff
#check Quadrisecants.Shear.exists_height
#check Quadrisecants.Shear.mem_axis_iff
#check Quadrisecants.Shear.straighten
#check Quadrisecants.Shear.transfer_neighborhood
#check Quadrisecants.Face.Edge.change_translate
#check Quadrisecants.Face.bandTurn_translate
#check Quadrisecants.Double.presentation
#check Quadrisecants.Double.equivalent
#check Quadrisecants.Double.straighten
#check Quadrisecants.SupportDrop.subgroup_step
#check Quadrisecants.SupportDrop.row_detects_aux
#check Quadrisecants.SupportDrop.row_detects
#check Quadrisecants.SupportDrop.detects
#check Quadrisecants.SupportDrop.augmentation_action
#check Quadrisecants.SupportDrop.endpoint_image
#check Quadrisecants.Face.Edge.restrict
#check Quadrisecants.Face.Crossing.clear_open
#check Quadrisecants.Face.Crossing.clear_edges
#check Quadrisecants.Face.Crossing.strip
#check Quadrisecants.Face.Crossing.jump
#check Quadrisecants.Face.Crossing.constant_on_strip
#check Quadrisecants.SupportDrop.reps_nonempty
#check Quadrisecants.SupportDrop.Reps.recover
#check Quadrisecants.SupportDrop.Reps.residue_rep
#check Quadrisecants.SupportDrop.Reps.height
#check Quadrisecants.SupportDrop.Reps.residue_mul_rep
#check Quadrisecants.SupportDrop.Reps.card_image_lt
#check Quadrisecants.SupportDrop.Reps.coeff_slice
#check Quadrisecants.SupportDrop.mem_rowSupport
#check Quadrisecants.SupportDrop.Reps.stack_support
#check Quadrisecants.SupportDrop.Reps.stack_ne_zero
#check Quadrisecants.SupportDrop.Reps.stack_support_lt
#check Quadrisecants.SupportDrop.includeKer_single
#check Quadrisecants.SupportDrop.Reps.slice_single_same
#check Quadrisecants.SupportDrop.Reps.slice_single_other
#check Quadrisecants.SupportDrop.Reps.slice_includeKer_mul
#check Quadrisecants.SupportDrop.Reps.reassemble
#check Quadrisecants.SupportDrop.Reps.stack_product
#check Quadrisecants.SupportDrop.Reps.augment_slice
#check Quadrisecants.SupportDrop.Reps.augment_blocks
#check Quadrisecants.SupportDrop.Reps.blocks_detect
#check Quadrisecants.SupportDrop.rowSupport_nonempty
#check Quadrisecants.SupportDrop.translate_row
#check Quadrisecants.SupportDrop.exists_other_support
#check Quadrisecants.SupportDrop.normalize_row
#check Quadrisecants.TrivialAction.abelianD_of
#check Quadrisecants.TrivialAction.toTensor_d
#check Quadrisecants.TrivialAction.fromTensor_one_of
#check Quadrisecants.TrivialAction.from_to
#check Quadrisecants.TrivialAction.to_from
#check Quadrisecants.TrivialAction.homologyEquiv_d
#check Quadrisecants.TrivialAction.homologyEquiv_symm_of
#check Quadrisecants.TrivialAction.augmentedForm_on_generator
#check Quadrisecants.Face.DiskTheorem.straighten
#check Quadrisecants.Face.DiskTheorem.flat
#check Quadrisecants.Face.DiskTheorem.crossing
#check Quadrisecants.Face.Crossing.shear
#check Quadrisecants.Face.DiskTheorem.wild
#check Quadrisecants.Face.integral_turn
#check Quadrisecants.Face.Crossing.winding

#print axioms Quadrisecants.Double.arc_domain
#print axioms Quadrisecants.Double.arc_sector
#print axioms Quadrisecants.Face.Lifts.change
#print axioms Quadrisecants.Face.Edge.lift
#print axioms Quadrisecants.Face.Edge.attach
#print axioms Quadrisecants.Face.Edge.add
#print axioms Quadrisecants.Face.turn_vertical
#print axioms Quadrisecants.Face.turn_horizontal
#print axioms Quadrisecants.Face.BoundaryLift.turn_zero
#print axioms Quadrisecants.AxisCover.exists_intervals_and_rectangles
#print axioms Quadrisecants.AxisCover.exists_intervals
#print axioms Quadrisecants.AxisCover.exists_rectangles
#print axioms Quadrisecants.Face.band_lift
#print axioms Quadrisecants.Face.bandTurn_zero
#print axioms Quadrisecants.Jordan.chord_inter
#print axioms Quadrisecants.Jordan.boundary_collapse
#print axioms Quadrisecants.Jordan.joined_fiber
#print axioms Quadrisecants.Jordan.single_fiber
#print axioms Quadrisecants.Double.arc_theorem
#print axioms Quadrisecants.Jordan.chord_half
#print axioms Quadrisecants.Reclock.clock
#print axioms Quadrisecants.Reclock.continuous_θ
#print axioms Quadrisecants.Reclock.norm_θ
#print axioms Quadrisecants.Reclock.θ_zero
#print axioms Quadrisecants.Reclock.θ_one
#print axioms Quadrisecants.Reclock.range_θ
#print axioms Quadrisecants.Reclock.θ_eq_iff
#print axioms Quadrisecants.Reclock.clock_disk
#print axioms Quadrisecants.Reclock.clock_fiber
#print axioms Quadrisecants.Reclock.clock_light
#print axioms Quadrisecants.Reclock.surjective_of_clock
#print axioms Quadrisecants.Reclock.no_open_collapse
#print axioms Quadrisecants.Double.move_center
#print axioms Quadrisecants.Double.extend_boundary
#print axioms Quadrisecants.CosetRetract.reps_complement
#print axioms Quadrisecants.CosetRetract.one_mem_reps
#print axioms Quadrisecants.CosetRetract.residue_mul
#print axioms Quadrisecants.CosetRetract.residue_mul_rep
#print axioms Quadrisecants.CosetRetract.residue_subtype
#print axioms Quadrisecants.CosetRetract.r_single
#print axioms Quadrisecants.CosetRetract.r_single_mul_rep
#print axioms Quadrisecants.CosetRetract.augmentation_r
#print axioms Quadrisecants.CosetRetract.inclusion_single
#print axioms Quadrisecants.CosetRetract.r_inclusion
#print axioms Quadrisecants.CosetRetract.r_inclusion_mul
#print axioms Quadrisecants.CosetRetract.inclusion_r
#print axioms Quadrisecants.CosetRetract.coeff_r_of_supported
#print axioms Quadrisecants.CosetRetract.r_mul_of_supported
#print axioms Quadrisecants.Face.Crossing.intervals
#print axioms Quadrisecants.Face.Crossing.cover
#print axioms Quadrisecants.Face.Crossing.edges
#print axioms Quadrisecants.LocalImage.onto_of_unit
#print axioms Quadrisecants.LocalImage.cyclic_image
#print axioms Quadrisecants.Jordan.two_paths
#print axioms Quadrisecants.Face.disk_data
#print axioms Quadrisecants.Face.DiskData.unique
#print axioms Quadrisecants.Face.DiskTheorem.extension
#print axioms Quadrisecants.Face.DiskTheorem.arc_boundary
#print axioms Quadrisecants.Reclock.disk_factor
#print axioms Quadrisecants.Double.presentation_equiv
#print axioms Quadrisecants.Double.two_arcs
#print axioms Quadrisecants.Face.Crossing.focus
#print axioms Quadrisecants.Face.graph_tube
#print axioms Quadrisecants.SupportDrop.Reps.extraBlocks_detect
#print axioms Quadrisecants.LocalImage.height_rows
#print axioms Quadrisecants.LocalImage.height_test
#print axioms Quadrisecants.SupportDrop.Reps.slice_heightZero
#print axioms Quadrisecants.SupportDrop.Reps.stack_heightZero
#print axioms Quadrisecants.SupportDrop.Reps.extraBlocks_zero
#print axioms Quadrisecants.Jordan.domain_bounds
#print axioms Quadrisecants.Jordan.arc_boundary
#print axioms Quadrisecants.Jordan.both_front
#print axioms Quadrisecants.Jordan.path_of_poles
#print axioms Quadrisecants.Jordan.cut_lift
#print axioms Quadrisecants.Jordan.no_radial_lift
#print axioms Quadrisecants.Jordan.split_of_lifts
#print axioms Quadrisecants.Jordan.side_of_partition
#print axioms Quadrisecants.Jordan.Side.contain
#print axioms Quadrisecants.Jordan.free_side
#print axioms Quadrisecants.Jordan.trace
#print axioms Quadrisecants.Jordan.mid_time
#print axioms Quadrisecants.Jordan.other
#print axioms Quadrisecants.Jordan.open_split
#print axioms Quadrisecants.Jordan.split
#print axioms Quadrisecants.Face.jump_support
#print axioms Quadrisecants.LaurentBlocks.augmented_kernel_iff
#print axioms Quadrisecants.LaurentBlocks.blocks_kernel
#print axioms Quadrisecants.LaurentBlocks.detects_of_rows
#print axioms Quadrisecants.LaurentBlocks.rows_of_detects
#print axioms Quadrisecants.LaurentLine.boundary_apply
#print axioms Quadrisecants.LaurentLine.boundary_specializes
#print axioms Quadrisecants.LaurentLine.test
#print axioms Quadrisecants.LaurentLine.nonzero_coordinate
#print axioms Quadrisecants.LaurentLine.specialize_kernel
#print axioms Quadrisecants.LaurentLine.test_of_rank
#print axioms Quadrisecants.LaurentMatrix.row_apply
#print axioms Quadrisecants.LaurentMatrix.map_row
#print axioms Quadrisecants.LaurentMatrix.forms_apply
#print axioms Quadrisecants.LaurentMatrix.zero_of_tests
#print axioms Quadrisecants.LaurentMatrix.zero_of_atOne
#print axioms Quadrisecants.LaurentMatrix.row_injective
#print axioms Quadrisecants.LaurentMatrix.augmented_zero
#print axioms Quadrisecants.LaurentMatrix.zero_of_augmented
#print axioms Quadrisecants.LaurentMatrix.detects_atOne
#print axioms Quadrisecants.LaurentMatrix.pack_coeff
#print axioms Quadrisecants.LaurentMatrix.pack_row_coeff
#print axioms Quadrisecants.LaurentMatrix.stacked_zero
#print axioms Quadrisecants.LaurentMatrix.byHeight_single
#print axioms Quadrisecants.LaurentMatrix.atOne_byHeight
#print axioms Quadrisecants.LaurentMatrix.zero_byHeight
#print axioms Quadrisecants.LaurentMatrix.stacked_byHeight
#print axioms Quadrisecants.Reclock.light_disk
#print axioms Quadrisecants.SupportDrop.LocallyIndicable.of_injective
#print axioms Quadrisecants.SupportDrop.LocallyIndicable.subgroup
#print axioms Quadrisecants.SupportDrop.LocallyIndicable.closure_height
#print axioms Quadrisecants.SupportDrop.LocallyIndicable.closure_heights
#print axioms Quadrisecants.Face.Crossing.thin_turn
#print axioms Quadrisecants.Face.Crossing.local_winding
#print axioms Quadrisecants.Jordan.loop_split
#print axioms Quadrisecants.Double.match_arcs
#print axioms Quadrisecants.Double.opposite_sector
#print axioms Quadrisecants.Double.Sheets.matching
#print axioms Quadrisecants.Face.bandTurn_split
#print axioms Quadrisecants.Face.Crossing.middle_turn
#print axioms Quadrisecants.Double.disk_off
#print axioms Quadrisecants.Double.sector_disjoint
#print axioms Quadrisecants.Double.halves_inj
#print axioms Quadrisecants.Angular.mem_swap_orderedZeros
#print axioms Quadrisecants.Face.BadBox.oriented_zeros
#print axioms Quadrisecants.Face.Crossing.phase_on
#print axioms Quadrisecants.Face.Crossing.vertical
#print axioms Quadrisecants.Face.jump_interval
#print axioms Quadrisecants.LocalImage.spans_kernel
#print axioms Quadrisecants.LocalImage.adjoined_line
#print axioms Quadrisecants.LocalImage.unit_height_boundary
#print axioms Quadrisecants.Face.disk_boundary
#print axioms Quadrisecants.Double.reindex_half
#print axioms Quadrisecants.Double.tails
#print axioms Quadrisecants.Double.tail_zero
#print axioms Quadrisecants.Double.tail_one
#print axioms Quadrisecants.Double.reconnect
#print axioms Quadrisecants.RestrictTests.eval_sum
#print axioms Quadrisecants.RestrictTests.eval_entries
#print axioms Quadrisecants.RestrictTests.restrict_kernel
#print axioms Quadrisecants.RestrictTests.finite_tests
#print axioms Quadrisecants.Face.Crossing.select_strip
#print axioms Quadrisecants.Shear.shear_apply
#print axioms Quadrisecants.Shear.shear_symm_apply
#print axioms Quadrisecants.Shear.mem_image_shear_iff
#print axioms Quadrisecants.Shear.exists_height
#print axioms Quadrisecants.Shear.mem_axis_iff
#print axioms Quadrisecants.Shear.straighten
#print axioms Quadrisecants.Shear.transfer_neighborhood
#print axioms Quadrisecants.Face.Edge.change_translate
#print axioms Quadrisecants.Face.bandTurn_translate
#print axioms Quadrisecants.Double.presentation
#print axioms Quadrisecants.Double.equivalent
#print axioms Quadrisecants.Double.straighten
#print axioms Quadrisecants.SupportDrop.subgroup_step
#print axioms Quadrisecants.SupportDrop.row_detects_aux
#print axioms Quadrisecants.SupportDrop.row_detects
#print axioms Quadrisecants.SupportDrop.detects
#print axioms Quadrisecants.SupportDrop.augmentation_action
#print axioms Quadrisecants.SupportDrop.endpoint_image
#print axioms Quadrisecants.Face.Edge.restrict
#print axioms Quadrisecants.Face.Crossing.clear_open
#print axioms Quadrisecants.Face.Crossing.clear_edges
#print axioms Quadrisecants.Face.Crossing.strip
#print axioms Quadrisecants.Face.Crossing.jump
#print axioms Quadrisecants.Face.Crossing.constant_on_strip
#print axioms Quadrisecants.SupportDrop.reps_nonempty
#print axioms Quadrisecants.SupportDrop.Reps.recover
#print axioms Quadrisecants.SupportDrop.Reps.residue_rep
#print axioms Quadrisecants.SupportDrop.Reps.height
#print axioms Quadrisecants.SupportDrop.Reps.residue_mul_rep
#print axioms Quadrisecants.SupportDrop.Reps.card_image_lt
#print axioms Quadrisecants.SupportDrop.Reps.coeff_slice
#print axioms Quadrisecants.SupportDrop.mem_rowSupport
#print axioms Quadrisecants.SupportDrop.Reps.stack_support
#print axioms Quadrisecants.SupportDrop.Reps.stack_ne_zero
#print axioms Quadrisecants.SupportDrop.Reps.stack_support_lt
#print axioms Quadrisecants.SupportDrop.includeKer_single
#print axioms Quadrisecants.SupportDrop.Reps.slice_single_same
#print axioms Quadrisecants.SupportDrop.Reps.slice_single_other
#print axioms Quadrisecants.SupportDrop.Reps.slice_includeKer_mul
#print axioms Quadrisecants.SupportDrop.Reps.reassemble
#print axioms Quadrisecants.SupportDrop.Reps.stack_product
#print axioms Quadrisecants.SupportDrop.Reps.augment_slice
#print axioms Quadrisecants.SupportDrop.Reps.augment_blocks
#print axioms Quadrisecants.SupportDrop.Reps.blocks_detect
#print axioms Quadrisecants.SupportDrop.rowSupport_nonempty
#print axioms Quadrisecants.SupportDrop.translate_row
#print axioms Quadrisecants.SupportDrop.exists_other_support
#print axioms Quadrisecants.SupportDrop.normalize_row
#print axioms Quadrisecants.TrivialAction.abelianD_of
#print axioms Quadrisecants.TrivialAction.toTensor_d
#print axioms Quadrisecants.TrivialAction.fromTensor_one_of
#print axioms Quadrisecants.TrivialAction.from_to
#print axioms Quadrisecants.TrivialAction.to_from
#print axioms Quadrisecants.TrivialAction.homologyEquiv_d
#print axioms Quadrisecants.TrivialAction.homologyEquiv_symm_of
#print axioms Quadrisecants.TrivialAction.augmentedForm_on_generator
#print axioms Quadrisecants.Face.DiskTheorem.straighten
#print axioms Quadrisecants.Face.DiskTheorem.flat
#print axioms Quadrisecants.Face.DiskTheorem.crossing
#print axioms Quadrisecants.Face.Crossing.shear
#print axioms Quadrisecants.Face.DiskTheorem.wild
#print axioms Quadrisecants.Face.integral_turn
#print axioms Quadrisecants.Face.Crossing.winding

-- Secant boxes, the boundary obstruction and visibility from the caps

#check Quadrisecants.Family.Patch.product_obstruction
#check Quadrisecants.Family.Patch.obstruction
#check Quadrisecants.Family.Patch.continuous_boundary
#check Quadrisecants.Family.Patch.continuous_product
#check Quadrisecants.Family.Patch.nonzero
#check Quadrisecants.Family.Patch.product_ne
#check Quadrisecants.Family.Patch.product_above
#check Quadrisecants.Family.Patch.deformations
#check Quadrisecants.Columns.contract_cap
#check Quadrisecants.Family.Rect.equator
#check Quadrisecants.Family.cap_phase
#check Quadrisecants.Family.Chart.retraction
#check Quadrisecants.Family.Chart.detect
#check Quadrisecants.Family.Index.edge_ne
#check Quadrisecants.Family.Index.no_vector
#check Quadrisecants.Face.Crossing.window
#check Quadrisecants.Spin.not_nullhomotopic
#check Quadrisecants.Spin.no_extension
#check Quadrisecants.Family.Patch.essential_boundary
#check Quadrisecants.Family.Patch.ball_data
#check Quadrisecants.Family.Index.edges
#check Quadrisecants.Family.Index.swap
#check Quadrisecants.Family.Index.no_argument
#check Quadrisecants.Family.Rect.contractible
#check Quadrisecants.Family.Patch.cover
#check Quadrisecants.Face.Plane.inverse_chart
#check Quadrisecants.Face.polar_model_open
#check Quadrisecants.Face.Plane.polar_chart
#check Quadrisecants.Family.proper_on_preimage
#check Quadrisecants.Family.isOpen_on_preimage
#check Quadrisecants.Family.column_deform
#check Quadrisecants.Family.Window.patch
#check Quadrisecants.Local.marked_sub
#check Quadrisecants.Local.closed_sub
#check Quadrisecants.Local.cut_target
#check Quadrisecants.Family.Patch.compact
#check Quadrisecants.Family.Patch.interior_solid
#check Quadrisecants.Family.Patch.maps
#check Quadrisecants.Family.Patch.cont
#check Quadrisecants.Family.Patch.zero_iff
#check Quadrisecants.Family.Patch.edge_mem
#check Quadrisecants.Family.Patch.edge_ne
#check Quadrisecants.Family.Patch.compact_edge
#check Quadrisecants.Family.Patch.target
#check Quadrisecants.Spin.upper
#check Quadrisecants.Spin.lower
#check Quadrisecants.Spin.equator
#check Quadrisecants.Spin.radius_cont
#check Quadrisecants.Spin.cont
#check Quadrisecants.Spin.positive
#check Quadrisecants.Spin.linear
#check Quadrisecants.Spin.square
#check Quadrisecants.Spin.exists_vector
#check Quadrisecants.Spin.constant_section
#check Quadrisecants.Spin.section_locally_constant
#check Quadrisecants.Spin.transport
#check Quadrisecants.Family.Patch.contractible
#check Quadrisecants.Family.Patch.small_ball
#check Quadrisecants.Family.Patch.stable
#check Quadrisecants.Family.Patch.essential
#check Quadrisecants.Columns.tube_columns
#check Quadrisecants.Face.Edge.change_neg
#check Quadrisecants.Face.Edge.change_congr
#check Quadrisecants.Face.turn_neg
#check Quadrisecants.Face.turn_congr
#check Quadrisecants.Columns.upward_inter_downward
#check Quadrisecants.Columns.upward_union_downward_of_unique
#check Quadrisecants.Columns.HeightGraph.unique
#check Quadrisecants.Columns.HeightGraph.compact
#check Quadrisecants.Columns.upward_union_downward
#check Quadrisecants.Columns.isOpen_upward
#check Quadrisecants.Columns.isOpen_downward
#check Quadrisecants.Columns.visible_cover
#check Quadrisecants.Face.Crossing.region_open
#check Quadrisecants.Face.Crossing.chart
#check Quadrisecants.Family.Patch.lines
#check Quadrisecants.Face.DiskTheorem.wild_family
#check Quadrisecants.Face.DiskTheorem.wild_germ
#check Quadrisecants.Face.DiskTheorem.wild_patch
#check Quadrisecants.Family.Rect.compact
#check Quadrisecants.Family.Rect.interior_base
#check Quadrisecants.Family.diff_zero

#print axioms Quadrisecants.Family.Patch.product_obstruction
#print axioms Quadrisecants.Family.Patch.obstruction
#print axioms Quadrisecants.Family.Patch.continuous_boundary
#print axioms Quadrisecants.Family.Patch.continuous_product
#print axioms Quadrisecants.Family.Patch.nonzero
#print axioms Quadrisecants.Family.Patch.product_ne
#print axioms Quadrisecants.Family.Patch.product_above
#print axioms Quadrisecants.Family.Patch.deformations
#print axioms Quadrisecants.Columns.contract_cap
#print axioms Quadrisecants.Family.Rect.equator
#print axioms Quadrisecants.Family.cap_phase
#print axioms Quadrisecants.Family.Chart.retraction
#print axioms Quadrisecants.Family.Chart.detect
#print axioms Quadrisecants.Family.Index.edge_ne
#print axioms Quadrisecants.Family.Index.no_vector
#print axioms Quadrisecants.Face.Crossing.window
#print axioms Quadrisecants.Spin.not_nullhomotopic
#print axioms Quadrisecants.Spin.no_extension
#print axioms Quadrisecants.Family.Patch.essential_boundary
#print axioms Quadrisecants.Family.Patch.ball_data
#print axioms Quadrisecants.Family.Index.edges
#print axioms Quadrisecants.Family.Index.swap
#print axioms Quadrisecants.Family.Index.no_argument
#print axioms Quadrisecants.Family.Rect.contractible
#print axioms Quadrisecants.Family.Patch.cover
#print axioms Quadrisecants.Face.Plane.inverse_chart
#print axioms Quadrisecants.Face.polar_model_open
#print axioms Quadrisecants.Face.Plane.polar_chart
#print axioms Quadrisecants.Family.proper_on_preimage
#print axioms Quadrisecants.Family.isOpen_on_preimage
#print axioms Quadrisecants.Family.column_deform
#print axioms Quadrisecants.Family.Window.patch
#print axioms Quadrisecants.Local.marked_sub
#print axioms Quadrisecants.Local.closed_sub
#print axioms Quadrisecants.Local.cut_target
#print axioms Quadrisecants.Family.Patch.compact
#print axioms Quadrisecants.Family.Patch.interior_solid
#print axioms Quadrisecants.Family.Patch.maps
#print axioms Quadrisecants.Family.Patch.cont
#print axioms Quadrisecants.Family.Patch.zero_iff
#print axioms Quadrisecants.Family.Patch.edge_mem
#print axioms Quadrisecants.Family.Patch.edge_ne
#print axioms Quadrisecants.Family.Patch.compact_edge
#print axioms Quadrisecants.Family.Patch.target
#print axioms Quadrisecants.Spin.upper
#print axioms Quadrisecants.Spin.lower
#print axioms Quadrisecants.Spin.equator
#print axioms Quadrisecants.Spin.radius_cont
#print axioms Quadrisecants.Spin.cont
#print axioms Quadrisecants.Spin.positive
#print axioms Quadrisecants.Spin.linear
#print axioms Quadrisecants.Spin.square
#print axioms Quadrisecants.Spin.exists_vector
#print axioms Quadrisecants.Spin.constant_section
#print axioms Quadrisecants.Spin.section_locally_constant
#print axioms Quadrisecants.Spin.transport
#print axioms Quadrisecants.Family.Patch.contractible
#print axioms Quadrisecants.Family.Patch.small_ball
#print axioms Quadrisecants.Family.Patch.stable
#print axioms Quadrisecants.Family.Patch.essential
#print axioms Quadrisecants.Columns.tube_columns
#print axioms Quadrisecants.Face.Edge.change_neg
#print axioms Quadrisecants.Face.Edge.change_congr
#print axioms Quadrisecants.Face.turn_neg
#print axioms Quadrisecants.Face.turn_congr
#print axioms Quadrisecants.Columns.upward_inter_downward
#print axioms Quadrisecants.Columns.upward_union_downward_of_unique
#print axioms Quadrisecants.Columns.HeightGraph.unique
#print axioms Quadrisecants.Columns.HeightGraph.compact
#print axioms Quadrisecants.Columns.upward_union_downward
#print axioms Quadrisecants.Columns.isOpen_upward
#print axioms Quadrisecants.Columns.isOpen_downward
#print axioms Quadrisecants.Columns.visible_cover
#print axioms Quadrisecants.Face.Crossing.region_open
#print axioms Quadrisecants.Face.Crossing.chart
#print axioms Quadrisecants.Family.Patch.lines
#print axioms Quadrisecants.Face.DiskTheorem.wild_family
#print axioms Quadrisecants.Face.DiskTheorem.wild_germ
#print axioms Quadrisecants.Face.DiskTheorem.wild_patch
#print axioms Quadrisecants.Family.Rect.compact
#print axioms Quadrisecants.Family.Rect.interior_base
#print axioms Quadrisecants.Family.diff_zero

-- Cutting secant fibers and transferring affine lifts

#check Quadrisecants.Belt.open_upper
#check Quadrisecants.Belt.open_lower
#check Quadrisecants.Belt.cover
#check Quadrisecants.Belt.norm_eq
#check Quadrisecants.Belt.side
#check Quadrisecants.Belt.continuous_equator
#check Quadrisecants.Belt.equator_mem
#check Quadrisecants.Belt.continuous_includeEquator
#check Quadrisecants.Belt.continuous_longitude
#check Quadrisecants.Belt.longitude_includeEquator
#check Quadrisecants.Belt.continuous_diskProj
#check Quadrisecants.Belt.fill
#check Quadrisecants.Belt.extend
#check Quadrisecants.Belt.contractible_upper
#check Quadrisecants.Belt.contractible_lower
#check Quadrisecants.Belt.extend_loop
#check Quadrisecants.Belt.sphereEquiv
#check Quadrisecants.Belt.overlapEquiv
#check Quadrisecants.CapLift.Weight.Coherent.mono
#check Quadrisecants.CapLift.Weight.Coherent.refl
#check Quadrisecants.CapLift.Weight.Coherent.symm
#check Quadrisecants.CapLift.Weight.Potential.coherent
#check Quadrisecants.CapLift.Weight.Coherent.triangle
#check Quadrisecants.CapLift.Weight.Coherent.potential
#check Quadrisecants.CapLift.lift_potentials
#check Quadrisecants.CapLift.lift
#check Quadrisecants.Fiber.corner_line
#check Quadrisecants.Family.Patch.fiber_fst
#check Quadrisecants.Family.Patch.noCorner
#check Quadrisecants.Face.Crossing.window_coords
#check Quadrisecants.Fiber.NoCorner.mono
#check Quadrisecants.Fiber.NoCorner.swap
#check Quadrisecants.Fiber.NoCorner.cut
#check Quadrisecants.Fiber.Cut.split
#check Quadrisecants.Fiber.NoCorner.induction
#check Quadrisecants.Fiber.glue
#check Quadrisecants.Fiber.NoCorner.section_near
#check Quadrisecants.Fiber.NoCorner.section_local
#check Quadrisecants.Trace.Weights.mass_iUnion
#check Quadrisecants.Trace.Weights.integrate_eq_sum
#check Quadrisecants.Trace.Weights.integrate_factor
#check Quadrisecants.Trace.Weights.integrate_const
#check Quadrisecants.Trace.Weights.integrate_add
#check Quadrisecants.Trace.Weights.integrate_add_of_eq
#check Quadrisecants.Trace.Weights.integrate_map
#check Quadrisecants.Trace.Weights.integrate_smul
#check Quadrisecants.Spin.Box.closed
#check Quadrisecants.Spin.Box.maps
#check Quadrisecants.Spin.Box.cont
#check Quadrisecants.Spin.Box.compact
#check Quadrisecants.Spin.Box.contractible
#check Quadrisecants.Spin.Box.zero
#check Quadrisecants.Spin.Tile.restrict
#check Quadrisecants.Spin.Tile.row
#check Quadrisecants.Spin.Tile.col
#check Quadrisecants.Spin.Tile.integral
#check Quadrisecants.Spin.Tile.compose
#check Quadrisecants.Spin.Tile.extends_zero
#check Quadrisecants.Spin.Tile.independent
#check Quadrisecants.Spin.phase_mul
#check Quadrisecants.Spin.FieldOn.change
#check Quadrisecants.Spin.FieldOn.comp
#check Quadrisecants.Spin.increment_split
#check Quadrisecants.Spin.increment_comp
#check Quadrisecants.Spin.Surface.Data.integral
#check Quadrisecants.Spin.Surface.Closed.independent
#check Quadrisecants.Spin.Surface.Closed.zero
#check Quadrisecants.Spin.field_exists
#check Quadrisecants.Trace.IndexValid.empty
#check Quadrisecants.Trace.IndexValid.univ
#check Quadrisecants.Trace.IndexValid.union
#check Quadrisecants.Trace.IndexValid.of_split
#check Quadrisecants.Trace.IndexValid.represent
#check Quadrisecants.Trace.IndexValid.represent_disjoint
#check Quadrisecants.Trace.LocalIndex.mass_eq
#check Quadrisecants.Trace.LocalIndex.conservedOn
#check Quadrisecants.Trace.LocalIndex.exists_weights
#check Quadrisecants.Fiber.full_neighborhood
#check Quadrisecants.Fiber.origins
#check Quadrisecants.Fiber.NoCorner.pull
#check Quadrisecants.Family.Patch.origins
#check Quadrisecants.PeriodLift.unique
#check Quadrisecants.PeriodLift.lift
#check Quadrisecants.PeriodLift.same_periods
#check Quadrisecants.PeriodLift.change_basepoint
#check Quadrisecants.Trace.Atlas.descend
#check Quadrisecants.Family.Patch.transfer
#check Quadrisecants.Spin.exists_frame
#check Quadrisecants.Spin.complex_linear
#check Quadrisecants.Spin.Frame.smul
#check Quadrisecants.Spin.Frame.dependent
#check Quadrisecants.Spin.ratio_formula
#check Quadrisecants.Spin.dot_self_ne_zero
#check Quadrisecants.Spin.ratio_smul
#check Quadrisecants.Spin.ratio_unique
#check Quadrisecants.Spin.existsUnique_smul
#check Quadrisecants.Spin.ratio_ne_zero
#check Quadrisecants.Spin.ratio_self
#check Quadrisecants.Spin.ratio_mul
#check Quadrisecants.Spin.ratio_inv
#check Quadrisecants.Spin.ratio_smul_right
#check Quadrisecants.Spin.ratio_smul_left
#check Quadrisecants.Spin.dot_cont
#check Quadrisecants.Spin.ratio_continuous
#check Quadrisecants.Spin.ratio_continuousOn
#check Quadrisecants.Spin.ratio_cont
#check Quadrisecants.Trace.Atlas.choose
#check Quadrisecants.Trace.Lifts.average
#check Quadrisecants.Trace.Origin.average
#check Quadrisecants.Trace.Atlas.Choices.lifts
#check Quadrisecants.Trace.Atlas.Choices.origin
#check Quadrisecants.Trace.compact_fiber
#check Quadrisecants.Trace.isLocallyConstantOn
#check Quadrisecants.Trace.Conserved.isLocallyConstant
#check Quadrisecants.Trace.Conserved.sectionTrace_apply
#check Quadrisecants.Trace.fiberTrace_map
#check Quadrisecants.Trace.fiberTrace_lift
#check Quadrisecants.Trace.Parallel.restrict
#check Quadrisecants.Trace.mean_lift
#check Quadrisecants.Trace.mean_affine
#check Quadrisecants.Trace.parallel_mean
#check Quadrisecants.Trace.transfer
#check Quadrisecants.Face.DiskTheorem.wild_family_coords
#check Quadrisecants.Face.DiskTheorem.wild_patch_coords

#print axioms Quadrisecants.Belt.open_upper
#print axioms Quadrisecants.Belt.open_lower
#print axioms Quadrisecants.Belt.cover
#print axioms Quadrisecants.Belt.norm_eq
#print axioms Quadrisecants.Belt.side
#print axioms Quadrisecants.Belt.continuous_equator
#print axioms Quadrisecants.Belt.equator_mem
#print axioms Quadrisecants.Belt.continuous_includeEquator
#print axioms Quadrisecants.Belt.continuous_longitude
#print axioms Quadrisecants.Belt.longitude_includeEquator
#print axioms Quadrisecants.Belt.continuous_diskProj
#print axioms Quadrisecants.Belt.fill
#print axioms Quadrisecants.Belt.extend
#print axioms Quadrisecants.Belt.contractible_upper
#print axioms Quadrisecants.Belt.contractible_lower
#print axioms Quadrisecants.Belt.extend_loop
#print axioms Quadrisecants.Belt.sphereEquiv
#print axioms Quadrisecants.Belt.overlapEquiv
#print axioms Quadrisecants.CapLift.Weight.Coherent.mono
#print axioms Quadrisecants.CapLift.Weight.Coherent.refl
#print axioms Quadrisecants.CapLift.Weight.Coherent.symm
#print axioms Quadrisecants.CapLift.Weight.Potential.coherent
#print axioms Quadrisecants.CapLift.Weight.Coherent.triangle
#print axioms Quadrisecants.CapLift.Weight.Coherent.potential
#print axioms Quadrisecants.CapLift.lift_potentials
#print axioms Quadrisecants.CapLift.lift
#print axioms Quadrisecants.Fiber.corner_line
#print axioms Quadrisecants.Family.Patch.fiber_fst
#print axioms Quadrisecants.Family.Patch.noCorner
#print axioms Quadrisecants.Face.Crossing.window_coords
#print axioms Quadrisecants.Fiber.NoCorner.mono
#print axioms Quadrisecants.Fiber.NoCorner.swap
#print axioms Quadrisecants.Fiber.NoCorner.cut
#print axioms Quadrisecants.Fiber.Cut.split
#print axioms Quadrisecants.Fiber.NoCorner.induction
#print axioms Quadrisecants.Fiber.glue
#print axioms Quadrisecants.Fiber.NoCorner.section_near
#print axioms Quadrisecants.Fiber.NoCorner.section_local
#print axioms Quadrisecants.Trace.Weights.mass_iUnion
#print axioms Quadrisecants.Trace.Weights.integrate_eq_sum
#print axioms Quadrisecants.Trace.Weights.integrate_factor
#print axioms Quadrisecants.Trace.Weights.integrate_const
#print axioms Quadrisecants.Trace.Weights.integrate_add
#print axioms Quadrisecants.Trace.Weights.integrate_add_of_eq
#print axioms Quadrisecants.Trace.Weights.integrate_map
#print axioms Quadrisecants.Trace.Weights.integrate_smul
#print axioms Quadrisecants.Spin.Box.closed
#print axioms Quadrisecants.Spin.Box.maps
#print axioms Quadrisecants.Spin.Box.cont
#print axioms Quadrisecants.Spin.Box.compact
#print axioms Quadrisecants.Spin.Box.contractible
#print axioms Quadrisecants.Spin.Box.zero
#print axioms Quadrisecants.Spin.Tile.restrict
#print axioms Quadrisecants.Spin.Tile.row
#print axioms Quadrisecants.Spin.Tile.col
#print axioms Quadrisecants.Spin.Tile.integral
#print axioms Quadrisecants.Spin.Tile.compose
#print axioms Quadrisecants.Spin.Tile.extends_zero
#print axioms Quadrisecants.Spin.Tile.independent
#print axioms Quadrisecants.Spin.phase_mul
#print axioms Quadrisecants.Spin.FieldOn.change
#print axioms Quadrisecants.Spin.FieldOn.comp
#print axioms Quadrisecants.Spin.increment_split
#print axioms Quadrisecants.Spin.increment_comp
#print axioms Quadrisecants.Spin.Surface.Data.integral
#print axioms Quadrisecants.Spin.Surface.Closed.independent
#print axioms Quadrisecants.Spin.Surface.Closed.zero
#print axioms Quadrisecants.Spin.field_exists
#print axioms Quadrisecants.Trace.IndexValid.empty
#print axioms Quadrisecants.Trace.IndexValid.univ
#print axioms Quadrisecants.Trace.IndexValid.union
#print axioms Quadrisecants.Trace.IndexValid.of_split
#print axioms Quadrisecants.Trace.IndexValid.represent
#print axioms Quadrisecants.Trace.IndexValid.represent_disjoint
#print axioms Quadrisecants.Trace.LocalIndex.mass_eq
#print axioms Quadrisecants.Trace.LocalIndex.conservedOn
#print axioms Quadrisecants.Trace.LocalIndex.exists_weights
#print axioms Quadrisecants.Fiber.full_neighborhood
#print axioms Quadrisecants.Fiber.origins
#print axioms Quadrisecants.Fiber.NoCorner.pull
#print axioms Quadrisecants.Family.Patch.origins
#print axioms Quadrisecants.PeriodLift.unique
#print axioms Quadrisecants.PeriodLift.lift
#print axioms Quadrisecants.PeriodLift.same_periods
#print axioms Quadrisecants.PeriodLift.change_basepoint
#print axioms Quadrisecants.Trace.Atlas.descend
#print axioms Quadrisecants.Family.Patch.transfer
#print axioms Quadrisecants.Spin.exists_frame
#print axioms Quadrisecants.Spin.complex_linear
#print axioms Quadrisecants.Spin.Frame.smul
#print axioms Quadrisecants.Spin.Frame.dependent
#print axioms Quadrisecants.Spin.ratio_formula
#print axioms Quadrisecants.Spin.dot_self_ne_zero
#print axioms Quadrisecants.Spin.ratio_smul
#print axioms Quadrisecants.Spin.ratio_unique
#print axioms Quadrisecants.Spin.existsUnique_smul
#print axioms Quadrisecants.Spin.ratio_ne_zero
#print axioms Quadrisecants.Spin.ratio_self
#print axioms Quadrisecants.Spin.ratio_mul
#print axioms Quadrisecants.Spin.ratio_inv
#print axioms Quadrisecants.Spin.ratio_smul_right
#print axioms Quadrisecants.Spin.ratio_smul_left
#print axioms Quadrisecants.Spin.dot_cont
#print axioms Quadrisecants.Spin.ratio_continuous
#print axioms Quadrisecants.Spin.ratio_continuousOn
#print axioms Quadrisecants.Spin.ratio_cont
#print axioms Quadrisecants.Trace.Atlas.choose
#print axioms Quadrisecants.Trace.Lifts.average
#print axioms Quadrisecants.Trace.Origin.average
#print axioms Quadrisecants.Trace.Atlas.Choices.lifts
#print axioms Quadrisecants.Trace.Atlas.Choices.origin
#print axioms Quadrisecants.Trace.compact_fiber
#print axioms Quadrisecants.Trace.isLocallyConstantOn
#print axioms Quadrisecants.Trace.Conserved.isLocallyConstant
#print axioms Quadrisecants.Trace.Conserved.sectionTrace_apply
#print axioms Quadrisecants.Trace.fiberTrace_map
#print axioms Quadrisecants.Trace.fiberTrace_lift
#print axioms Quadrisecants.Trace.Parallel.restrict
#print axioms Quadrisecants.Trace.mean_lift
#print axioms Quadrisecants.Trace.mean_affine
#print axioms Quadrisecants.Trace.parallel_mean
#print axioms Quadrisecants.Trace.transfer
#print axioms Quadrisecants.Face.DiskTheorem.wild_family_coords
#print axioms Quadrisecants.Face.DiskTheorem.wild_patch_coords

-- The moving angular diagram, the integer index and affine descent

#check Quadrisecants.Grid.Edges.reduce_curl
#check Quadrisecants.Grid.blocks
#check Quadrisecants.Grid.pair_reduce
#check Quadrisecants.Grid.inc_refine
#check Quadrisecants.Grid.reduce_h
#check Quadrisecants.Grid.reduce_v
#check Quadrisecants.Grid.exposed.le
#check Quadrisecants.Grid.exposed.conflict
#check Quadrisecants.Grid.Diagram.slice
#check Quadrisecants.Grid.Diagram.along
#check Quadrisecants.Grid.telescope
#check Quadrisecants.Grid.cancel
#check Quadrisecants.Grid.compare
#check Quadrisecants.Grid.adj_eq
#check Quadrisecants.Grid.inc_eq
#check Quadrisecants.Grid.changeArg_perturb
#check Quadrisecants.Grid.inc_perturb
#check Quadrisecants.Grid.inc_add
#check Quadrisecants.Grid.inc_chain
#check Quadrisecants.Trace.LocalIndex.surjective
#check Quadrisecants.Grid.Diagram.count_stable
#check Quadrisecants.Grid.Diagram.full
#check Quadrisecants.Grid.Diagram.full_turn
#check Quadrisecants.Grid.Diagram.full_nonzero
#check Quadrisecants.Grid.Diagram.constant
#check Quadrisecants.Grid.Diagram.localIndex
#check Quadrisecants.Grid.marks_fine
#check Quadrisecants.Grid.Marks.near
#check Quadrisecants.Grid.node_zero
#check Quadrisecants.Grid.node_last
#check Quadrisecants.Grid.node_mono
#check Quadrisecants.Grid.node_mul
#check Quadrisecants.Grid.node_mem
#check Quadrisecants.Grid.span_sub
#check Quadrisecants.Grid.block_lt
#check Quadrisecants.Grid.cell_sub
#check Quadrisecants.Grid.span_refine
#check Quadrisecants.Grid.cell_refine
#check Quadrisecants.Grid.node_step
#check Quadrisecants.Grid.dist_le_span
#check Quadrisecants.Grid.fine
#check Quadrisecants.Grid.unit_edge
#check Quadrisecants.Grid.circulation_eq
#check Quadrisecants.Grid.circulation_zero
#check Quadrisecants.Grid.inc_near
#check Quadrisecants.Grid.horizontal
#check Quadrisecants.Grid.vertical
#check Quadrisecants.Grid.Diagram.horizontal_ne
#check Quadrisecants.Grid.Diagram.vertical_ne
#check Quadrisecants.Grid.Diagram.value_near
#check Quadrisecants.Grid.Diagram.support
#check Quadrisecants.Grid.Diagram.horizontal_edge
#check Quadrisecants.Grid.Diagram.vertical_edge
#check Quadrisecants.Grid.Diagram.refine_value
#check Quadrisecants.Grid.Diagram.available
#check Quadrisecants.Grid.Diagram.independent
#check Quadrisecants.Grid.Diagram.count_eq
#check Quadrisecants.Grid.Diagram.count_empty
#check Quadrisecants.Grid.Diagram.count_congr
#check Quadrisecants.Grid.Diagram.count_add
#check Quadrisecants.Family.Chart.open_zone
#check Quadrisecants.Family.Chart.ψ_read_direction
#check Quadrisecants.Family.Chart.ψ_read
#check Quadrisecants.Family.Chart.ψ_mem_zone
#check Quadrisecants.Family.Chart.read_ψ
#check Quadrisecants.Family.Chart.direction_mem_zone
#check Quadrisecants.Family.Chart.read_direction
#check Quadrisecants.Family.Chart.continuousOn_read
#check Quadrisecants.Family.Chart.open_range
#check Quadrisecants.Family.Chart.stable
#check Quadrisecants.Family.View.to_zone
#check Quadrisecants.Family.View.read_point
#check Quadrisecants.Family.View.moving
#check Quadrisecants.Columns.movingHeight_zero
#check Quadrisecants.Columns.movingHeight_lt
#check Quadrisecants.Columns.u_movingHeight
#check Quadrisecants.Columns.point_injective
#check Quadrisecants.Columns.point_movingHeight_sub
#check Quadrisecants.Columns.point_movingHeight_iff
#check Quadrisecants.Columns.height_le_norm
#check Quadrisecants.Columns.movingHeight_le_norm
#check Quadrisecants.Columns.eq_movingHeight
#check Quadrisecants.Columns.point_eq_iff_movingHeight
#check Quadrisecants.Columns.direction_iff_existsUnique_point
#check Quadrisecants.Columns.direction_iff_exists_point
#check Quadrisecants.Columns.movingHeight_continuousAt
#check Quadrisecants.Columns.movingHeight_continuous
#check Quadrisecants.Columns.movingHeight_uniform
#check Quadrisecants.Family.Index.congr
#check Quadrisecants.Family.Patch.Moving.index
#check Quadrisecants.Family.Patch.Moving.source_sub
#check Quadrisecants.Family.Patch.Moving.avoids
#check Quadrisecants.Family.Patch.Moving.open_source
#check Quadrisecants.Family.Patch.Moving.restricted_hit
#check Quadrisecants.Family.Patch.Moving.diagram
#check Quadrisecants.Family.Patch.Moving.nonzero
#check Quadrisecants.Family.Patch.Moving.fixed_total
#check Quadrisecants.Family.Patch.Moving.covers
#check Quadrisecants.Family.Patch.Moving.contained
#check Quadrisecants.Family.Patch.Moving.localIndex
#check Quadrisecants.Family.Patch.d_zero
#check Quadrisecants.Family.Patch.level_zero
#check Quadrisecants.Family.Patch.moving
#check Quadrisecants.Family.Patch.Moving.level_le_norm
#check Quadrisecants.Family.Patch.Moving.graph
#check Quadrisecants.Family.Patch.Moving.transfer
#check Quadrisecants.Face.DiskTheorem.wild_transfer

#print axioms Quadrisecants.Grid.Edges.reduce_curl
#print axioms Quadrisecants.Grid.blocks
#print axioms Quadrisecants.Grid.pair_reduce
#print axioms Quadrisecants.Grid.inc_refine
#print axioms Quadrisecants.Grid.reduce_h
#print axioms Quadrisecants.Grid.reduce_v
#print axioms Quadrisecants.Grid.exposed.le
#print axioms Quadrisecants.Grid.exposed.conflict
#print axioms Quadrisecants.Grid.Diagram.slice
#print axioms Quadrisecants.Grid.Diagram.along
#print axioms Quadrisecants.Grid.telescope
#print axioms Quadrisecants.Grid.cancel
#print axioms Quadrisecants.Grid.compare
#print axioms Quadrisecants.Grid.adj_eq
#print axioms Quadrisecants.Grid.inc_eq
#print axioms Quadrisecants.Grid.changeArg_perturb
#print axioms Quadrisecants.Grid.inc_perturb
#print axioms Quadrisecants.Grid.inc_add
#print axioms Quadrisecants.Grid.inc_chain
#print axioms Quadrisecants.Trace.LocalIndex.surjective
#print axioms Quadrisecants.Grid.Diagram.count_stable
#print axioms Quadrisecants.Grid.Diagram.full
#print axioms Quadrisecants.Grid.Diagram.full_turn
#print axioms Quadrisecants.Grid.Diagram.full_nonzero
#print axioms Quadrisecants.Grid.Diagram.constant
#print axioms Quadrisecants.Grid.Diagram.localIndex
#print axioms Quadrisecants.Grid.marks_fine
#print axioms Quadrisecants.Grid.Marks.near
#print axioms Quadrisecants.Grid.node_zero
#print axioms Quadrisecants.Grid.node_last
#print axioms Quadrisecants.Grid.node_mono
#print axioms Quadrisecants.Grid.node_mul
#print axioms Quadrisecants.Grid.node_mem
#print axioms Quadrisecants.Grid.span_sub
#print axioms Quadrisecants.Grid.block_lt
#print axioms Quadrisecants.Grid.cell_sub
#print axioms Quadrisecants.Grid.span_refine
#print axioms Quadrisecants.Grid.cell_refine
#print axioms Quadrisecants.Grid.node_step
#print axioms Quadrisecants.Grid.dist_le_span
#print axioms Quadrisecants.Grid.fine
#print axioms Quadrisecants.Grid.unit_edge
#print axioms Quadrisecants.Grid.circulation_eq
#print axioms Quadrisecants.Grid.circulation_zero
#print axioms Quadrisecants.Grid.inc_near
#print axioms Quadrisecants.Grid.horizontal
#print axioms Quadrisecants.Grid.vertical
#print axioms Quadrisecants.Grid.Diagram.horizontal_ne
#print axioms Quadrisecants.Grid.Diagram.vertical_ne
#print axioms Quadrisecants.Grid.Diagram.value_near
#print axioms Quadrisecants.Grid.Diagram.support
#print axioms Quadrisecants.Grid.Diagram.horizontal_edge
#print axioms Quadrisecants.Grid.Diagram.vertical_edge
#print axioms Quadrisecants.Grid.Diagram.refine_value
#print axioms Quadrisecants.Grid.Diagram.available
#print axioms Quadrisecants.Grid.Diagram.independent
#print axioms Quadrisecants.Grid.Diagram.count_eq
#print axioms Quadrisecants.Grid.Diagram.count_empty
#print axioms Quadrisecants.Grid.Diagram.count_congr
#print axioms Quadrisecants.Grid.Diagram.count_add
#print axioms Quadrisecants.Family.Chart.open_zone
#print axioms Quadrisecants.Family.Chart.ψ_read_direction
#print axioms Quadrisecants.Family.Chart.ψ_read
#print axioms Quadrisecants.Family.Chart.ψ_mem_zone
#print axioms Quadrisecants.Family.Chart.read_ψ
#print axioms Quadrisecants.Family.Chart.direction_mem_zone
#print axioms Quadrisecants.Family.Chart.read_direction
#print axioms Quadrisecants.Family.Chart.continuousOn_read
#print axioms Quadrisecants.Family.Chart.open_range
#print axioms Quadrisecants.Family.Chart.stable
#print axioms Quadrisecants.Family.View.to_zone
#print axioms Quadrisecants.Family.View.read_point
#print axioms Quadrisecants.Family.View.moving
#print axioms Quadrisecants.Columns.movingHeight_zero
#print axioms Quadrisecants.Columns.movingHeight_lt
#print axioms Quadrisecants.Columns.u_movingHeight
#print axioms Quadrisecants.Columns.point_injective
#print axioms Quadrisecants.Columns.point_movingHeight_sub
#print axioms Quadrisecants.Columns.point_movingHeight_iff
#print axioms Quadrisecants.Columns.height_le_norm
#print axioms Quadrisecants.Columns.movingHeight_le_norm
#print axioms Quadrisecants.Columns.eq_movingHeight
#print axioms Quadrisecants.Columns.point_eq_iff_movingHeight
#print axioms Quadrisecants.Columns.direction_iff_existsUnique_point
#print axioms Quadrisecants.Columns.direction_iff_exists_point
#print axioms Quadrisecants.Columns.movingHeight_continuousAt
#print axioms Quadrisecants.Columns.movingHeight_continuous
#print axioms Quadrisecants.Columns.movingHeight_uniform
#print axioms Quadrisecants.Family.Index.congr
#print axioms Quadrisecants.Family.Patch.Moving.index
#print axioms Quadrisecants.Family.Patch.Moving.source_sub
#print axioms Quadrisecants.Family.Patch.Moving.avoids
#print axioms Quadrisecants.Family.Patch.Moving.open_source
#print axioms Quadrisecants.Family.Patch.Moving.restricted_hit
#print axioms Quadrisecants.Family.Patch.Moving.diagram
#print axioms Quadrisecants.Family.Patch.Moving.nonzero
#print axioms Quadrisecants.Family.Patch.Moving.fixed_total
#print axioms Quadrisecants.Family.Patch.Moving.covers
#print axioms Quadrisecants.Family.Patch.Moving.contained
#print axioms Quadrisecants.Family.Patch.Moving.localIndex
#print axioms Quadrisecants.Family.Patch.d_zero
#print axioms Quadrisecants.Family.Patch.level_zero
#print axioms Quadrisecants.Family.Patch.moving
#print axioms Quadrisecants.Family.Patch.Moving.level_le_norm
#print axioms Quadrisecants.Family.Patch.Moving.graph
#print axioms Quadrisecants.Family.Patch.Moving.transfer
#print axioms Quadrisecants.Face.DiskTheorem.wild_transfer
#check Quadrisecants.Face.DiskTheorem.arc_transfer
#print axioms Quadrisecants.Face.DiskTheorem.arc_transfer

-- Monodromy, the universal lift, tail tests and the finite cut

#check Quadrisecants.Trace.System.transport_refl
#check Quadrisecants.Trace.System.transport_trans
#check Quadrisecants.Trace.System.transport_chart
#check Quadrisecants.Trace.chart_induction_on
#check Quadrisecants.Trace.chart_induction
#check Quadrisecants.Trace.System.affine
#check Quadrisecants.Trace.System.transport_affine
#check Quadrisecants.Trace.System.transport_project
#check Quadrisecants.Trace.System.transport_origin
#check Quadrisecants.AffinePeriod.Transport.shift_id
#check Quadrisecants.AffinePeriod.Transport.shift_inv
#check Quadrisecants.AffinePeriod.Transport.shift_eqToHom
#check Quadrisecants.AffinePeriod.base_eq
#check Quadrisecants.AffinePeriod.base_base
#check Quadrisecants.AffinePeriod.Transport.shift_spoke_base
#check Quadrisecants.AffinePeriod.back_loop
#check Quadrisecants.AffinePeriod.back_comp
#check Quadrisecants.AffinePeriod.Period.extend_loop
#check Quadrisecants.AffinePeriod.Transport.close
#check Quadrisecants.AffinePeriod.Lift.natural
#check Quadrisecants.AffinePeriod.Lift.projects_loop
#check Quadrisecants.AffinePeriod.Period.lift_loop
#check Quadrisecants.AffinePeriod.Period.lift_origin
#check Quadrisecants.AffinePeriod.Lift.Iso.natural
#check Quadrisecants.AffinePeriod.Lift.Iso.projects
#check Quadrisecants.AffinePeriod.Lift.compare_base
#check Quadrisecants.AffinePeriod.Lift.Iso.unique
#check Quadrisecants.AffinePeriod.Lift.iso_of_same
#check Quadrisecants.AffinePeriod.Lift.iso_iff
#check Quadrisecants.AffinePeriod.Deck.shift_loop
#check Quadrisecants.AffinePeriod.Deck.pull_loop
#check Quadrisecants.AffinePeriod.Deck.pull_iso
#check Quadrisecants.AffinePeriod.Deck.comparison_iff
#check Quadrisecants.AffinePeriod.from_splitting
#check Quadrisecants.AffinePeriod.from_overlap
#check Quadrisecants.Trace.BasedFrame.exists_frame
#check Quadrisecants.Trace.BasedFrame.word_trans
#check Quadrisecants.Trace.BasedFrame.word_chart
#check Quadrisecants.Trace.BasedFrame.word_loop
#check Quadrisecants.Trace.BasedFrame.change_self
#check Quadrisecants.Trace.BasedFrame.change_mul
#check Quadrisecants.Trace.BasedFrame.change_along
#check Quadrisecants.Trace.BasedFrame.locally
#check Quadrisecants.CutLabels.detects_image
#check Quadrisecants.CutLabels.DetectsCharacters.retract_bot
#check Quadrisecants.CutLabels.splitsAway_of_factors
#check Quadrisecants.CutLabels.DetectsCharacters.collapse
#check Quadrisecants.CutLabels.mem_labels_of_zero
#check Quadrisecants.CutLabels.zeroGroup_spec
#check Quadrisecants.CutLabels.ZeroStabilizer.surface
#check Quadrisecants.CutLabels.ZeroStabilizer.labels
#check Quadrisecants.CutLabels.finite_cut
#check Quadrisecants.CutLabels.eval_action
#check Quadrisecants.CutLabels.constant_on_fibers
#check Quadrisecants.CutLabels.factor
#check Quadrisecants.CutLabels.descend_cut
#check Quadrisecants.CutLabels.finite_image
#check Quadrisecants.CutLabels.finite_of_descent
#check Quadrisecants.CutLabels.D_crossed
#check Quadrisecants.CutLabels.D_generator
#check Quadrisecants.CutLabels.vanish_closure
#check Quadrisecants.CutLabels.D_closure
#check Quadrisecants.CutLabels.subgroup_fg
#check Quadrisecants.CutLabels.image_mem
#check Quadrisecants.CutLabels.edge_zero
#check Quadrisecants.CutLabels.boundary_single
#check Quadrisecants.CutLabels.boundary_delete
#check Quadrisecants.CutLabels.D_boundary
#check Quadrisecants.CutLabels.translate_single
#check Quadrisecants.CutLabels.translate_apply
#check Quadrisecants.CutLabels.translate_projection
#check Quadrisecants.CutLabels.mass_single
#check Quadrisecants.CutLabels.mass_projection
#check Quadrisecants.CutLabels.augmentation_boundary
#check Quadrisecants.CutLabels.mass_vertex
#check Quadrisecants.CutLabels.vertex_support
#check Quadrisecants.CutLabels.vertex_equivariant
#check Quadrisecants.CutLabels.stabilizes_support
#check Quadrisecants.CutLabels.finite_index
#check Quadrisecants.CutLabels.fg_image
#check Quadrisecants.CutLabels.fg_extension
#check Quadrisecants.CutLabels.retract_fg
#check Quadrisecants.CutLabels.vertex_finite_index
#check Quadrisecants.CutLabels.vertex_fg
#check Quadrisecants.CutLabels.trim_coeff
#check Quadrisecants.CutLabels.trim_one
#check Quadrisecants.CutLabels.trim_left
#check Quadrisecants.CutLabels.trim_right
#check Quadrisecants.CutLabels.trim_inclusion
#check Quadrisecants.CutLabels.restrict_apply
#check Quadrisecants.CutLabels.restrict_single
#check Quadrisecants.CutLabels.restrict_smul
#check Quadrisecants.CutLabels.incl_apply
#check Quadrisecants.CutLabels.restrict_incl
#check Quadrisecants.CutLabels.incl_injective
#check Quadrisecants.CutLabels.incl_smul
#check Quadrisecants.CutLabels.restrict_relation
#check Quadrisecants.CutLabels.restrict_relations
#check Quadrisecants.CutLabels.zH_crossed
#check Quadrisecants.CutLabels.zH_mkQ
#check Quadrisecants.CutLabels.restrict_lift
#check Quadrisecants.CutLabels.range_vertex_fg
#check Quadrisecants.Trace.BasedFrame.images
#check Quadrisecants.Trace.BasedFrame.system
#check Quadrisecants.Trace.BasedFrame.transport_word
#check Quadrisecants.Trace.BasedFrame.transport_loop
#check Quadrisecants.Trace.BasedFrame.of_descent
#check Quadrisecants.Trace.BasedFrame.descent_of_cuts
#check Quadrisecants.Trace.BasedFrame.crossed_lift
#check Quadrisecants.Trace.BasedFrame.linear_system
#check Quadrisecants.Trace.BasedFrame.linear_loop
#check Quadrisecants.Trace.BasedFrame.affine_one
#check Quadrisecants.Trace.BasedFrame.affine_mul
#check Quadrisecants.Trace.BasedFrame.offset_system
#check Quadrisecants.Trace.BasedFrame.offset_loop
#check Quadrisecants.Trace.loopImage_iff
#check Quadrisecants.Trace.loopImage_mono
#check Quadrisecants.Projective.linearAction_apply
#check Quadrisecants.Projective.rationalMap_apply
#check Quadrisecants.Projective.one_section
#check Quadrisecants.Projective.one_lift
#check Quadrisecants.Projective.one_lift_iff
#check Quadrisecants.Trace.BasedFrame.lift_scalar
#check Quadrisecants.Trace.BasedFrame.form_eq
#check Quadrisecants.Family.Patch.Moving.projective
#check Quadrisecants.Family.Patch.Moving.images
#check Quadrisecants.Family.Patch.Moving.endpoint
#check Quadrisecants.Family.Patch.Moving.interior_image
#check Quadrisecants.TailEvaluation.side
#check Quadrisecants.TailEvaluation.endpoint_difference
#check Quadrisecants.TailEvaluation.normalize_apply
#check Quadrisecants.TailEvaluation.normalize_locallyConstant
#check Quadrisecants.TailEvaluation.normalize_eq_iff
#check Quadrisecants.TailEvaluation.normalize_fixed
#check Quadrisecants.TailEvaluation.test_left
#check Quadrisecants.TailEvaluation.test_right
#check Quadrisecants.TailEvaluation.normalize_of_vanish
#check Quadrisecants.TailEvaluation.vanish_iff
#check Quadrisecants.TailEvaluation.endpoint_iff
#check Quadrisecants.TailEvaluation.injective_normalize
#check Quadrisecants.TailEvaluation.rank_le_one
#check Quadrisecants.TailEvaluation.endpoint_rank_zero
#check Quadrisecants.TailEvaluation.all_tests
#check Quadrisecants.TailEvaluation.rank_interior
#check Quadrisecants.TailEvaluation.rank_endpoint
#check Quadrisecants.Trace.BasedFrame.lift_universal
#check Quadrisecants.Trace.BasedFrame.projective
#check Quadrisecants.Trace.BasedFrame.projective_of_cuts

#print axioms Quadrisecants.Trace.System.transport_refl
#print axioms Quadrisecants.Trace.System.transport_trans
#print axioms Quadrisecants.Trace.System.transport_chart
#print axioms Quadrisecants.Trace.chart_induction_on
#print axioms Quadrisecants.Trace.chart_induction
#print axioms Quadrisecants.Trace.System.affine
#print axioms Quadrisecants.Trace.System.transport_affine
#print axioms Quadrisecants.Trace.System.transport_project
#print axioms Quadrisecants.Trace.System.transport_origin
#print axioms Quadrisecants.AffinePeriod.Transport.shift_id
#print axioms Quadrisecants.AffinePeriod.Transport.shift_inv
#print axioms Quadrisecants.AffinePeriod.Transport.shift_eqToHom
#print axioms Quadrisecants.AffinePeriod.base_eq
#print axioms Quadrisecants.AffinePeriod.base_base
#print axioms Quadrisecants.AffinePeriod.Transport.shift_spoke_base
#print axioms Quadrisecants.AffinePeriod.back_loop
#print axioms Quadrisecants.AffinePeriod.back_comp
#print axioms Quadrisecants.AffinePeriod.Period.extend_loop
#print axioms Quadrisecants.AffinePeriod.Transport.close
#print axioms Quadrisecants.AffinePeriod.Lift.natural
#print axioms Quadrisecants.AffinePeriod.Lift.projects_loop
#print axioms Quadrisecants.AffinePeriod.Period.lift_loop
#print axioms Quadrisecants.AffinePeriod.Period.lift_origin
#print axioms Quadrisecants.AffinePeriod.Lift.Iso.natural
#print axioms Quadrisecants.AffinePeriod.Lift.Iso.projects
#print axioms Quadrisecants.AffinePeriod.Lift.compare_base
#print axioms Quadrisecants.AffinePeriod.Lift.Iso.unique
#print axioms Quadrisecants.AffinePeriod.Lift.iso_of_same
#print axioms Quadrisecants.AffinePeriod.Lift.iso_iff
#print axioms Quadrisecants.AffinePeriod.Deck.shift_loop
#print axioms Quadrisecants.AffinePeriod.Deck.pull_loop
#print axioms Quadrisecants.AffinePeriod.Deck.pull_iso
#print axioms Quadrisecants.AffinePeriod.Deck.comparison_iff
#print axioms Quadrisecants.AffinePeriod.from_splitting
#print axioms Quadrisecants.AffinePeriod.from_overlap
#print axioms Quadrisecants.Trace.BasedFrame.exists_frame
#print axioms Quadrisecants.Trace.BasedFrame.word_trans
#print axioms Quadrisecants.Trace.BasedFrame.word_chart
#print axioms Quadrisecants.Trace.BasedFrame.word_loop
#print axioms Quadrisecants.Trace.BasedFrame.change_self
#print axioms Quadrisecants.Trace.BasedFrame.change_mul
#print axioms Quadrisecants.Trace.BasedFrame.change_along
#print axioms Quadrisecants.Trace.BasedFrame.locally
#print axioms Quadrisecants.CutLabels.detects_image
#print axioms Quadrisecants.CutLabels.DetectsCharacters.retract_bot
#print axioms Quadrisecants.CutLabels.splitsAway_of_factors
#print axioms Quadrisecants.CutLabels.DetectsCharacters.collapse
#print axioms Quadrisecants.CutLabels.mem_labels_of_zero
#print axioms Quadrisecants.CutLabels.zeroGroup_spec
#print axioms Quadrisecants.CutLabels.ZeroStabilizer.surface
#print axioms Quadrisecants.CutLabels.ZeroStabilizer.labels
#print axioms Quadrisecants.CutLabels.finite_cut
#print axioms Quadrisecants.CutLabels.eval_action
#print axioms Quadrisecants.CutLabels.constant_on_fibers
#print axioms Quadrisecants.CutLabels.factor
#print axioms Quadrisecants.CutLabels.descend_cut
#print axioms Quadrisecants.CutLabels.finite_image
#print axioms Quadrisecants.CutLabels.finite_of_descent
#print axioms Quadrisecants.CutLabels.D_crossed
#print axioms Quadrisecants.CutLabels.D_generator
#print axioms Quadrisecants.CutLabels.vanish_closure
#print axioms Quadrisecants.CutLabels.D_closure
#print axioms Quadrisecants.CutLabels.subgroup_fg
#print axioms Quadrisecants.CutLabels.image_mem
#print axioms Quadrisecants.CutLabels.edge_zero
#print axioms Quadrisecants.CutLabels.boundary_single
#print axioms Quadrisecants.CutLabels.boundary_delete
#print axioms Quadrisecants.CutLabels.D_boundary
#print axioms Quadrisecants.CutLabels.translate_single
#print axioms Quadrisecants.CutLabels.translate_apply
#print axioms Quadrisecants.CutLabels.translate_projection
#print axioms Quadrisecants.CutLabels.mass_single
#print axioms Quadrisecants.CutLabels.mass_projection
#print axioms Quadrisecants.CutLabels.augmentation_boundary
#print axioms Quadrisecants.CutLabels.mass_vertex
#print axioms Quadrisecants.CutLabels.vertex_support
#print axioms Quadrisecants.CutLabels.vertex_equivariant
#print axioms Quadrisecants.CutLabels.stabilizes_support
#print axioms Quadrisecants.CutLabels.finite_index
#print axioms Quadrisecants.CutLabels.fg_image
#print axioms Quadrisecants.CutLabels.fg_extension
#print axioms Quadrisecants.CutLabels.retract_fg
#print axioms Quadrisecants.CutLabels.vertex_finite_index
#print axioms Quadrisecants.CutLabels.vertex_fg
#print axioms Quadrisecants.CutLabels.trim_coeff
#print axioms Quadrisecants.CutLabels.trim_one
#print axioms Quadrisecants.CutLabels.trim_left
#print axioms Quadrisecants.CutLabels.trim_right
#print axioms Quadrisecants.CutLabels.trim_inclusion
#print axioms Quadrisecants.CutLabels.restrict_apply
#print axioms Quadrisecants.CutLabels.restrict_single
#print axioms Quadrisecants.CutLabels.restrict_smul
#print axioms Quadrisecants.CutLabels.incl_apply
#print axioms Quadrisecants.CutLabels.restrict_incl
#print axioms Quadrisecants.CutLabels.incl_injective
#print axioms Quadrisecants.CutLabels.incl_smul
#print axioms Quadrisecants.CutLabels.restrict_relation
#print axioms Quadrisecants.CutLabels.restrict_relations
#print axioms Quadrisecants.CutLabels.zH_crossed
#print axioms Quadrisecants.CutLabels.zH_mkQ
#print axioms Quadrisecants.CutLabels.restrict_lift
#print axioms Quadrisecants.CutLabels.range_vertex_fg
#print axioms Quadrisecants.Trace.BasedFrame.images
#print axioms Quadrisecants.Trace.BasedFrame.system
#print axioms Quadrisecants.Trace.BasedFrame.transport_word
#print axioms Quadrisecants.Trace.BasedFrame.transport_loop
#print axioms Quadrisecants.Trace.BasedFrame.of_descent
#print axioms Quadrisecants.Trace.BasedFrame.descent_of_cuts
#print axioms Quadrisecants.Trace.BasedFrame.crossed_lift
#print axioms Quadrisecants.Trace.BasedFrame.linear_system
#print axioms Quadrisecants.Trace.BasedFrame.linear_loop
#print axioms Quadrisecants.Trace.BasedFrame.affine_one
#print axioms Quadrisecants.Trace.BasedFrame.affine_mul
#print axioms Quadrisecants.Trace.BasedFrame.offset_system
#print axioms Quadrisecants.Trace.BasedFrame.offset_loop
#print axioms Quadrisecants.Trace.loopImage_iff
#print axioms Quadrisecants.Trace.loopImage_mono
#print axioms Quadrisecants.Projective.linearAction_apply
#print axioms Quadrisecants.Projective.rationalMap_apply
#print axioms Quadrisecants.Projective.one_section
#print axioms Quadrisecants.Projective.one_lift
#print axioms Quadrisecants.Projective.one_lift_iff
#print axioms Quadrisecants.Trace.BasedFrame.lift_scalar
#print axioms Quadrisecants.Trace.BasedFrame.form_eq
#print axioms Quadrisecants.Family.Patch.Moving.projective
#print axioms Quadrisecants.Family.Patch.Moving.images
#print axioms Quadrisecants.Family.Patch.Moving.endpoint
#print axioms Quadrisecants.Family.Patch.Moving.interior_image
#print axioms Quadrisecants.TailEvaluation.side
#print axioms Quadrisecants.TailEvaluation.endpoint_difference
#print axioms Quadrisecants.TailEvaluation.normalize_apply
#print axioms Quadrisecants.TailEvaluation.normalize_locallyConstant
#print axioms Quadrisecants.TailEvaluation.normalize_eq_iff
#print axioms Quadrisecants.TailEvaluation.normalize_fixed
#print axioms Quadrisecants.TailEvaluation.test_left
#print axioms Quadrisecants.TailEvaluation.test_right
#print axioms Quadrisecants.TailEvaluation.normalize_of_vanish
#print axioms Quadrisecants.TailEvaluation.vanish_iff
#print axioms Quadrisecants.TailEvaluation.endpoint_iff
#print axioms Quadrisecants.TailEvaluation.injective_normalize
#print axioms Quadrisecants.TailEvaluation.rank_le_one
#print axioms Quadrisecants.TailEvaluation.endpoint_rank_zero
#print axioms Quadrisecants.TailEvaluation.all_tests
#print axioms Quadrisecants.TailEvaluation.rank_interior
#print axioms Quadrisecants.TailEvaluation.rank_endpoint
#print axioms Quadrisecants.Trace.BasedFrame.lift_universal
#print axioms Quadrisecants.Trace.BasedFrame.projective
#print axioms Quadrisecants.Trace.BasedFrame.projective_of_cuts
#check Quadrisecants.CutLabels.test_of_gluing
#check Quadrisecants.Family.Patch.Moving.finite_range
#print axioms Quadrisecants.CutLabels.test_of_gluing
#print axioms Quadrisecants.Family.Patch.Moving.finite_range

-- Constructing the atlases, moving the tails and killing null-homologous loops

#check Quadrisecants.Family.ParamArc.closed
#check Quadrisecants.Family.ParamArc.interval_sub
#check Quadrisecants.Family.ParamArc.tail_closed
#check Quadrisecants.Family.ParamArc.tail_sub
#check Quadrisecants.Family.ParamArc.missing
#check Quadrisecants.Family.ParamArc.outward
#check Quadrisecants.Family.ParamArc.gap
#check Quadrisecants.CutLabels.agree_of_isPushout
#check Quadrisecants.CutLabels.glue_homs_of_isPushout
#check Quadrisecants.CutLabels.glues_of_isPushout
#check Quadrisecants.CutLabels.gluesCharacters_of_isPushout
#check Quadrisecants.CutLabels.trivial_of_abelianization
#check Quadrisecants.CutLabels.abelianization_surjective_of_isPushout
#check Quadrisecants.CutLabels.cut_generators
#check Quadrisecants.CutLabels.fg_cut_image
#check Quadrisecants.CutLabels.isPushout_of_cut_equiv
#check Quadrisecants.Family.Patch.Moving.finite_range_of_pushouts
#check Quadrisecants.TailEvaluation.unit_height_of_step
#check Quadrisecants.TailEvaluation.unit_height
#check Quadrisecants.TailEvaluation.unit_height_of_abelianization
#check Quadrisecants.Family.Patch.Moving.endpoint_contraction
#check Quadrisecants.Family.Patch.Moving.interior_contraction
#check Quadrisecants.Trace.kills_of_trivial
#check Quadrisecants.Trace.kills_of_height
#check Quadrisecants.AffinePeriod.Charts.lifted_project
#check Quadrisecants.AffinePeriod.Charts.lifted_along
#check Quadrisecants.AffinePeriod.Charts.disp_spec
#check Quadrisecants.AffinePeriod.Charts.projects
#check Quadrisecants.AffinePeriod.Charts.cocycle
#check Quadrisecants.AffinePeriod.Charts.disp_along
#check Quadrisecants.AffinePeriod.Charts.parallel
#check Quadrisecants.AffinePeriod.Charts.source
#check Quadrisecants.AffinePeriod.Sheets.swap_comp
#check Quadrisecants.AffinePeriod.Sheets.change_comp
#check Quadrisecants.AffinePeriod.Sheets.change_add
#check Quadrisecants.AffinePeriod.Sheets.point_eq
#check Quadrisecants.AffinePeriod.Sheets.forward_project
#check Quadrisecants.AffinePeriod.Sheets.change_project
#check Quadrisecants.AffinePeriod.Sheets.forward_natural
#check Quadrisecants.AffinePeriod.Sheets.change_natural
#check Quadrisecants.Trace.BasedFrame.presentation_kernel
#check Quadrisecants.Family.Patch.Moving.projective_of_source
#check Quadrisecants.Family.Patch.Moving.projective_of_comparisons
#check Quadrisecants.Trace.BasedFrame.presentation_of_source
#check Quadrisecants.Trace.BasedFrame.presentation_of_comparisons
#check Quadrisecants.Trace.BasedFrame.presentation_of_solution
#check Quadrisecants.Trace.BasedFrame.scalar_of_slides
#check Quadrisecants.Family.Patch.Moving.images_of_slides
#check Quadrisecants.Trace.BasedFrame.slideWord_trans
#check Quadrisecants.Trace.BasedFrame.slide_origin
#check Quadrisecants.Trace.BasedFrame.scalar_origin
#check Quadrisecants.Trace.BasedFrame.linear_origin
#check Quadrisecants.Trace.BasedFrame.loop_of_null
#check Quadrisecants.Trace.BasedFrame.slideWord_map_eq_one
#check Quadrisecants.Family.Patch.unitLevel_zero
#check Quadrisecants.Family.Patch.unitLevel_one
#check Quadrisecants.Family.Patch.unitLevel_mem
#check Quadrisecants.Family.Patch.unitLevel_injective
#check Quadrisecants.Family.Patch.units_spec
#check Quadrisecants.Family.Patch.box_maps
#check Quadrisecants.Family.Patch.box_caps
#check Quadrisecants.Family.Patch.box_one
#check Quadrisecants.Family.Patch.box_monotone
#check Quadrisecants.Family.Patch.continuous_restriction
#check Quadrisecants.Family.Patch.after_inclusion
#check Quadrisecants.Family.Patch.Cut.subset
#check Quadrisecants.Family.Patch.Cut.opposite
#check Quadrisecants.Family.Patch.common_open
#check Quadrisecants.Trace.BasedFrame.Extends.vanish
#check Quadrisecants.Trace.BasedFrame.source_of_slides
#check Quadrisecants.Trace.Source.value_shift
#check Quadrisecants.Trace.Source.value_chart
#check Quadrisecants.Trace.Source.value_parallel
#check Quadrisecants.Trace.Source.trivial
#check Quadrisecants.Trace.Source.atlas
#check Quadrisecants.Trace.Source.disp_chart
#check Quadrisecants.Trace.Source.disp_project
#check Quadrisecants.Trace.Source.disp_chain
#check Quadrisecants.Trace.Source.disp_parallel
#check Quadrisecants.Trace.Source.maps
#check Quadrisecants.Trace.Source.chain
#check Quadrisecants.Trace.Source.project
#check Quadrisecants.Trace.Source.same
#check Quadrisecants.Trace.Source.diagonal
#check Quadrisecants.Trace.Source.pick_mem
#check Quadrisecants.Trace.Source.Point.here
#check Quadrisecants.Trace.Source.Point.coord_base
#check Quadrisecants.Trace.Source.Point.eq_of_coord
#check Quadrisecants.Trace.Source.coord_put
#check Quadrisecants.Trace.Source.coord_put_self
#check Quadrisecants.Trace.Source.mem_put
#check Quadrisecants.Trace.Source.put_base
#check Quadrisecants.Trace.Source.parallel_near
#check Quadrisecants.Trace.Source.point_open
#check Quadrisecants.Trace.Source.open_put
#check Quadrisecants.Trace.Source.cont_x
#check Quadrisecants.Trace.Source.open_x
#check Quadrisecants.Trace.Source.local_x
#check Quadrisecants.Trace.Source.Point.continuous_shift
#check Quadrisecants.Trace.Source.homogeneous_x
#check Quadrisecants.Trace.Source.fixed_near
#check Quadrisecants.Trace.BasedFrame.tail_source
#check Quadrisecants.Family.Patch.Faces.inward
#check Quadrisecants.Family.Patch.Faces.order
#check Quadrisecants.Family.Patch.Faces.cap
#check Quadrisecants.Family.Patch.Faces.failed
#check Quadrisecants.Family.Patch.Faces.cut_J
#check Quadrisecants.Family.Patch.Faces.cut_out
#check Quadrisecants.Family.Patch.Faces.cut_in
#check Quadrisecants.Family.Patch.Faces.cut
#check Quadrisecants.Family.Patch.Moving.images_of_tails
#check Quadrisecants.Family.Patch.Moving.endpoint_of_tails
#check Quadrisecants.Family.Patch.Moving.interior_of_tails
#check Quadrisecants.TailEvaluation.character_of_naturality
#check Quadrisecants.TailEvaluation.differenceCharacter
#check Quadrisecants.Family.Patch.Faces.initial
#check Quadrisecants.Family.Patch.Faces.restricts
#check Quadrisecants.Family.Patch.Faces.finalPoint
#check Quadrisecants.Family.Patch.Faces.zero_mem
#check Quadrisecants.Family.Patch.Faces.common
#check Quadrisecants.Family.Patch.Faces.tailCut
#check Quadrisecants.Family.Patch.Faces.box_sub
#check Quadrisecants.Family.Patch.Faces.extends_period

#print axioms Quadrisecants.Family.ParamArc.closed
#print axioms Quadrisecants.Family.ParamArc.interval_sub
#print axioms Quadrisecants.Family.ParamArc.tail_closed
#print axioms Quadrisecants.Family.ParamArc.tail_sub
#print axioms Quadrisecants.Family.ParamArc.missing
#print axioms Quadrisecants.Family.ParamArc.outward
#print axioms Quadrisecants.Family.ParamArc.gap
#print axioms Quadrisecants.CutLabels.agree_of_isPushout
#print axioms Quadrisecants.CutLabels.glue_homs_of_isPushout
#print axioms Quadrisecants.CutLabels.glues_of_isPushout
#print axioms Quadrisecants.CutLabels.gluesCharacters_of_isPushout
#print axioms Quadrisecants.CutLabels.trivial_of_abelianization
#print axioms Quadrisecants.CutLabels.abelianization_surjective_of_isPushout
#print axioms Quadrisecants.CutLabels.cut_generators
#print axioms Quadrisecants.CutLabels.fg_cut_image
#print axioms Quadrisecants.CutLabels.isPushout_of_cut_equiv
#print axioms Quadrisecants.Family.Patch.Moving.finite_range_of_pushouts
#print axioms Quadrisecants.TailEvaluation.unit_height_of_step
#print axioms Quadrisecants.TailEvaluation.unit_height
#print axioms Quadrisecants.TailEvaluation.unit_height_of_abelianization
#print axioms Quadrisecants.Family.Patch.Moving.endpoint_contraction
#print axioms Quadrisecants.Family.Patch.Moving.interior_contraction
#print axioms Quadrisecants.Trace.kills_of_trivial
#print axioms Quadrisecants.Trace.kills_of_height
#print axioms Quadrisecants.AffinePeriod.Charts.lifted_project
#print axioms Quadrisecants.AffinePeriod.Charts.lifted_along
#print axioms Quadrisecants.AffinePeriod.Charts.disp_spec
#print axioms Quadrisecants.AffinePeriod.Charts.projects
#print axioms Quadrisecants.AffinePeriod.Charts.cocycle
#print axioms Quadrisecants.AffinePeriod.Charts.disp_along
#print axioms Quadrisecants.AffinePeriod.Charts.parallel
#print axioms Quadrisecants.AffinePeriod.Charts.source
#print axioms Quadrisecants.AffinePeriod.Sheets.swap_comp
#print axioms Quadrisecants.AffinePeriod.Sheets.change_comp
#print axioms Quadrisecants.AffinePeriod.Sheets.change_add
#print axioms Quadrisecants.AffinePeriod.Sheets.point_eq
#print axioms Quadrisecants.AffinePeriod.Sheets.forward_project
#print axioms Quadrisecants.AffinePeriod.Sheets.change_project
#print axioms Quadrisecants.AffinePeriod.Sheets.forward_natural
#print axioms Quadrisecants.AffinePeriod.Sheets.change_natural
#print axioms Quadrisecants.Trace.BasedFrame.presentation_kernel
#print axioms Quadrisecants.Family.Patch.Moving.projective_of_source
#print axioms Quadrisecants.Family.Patch.Moving.projective_of_comparisons
#print axioms Quadrisecants.Trace.BasedFrame.presentation_of_source
#print axioms Quadrisecants.Trace.BasedFrame.presentation_of_comparisons
#print axioms Quadrisecants.Trace.BasedFrame.presentation_of_solution
#print axioms Quadrisecants.Trace.BasedFrame.scalar_of_slides
#print axioms Quadrisecants.Family.Patch.Moving.images_of_slides
#print axioms Quadrisecants.Trace.BasedFrame.slideWord_trans
#print axioms Quadrisecants.Trace.BasedFrame.slide_origin
#print axioms Quadrisecants.Trace.BasedFrame.scalar_origin
#print axioms Quadrisecants.Trace.BasedFrame.linear_origin
#print axioms Quadrisecants.Trace.BasedFrame.loop_of_null
#print axioms Quadrisecants.Trace.BasedFrame.slideWord_map_eq_one
#print axioms Quadrisecants.Family.Patch.unitLevel_zero
#print axioms Quadrisecants.Family.Patch.unitLevel_one
#print axioms Quadrisecants.Family.Patch.unitLevel_mem
#print axioms Quadrisecants.Family.Patch.unitLevel_injective
#print axioms Quadrisecants.Family.Patch.units_spec
#print axioms Quadrisecants.Family.Patch.box_maps
#print axioms Quadrisecants.Family.Patch.box_caps
#print axioms Quadrisecants.Family.Patch.box_one
#print axioms Quadrisecants.Family.Patch.box_monotone
#print axioms Quadrisecants.Family.Patch.continuous_restriction
#print axioms Quadrisecants.Family.Patch.after_inclusion
#print axioms Quadrisecants.Family.Patch.Cut.subset
#print axioms Quadrisecants.Family.Patch.Cut.opposite
#print axioms Quadrisecants.Family.Patch.common_open
#print axioms Quadrisecants.Trace.BasedFrame.Extends.vanish
#print axioms Quadrisecants.Trace.BasedFrame.source_of_slides
#print axioms Quadrisecants.Trace.Source.value_shift
#print axioms Quadrisecants.Trace.Source.value_chart
#print axioms Quadrisecants.Trace.Source.value_parallel
#print axioms Quadrisecants.Trace.Source.trivial
#print axioms Quadrisecants.Trace.Source.atlas
#print axioms Quadrisecants.Trace.Source.disp_chart
#print axioms Quadrisecants.Trace.Source.disp_project
#print axioms Quadrisecants.Trace.Source.disp_chain
#print axioms Quadrisecants.Trace.Source.disp_parallel
#print axioms Quadrisecants.Trace.Source.maps
#print axioms Quadrisecants.Trace.Source.chain
#print axioms Quadrisecants.Trace.Source.project
#print axioms Quadrisecants.Trace.Source.same
#print axioms Quadrisecants.Trace.Source.diagonal
#print axioms Quadrisecants.Trace.Source.pick_mem
#print axioms Quadrisecants.Trace.Source.Point.here
#print axioms Quadrisecants.Trace.Source.Point.coord_base
#print axioms Quadrisecants.Trace.Source.Point.eq_of_coord
#print axioms Quadrisecants.Trace.Source.coord_put
#print axioms Quadrisecants.Trace.Source.coord_put_self
#print axioms Quadrisecants.Trace.Source.mem_put
#print axioms Quadrisecants.Trace.Source.put_base
#print axioms Quadrisecants.Trace.Source.parallel_near
#print axioms Quadrisecants.Trace.Source.point_open
#print axioms Quadrisecants.Trace.Source.open_put
#print axioms Quadrisecants.Trace.Source.cont_x
#print axioms Quadrisecants.Trace.Source.open_x
#print axioms Quadrisecants.Trace.Source.local_x
#print axioms Quadrisecants.Trace.Source.Point.continuous_shift
#print axioms Quadrisecants.Trace.Source.homogeneous_x
#print axioms Quadrisecants.Trace.Source.fixed_near
#print axioms Quadrisecants.Trace.BasedFrame.tail_source
#print axioms Quadrisecants.Family.Patch.Faces.inward
#print axioms Quadrisecants.Family.Patch.Faces.order
#print axioms Quadrisecants.Family.Patch.Faces.cap
#print axioms Quadrisecants.Family.Patch.Faces.failed
#print axioms Quadrisecants.Family.Patch.Faces.cut_J
#print axioms Quadrisecants.Family.Patch.Faces.cut_out
#print axioms Quadrisecants.Family.Patch.Faces.cut_in
#print axioms Quadrisecants.Family.Patch.Faces.cut
#print axioms Quadrisecants.Family.Patch.Moving.images_of_tails
#print axioms Quadrisecants.Family.Patch.Moving.endpoint_of_tails
#print axioms Quadrisecants.Family.Patch.Moving.interior_of_tails
#print axioms Quadrisecants.TailEvaluation.character_of_naturality
#print axioms Quadrisecants.TailEvaluation.differenceCharacter
#print axioms Quadrisecants.Family.Patch.Faces.initial
#print axioms Quadrisecants.Family.Patch.Faces.restricts
#print axioms Quadrisecants.Family.Patch.Faces.finalPoint
#print axioms Quadrisecants.Family.Patch.Faces.zero_mem
#print axioms Quadrisecants.Family.Patch.Faces.common
#print axioms Quadrisecants.Family.Patch.Faces.tailCut
#print axioms Quadrisecants.Family.Patch.Faces.box_sub
#print axioms Quadrisecants.Family.Patch.Faces.extends_period

-- Convex secant boxes, van Kampen, kernel periods and the flat interval reduction

#check Quadrisecants.Trace.fundamental_comp
#check Quadrisecants.Trace.AbelianImage.pre
#check Quadrisecants.Trace.AbelianImage.post
#check Quadrisecants.Trace.abelian_of_kills
#check Quadrisecants.Trace.AbelianIn.mono
#check Quadrisecants.Trace.abelian_of_relative
#check Quadrisecants.Family.ArcDuality.acyclic
#check Quadrisecants.Family.ParamArc.frontier_connected
#check Quadrisecants.Family.BoxBoundary.outside_connected
#check Quadrisecants.Family.BoxBoundary.continuous_width
#check Quadrisecants.Family.BoxBoundary.width_pos
#check Quadrisecants.Family.BoxBoundary.continuous_project
#check Quadrisecants.Family.BoxBoundary.open_outer
#check Quadrisecants.Family.BoxBoundary.cover_outer
#check Quadrisecants.Family.BoxBoundary.gauge_project
#check Quadrisecants.Family.BoxBoundary.inward_free
#check Quadrisecants.Family.BoxBoundary.inward_data
#check Quadrisecants.Family.BoxBoundary.depth_data
#check Quadrisecants.Family.BoxBoundary.overlap_connected
#check Quadrisecants.Family.ParamArc.exterior_cover
#check Quadrisecants.Family.LocalBox.inner_sub
#check Quadrisecants.Family.LocalBox.inclusion
#check Quadrisecants.Family.LocalBox.kills
#check Quadrisecants.Family.LocalBox.abelian
#check Quadrisecants.Family.ArcDuality.rational
#check Quadrisecants.Family.LocalBox.abelian_of_duality
#check Quadrisecants.Family.LocalBox.height
#check Quadrisecants.Family.ParamArc.exterior_restrict
#check Quadrisecants.Family.IntegralEvaluations.unit
#check Quadrisecants.Family.LocalBox.whole_sub
#check Quadrisecants.Family.LocalBox.restricts
#check Quadrisecants.Projective.rational_multiple
#check Quadrisecants.Projective.rationalization
#check Quadrisecants.Wild.uncenter
#check Quadrisecants.Wild.local_of_centered
#check Quadrisecants.Wild.uniform_of_local
#check Quadrisecants.Family.ParamArc.zero_mem
#check Quadrisecants.Family.ParamArc.symmetric
#check Quadrisecants.Family.ParamArc.window
#check Quadrisecants.Family.ParamArc.wild_centered
#check Quadrisecants.Family.ParamArc.parameter
#check Quadrisecants.Family.ParamArc.interval_in_image
#check Quadrisecants.Family.ParamArc.subarc_germ
#check Quadrisecants.Family.ParamArc.flat_of_interval
#check Quadrisecants.Family.ParamArc.flat_of_remote
#check Quadrisecants.ConeContact.radial_graph
#check Quadrisecants.ConeContact.sphere_chord
#check Quadrisecants.ConeContact.flat_spherical
#check Quadrisecants.ConeContact.flat_of_direction
#check Quadrisecants.Family.Patch.contracting_cover
#check Quadrisecants.LiftedPaths.loop_kernel
#check Quadrisecants.LiftedPaths.KernelPeriods.lifted
#check Quadrisecants.LiftedPaths.LiftedPeriods.lift_loop
#check Quadrisecants.LiftedPaths.LiftedPeriods.comparisons
#check Quadrisecants.Family.Patch.Moving.projective_of_open_kernel
#check Quadrisecants.Family.Patch.Moving.images_of_open_kernel
#check Quadrisecants.Family.Patch.Moving.projective_of_lift
#check Quadrisecants.Family.Patch.Moving.projective_of_kernel
#check Quadrisecants.Family.Patch.Moving.principal_of_lift
#check Quadrisecants.Family.Patch.presentation_of_kernel
#check Quadrisecants.Family.Patch.faces_compact
#check Quadrisecants.Family.Patch.faces_of_height
#check Quadrisecants.ConeFaces.perturb_apply
#check Quadrisecants.ConeFaces.perturb_injective
#check Quadrisecants.ConeFaces.heights
#check Quadrisecants.Family.Window.point_core
#check Quadrisecants.Family.Window.patch_positive
#check Quadrisecants.Family.Window.patch_caps
#check Quadrisecants.Trace.BasedFrame.open_cover
#check Quadrisecants.Family.path_connected_sdiff
#check Quadrisecants.Family.ParamArc.path_connected
#check Quadrisecants.Family.Window.core_injective
#check Quadrisecants.Family.Window.core_convex
#check Quadrisecants.Family.Window.remote_of_nontrivial
#check Quadrisecants.Family.sphere_missing
#check Quadrisecants.Family.sphere_avoid
#check Quadrisecants.Wild.germ_of_subarc
#check Quadrisecants.Wild.uniform_of_wild_interval
#check Quadrisecants.Wild.exists_flat
#check Quadrisecants.Wild.flat_in_every_interval
#check Quadrisecants.LiftedPaths.comp_path
#check Quadrisecants.LiftedPaths.endpoint
#check Quadrisecants.LiftedPaths.ext
#check Quadrisecants.LiftedPaths.deck_path
#check Quadrisecants.LiftedPaths.cast_path
#check Quadrisecants.LiftedPaths.Routes.chart_cover
#check Quadrisecants.LiftedPaths.Routes.leg_word
#check Quadrisecants.LiftedPaths.Routes.chart_open
#check Quadrisecants.LiftedPaths.Routes.leg_along
#check Quadrisecants.LiftedPaths.Routes.coordinate
#check Quadrisecants.LiftedPaths.Routes.sheet_linear
#check Quadrisecants.LiftedPaths.Routes.sheet_target
#check Quadrisecants.LiftedPaths.Routes.chart_linear
#check Quadrisecants.LiftedPaths.Routes.chart_origin
#check Quadrisecants.LiftedPaths.Routes.charts
#check Quadrisecants.LiftedPaths.route_of_loops
#check Quadrisecants.LiftedPaths.routes_of_contractions
#check Quadrisecants.LiftedPaths.Routes.label_along
#check Quadrisecants.LiftedPaths.Routes.label_point
#check Quadrisecants.LiftedPaths.compat
#check Quadrisecants.LiftedSplit.rho_one
#check Quadrisecants.LiftedSplit.d_conj
#check Quadrisecants.LiftedSplit.overlap
#check Quadrisecants.LiftedSplit.kernel_periods
#check Quadrisecants.LiftedSplit.of_pushout
#check Quadrisecants.LiftedSplit.glue_crossed
#check Quadrisecants.LiftedSplit.potential_single
#check Quadrisecants.LiftedSplit.potential_diff
#check Quadrisecants.LiftedSplit.potential_boundary
#check Quadrisecants.LiftedSplit.boundary_outside
#check Quadrisecants.LiftedSplit.exact_iff
#check Quadrisecants.LiftedSplit.cycles_surjective
#check Quadrisecants.LiftedSplit.lift_cycles
#check Quadrisecants.LiftedSplit.Extension.ext
#check Quadrisecants.LiftedSplit.free_lift
#check Quadrisecants.LiftedSplit.signed_d
#check Quadrisecants.LiftedSplit.boundary_signed
#check Quadrisecants.LiftedSplit.injective
#check Quadrisecants.LiftedSplit.kernel_preimage
#check Quadrisecants.Family.ParamArc.local_box
#check Quadrisecants.Family.local_boxes
#check Quadrisecants.Family.ParamArc.avoid_ends
#check Quadrisecants.Family.ParamArc.orient
#check Quadrisecants.Family.ParamArc.sub_wild
#check Quadrisecants.ConeContact.flat_of_plane
#check Quadrisecants.Family.ParamArc.no_plane_interval
#check Quadrisecants.Family.ParamArc.totallyDisconnected_planes
#check Quadrisecants.Family.ParamArc.frontier_nonempty
#check Quadrisecants.Family.LocalBox.contacts_image
#check Quadrisecants.Family.LocalBox.frontier_nonempty
#check Quadrisecants.Family.LocalBox.contacts_nonempty
#check Quadrisecants.Family.LocalBox.contacts_compact
#check Quadrisecants.Family.LocalBox.frontier_compact
#check Quadrisecants.Family.LocalBox.continuous_contact
#check Quadrisecants.Family.LocalBox.stage_nonempty
#check Quadrisecants.Family.LocalBox.contacts_totallyDisconnected
#check Quadrisecants.Family.LocalBox.frontier_totallyDisconnected
#check Quadrisecants.Family.LocalBox.partitions_separate
#check Quadrisecants.Family.LocalBox.partitions_small
#check Quadrisecants.Family.LocalBox.ambient_limit
#check Quadrisecants.Family.ParamArc.contacts
#check Quadrisecants.Family.Patch.Faces.open_box
#check Quadrisecants.Family.Patch.Faces.frontier_face
#check Quadrisecants.Family.Patch.Faces.frontier_parameters
#check Quadrisecants.Family.Patch.Faces.frontier_contacts
#check Quadrisecants.Family.ContactSequence.exists_sequence
#check Quadrisecants.Family.ContactSequence.continuous_bit
#check Quadrisecants.Family.ContactSequence.proj_continuous
#check Quadrisecants.Family.ContactSequence.proj_surjective
#check Quadrisecants.Family.ContactSequence.finite
#check Quadrisecants.Family.ContactSequence.fiber
#check Quadrisecants.Family.ContactSequence.earlier
#check Quadrisecants.Family.ContactSequence.resolves
#check Quadrisecants.Family.ContactSequence.drop_proj
#check Quadrisecants.Family.ContactSequence.onto
#check Quadrisecants.Family.ContactSequence.continuous_code
#check Quadrisecants.Family.ContactSequence.surjective_code
#check Quadrisecants.Family.ContactSequence.separates
#check Quadrisecants.Family.ContactSequence.injective_code
#check Quadrisecants.Family.ContactSequence.small
#check Quadrisecants.Family.SecantBox.zero_mem
#check Quadrisecants.Family.SecantBox.sub_ball
#check Quadrisecants.Family.SecantBox.inside
#check Quadrisecants.Family.SecantBox.sub
#check Quadrisecants.Family.SecantBox.ball_sub
#check Quadrisecants.Family.ParamArc.box
#check Quadrisecants.Family.LocalBox.kernel_periods
#check Quadrisecants.Family.LocalBox.abelian_of_surface
#check Quadrisecants.Family.box_condition
#check Quadrisecants.VanKampen.existsUnique_extension
#check Quadrisecants.VanKampen.isPushout_fundamentalGroup
#check Quadrisecants.VanKampen.induced_hom
#check Quadrisecants.VanKampen.CollarCover.cut_inclusion
#check Quadrisecants.VanKampen.CollarCover.pushout
#check Quadrisecants.Family.ArcDuality.acyclic_univ
#check Quadrisecants.Family.LocalBox.local_pushout
#check Quadrisecants.Family.LocalBox.whole_pushout
#check Quadrisecants.Family.LocalBox.surface_surjective
#check Quadrisecants.Family.LocalBox.finite_range
#check Quadrisecants.VanKampen.map_conj
#check Quadrisecants.Family.BoxBoundary.PushoutAt.rebase
#check Quadrisecants.Family.BoxBoundary.intoBox_val
#check Quadrisecants.Family.BoxBoundary.intoExterior_val
#check Quadrisecants.Family.BoxBoundary.pushout
#check Quadrisecants.Family.BoxBoundary.localSub
#check Quadrisecants.Family.BoxBoundary.globalSub
#check Quadrisecants.Family.ParamArc.pushout_complement
#check Quadrisecants.Family.ParamArc.pushout_local
#check Quadrisecants.Family.ParamArc.pushout_global
#check Quadrisecants.VanKampen.CollarCover.pushout_slice
#check Quadrisecants.VanKampen.CollarCover.overlap_fg
#check Quadrisecants.VanKampen.Cut.pushout
#check Quadrisecants.VanKampen.Cut.generates
#check Quadrisecants.VanKampen.Cut.test
#check Quadrisecants.Family.Patch.Moving.finite_range_of_covers
#check Quadrisecants.VanKampen.LocalRule.value_eq
#check Quadrisecants.VanKampen.LocalRule.value_small
#check Quadrisecants.VanKampen.LocalRule.value_const
#check Quadrisecants.VanKampen.LocalRule.value_homotopic
#check Quadrisecants.VanKampen.LocalRule.value_trans
#check Quadrisecants.VanKampen.LocalRule.desc_mk
#check Quadrisecants.VanKampen.Matches.exact
#check Quadrisecants.VanKampen.LocalRule.restrict
#check Quadrisecants.VanKampen.LocalRule.restrict_right
#check Quadrisecants.VanKampen.exists_matches
#check Quadrisecants.VanKampen.extension_unique
#check Quadrisecants.VanKampen.Primitive.comp
#check Quadrisecants.VanKampen.ExactOn.change
#check Quadrisecants.VanKampen.Primitive.increment
#check Quadrisecants.VanKampen.primitive_of_cover
#check Quadrisecants.VanKampen.exists_roads
#check Quadrisecants.VanKampen.Roads.word_trans
#check Quadrisecants.VanKampen.Roads.read_path
#check Quadrisecants.VanKampen.Roads.read_loop
#check Quadrisecants.VanKampen.Roads.read_map
#check Quadrisecants.VanKampen.Roads.exact

#print axioms Quadrisecants.Trace.fundamental_comp
#print axioms Quadrisecants.Trace.AbelianImage.pre
#print axioms Quadrisecants.Trace.AbelianImage.post
#print axioms Quadrisecants.Trace.abelian_of_kills
#print axioms Quadrisecants.Trace.AbelianIn.mono
#print axioms Quadrisecants.Trace.abelian_of_relative
#print axioms Quadrisecants.Family.ArcDuality.acyclic
#print axioms Quadrisecants.Family.ParamArc.frontier_connected
#print axioms Quadrisecants.Family.BoxBoundary.outside_connected
#print axioms Quadrisecants.Family.BoxBoundary.continuous_width
#print axioms Quadrisecants.Family.BoxBoundary.width_pos
#print axioms Quadrisecants.Family.BoxBoundary.continuous_project
#print axioms Quadrisecants.Family.BoxBoundary.open_outer
#print axioms Quadrisecants.Family.BoxBoundary.cover_outer
#print axioms Quadrisecants.Family.BoxBoundary.gauge_project
#print axioms Quadrisecants.Family.BoxBoundary.inward_free
#print axioms Quadrisecants.Family.BoxBoundary.inward_data
#print axioms Quadrisecants.Family.BoxBoundary.depth_data
#print axioms Quadrisecants.Family.BoxBoundary.overlap_connected
#print axioms Quadrisecants.Family.ParamArc.exterior_cover
#print axioms Quadrisecants.Family.LocalBox.inner_sub
#print axioms Quadrisecants.Family.LocalBox.inclusion
#print axioms Quadrisecants.Family.LocalBox.kills
#print axioms Quadrisecants.Family.LocalBox.abelian
#print axioms Quadrisecants.Family.ArcDuality.rational
#print axioms Quadrisecants.Family.LocalBox.abelian_of_duality
#print axioms Quadrisecants.Family.LocalBox.height
#print axioms Quadrisecants.Family.ParamArc.exterior_restrict
#print axioms Quadrisecants.Family.IntegralEvaluations.unit
#print axioms Quadrisecants.Family.LocalBox.whole_sub
#print axioms Quadrisecants.Family.LocalBox.restricts
#print axioms Quadrisecants.Projective.rational_multiple
#print axioms Quadrisecants.Projective.rationalization
#print axioms Quadrisecants.Wild.uncenter
#print axioms Quadrisecants.Wild.local_of_centered
#print axioms Quadrisecants.Wild.uniform_of_local
#print axioms Quadrisecants.Family.ParamArc.zero_mem
#print axioms Quadrisecants.Family.ParamArc.symmetric
#print axioms Quadrisecants.Family.ParamArc.window
#print axioms Quadrisecants.Family.ParamArc.wild_centered
#print axioms Quadrisecants.Family.ParamArc.parameter
#print axioms Quadrisecants.Family.ParamArc.interval_in_image
#print axioms Quadrisecants.Family.ParamArc.subarc_germ
#print axioms Quadrisecants.Family.ParamArc.flat_of_interval
#print axioms Quadrisecants.Family.ParamArc.flat_of_remote
#print axioms Quadrisecants.ConeContact.radial_graph
#print axioms Quadrisecants.ConeContact.sphere_chord
#print axioms Quadrisecants.ConeContact.flat_spherical
#print axioms Quadrisecants.ConeContact.flat_of_direction
#print axioms Quadrisecants.Family.Patch.contracting_cover
#print axioms Quadrisecants.LiftedPaths.loop_kernel
#print axioms Quadrisecants.LiftedPaths.KernelPeriods.lifted
#print axioms Quadrisecants.LiftedPaths.LiftedPeriods.lift_loop
#print axioms Quadrisecants.LiftedPaths.LiftedPeriods.comparisons
#print axioms Quadrisecants.Family.Patch.Moving.projective_of_open_kernel
#print axioms Quadrisecants.Family.Patch.Moving.images_of_open_kernel
#print axioms Quadrisecants.Family.Patch.Moving.projective_of_lift
#print axioms Quadrisecants.Family.Patch.Moving.projective_of_kernel
#print axioms Quadrisecants.Family.Patch.Moving.principal_of_lift
#print axioms Quadrisecants.Family.Patch.presentation_of_kernel
#print axioms Quadrisecants.Family.Patch.faces_compact
#print axioms Quadrisecants.Family.Patch.faces_of_height
#print axioms Quadrisecants.ConeFaces.perturb_apply
#print axioms Quadrisecants.ConeFaces.perturb_injective
#print axioms Quadrisecants.ConeFaces.heights
#print axioms Quadrisecants.Family.Window.point_core
#print axioms Quadrisecants.Family.Window.patch_positive
#print axioms Quadrisecants.Family.Window.patch_caps
#print axioms Quadrisecants.Trace.BasedFrame.open_cover
#print axioms Quadrisecants.Family.path_connected_sdiff
#print axioms Quadrisecants.Family.ParamArc.path_connected
#print axioms Quadrisecants.Family.Window.core_injective
#print axioms Quadrisecants.Family.Window.core_convex
#print axioms Quadrisecants.Family.Window.remote_of_nontrivial
#print axioms Quadrisecants.Family.sphere_missing
#print axioms Quadrisecants.Family.sphere_avoid
#print axioms Quadrisecants.Wild.germ_of_subarc
#print axioms Quadrisecants.Wild.uniform_of_wild_interval
#print axioms Quadrisecants.Wild.exists_flat
#print axioms Quadrisecants.Wild.flat_in_every_interval
#print axioms Quadrisecants.LiftedPaths.comp_path
#print axioms Quadrisecants.LiftedPaths.endpoint
#print axioms Quadrisecants.LiftedPaths.ext
#print axioms Quadrisecants.LiftedPaths.deck_path
#print axioms Quadrisecants.LiftedPaths.cast_path
#print axioms Quadrisecants.LiftedPaths.Routes.chart_cover
#print axioms Quadrisecants.LiftedPaths.Routes.leg_word
#print axioms Quadrisecants.LiftedPaths.Routes.chart_open
#print axioms Quadrisecants.LiftedPaths.Routes.leg_along
#print axioms Quadrisecants.LiftedPaths.Routes.coordinate
#print axioms Quadrisecants.LiftedPaths.Routes.sheet_linear
#print axioms Quadrisecants.LiftedPaths.Routes.sheet_target
#print axioms Quadrisecants.LiftedPaths.Routes.chart_linear
#print axioms Quadrisecants.LiftedPaths.Routes.chart_origin
#print axioms Quadrisecants.LiftedPaths.Routes.charts
#print axioms Quadrisecants.LiftedPaths.route_of_loops
#print axioms Quadrisecants.LiftedPaths.routes_of_contractions
#print axioms Quadrisecants.LiftedPaths.Routes.label_along
#print axioms Quadrisecants.LiftedPaths.Routes.label_point
#print axioms Quadrisecants.LiftedPaths.compat
#print axioms Quadrisecants.LiftedSplit.rho_one
#print axioms Quadrisecants.LiftedSplit.d_conj
#print axioms Quadrisecants.LiftedSplit.overlap
#print axioms Quadrisecants.LiftedSplit.kernel_periods
#print axioms Quadrisecants.LiftedSplit.of_pushout
#print axioms Quadrisecants.LiftedSplit.glue_crossed
#print axioms Quadrisecants.LiftedSplit.potential_single
#print axioms Quadrisecants.LiftedSplit.potential_diff
#print axioms Quadrisecants.LiftedSplit.potential_boundary
#print axioms Quadrisecants.LiftedSplit.boundary_outside
#print axioms Quadrisecants.LiftedSplit.exact_iff
#print axioms Quadrisecants.LiftedSplit.cycles_surjective
#print axioms Quadrisecants.LiftedSplit.lift_cycles
#print axioms Quadrisecants.LiftedSplit.Extension.ext
#print axioms Quadrisecants.LiftedSplit.free_lift
#print axioms Quadrisecants.LiftedSplit.signed_d
#print axioms Quadrisecants.LiftedSplit.boundary_signed
#print axioms Quadrisecants.LiftedSplit.injective
#print axioms Quadrisecants.LiftedSplit.kernel_preimage
#print axioms Quadrisecants.Family.ParamArc.local_box
#print axioms Quadrisecants.Family.local_boxes
#print axioms Quadrisecants.Family.ParamArc.avoid_ends
#print axioms Quadrisecants.Family.ParamArc.orient
#print axioms Quadrisecants.Family.ParamArc.sub_wild
#print axioms Quadrisecants.ConeContact.flat_of_plane
#print axioms Quadrisecants.Family.ParamArc.no_plane_interval
#print axioms Quadrisecants.Family.ParamArc.totallyDisconnected_planes
#print axioms Quadrisecants.Family.ParamArc.frontier_nonempty
#print axioms Quadrisecants.Family.LocalBox.contacts_image
#print axioms Quadrisecants.Family.LocalBox.frontier_nonempty
#print axioms Quadrisecants.Family.LocalBox.contacts_nonempty
#print axioms Quadrisecants.Family.LocalBox.contacts_compact
#print axioms Quadrisecants.Family.LocalBox.frontier_compact
#print axioms Quadrisecants.Family.LocalBox.continuous_contact
#print axioms Quadrisecants.Family.LocalBox.stage_nonempty
#print axioms Quadrisecants.Family.LocalBox.contacts_totallyDisconnected
#print axioms Quadrisecants.Family.LocalBox.frontier_totallyDisconnected
#print axioms Quadrisecants.Family.LocalBox.partitions_separate
#print axioms Quadrisecants.Family.LocalBox.partitions_small
#print axioms Quadrisecants.Family.LocalBox.ambient_limit
#print axioms Quadrisecants.Family.ParamArc.contacts
#print axioms Quadrisecants.Family.Patch.Faces.open_box
#print axioms Quadrisecants.Family.Patch.Faces.frontier_face
#print axioms Quadrisecants.Family.Patch.Faces.frontier_parameters
#print axioms Quadrisecants.Family.Patch.Faces.frontier_contacts
#print axioms Quadrisecants.Family.ContactSequence.exists_sequence
#print axioms Quadrisecants.Family.ContactSequence.continuous_bit
#print axioms Quadrisecants.Family.ContactSequence.proj_continuous
#print axioms Quadrisecants.Family.ContactSequence.proj_surjective
#print axioms Quadrisecants.Family.ContactSequence.finite
#print axioms Quadrisecants.Family.ContactSequence.fiber
#print axioms Quadrisecants.Family.ContactSequence.earlier
#print axioms Quadrisecants.Family.ContactSequence.resolves
#print axioms Quadrisecants.Family.ContactSequence.drop_proj
#print axioms Quadrisecants.Family.ContactSequence.onto
#print axioms Quadrisecants.Family.ContactSequence.continuous_code
#print axioms Quadrisecants.Family.ContactSequence.surjective_code
#print axioms Quadrisecants.Family.ContactSequence.separates
#print axioms Quadrisecants.Family.ContactSequence.injective_code
#print axioms Quadrisecants.Family.ContactSequence.small
#print axioms Quadrisecants.Family.SecantBox.zero_mem
#print axioms Quadrisecants.Family.SecantBox.sub_ball
#print axioms Quadrisecants.Family.SecantBox.inside
#print axioms Quadrisecants.Family.SecantBox.sub
#print axioms Quadrisecants.Family.SecantBox.ball_sub
#print axioms Quadrisecants.Family.ParamArc.box
#print axioms Quadrisecants.Family.LocalBox.kernel_periods
#print axioms Quadrisecants.Family.LocalBox.abelian_of_surface
#print axioms Quadrisecants.Family.box_condition
#print axioms Quadrisecants.VanKampen.existsUnique_extension
#print axioms Quadrisecants.VanKampen.isPushout_fundamentalGroup
#print axioms Quadrisecants.VanKampen.induced_hom
#print axioms Quadrisecants.VanKampen.CollarCover.cut_inclusion
#print axioms Quadrisecants.VanKampen.CollarCover.pushout
#print axioms Quadrisecants.Family.ArcDuality.acyclic_univ
#print axioms Quadrisecants.Family.LocalBox.local_pushout
#print axioms Quadrisecants.Family.LocalBox.whole_pushout
#print axioms Quadrisecants.Family.LocalBox.surface_surjective
#print axioms Quadrisecants.Family.LocalBox.finite_range
#print axioms Quadrisecants.VanKampen.map_conj
#print axioms Quadrisecants.Family.BoxBoundary.PushoutAt.rebase
#print axioms Quadrisecants.Family.BoxBoundary.intoBox_val
#print axioms Quadrisecants.Family.BoxBoundary.intoExterior_val
#print axioms Quadrisecants.Family.BoxBoundary.pushout
#print axioms Quadrisecants.Family.BoxBoundary.localSub
#print axioms Quadrisecants.Family.BoxBoundary.globalSub
#print axioms Quadrisecants.Family.ParamArc.pushout_complement
#print axioms Quadrisecants.Family.ParamArc.pushout_local
#print axioms Quadrisecants.Family.ParamArc.pushout_global
#print axioms Quadrisecants.VanKampen.CollarCover.pushout_slice
#print axioms Quadrisecants.VanKampen.CollarCover.overlap_fg
#print axioms Quadrisecants.VanKampen.Cut.pushout
#print axioms Quadrisecants.VanKampen.Cut.generates
#print axioms Quadrisecants.VanKampen.Cut.test
#print axioms Quadrisecants.Family.Patch.Moving.finite_range_of_covers
#print axioms Quadrisecants.VanKampen.LocalRule.value_eq
#print axioms Quadrisecants.VanKampen.LocalRule.value_small
#print axioms Quadrisecants.VanKampen.LocalRule.value_const
#print axioms Quadrisecants.VanKampen.LocalRule.value_homotopic
#print axioms Quadrisecants.VanKampen.LocalRule.value_trans
#print axioms Quadrisecants.VanKampen.LocalRule.desc_mk
#print axioms Quadrisecants.VanKampen.Matches.exact
#print axioms Quadrisecants.VanKampen.LocalRule.restrict
#print axioms Quadrisecants.VanKampen.LocalRule.restrict_right
#print axioms Quadrisecants.VanKampen.exists_matches
#print axioms Quadrisecants.VanKampen.extension_unique
#print axioms Quadrisecants.VanKampen.Primitive.comp
#print axioms Quadrisecants.VanKampen.ExactOn.change
#print axioms Quadrisecants.VanKampen.Primitive.increment
#print axioms Quadrisecants.VanKampen.primitive_of_cover
#print axioms Quadrisecants.VanKampen.exists_roads
#print axioms Quadrisecants.VanKampen.Roads.word_trans
#print axioms Quadrisecants.VanKampen.Roads.read_path
#print axioms Quadrisecants.VanKampen.Roads.read_loop
#print axioms Quadrisecants.VanKampen.Roads.read_map
#print axioms Quadrisecants.VanKampen.Roads.exact

-- Integral arc duality, finite cubical models and a conditional quadrisecant theorem

#check Quadrisecants.Family.ExteriorClass.mk_surjective
#check Quadrisecants.Family.ExteriorClass.mk_zero
#check Quadrisecants.Family.ExteriorClass.mk_eq
#check Quadrisecants.Family.ExteriorClass.pull_mk
#check Quadrisecants.Family.ExteriorClass.pull_id
#check Quadrisecants.Family.ExteriorClass.pull_comp
#check Quadrisecants.Family.ArcDuality.abelianMap_bijective
#check Quadrisecants.Family.ArcDuality.abelianEquiv_of
#check Quadrisecants.Family.ArcDuality.abelianEquiv_natural
#check Quadrisecants.Family.ArcRegion.abelianEquiv_natural
#check Quadrisecants.Family.ExteriorClass.on_component
#check Quadrisecants.Family.ExteriorClass.separate
#check Quadrisecants.Family.ExteriorClass.pull_injective_iff
#check Quadrisecants.Family.ArcRegion.abelianMap_injective_iff
#check Quadrisecants.Family.ExteriorClass.difference_mk
#check Quadrisecants.Family.ExteriorClass.finite_of_fg
#check Quadrisecants.Family.ExteriorClass.fg_iff
#check Quadrisecants.Family.ArcRegion.abelian_fg_iff
#check Quadrisecants.Family.ArcRegion.not_fg_of_infinite_exterior_components
#check Quadrisecants.Family.ArcAvoid.Reroute.chart
#check Quadrisecants.Family.ArcAvoid.Reroute.trans
#check Quadrisecants.Family.ArcAvoid.reroute
#check Quadrisecants.Family.ArcAvoid.path_surjective
#check Quadrisecants.Family.surjective_sdiff
#check Quadrisecants.Family.ParamArc.duality
#check Quadrisecants.Family.ParamArc.acyclic
#check Quadrisecants.BoundaryGrid.Disk.inner_core
#check Quadrisecants.BoundaryGrid.Disk.core_outer
#check Quadrisecants.BoundaryGrid.Disk.inner_outer
#check Quadrisecants.BoundaryGrid.Disk.compact_outer
#check Quadrisecants.BoundaryGrid.Disk.compact_core
#check Quadrisecants.BoundaryGrid.Disk.open_inner
#check Quadrisecants.BoundaryGrid.Stage.open_region
#check Quadrisecants.BoundaryGrid.Stage.open_piece
#check Quadrisecants.BoundaryGrid.Stage.off
#check Quadrisecants.BoundaryGrid.Stage.image_piece
#check Quadrisecants.BoundaryGrid.Stage.Refines.region_mono
#check Quadrisecants.BoundaryGrid.Stage.Refines.piece_mono
#check Quadrisecants.BoundaryGrid.Disk.circle
#check Quadrisecants.BoundaryGrid.Disk.small
#check Quadrisecants.BoundaryGrid.Disk.blocks
#check Quadrisecants.BoundaryGrid.barrier
#check Quadrisecants.BoundaryGrid.plane
#check Quadrisecants.BoundaryGrid.Disk.capture
#check Quadrisecants.BoundaryGrid.Disk.annulus
#check Quadrisecants.BoundaryGrid.Stage.connected
#check Quadrisecants.BoundaryGrid.Stage.piece_connected
#check Quadrisecants.BoundaryGrid.Stage.piece_adds
#check Quadrisecants.BoundaryGrid.sequence
#check Quadrisecants.BoundaryGrid.Sequence.free
#check Quadrisecants.BoundaryGrid.Stage.collar_outer
#check Quadrisecants.BoundaryGrid.Stage.open_collar
#check Quadrisecants.BoundaryGrid.Stage.overlap
#check Quadrisecants.BoundaryGrid.Stage.Refines.adds
#check Quadrisecants.BoundaryGrid.frontier_model
#check Quadrisecants.BoundaryGrid.sphere_pc
#check Quadrisecants.BoundaryGrid.frontier_free_of_model
#check Quadrisecants.BoundaryGrid.stage_of_blocks
#check Quadrisecants.BoundaryGrid.Stage.refines_of_subset
#check Quadrisecants.BoundaryGrid.Stage.refine_away
#check Quadrisecants.BoundaryGrid.start
#check Quadrisecants.BoundaryGrid.complement_free
#check Quadrisecants.Family.ParamArc.frontier_free
#check Quadrisecants.Family.LocalBox.free_surface
#check Quadrisecants.CompactArc.binary_induction
#check Quadrisecants.Complement.Degrees.at_res
#check Quadrisecants.Complement.Degrees.unit
#check Quadrisecants.Complement.Degrees.constant
#check Quadrisecants.Complement.Degrees.locally_constant
#check Quadrisecants.Complement.Degrees.determined
#check Quadrisecants.Complement.arc_duality
#check Quadrisecants.Complement.Groups.res_comp
#check Quadrisecants.Complement.Groups.zero_of_points
#check Quadrisecants.Family.ArcRegion.onto
#check Quadrisecants.Family.ArcRegion.zero_iff
#check Quadrisecants.Family.ArcRegion.compare
#check Quadrisecants.Complement.MV.separated
#check Quadrisecants.Complement.MV.arc_acyclic
#check Quadrisecants.Complement.Groups.pull_singleton
#check Quadrisecants.Complement.Groups.pull_mem
#check Quadrisecants.Complement.Groups.pull_compact
#check Quadrisecants.Complement.Groups.pull_subsingleton
#check Quadrisecants.Complement.Groups.pull_localZero
#check Quadrisecants.Complement.Groups.pull_separated
#check Quadrisecants.Complement.Degrees.pullPoint_res
#check Quadrisecants.Complement.Degrees.pull_atPoint
#check Quadrisecants.Complement.Hurewicz.loops_natural
#check Quadrisecants.Complement.MV.pull_cover
#check Quadrisecants.Complement.Degrees.eq_on_small
#check Quadrisecants.Complement.Degrees.realize
#check Quadrisecants.Family.ArcRegion.compact_interval
#check Quadrisecants.Family.ArcRegion.continuous
#check Quadrisecants.Family.ArcRegion.compact
#check Quadrisecants.Family.ArcRegion.preconnected
#check Quadrisecants.Family.ArcRegion.ext_sub
#check Quadrisecants.Family.ArcRegion.compact_exterior
#check Quadrisecants.Family.ArcRegion.compact_obstacle
#check Quadrisecants.Family.ArcRegion.obstacle_sub
#check Quadrisecants.Family.ArcRegion.cover
#check Quadrisecants.ContactFree.FreeStep.injective
#check Quadrisecants.ContactFree.IsColimit.unique_extension
#check Quadrisecants.ContactFree.bijective_square
#check Quadrisecants.ContactFree.bijective_pushout
#check Quadrisecants.ContactFree.bijective_path
#check Quadrisecants.ContactFree.SameLoops.refl
#check Quadrisecants.ContactFree.SameLoops.trans
#check Quadrisecants.ContactFree.SameLoops.cancel
#check Quadrisecants.ContactFree.SameLoops.collar
#check Quadrisecants.ContactFree.Adjoins.of_pushout
#check Quadrisecants.ContactFree.Adjoins.of_cyclic
#check Quadrisecants.ContactFree.Adjoins.of_homotopyEquiv
#check Quadrisecants.ContactFree.Adjoins.map_comp
#check Quadrisecants.ContactFree.Adjoins.of_homeo
#check Quadrisecants.ContactFree.Adjoins.of_path
#check Quadrisecants.VanKampen.CollarCover.adjoins_of_right
#check Quadrisecants.VanKampen.CollarCover.adjoins
#check Quadrisecants.BoundaryGrid.Disk.patch_outer
#check Quadrisecants.BoundaryGrid.Disk.core_patch
#check Quadrisecants.BoundaryGrid.Disk.center_core
#check Quadrisecants.BoundaryGrid.Disk.open_patch
#check Quadrisecants.BoundaryGrid.Disk.connected_patch
#check Quadrisecants.BoundaryGrid.Disk.chart_loops
#check Quadrisecants.BoundaryGrid.Disk.chart_adjoins
#check Quadrisecants.BoundaryGrid.Disk.image_sdiff
#check Quadrisecants.BoundaryGrid.Disk.image_annulus
#check Quadrisecants.BoundaryGrid.Disk.image_punctured
#check Quadrisecants.BoundaryGrid.Disk.punctured_connected
#check Quadrisecants.BoundaryGrid.Disk.punctured_loops
#check Quadrisecants.ContactFree.Exhaustion.joint
#check Quadrisecants.ContactFree.Exhaustion.later_eq
#check Quadrisecants.ContactFree.Exhaustion.colimit
#check Quadrisecants.ContactFree.Exhaustion.free
#check Quadrisecants.BoundaryGrid.Stage.centers_cores
#check Quadrisecants.BoundaryGrid.Stage.open_remove
#check Quadrisecants.BoundaryGrid.Stage.connected_remove
#check Quadrisecants.BoundaryGrid.Stage.open_fill
#check Quadrisecants.BoundaryGrid.Stage.fill_finish
#check Quadrisecants.BoundaryGrid.Stage.fill_meet
#check Quadrisecants.BoundaryGrid.Stage.fill_loops
#check Quadrisecants.BoundaryGrid.Disk.adjoins_punctures
#check Quadrisecants.BoundaryGrid.Stage.Refines.holed
#check Quadrisecants.ContactFree.FreeStep.ext
#check Quadrisecants.ContactFree.FreeStep.extend
#check Quadrisecants.ContactFree.Adjoins.of_square_small
#check Quadrisecants.ContactFree.Adjoins.of_bijective
#check Quadrisecants.ContactFree.Adjoins.comp
#check Quadrisecants.ContactFree.Adjoins.of_square
#check Quadrisecants.ContactFree.Adjoins.of_gluing
#check Quadrisecants.ContactFree.IsColimit.of_cover
#check Quadrisecants.ContactFree.IsColimit.of_injective
#check Quadrisecants.EndCollar.DenseCharts.cutHeight
#check Quadrisecants.EndCollar.DenseFlat.cutHeight
#check Quadrisecants.Family.ParamArc.cutHeight
#check Quadrisecants.EndCollar.CutBall.height_eq
#check Quadrisecants.EndCollar.CutBall.height_center
#check Quadrisecants.EndCollar.CutBall.height_cont
#check Quadrisecants.EndCollar.CutBall.from_axis
#check Quadrisecants.EndCollar.CutBall.height_zero
#check Quadrisecants.EndCollar.CutBall.flip_center
#check Quadrisecants.EndCollar.CutBall.flip_solid
#check Quadrisecants.EndCollar.CutBall.flip_height
#check Quadrisecants.EndCollar.CutHeight.glue
#check Quadrisecants.EndCollar.CutBall.axis_mem
#check Quadrisecants.EndCollar.CutBall.axis_in_arc
#check Quadrisecants.EndCollar.CutBall.shrink_sub
#check Quadrisecants.EndCollar.CutHeight.levels
#check Quadrisecants.EndCollar.CutHeight.shrink
#check Quadrisecants.EndCollar.CutBall.directed
#check Quadrisecants.EndCollar.CutHeight.pair
#check Quadrisecants.EndCollar.abelian_between
#check Quadrisecants.EndCollar.Chart.spatial_embedding
#check Quadrisecants.EndCollar.Chart.near_missing
#check Quadrisecants.EndCollar.Chart.sandwich
#check Quadrisecants.EndCollar.Chart.abelian
#check Quadrisecants.EndCollar.Intervals.attachment
#check Quadrisecants.EndCollar.AttachedCompactification.cuts
#check Quadrisecants.EndCollar.flat_of_attachments
#check Quadrisecants.EndCollar.CutBall.compact
#check Quadrisecants.EndCollar.CutBall.isOpen
#check Quadrisecants.EndCollar.CutBall.center_mem
#check Quadrisecants.EndCollar.CutBall.hole_subset
#check Quadrisecants.EndCollar.CutBall.rim_subset
#check Quadrisecants.EndCollar.CutBall.mem_hole
#check Quadrisecants.EndCollar.CutBall.rim_eq
#check Quadrisecants.EndCollar.CutBall.pole
#check Quadrisecants.EndCollar.NormalChart.cutBall
#check Quadrisecants.EndCollar.NormalChart.embed
#check Quadrisecants.EndCollar.MissingBoundary.to_model
#check Quadrisecants.EndCollar.restrict_injective
#check Quadrisecants.EndCollar.restrict_near
#check Quadrisecants.EndCollar.Retained.hasEnd
#check Quadrisecants.EndCollar.HasEnd.abelian
#check Quadrisecants.EndCollar.abelian_of_embedding
#check Quadrisecants.EndCollar.local_of_collars
#check Quadrisecants.EndCollar.local_of_embedded
#check Quadrisecants.EndCollar.uniform_of_collars
#check Quadrisecants.EndCollar.flat_of_collars
#check Quadrisecants.EndCollar.thin
#check Quadrisecants.EndCollar.neighborhood
#check Quadrisecants.EndCollar.compact_outside
#check Quadrisecants.EndCollar.CompactificationCriterion.attachments
#check Quadrisecants.EndCollar.flat_of_compactification
#check Quadrisecants.EndCollar.flat_of_boxes
#check Quadrisecants.EndCollar.Contained.of_range
#check Quadrisecants.EndCollar.Contained.pre
#check Quadrisecants.EndCollar.Contained.post
#check Quadrisecants.EndCollar.Contained.mono
#check Quadrisecants.EndCollar.Contained.small
#check Quadrisecants.EndCollar.Contained.small_in
#check Quadrisecants.EndCollar.finiteAt_of_regions
#check Quadrisecants.EndCollar.Window.retained_sub
#check Quadrisecants.EndCollar.Window.compact_discard
#check Quadrisecants.EndCollar.admitsCut_of_dense
#check Quadrisecants.EndCollar.NormalChart.sdiff
#check Quadrisecants.EndCollar.NormalChart.region
#check Quadrisecants.EndCollar.fg_cyclic
#check Quadrisecants.EndCollar.NormalChart.charts
#check Quadrisecants.EndCollar.NormalChart.finiteAt
#check Quadrisecants.EndCollar.spatial_embedding
#check Quadrisecants.EndCollar.DenseFlat.charts
#check Quadrisecants.EndCollar.flat_of_dense
#check Quadrisecants.EndCollar.CutBall.closure_hole
#check Quadrisecants.EndCollar.CutBall.two_poles
#check Quadrisecants.EndCollar.CutBall.diameter
#check Quadrisecants.EndCollar.CutBall.normal_ends
#check Quadrisecants.EndCollar.cut_of_flat
#check Quadrisecants.EndCollar.CutBall.puncture
#check Quadrisecants.EndCollar.open_disks
#check Quadrisecants.EndCollar.captures
#check Quadrisecants.EndCollar.closure_disks
#check Quadrisecants.EndCollar.Retained.of_planes
#check Quadrisecants.EndCollar.CutBall.exterior_closed
#check Quadrisecants.EndCollar.CutBall.mem_exterior
#check Quadrisecants.EndCollar.CutBall.exterior_near
#check Quadrisecants.EndCollar.CutBall.exterior_at
#check Quadrisecants.EndCollar.CutBall.attachments
#check Quadrisecants.EndCollar.Link.open_star
#check Quadrisecants.EndCollar.Link.nonempty_live
#check Quadrisecants.EndCollar.Link.connected_star
#check Quadrisecants.EndCollar.Link.finite
#check Quadrisecants.EndCollar.Link.filled_sdiff
#check Quadrisecants.EndCollar.axis_chart
#check Quadrisecants.EndCollar.normal_of_flat
#check Quadrisecants.EndCollar.finiteAt_of_flat
#check Quadrisecants.EndCollar.Retained.interior_charts
#check Quadrisecants.EndCollar.Retained.end_charts
#check Quadrisecants.EndCollar.Intervals.left_eq
#check Quadrisecants.EndCollar.Intervals.right_eq
#check Quadrisecants.EndCollar.Intervals.before
#check Quadrisecants.EndCollar.Intervals.after
#check Quadrisecants.EndCollar.Intervals.low
#check Quadrisecants.EndCollar.Intervals.high
#check Quadrisecants.EndCollar.Intervals.nondegenerate
#check Quadrisecants.EndCollar.Intervals.within
#check Quadrisecants.EndCollar.Intervals.exterior_mem
#check Quadrisecants.EndCollar.Intervals.retained_eq
#check Quadrisecants.EndCollar.finite_components_of_equiv
#check Quadrisecants.EndCollar.fg_of_equiv
#check Quadrisecants.EndCollar.FaceCharts.charts
#check Quadrisecants.EndCollar.locally_of_faces
#check Quadrisecants.EndCollar.CutBall.normal
#check Quadrisecants.EndCollar.NormalChart.congr
#check Quadrisecants.EndCollar.CutBall.normal_at
#check Quadrisecants.EndCollar.abelian_punctures
#check Quadrisecants.EndCollar.retract_disks
#check Quadrisecants.EndCollar.Retained.finite_ends
#check Quadrisecants.EndCollar.AdmitsCut.hasEnd
#check Quadrisecants.EndCollar.local_of_cuts
#check Quadrisecants.EndCollar.flat_of_cuts
#check Quadrisecants.EndCollar.Retained.obstruction
#check Quadrisecants.EndCollar.Retained.compact_preimage
#check Quadrisecants.EndCollar.CutBall.rims_sub
#check Quadrisecants.EndCollar.CutBall.open_rim
#check Quadrisecants.EndCollar.CutBall.model_of_rims
#check Quadrisecants.EndCollar.Window.sites_kept
#check Quadrisecants.EndCollar.Window.select
#check Quadrisecants.EndCollar.AbelianLoops.image
#check Quadrisecants.EndCollar.AbelianLoops.of_equiv
#check Quadrisecants.EndCollar.disk
#check Quadrisecants.EndCollar.circle
#check Quadrisecants.EndCollar.annulus
#check Quadrisecants.EndCollar.SectionShape.abelian
#check Quadrisecants.EndCollar.slab_abelian
#check Quadrisecants.EndCollar.AbelianLoops.of_retract
#check Quadrisecants.EndCollar.abelian_section
#check Quadrisecants.EndCollar.Retained.of_sphere
#check Quadrisecants.EndCollar.flat_of_embedded
#check Quadrisecants.EndCollar.trivial_of_cover
#check Quadrisecants.EndCollar.trivial_of_union
#check Quadrisecants.EndCollar.small_of_fg
#check Quadrisecants.EndCollar.finite_of_stars
#check Quadrisecants.EndCollar.Retained.of_model
#check Quadrisecants.EndCollar.EndCharts.finite
#check Quadrisecants.EndCollar.retained_of_discarded
#check Quadrisecants.EndCollar.Retained.of_end_charts
#check Quadrisecants.EndCollar.Window.interior_sites
#check Quadrisecants.EndCollar.Window.site_ne
#check Quadrisecants.EndCollar.Window.nonempty_sites
#check Quadrisecants.EndCollar.Window.two_sites
#check Quadrisecants.EndCollar.window_of_dense
#check Quadrisecants.EndCollar.Contained.of_one
#check Quadrisecants.EndCollar.Contained.of_onto
#check Quadrisecants.Family.LocalBox.finite_models
#check Quadrisecants.EndCollar.uncenter
#check Quadrisecants.EndCollar.FiniteAt.of_centered
#check Quadrisecants.FiniteCover.fg_of_pairs
#check Quadrisecants.FiniteCover.fg
#check Quadrisecants.FiniteCover.small_of_factor
#check Quadrisecants.FiniteCover.fg_components
#check Quadrisecants.FiniteCover.fg_of_compact
#check Quadrisecants.FiniteCover.Small.mono
#check Quadrisecants.FiniteCover.passages
#check Quadrisecants.FiniteCover.controls
#check Quadrisecants.FiniteCover.all_pairs
#check Quadrisecants.FiniteCover.subdivision
#check Quadrisecants.FiniteCover.label_loop
#check Quadrisecants.FiniteCover.label_trans
#check Quadrisecants.FiniteCover.label_via
#check Quadrisecants.Family.ParamArc.finite_center
#check Quadrisecants.Wild.finite_interior
#check Quadrisecants.Family.LocalBox.periods_of_finite
#check Quadrisecants.Family.box_condition_of_finite
#check Quadrisecants.Family.LocalBox.outside_cover
#check Quadrisecants.Family.LocalBox.outside_open
#check Quadrisecants.Family.LocalBox.seam_eq
#check Quadrisecants.Family.LocalBox.seam_inside
#check Quadrisecants.Family.LocalBox.seam_outside
#check Quadrisecants.Family.LocalBox.seam_connected
#check Quadrisecants.Family.LocalBox.exhausts
#check Quadrisecants.Family.LocalBox.rebase_seam
#check Quadrisecants.Family.LocalBox.rebase_inclusion
#check Quadrisecants.EndCollar.FiniteAt.subarc
#check Quadrisecants.Family.LocalBox.indicable
#check Quadrisecants.Family.LocalBox.kernel_of_grid
#check Quadrisecants.Family.LocalBox.abelian_of_grid
#check Quadrisecants.Family.box_condition_of_grid
#check Quadrisecants.Wild.flat_of_grid
#check Quadrisecants.LiftedSplit.Grid.dyadic
#check Quadrisecants.LiftedSplit.Grid.edges
#check Quadrisecants.LiftedSplit.Grid.d₁
#check Quadrisecants.LiftedSplit.Grid.dimension
#check Quadrisecants.LiftedSplit.Grid.duality_of_detection
#check Quadrisecants.LiftedSplit.Grid.below_tip
#check Quadrisecants.LiftedSplit.Grid.tip_below
#check Quadrisecants.LiftedSplit.Grid.below_eq_iff
#check Quadrisecants.LiftedSplit.Grid.eq_below_iff
#check Quadrisecants.LiftedSplit.Grid.tip_comm
#check Quadrisecants.LiftedSplit.Grid.edgeBoundaryOver_single
#check Quadrisecants.LiftedSplit.Grid.faceBoundaryOver_single
#check Quadrisecants.LiftedSplit.Grid.edgeBoundary_single
#check Quadrisecants.LiftedSplit.Grid.faceBoundary_single
#check Quadrisecants.LiftedSplit.Grid.edgeBoundaryOver_apply
#check Quadrisecants.LiftedSplit.Grid.faceBoundaryOver_apply
#check Quadrisecants.LiftedSplit.Grid.edgeBoundary_faceBoundary_over
#check Quadrisecants.LiftedSplit.Grid.faceBoundary_boundary_over
#check Quadrisecants.LiftedSplit.Grid.faceBoundaryOver_eq_zero_iff
#check Quadrisecants.LiftedSplit.Grid.edgeBoundary_apply
#check Quadrisecants.LiftedSplit.Grid.faceBoundary_apply
#check Quadrisecants.LiftedSplit.Grid.edgeBoundary_faceBoundary
#check Quadrisecants.LiftedSplit.Grid.faceBoundary_boundary
#check Quadrisecants.LiftedSplit.Grid.faceBoundary_eq_zero_iff
#check Quadrisecants.LiftedSplit.Grid.refineVertex_single
#check Quadrisecants.LiftedSplit.Grid.refineEdge_single
#check Quadrisecants.LiftedSplit.Grid.tip_tip_corner
#check Quadrisecants.LiftedSplit.Grid.edgeBoundary_refineEdge
#check Quadrisecants.LiftedSplit.Grid.corner_iff
#check Quadrisecants.LiftedSplit.Grid.tip_corner_iff
#check Quadrisecants.LiftedSplit.Grid.refineEdge_apply
#check Quadrisecants.LiftedSplit.Grid.refineVertex_corner
#check Quadrisecants.LiftedSplit.Grid.refineVertex_apply
#check Quadrisecants.LiftedSplit.Grid.refineVertex_injective
#check Quadrisecants.LiftedSplit.Grid.refineEdge_corner
#check Quadrisecants.LiftedSplit.Grid.refineEdge_injective
#check Quadrisecants.LiftedSplit.Grid.external_below
#check Quadrisecants.LiftedSplit.Grid.refineFace_diff
#check Quadrisecants.LiftedSplit.Grid.faceBoundary_refineFace
#check Quadrisecants.LiftedSplit.Grid.Twist.exhausts_of_bounded
#check Quadrisecants.LiftedSplit.Grid.Twist.ball_exterior
#check Quadrisecants.LiftedSplit.Grid.Twist.exhausts_cut
#check Quadrisecants.LiftedSplit.Grid.Polygon.realize_single
#check Quadrisecants.LiftedSplit.Grid.Polygon.boundary_realize
#check Quadrisecants.LiftedSplit.Grid.Polygon.start_mem
#check Quadrisecants.LiftedSplit.Grid.Polygon.end_mem
#check Quadrisecants.LiftedSplit.Grid.Polygon.segment_sub
#check Quadrisecants.LiftedSplit.Grid.Polygon.supported
#check Quadrisecants.LiftedSplit.Grid.Polygon.cycle
#check Quadrisecants.LiftedSplit.Grid.Polygon.triangle
#check Quadrisecants.LiftedSplit.Grid.Polygon.square
#check Quadrisecants.LiftedSplit.Grid.Polygon.bisection
#check Quadrisecants.LiftedSplit.Grid.Polygon.mem_of_units
#check Quadrisecants.LiftedSplit.Grid.Polygon.realizes_boundary
#check Quadrisecants.LiftedSplit.Grid.Polygon.realizes_refinement
#check Quadrisecants.LiftedSplit.Grid.Polygon.reduce_refinement
#check Quadrisecants.LiftedSplit.Grid.Polygon.red_zero
#check Quadrisecants.LiftedSplit.Grid.Polygon.read_square
#check Quadrisecants.LiftedSplit.Grid.Polygon.box_of_cell
#check Quadrisecants.LiftedSplit.Grid.Polygon.route_eq
#check Quadrisecants.LiftedSplit.Grid.Polygon.route_tip
#check Quadrisecants.LiftedSplit.Grid.Polygon.locate_vertex
#check Quadrisecants.LiftedSplit.Grid.Polygon.vert_locate
#check Quadrisecants.LiftedSplit.Grid.Polygon.Inside.local_short
#check Quadrisecants.LiftedSplit.Grid.Polygon.stages
#check Quadrisecants.LiftedSplit.Grid.Polygon.presents_exists
#check Quadrisecants.LiftedSplit.Grid.Polygon.Presents.unique
#check Quadrisecants.LiftedSplit.Grid.Polygon.Presents.add
#check Quadrisecants.LiftedSplit.Grid.Polygon.presents_forward
#check Quadrisecants.LiftedSplit.Grid.Polygon.forward_natural
#check Quadrisecants.LiftedSplit.Grid.Polygon.approx_unit
#check Quadrisecants.LiftedSplit.Grid.Polygon.approx_triangle
#check Quadrisecants.LiftedSplit.Grid.Polygon.boundaries_vanish
#check Quadrisecants.LiftedSplit.Grid.Polygon.eq_of_units
#check Quadrisecants.LiftedSplit.Grid.Polygon.approx_cell
#check Quadrisecants.LiftedSplit.Grid.Polygon.approx_realize
#check Quadrisecants.LiftedSplit.Grid.Polygon.approx_refinement
#check Quadrisecants.LiftedSplit.Grid.Polygon.injective
#check Quadrisecants.LiftedSplit.Grid.Polygon.integrate_eq
#check Quadrisecants.LiftedSplit.Grid.Polygon.integrate_triangle
#check Quadrisecants.LiftedSplit.Grid.Polygon.iterate_refine
#check Quadrisecants.LiftedSplit.Grid.Polygon.lift_surjective
#check Quadrisecants.LiftedSplit.Grid.Polygon.lift_injective
#check Quadrisecants.LiftedSplit.Grid.Polygon.unit_supported
#check Quadrisecants.LiftedSplit.Grid.Polygon.Inside.mono
#check Quadrisecants.LiftedSplit.Grid.Polygon.inside_eventually
#check Quadrisecants.LiftedSplit.Grid.Polygon.Inside.join
#check Quadrisecants.LiftedSplit.Grid.Polygon.convex_reduce
#check Quadrisecants.LiftedSplit.Grid.Polygon.lift_unit
#check Quadrisecants.LiftedSplit.Grid.Polygon.surjective
#check Quadrisecants.LiftedSplit.Grid.mem_children
#check Quadrisecants.LiftedSplit.Grid.internal
#check Quadrisecants.LiftedSplit.Grid.parent_corner
#check Quadrisecants.LiftedSplit.Grid.refineCube_apply
#check Quadrisecants.LiftedSplit.Grid.refineFace_apply
#check Quadrisecants.LiftedSplit.Grid.boundary_refineCube
#check Quadrisecants.LiftedSplit.Grid.coord_fromCoord
#check Quadrisecants.LiftedSplit.Grid.fromCoord_coord
#check Quadrisecants.LiftedSplit.Grid.coord_injective
#check Quadrisecants.LiftedSplit.Grid.mem_cell
#check Quadrisecants.LiftedSplit.Grid.mem_locate
#check Quadrisecants.LiftedSplit.Grid.cell_cover
#check Quadrisecants.LiftedSplit.Grid.cell_union
#check Quadrisecants.LiftedSplit.Grid.cell_compact
#check Quadrisecants.LiftedSplit.Grid.cell_convex
#check Quadrisecants.LiftedSplit.Grid.cell_nonempty
#check Quadrisecants.LiftedSplit.Grid.cell_dist
#check Quadrisecants.LiftedSplit.Grid.cells_subordinate
#check Quadrisecants.LiftedSplit.Grid.cell_fine
#check Quadrisecants.LiftedSplit.Grid.cells_finite
#check Quadrisecants.LiftedSplit.Grid.ray_away
#check Quadrisecants.LiftedSplit.Grid.SupportedIn.fill_of_convex
#check Quadrisecants.LiftedSplit.Grid.Dyadic.convex_two
#check Quadrisecants.LiftedSplit.Grid.Dyadic.Evaluates.zero_iff
#check Quadrisecants.LiftedSplit.Grid.Dyadic.Evaluates.unique
#check Quadrisecants.LiftedSplit.Grid.Dyadic.Evaluates.add
#check Quadrisecants.LiftedSplit.Grid.Dyadic.Evaluates.res
#check Quadrisecants.LiftedSplit.Grid.Dyadic.evaluates
#check Quadrisecants.LiftedSplit.Grid.Dyadic.value_spec
#check Quadrisecants.LiftedSplit.Grid.Dyadic.value_res
#check Quadrisecants.LiftedSplit.Grid.Dyadic.value_injective
#check Quadrisecants.LiftedSplit.Grid.Dyadic.value_locally_constant
#check Quadrisecants.LiftedSplit.Grid.Dyadic.value_onto
#check Quadrisecants.LiftedSplit.Grid.Dyadic.point_res
#check Quadrisecants.LiftedSplit.Grid.Dyadic.big
#check Quadrisecants.LiftedSplit.Grid.Dyadic.empty
#check Quadrisecants.LiftedSplit.Grid.Dyadic.injective_boundary
#check Quadrisecants.LiftedSplit.Grid.cells_inside
#check Quadrisecants.LiftedSplit.Grid.incident_step
#check Quadrisecants.LiftedSplit.Grid.incident_splice
#check Quadrisecants.LiftedSplit.Grid.incident_eq
#check Quadrisecants.LiftedSplit.Grid.eventually_incident
#check Quadrisecants.LiftedSplit.Grid.compact_cell_cover
#check Quadrisecants.LiftedSplit.Grid.eventually_eq_cube
#check Quadrisecants.LiftedSplit.Grid.locally_constant_cubes
#check Quadrisecants.LiftedSplit.Grid.cubes_eq_of_preconnected
#check Quadrisecants.LiftedSplit.Grid.Tracks.restrict
#check Quadrisecants.LiftedSplit.Grid.Tracks.locally_constant
#check Quadrisecants.LiftedSplit.Grid.Tracks.add
#check Quadrisecants.LiftedSplit.Grid.Tracks.neg
#check Quadrisecants.LiftedSplit.Grid.Tracks.sub
#check Quadrisecants.LiftedSplit.Grid.Tracks.zero_iff
#check Quadrisecants.LiftedSplit.Grid.Tracks.cycle
#check Quadrisecants.LiftedSplit.Grid.Tracks.exists_of_function
#check Quadrisecants.LiftedSplit.Grid.Dyadic.tracks
#check Quadrisecants.LiftedSplit.Grid.coord_parent
#check Quadrisecants.LiftedSplit.Grid.cell_parent
#check Quadrisecants.LiftedSplit.Grid.cell_children
#check Quadrisecants.LiftedSplit.Grid.cells_constant
#check Quadrisecants.LiftedSplit.Grid.represent_cubes
#check Quadrisecants.LiftedSplit.Grid.Represents.support
#check Quadrisecants.LiftedSplit.Grid.Represents.restrict
#check Quadrisecants.LiftedSplit.Grid.Represents.eq_zero_iff
#check Quadrisecants.LiftedSplit.Grid.supported_faces_iff
#check Quadrisecants.LiftedSplit.Grid.SupportedIn.represents
#check Quadrisecants.LiftedSplit.Grid.SupportedIn.locally_constant
#check Quadrisecants.LiftedSplit.Grid.SupportedIn.eventually_constant
#check Quadrisecants.LiftedSplit.Grid.SupportedIn.zero_iff
#check Quadrisecants.LiftedSplit.Grid.Represents.refine
#check Quadrisecants.LiftedSplit.Grid.SupportedIn.refine_value
#check Quadrisecants.LiftedSplit.Grid.cube_values_onto
#check Quadrisecants.LiftedSplit.Grid.supportedIn_iff
#check Quadrisecants.LiftedSplit.Grid.supportedIn_self
#check Quadrisecants.LiftedSplit.Grid.compact_chainSupport
#check Quadrisecants.LiftedSplit.Grid.SupportedIn.mono
#check Quadrisecants.LiftedSplit.Grid.SupportedIn.add
#check Quadrisecants.LiftedSplit.Grid.SupportedIn.neg
#check Quadrisecants.LiftedSplit.Grid.SupportedIn.sub
#check Quadrisecants.LiftedSplit.Grid.SupportedIn.zero
#check Quadrisecants.LiftedSplit.Grid.SupportedIn.vanish
#check Quadrisecants.LiftedSplit.Grid.SupportedIn.cube_boundary
#check Quadrisecants.LiftedSplit.Grid.SupportedIn.face_boundary
#check Quadrisecants.LiftedSplit.Grid.SupportedIn.edge_boundary
#check Quadrisecants.LiftedSplit.Grid.chainSupport_boundary
#check Quadrisecants.LiftedSplit.Grid.chainSupport_faceBoundary
#check Quadrisecants.LiftedSplit.Grid.chainSupport_edgeBoundary
#check Quadrisecants.LiftedSplit.Grid.Axis.index_injective
#check Quadrisecants.LiftedSplit.Grid.coord_tip
#check Quadrisecants.LiftedSplit.Grid.coord_below
#check Quadrisecants.LiftedSplit.Grid.vertex_le_tip
#check Quadrisecants.LiftedSplit.Grid.vertexCell_edge
#check Quadrisecants.LiftedSplit.Grid.tipCell_edge
#check Quadrisecants.LiftedSplit.Grid.faceCell_cell
#check Quadrisecants.LiftedSplit.Grid.faceCell_below
#check Quadrisecants.LiftedSplit.Grid.mem_faceCell
#check Quadrisecants.LiftedSplit.Grid.edgeCell_cell
#check Quadrisecants.LiftedSplit.Grid.edgeCell_face
#check Quadrisecants.LiftedSplit.Grid.edgeCell_face_below
#check Quadrisecants.LiftedSplit.Grid.edgeCell_compact
#check Quadrisecants.LiftedSplit.Grid.edgeCell_convex
#check Quadrisecants.LiftedSplit.Grid.edgeCell_nonempty
#check Quadrisecants.LiftedSplit.Grid.faceCell_compact
#check Quadrisecants.LiftedSplit.Grid.faceCell_convex
#check Quadrisecants.LiftedSplit.Grid.faceCell_nonempty
#check Quadrisecants.LiftedSplit.Grid.chainSupport_iterate
#check Quadrisecants.LiftedSplit.Grid.chainSupport_eventually
#check Quadrisecants.LiftedSplit.Grid.split_on_cells
#check Quadrisecants.LiftedSplit.Grid.eventually_split_support
#check Quadrisecants.LiftedSplit.Grid.vertexCell_compact
#check Quadrisecants.LiftedSplit.Grid.split_cube
#check Quadrisecants.LiftedSplit.Grid.split_face
#check Quadrisecants.LiftedSplit.Grid.split_edge
#check Quadrisecants.LiftedSplit.Grid.split_vertex
#check Quadrisecants.LiftedSplit.Grid.coord_corner
#check Quadrisecants.LiftedSplit.Grid.vertex_corner
#check Quadrisecants.LiftedSplit.Grid.vertexCell_corner
#check Quadrisecants.LiftedSplit.Grid.faceCell_parent
#check Quadrisecants.LiftedSplit.Grid.edgeCell_first
#check Quadrisecants.LiftedSplit.Grid.edgeCell_second
#check Quadrisecants.LiftedSplit.Grid.edgeCell_parent
#check Quadrisecants.LiftedSplit.Grid.edgeCell_children
#check Quadrisecants.LiftedSplit.Grid.external_iff_coord
#check Quadrisecants.LiftedSplit.Grid.faceCell_children
#check Quadrisecants.LiftedSplit.Grid.mem_chainSupport
#check Quadrisecants.LiftedSplit.Grid.chainSupport_refineCube
#check Quadrisecants.LiftedSplit.Grid.chainSupport_refineFace
#check Quadrisecants.LiftedSplit.Grid.refineEdge_tip_corner
#check Quadrisecants.LiftedSplit.Grid.chainSupport_refineEdge
#check Quadrisecants.LiftedSplit.Grid.chainSupport_refineVertex
#check Quadrisecants.LiftedSplit.Grid.supportedIn_refineCube_iff
#check Quadrisecants.LiftedSplit.Grid.SupportedIn.cube_refine
#check Quadrisecants.LiftedSplit.Grid.supportedIn_refineFace_iff
#check Quadrisecants.LiftedSplit.Grid.SupportedIn.face_refine
#check Quadrisecants.LiftedSplit.Grid.supportedIn_refineEdge_iff
#check Quadrisecants.LiftedSplit.Grid.SupportedIn.edge_refine
#check Quadrisecants.LiftedSplit.Grid.supportedIn_refineVertex_iff
#check Quadrisecants.LiftedSplit.Grid.SupportedIn.vertex_refine
#check Quadrisecants.Indicate.relators
#check Quadrisecants.Indicate.Lifts.indicable
#check Quadrisecants.Indicate.compact_presentation
#check Quadrisecants.Indicate.of_cofinal
#check Quadrisecants.Indicate.inc_comp
#check Quadrisecants.Indicate.compact_loop
#check Quadrisecants.Indicate.compact_eq
#check Quadrisecants.Indicate.compact_generators
#check Quadrisecants.Indicate.of_cut
#check Quadrisecants.Indicate.finite_faces
#check Quadrisecants.Indicate.of_grid
#check Quadrisecants.Indicate.of_bounded
#check Quadrisecants.Indicate.relation_spine
#check Quadrisecants.Indicate.spine_indicable
#check Quadrisecants.Indicate.exists_close
#check Quadrisecants.Indicate.Close.box
#check Quadrisecants.Indicate.Close.product
#check Quadrisecants.Indicate.Close.factors
#check Quadrisecants.Indicate.cyclic_indicable
#check Quadrisecants.Indicate.cyclic_exact
#check Quadrisecants.Indicate.spine_injective
#check Quadrisecants.Indicate.model_boundary
#check Quadrisecants.Indicate.Tower.independent
#check Quadrisecants.Indicate.spine_tower
#check Quadrisecants.Indicate.Squares.Independent.inter
#check Quadrisecants.Indicate.criterion_of_spines
#check Quadrisecants.Indicate.Squares.Independent.restrict
#check Quadrisecants.Indicate.Squares.ordinary_twist
#check Quadrisecants.Indicate.Squares.gather_single
#check Quadrisecants.Indicate.Squares.cover_boundary
#check Quadrisecants.Indicate.Squares.Independent.cover
#check Quadrisecants.Indicate.Squares.Independent.cyclic
#check Quadrisecants.LiftedSplit.Grid.Twist.mem_anchor
#check Quadrisecants.LiftedSplit.Grid.Twist.incident_vert
#check Quadrisecants.LiftedSplit.Grid.Twist.mem_star
#check Quadrisecants.LiftedSplit.Grid.Twist.star_vert
#check Quadrisecants.LiftedSplit.Grid.Twist.rule_exact
#check Quadrisecants.LiftedSplit.Grid.Twist.rule_primitive
#check Quadrisecants.LiftedSplit.Grid.Twist.traces_exist
#check Quadrisecants.LiftedSplit.Bar.range_d₂
#check Quadrisecants.LiftedSplit.Bar.zero_iff
#check Quadrisecants.LiftedSplit.Bar.d₁_d₂
#check Quadrisecants.LiftedSplit.Bar.d₂_d₃
#check Quadrisecants.LiftedSplit.Bar.d₂_triangle
#check Quadrisecants.LiftedSplit.separate
#check Quadrisecants.LiftedSplit.caps_vanish
#check Quadrisecants.LiftedSplit.Caps.vanish
#check Quadrisecants.LiftedSplit.of_caps
#check Quadrisecants.LiftedSplit.cone₂_cone₃
#check Quadrisecants.LiftedSplit.signed_mkQ
#check Quadrisecants.LiftedSplit.cycleInjective_of_h₂zero
#check Quadrisecants.LiftedSplit.of_cone
#check Quadrisecants.LiftedSplit.Grid.Twist.project_eq
#check Quadrisecants.LiftedSplit.Grid.Twist.walk_self
#check Quadrisecants.LiftedSplit.Grid.Twist.move_square
#check Quadrisecants.LiftedSplit.Grid.Twist.Box.positive
#check Quadrisecants.LiftedSplit.Grid.Twist.tip_ne
#check Quadrisecants.LiftedSplit.Grid.Twist.Box.leg_eq
#check Quadrisecants.LiftedSplit.Grid.Twist.Box.walk_eq
#check Quadrisecants.LiftedSplit.Grid.Twist.Box.triangle
#check Quadrisecants.LiftedSplit.Grid.step_outside
#check Quadrisecants.LiftedSplit.Grid.ConnectedOutside.escapes
#check Quadrisecants.LiftedSplit.Grid.ordinary_exact
#check Quadrisecants.LiftedSplit.Grid.lower_face
#check Quadrisecants.LiftedSplit.Grid.pivots
#check Quadrisecants.LiftedSplit.Grid.twisted_exact
#check Quadrisecants.LiftedSplit.Grid.boundary_injective
#check Quadrisecants.LiftedSplit.Grid.closed_boundary
#check Quadrisecants.LiftedSplit.Grid.closed_iff
#check Quadrisecants.LiftedSplit.Grid.Region.mem_cycles
#check Quadrisecants.LiftedSplit.Grid.Region.fills
#check Quadrisecants.LiftedSplit.Grid.Region.degree_apply
#check Quadrisecants.LiftedSplit.Grid.Region.degree_surjective
#check Quadrisecants.LiftedSplit.Grid.Region.degree_zero_iff
#check Quadrisecants.LiftedSplit.Grid.Region.degreeEquiv_mk
#check Quadrisecants.LiftedSplit.Grid.Region.degree_transfer
#check Quadrisecants.LiftedSplit.Grid.Twist.LoopModel.realize_equiv
#check Quadrisecants.LiftedSplit.Grid.Twist.faces_of_cube
#check Quadrisecants.LiftedSplit.Grid.Twist.common_mesh
#check Quadrisecants.LiftedSplit.Grid.Twist.trace_spec
#check Quadrisecants.LiftedSplit.Grid.Twist.Deformation.moves
#check Quadrisecants.LiftedSplit.Grid.Twist.Deformation.product
#check Quadrisecants.LiftedSplit.from_support
#check Quadrisecants.LiftedSplit.side_filling
#check Quadrisecants.LiftedSplit.Realization.caps
#check Quadrisecants.LiftedSplit.caps_of_finite
#check Quadrisecants.LiftedSplit.of_finite
#check Quadrisecants.LiftedSplit.Grid.grad_finite
#check Quadrisecants.LiftedSplit.Grid.boundary_apply
#check Quadrisecants.LiftedSplit.Grid.enclosed
#check Quadrisecants.LiftedSplit.Grid.primitive_zero
#check Quadrisecants.LiftedSplit.Grid.primitive_x
#check Quadrisecants.LiftedSplit.Grid.vanishes
#check Quadrisecants.LiftedSplit.Grid.primitive_y
#check Quadrisecants.LiftedSplit.Grid.primitive_z
#check Quadrisecants.LiftedSplit.Grid.primitive_finite
#check Quadrisecants.LiftedSplit.Grid.fill
#check Quadrisecants.LiftedSplit.Grid.fill_over
#check Quadrisecants.LiftedSplit.Grid.Twist.matched_corner
#check Quadrisecants.LiftedSplit.Grid.Twist.ArbitrarilyFine.realization
#check Quadrisecants.LiftedSplit.Grid.Twist.ArbitrarilyFine.periods
#check Quadrisecants.LiftedSplit.Grid.Twist.flat_of_squares
#check Quadrisecants.LiftedSplit.Grid.Twist.bounds_moves
#check Quadrisecants.LiftedSplit.Grid.Twist.chains_single
#check Quadrisecants.LiftedSplit.Grid.Twist.triangle
#check Quadrisecants.LiftedSplit.Grid.Twist.read_compatible
#check Quadrisecants.LiftedSplit.Grid.Twist.forget_range
#check Quadrisecants.LiftedSplit.Grid.Twist.LoopModel.toPathModel
#check Quadrisecants.LiftedSplit.Grid.Twist.LoopModel.realize
#check Quadrisecants.LiftedSplit.Chains.outside_edge_of_incidence
#check Quadrisecants.LiftedSplit.Chains.OutsideConnected.escapes
#check Quadrisecants.LiftedSplit.Chains.filling_supported
#check Quadrisecants.LiftedSplit.Chains.ordinary_subcomplex
#check Quadrisecants.LiftedSplit.Grid.Twist.PathModel.fine
#check Quadrisecants.LiftedSplit.Grid.Twist.PathModel.realize
#check Quadrisecants.LiftedSplit.Grid.Twist.near_eventually
#check Quadrisecants.LiftedSplit.Grid.Twist.Traces.in_group
#check Quadrisecants.LiftedSplit.Grid.Twist.bridge_inside
#check Quadrisecants.LiftedSplit.Grid.Twist.Traces.read
#check Quadrisecants.LiftedSplit.Grid.Twist.lift_adjusted
#check Quadrisecants.LiftedSplit.Grid.Twist.adjusted_square
#check Quadrisecants.LiftedSplit.Grid.Twist.trace_read
#check Quadrisecants.LiftedSplit.Grid.finite_region
#check Quadrisecants.LiftedSplit.Grid.connected_region
#check Quadrisecants.LiftedSplit.Grid.onSide_of_cell
#check Quadrisecants.LiftedSplit.Grid.region_split
#check Quadrisecants.LiftedSplit.Grid.Twist.compatible_roads
#check Quadrisecants.LiftedSplit.Grid.Twist.read_lift
#check Quadrisecants.LiftedSplit.Grid.Twist.read_split
#check Quadrisecants.LiftedSplit.Grid.Twist.read_convex
#check Quadrisecants.LiftedSplit.Grid.Twist.read_loop
#check Quadrisecants.LiftedSplit.Grid.Twist.line_mem
#check Quadrisecants.LiftedSplit.Grid.Twist.vertex_vert
#check Quadrisecants.LiftedSplit.Grid.Twist.leg_adj_x
#check Quadrisecants.LiftedSplit.Grid.Twist.walk_induction
#check Quadrisecants.LiftedSplit.Grid.Twist.edgeLine_mem
#check Quadrisecants.LiftedSplit.Grid.Twist.Rule.Exact.line_eq
#check Quadrisecants.LiftedSplit.Grid.Twist.Rule.Exact.walk_eq
#check Quadrisecants.LiftedSplit.Grid.Twist.Rule.square
#check Quadrisecants.LiftedSplit.Chains.reduce_apply
#check Quadrisecants.LiftedSplit.Chains.reduce_mapRange
#check Quadrisecants.LiftedSplit.Chains.reduce_comp
#check Quadrisecants.LiftedSplit.Chains.reduce_surjective
#check Quadrisecants.LiftedSplit.Chains.unit_triangular
#check Quadrisecants.LiftedSplit.Chains.joint
#check Quadrisecants.LiftedSplit.Chains.two_dimensional
#check Quadrisecants.LiftedSplit.Chains.three_dimensional
#check Quadrisecants.LiftedSplit.Chains.collapse
#check Quadrisecants.LiftedSplit.Grid.Twist.Traces.increment
#check Quadrisecants.LiftedSplit.Grid.Twist.Traces.along
#check Quadrisecants.LiftedSplit.Grid.Twist.traces_const
#check Quadrisecants.LiftedSplit.Grid.Twist.Traces.square
#check Quadrisecants.LiftedSplit.Grid.Twist.Traces.concat
#check Quadrisecants.LiftedSplit.Grid.Twist.weight_unit
#check Quadrisecants.LiftedSplit.Grid.Twist.weight_one
#check Quadrisecants.LiftedSplit.Grid.Twist.weight_comm
#check Quadrisecants.LiftedSplit.Grid.Twist.d_single
#check Quadrisecants.LiftedSplit.Grid.Twist.shell_apply
#check Quadrisecants.LiftedSplit.Grid.Twist.shell_zero
#check Quadrisecants.LiftedSplit.Grid.Twist.shell_unit
#check Quadrisecants.LiftedSplit.Grid.Twist.rim_shell
#check Quadrisecants.LiftedSplit.Grid.Twist.ordinary_d
#check Quadrisecants.LiftedSplit.Grid.Twist.faceMap_single
#check Quadrisecants.LiftedSplit.Grid.Twist.cubeMap_single
#check Quadrisecants.LiftedSplit.Grid.Twist.extends_shell
#check Quadrisecants.LiftedSplit.Grid.Twist.complex
#check Quadrisecants.LiftedSplit.Grid.Twist.reduce_domain
#check Quadrisecants.LiftedSplit.Grid.Twist.cycles
#check Quadrisecants.LiftedSplit.Grid.Twist.aug_shell
#check Quadrisecants.LiftedSplit.Grid.Twist.incidence
#check Quadrisecants.LiftedSplit.Grid.Twist.supported
#check Quadrisecants.LiftedSplit.Grid.Twist.Moves.eval
#check Quadrisecants.LiftedSplit.Grid.Twist.endpoint
#check Quadrisecants.LiftedSplit.Grid.Twist.chain_mul
#check Quadrisecants.LiftedSplit.Grid.Twist.chain_edge
#check Quadrisecants.LiftedSplit.Grid.Twist.chain_rim
#check Quadrisecants.LiftedSplit.Grid.Twist.bounds_of_moves
#check Quadrisecants.LiftedSplit.Grid.Twist.reads_chain
#check Quadrisecants.LiftedSplit.Grid.Twist.reads_rim
#check Quadrisecants.Mesh.lift_apply
#check Quadrisecants.Mesh.chains_map
#check Quadrisecants.Mesh.Complex.cycle₂
#check Quadrisecants.Mesh.Complex.cycle₁
#check Quadrisecants.Mesh.Complex.bound₂
#check Quadrisecants.Mesh.Complex.bound₁
#check Quadrisecants.Mesh.Complex.supported₂
#check Quadrisecants.Mesh.Complex.supported₁
#check Quadrisecants.Mesh.Complex.closed₂
#check Quadrisecants.Mesh.Complex.closed₁
#check Quadrisecants.Mesh.model_localZero
#check Quadrisecants.Mesh.Complex.connect_exists
#check Quadrisecants.Mesh.Complex.Connect.unique
#check Quadrisecants.Mesh.Complex.Connect.add
#check Quadrisecants.Mesh.Complex.delta_spec
#check Quadrisecants.Mesh.Complex.separated
#check Quadrisecants.Mesh.Complex.glue
#check Quadrisecants.Mesh.Model.mk_surjective
#check Quadrisecants.Mesh.Model.mk_zero_iff
#check Quadrisecants.Mesh.Model.mk_eq_iff
#check Quadrisecants.Mesh.Model.map_mk
#check Quadrisecants.Mesh.Complex.bd_eq
#check Quadrisecants.Mesh.Complex.natural
#check Quadrisecants.Mesh.Complex.exact₁
#check Quadrisecants.Mesh.Complex.exact₂
#check Quadrisecants.Mesh.stage_add
#check Quadrisecants.Mesh.stage_mem
#check Quadrisecants.Mesh.stage_eq
#check Quadrisecants.Mesh.chains_mono
#check Quadrisecants.Mesh.chains_inter
#check Quadrisecants.Mesh.chains_split
#check Quadrisecants.VanKampen.CollarCover.pushout_along
#check Quadrisecants.Family.OpenCut.localCover
#check Quadrisecants.Family.OpenCut.wholeCover
#check Quadrisecants.Family.OpenCut.of_overlap
#check Quadrisecants.Family.OpenCut.of_point
#check Quadrisecants.VanKampen.CollarCover.restrict_cover
#check Quadrisecants.VanKampen.CollarCover.restrict_first
#check Quadrisecants.VanKampen.CollarCover.restrict_second
#check Quadrisecants.VanKampen.CollarCover.restrict_ambient
#check Quadrisecants.VanKampen.CollarCover.realize_along
#check Quadrisecants.Family.OpenCut.periods_along
#check Quadrisecants.Family.OpenCut.finite_range_along
#check Quadrisecants.Family.OpenCut.finite_range_seam
#check Quadrisecants.Family.OpenCut.finite_range
#check Quadrisecants.Family.OpenCut.finite_range_of_grid
#check Quadrisecants.PolygonGroup.moves_iff
#check Quadrisecants.PolygonGroup.Class.equiv_apply
#check Quadrisecants.PolygonGroup.Class.equiv_natural
#check Quadrisecants.PolygonGroup.loopEquiv_apply
#check Quadrisecants.PolygonGroup.loopEquiv_natural
#check Quadrisecants.PolygonGroup.abelianLoop_of
#check Quadrisecants.PolygonGroup.abelianLoop_injective
#check Quadrisecants.PolygonGroup.abelianEquiv_of
#check Quadrisecants.PolygonGroup.abelianEquiv_natural
#check Quadrisecants.PolygonGroup.Class.based_trans
#check Quadrisecants.PolygonGroup.Class.based_nil
#check Quadrisecants.PolygonGroup.Class.based_injective
#check Quadrisecants.PolygonGroup.boundary_single
#check Quadrisecants.PolygonGroup.boundary_face
#check Quadrisecants.PolygonGroup.Supported.mono
#check Quadrisecants.PolygonGroup.Supported.zero
#check Quadrisecants.PolygonGroup.Supported.single
#check Quadrisecants.PolygonGroup.Supported.add
#check Quadrisecants.PolygonGroup.Supported.neg
#check Quadrisecants.PolygonGroup.Supported.sub
#check Quadrisecants.PolygonGroup.cycles_mono
#check Quadrisecants.PolygonGroup.boundaries_mono
#check Quadrisecants.PolygonGroup.face_mem
#check Quadrisecants.PolygonGroup.boundaries_le_cycles
#check Quadrisecants.PolygonGroup.Walk.supported
#check Quadrisecants.PolygonGroup.Walk.boundary_chain
#check Quadrisecants.PolygonGroup.Chart.opens
#check Quadrisecants.PolygonGroup.Chart.cover
#check Quadrisecants.PolygonGroup.Chart.contains
#check Quadrisecants.PolygonGroup.Class.surjective
#check Quadrisecants.PolygonGroup.transfer_convex_zero
#check Quadrisecants.PolygonGroup.transfer_point_zero
#check Quadrisecants.PolygonGroup.cone_zero
#check Quadrisecants.PolygonGroup.zero_of_cones
#check Quadrisecants.PolygonGroup.convex_zero
#check Quadrisecants.PolygonGroup.loop_realize
#check Quadrisecants.PolygonGroup.loop_mul
#check Quadrisecants.PolygonGroup.loop_natural
#check Quadrisecants.PolygonGroup.loop_onto
#check Quadrisecants.PolygonGroup.loop_kernel
#check Quadrisecants.PolygonGroup.Edge.mono
#check Quadrisecants.PolygonGroup.Triangle.mono
#check Quadrisecants.PolygonGroup.Moves.map
#check Quadrisecants.PolygonGroup.Walk.realize_map
#check Quadrisecants.PolygonGroup.Class.map_mk
#check Quadrisecants.PolygonGroup.Class.map_edge
#check Quadrisecants.PolygonGroup.Class.map_nil
#check Quadrisecants.PolygonGroup.Class.map_trans
#check Quadrisecants.PolygonGroup.Class.realize_map
#check Quadrisecants.PolygonGroup.Edge.stays
#check Quadrisecants.PolygonGroup.eq_of_convex
#check Quadrisecants.PolygonGroup.compose_of_convex
#check Quadrisecants.PolygonGroup.Moves.sound
#check Quadrisecants.PolygonGroup.Class.realize_mk
#check Quadrisecants.PolygonGroup.Class.realize_nil
#check Quadrisecants.PolygonGroup.Class.realize_edge
#check Quadrisecants.PolygonGroup.Class.realize_trans
#check Quadrisecants.PolygonGroup.Period.integral_chain
#check Quadrisecants.PolygonGroup.Period.boundary_zero
#check Quadrisecants.PolygonGroup.Period.based_loop
#check Quadrisecants.PolygonGroup.Period.detect
#check Quadrisecants.PolygonGroup.cone_avoids_point
#check Quadrisecants.PolygonGroup.point_zero
#check Quadrisecants.PolygonGroup.Class.homology_surjective
#check Quadrisecants.PolygonGroup.Chart.ray
#check Quadrisecants.PolygonGroup.Chart.label_step
#check Quadrisecants.PolygonGroup.Chart.system
#check Quadrisecants.PolygonGroup.Chart.transport_edge
#check Quadrisecants.PolygonGroup.Chart.transport_realize
#check Quadrisecants.PolygonGroup.Class.injective
#check Quadrisecants.PolygonGroup.Edge.refl
#check Quadrisecants.PolygonGroup.Edge.symm
#check Quadrisecants.PolygonGroup.Edge.of_convex
#check Quadrisecants.PolygonGroup.Triangle.of_convex
#check Quadrisecants.PolygonGroup.Class.eq
#check Quadrisecants.PolygonGroup.Class.induction
#check Quadrisecants.PolygonGroup.Class.mk_trans
#check Quadrisecants.PolygonGroup.Class.nil_trans
#check Quadrisecants.PolygonGroup.Class.trans_nil
#check Quadrisecants.PolygonGroup.Class.assoc
#check Quadrisecants.PolygonGroup.Class.stationary
#check Quadrisecants.PolygonGroup.Class.backtrack
#check Quadrisecants.PolygonGroup.Class.triangle
#check Quadrisecants.PolygonGroup.Class.exists_reverse
#check Quadrisecants.PolygonGroup.Class.trans_reverse
#check Quadrisecants.PolygonGroup.Class.reverse_trans
#check Quadrisecants.PolygonGroup.Class.cancel_left
#check Quadrisecants.PolygonGroup.Class.cancel_right
#check Quadrisecants.PolygonGroup.reduce_zero
#check Quadrisecants.PolygonGroup.reduce_eq
#check Quadrisecants.PolygonGroup.reduce_triangle
#check Quadrisecants.PolygonGroup.reduce_constant
#check Quadrisecants.PolygonGroup.Moves.reduce_eq
#check Quadrisecants.PolygonGroup.Walk.chain_map
#check Quadrisecants.PolygonGroup.Class.weight_mk
#check Quadrisecants.PolygonGroup.Class.weight_nil
#check Quadrisecants.PolygonGroup.Class.weight_edge
#check Quadrisecants.PolygonGroup.Class.weight_trans
#check Quadrisecants.PolygonGroup.Class.weight_reverse
#check Quadrisecants.PolygonGroup.Class.homology_mk
#check Quadrisecants.PolygonGroup.Class.homology_eq
#check Quadrisecants.PolygonGroup.Class.homology_zero
#check Quadrisecants.PolygonGroup.Class.homology_trans
#check Quadrisecants.PolygonGroup.Class.homology_map
#check Quadrisecants.PuncturedFree.disk
#check Quadrisecants.PuncturedFree.boundary
#check Quadrisecants.PuncturedFree.free
#check Quadrisecants.PuncturedFree.punctured
#check Quadrisecants.PuncturedFree.annulus
#check Quadrisecants.PuncturedFree.annulus_step
#check Quadrisecants.PuncturedFree.exterior
#check Quadrisecants.PuncturedFree.invert
#check Quadrisecants.BoundaryGrid.Stage.Refines.membership
#check Quadrisecants.PuncturedFree.move
#check Quadrisecants.PuncturedFree.Shell.gt
#check Quadrisecants.PuncturedFree.Shell.pos
#check Quadrisecants.PuncturedFree.Shell.radial_dist
#check Quadrisecants.PuncturedFree.Shell.recover
#check Quadrisecants.PuncturedFree.Shell.slide
#check Quadrisecants.PuncturedFree.connected
#check Quadrisecants.PuncturedFree.separate
#check Quadrisecants.PuncturedFree.split
#check Quadrisecants.Separator.jump_eq
#check Quadrisecants.Separator.transitions
#check Quadrisecants.Separator.coordinates
#check Quadrisecants.Separator.Band.cut
#check Quadrisecants.smallCuts_of_bands
#check Quadrisecants.Separator.ConstantOnPieces.eq
#check Quadrisecants.Separator.total_one
#check Quadrisecants.Separator.different
#check Quadrisecants.Trace.System.parallel_section
#check Quadrisecants.Separator.ConstantOnPieces.open_part
#check Quadrisecants.Separator.Band.select
#check Quadrisecants.Wild.straightening_of_cuts
#check Quadrisecants.Wild.infinite_of_cuts
#check Quadrisecants.Wild.infinite_of_bands
#check Quadrisecants.LiftedSplit.Grid.complex
#check Quadrisecants.Mesh.Complex.mv
#check Quadrisecants.PolygonGroup.hurewicz
#check Quadrisecants.Family.ArcRegion.abelianEquiv
#check Quadrisecants.LiftedSplit.Grid.Twist.LoopModel.of_equiv

#print axioms Quadrisecants.Family.ExteriorClass.mk_surjective
#print axioms Quadrisecants.Family.ExteriorClass.mk_zero
#print axioms Quadrisecants.Family.ExteriorClass.mk_eq
#print axioms Quadrisecants.Family.ExteriorClass.pull_mk
#print axioms Quadrisecants.Family.ExteriorClass.pull_id
#print axioms Quadrisecants.Family.ExteriorClass.pull_comp
#print axioms Quadrisecants.Family.ArcDuality.abelianMap_bijective
#print axioms Quadrisecants.Family.ArcDuality.abelianEquiv_of
#print axioms Quadrisecants.Family.ArcDuality.abelianEquiv_natural
#print axioms Quadrisecants.Family.ArcRegion.abelianEquiv_natural
#print axioms Quadrisecants.Family.ExteriorClass.on_component
#print axioms Quadrisecants.Family.ExteriorClass.separate
#print axioms Quadrisecants.Family.ExteriorClass.pull_injective_iff
#print axioms Quadrisecants.Family.ArcRegion.abelianMap_injective_iff
#print axioms Quadrisecants.Family.ExteriorClass.difference_mk
#print axioms Quadrisecants.Family.ExteriorClass.finite_of_fg
#print axioms Quadrisecants.Family.ExteriorClass.fg_iff
#print axioms Quadrisecants.Family.ArcRegion.abelian_fg_iff
#print axioms Quadrisecants.Family.ArcRegion.not_fg_of_infinite_exterior_components
#print axioms Quadrisecants.Family.ArcAvoid.Reroute.chart
#print axioms Quadrisecants.Family.ArcAvoid.Reroute.trans
#print axioms Quadrisecants.Family.ArcAvoid.reroute
#print axioms Quadrisecants.Family.ArcAvoid.path_surjective
#print axioms Quadrisecants.Family.surjective_sdiff
#print axioms Quadrisecants.Family.ParamArc.duality
#print axioms Quadrisecants.Family.ParamArc.acyclic
#print axioms Quadrisecants.BoundaryGrid.Disk.inner_core
#print axioms Quadrisecants.BoundaryGrid.Disk.core_outer
#print axioms Quadrisecants.BoundaryGrid.Disk.inner_outer
#print axioms Quadrisecants.BoundaryGrid.Disk.compact_outer
#print axioms Quadrisecants.BoundaryGrid.Disk.compact_core
#print axioms Quadrisecants.BoundaryGrid.Disk.open_inner
#print axioms Quadrisecants.BoundaryGrid.Stage.open_region
#print axioms Quadrisecants.BoundaryGrid.Stage.open_piece
#print axioms Quadrisecants.BoundaryGrid.Stage.off
#print axioms Quadrisecants.BoundaryGrid.Stage.image_piece
#print axioms Quadrisecants.BoundaryGrid.Stage.Refines.region_mono
#print axioms Quadrisecants.BoundaryGrid.Stage.Refines.piece_mono
#print axioms Quadrisecants.BoundaryGrid.Disk.circle
#print axioms Quadrisecants.BoundaryGrid.Disk.small
#print axioms Quadrisecants.BoundaryGrid.Disk.blocks
#print axioms Quadrisecants.BoundaryGrid.barrier
#print axioms Quadrisecants.BoundaryGrid.plane
#print axioms Quadrisecants.BoundaryGrid.Disk.capture
#print axioms Quadrisecants.BoundaryGrid.Disk.annulus
#print axioms Quadrisecants.BoundaryGrid.Stage.connected
#print axioms Quadrisecants.BoundaryGrid.Stage.piece_connected
#print axioms Quadrisecants.BoundaryGrid.Stage.piece_adds
#print axioms Quadrisecants.BoundaryGrid.sequence
#print axioms Quadrisecants.BoundaryGrid.Sequence.free
#print axioms Quadrisecants.BoundaryGrid.Stage.collar_outer
#print axioms Quadrisecants.BoundaryGrid.Stage.open_collar
#print axioms Quadrisecants.BoundaryGrid.Stage.overlap
#print axioms Quadrisecants.BoundaryGrid.Stage.Refines.adds
#print axioms Quadrisecants.BoundaryGrid.frontier_model
#print axioms Quadrisecants.BoundaryGrid.sphere_pc
#print axioms Quadrisecants.BoundaryGrid.frontier_free_of_model
#print axioms Quadrisecants.BoundaryGrid.stage_of_blocks
#print axioms Quadrisecants.BoundaryGrid.Stage.refines_of_subset
#print axioms Quadrisecants.BoundaryGrid.Stage.refine_away
#print axioms Quadrisecants.BoundaryGrid.start
#print axioms Quadrisecants.BoundaryGrid.complement_free
#print axioms Quadrisecants.Family.ParamArc.frontier_free
#print axioms Quadrisecants.Family.LocalBox.free_surface
#print axioms Quadrisecants.CompactArc.binary_induction
#print axioms Quadrisecants.Complement.Degrees.at_res
#print axioms Quadrisecants.Complement.Degrees.unit
#print axioms Quadrisecants.Complement.Degrees.constant
#print axioms Quadrisecants.Complement.Degrees.locally_constant
#print axioms Quadrisecants.Complement.Degrees.determined
#print axioms Quadrisecants.Complement.arc_duality
#print axioms Quadrisecants.Complement.Groups.res_comp
#print axioms Quadrisecants.Complement.Groups.zero_of_points
#print axioms Quadrisecants.Family.ArcRegion.onto
#print axioms Quadrisecants.Family.ArcRegion.zero_iff
#print axioms Quadrisecants.Family.ArcRegion.compare
#print axioms Quadrisecants.Complement.MV.separated
#print axioms Quadrisecants.Complement.MV.arc_acyclic
#print axioms Quadrisecants.Complement.Groups.pull_singleton
#print axioms Quadrisecants.Complement.Groups.pull_mem
#print axioms Quadrisecants.Complement.Groups.pull_compact
#print axioms Quadrisecants.Complement.Groups.pull_subsingleton
#print axioms Quadrisecants.Complement.Groups.pull_localZero
#print axioms Quadrisecants.Complement.Groups.pull_separated
#print axioms Quadrisecants.Complement.Degrees.pullPoint_res
#print axioms Quadrisecants.Complement.Degrees.pull_atPoint
#print axioms Quadrisecants.Complement.Hurewicz.loops_natural
#print axioms Quadrisecants.Complement.MV.pull_cover
#print axioms Quadrisecants.Complement.Degrees.eq_on_small
#print axioms Quadrisecants.Complement.Degrees.realize
#print axioms Quadrisecants.Family.ArcRegion.compact_interval
#print axioms Quadrisecants.Family.ArcRegion.continuous
#print axioms Quadrisecants.Family.ArcRegion.compact
#print axioms Quadrisecants.Family.ArcRegion.preconnected
#print axioms Quadrisecants.Family.ArcRegion.ext_sub
#print axioms Quadrisecants.Family.ArcRegion.compact_exterior
#print axioms Quadrisecants.Family.ArcRegion.compact_obstacle
#print axioms Quadrisecants.Family.ArcRegion.obstacle_sub
#print axioms Quadrisecants.Family.ArcRegion.cover
#print axioms Quadrisecants.ContactFree.FreeStep.injective
#print axioms Quadrisecants.ContactFree.IsColimit.unique_extension
#print axioms Quadrisecants.ContactFree.bijective_square
#print axioms Quadrisecants.ContactFree.bijective_pushout
#print axioms Quadrisecants.ContactFree.bijective_path
#print axioms Quadrisecants.ContactFree.SameLoops.refl
#print axioms Quadrisecants.ContactFree.SameLoops.trans
#print axioms Quadrisecants.ContactFree.SameLoops.cancel
#print axioms Quadrisecants.ContactFree.SameLoops.collar
#print axioms Quadrisecants.ContactFree.Adjoins.of_pushout
#print axioms Quadrisecants.ContactFree.Adjoins.of_cyclic
#print axioms Quadrisecants.ContactFree.Adjoins.of_homotopyEquiv
#print axioms Quadrisecants.ContactFree.Adjoins.map_comp
#print axioms Quadrisecants.ContactFree.Adjoins.of_homeo
#print axioms Quadrisecants.ContactFree.Adjoins.of_path
#print axioms Quadrisecants.VanKampen.CollarCover.adjoins_of_right
#print axioms Quadrisecants.VanKampen.CollarCover.adjoins
#print axioms Quadrisecants.BoundaryGrid.Disk.patch_outer
#print axioms Quadrisecants.BoundaryGrid.Disk.core_patch
#print axioms Quadrisecants.BoundaryGrid.Disk.center_core
#print axioms Quadrisecants.BoundaryGrid.Disk.open_patch
#print axioms Quadrisecants.BoundaryGrid.Disk.connected_patch
#print axioms Quadrisecants.BoundaryGrid.Disk.chart_loops
#print axioms Quadrisecants.BoundaryGrid.Disk.chart_adjoins
#print axioms Quadrisecants.BoundaryGrid.Disk.image_sdiff
#print axioms Quadrisecants.BoundaryGrid.Disk.image_annulus
#print axioms Quadrisecants.BoundaryGrid.Disk.image_punctured
#print axioms Quadrisecants.BoundaryGrid.Disk.punctured_connected
#print axioms Quadrisecants.BoundaryGrid.Disk.punctured_loops
#print axioms Quadrisecants.ContactFree.Exhaustion.joint
#print axioms Quadrisecants.ContactFree.Exhaustion.later_eq
#print axioms Quadrisecants.ContactFree.Exhaustion.colimit
#print axioms Quadrisecants.ContactFree.Exhaustion.free
#print axioms Quadrisecants.BoundaryGrid.Stage.centers_cores
#print axioms Quadrisecants.BoundaryGrid.Stage.open_remove
#print axioms Quadrisecants.BoundaryGrid.Stage.connected_remove
#print axioms Quadrisecants.BoundaryGrid.Stage.open_fill
#print axioms Quadrisecants.BoundaryGrid.Stage.fill_finish
#print axioms Quadrisecants.BoundaryGrid.Stage.fill_meet
#print axioms Quadrisecants.BoundaryGrid.Stage.fill_loops
#print axioms Quadrisecants.BoundaryGrid.Disk.adjoins_punctures
#print axioms Quadrisecants.BoundaryGrid.Stage.Refines.holed
#print axioms Quadrisecants.ContactFree.FreeStep.ext
#print axioms Quadrisecants.ContactFree.FreeStep.extend
#print axioms Quadrisecants.ContactFree.Adjoins.of_square_small
#print axioms Quadrisecants.ContactFree.Adjoins.of_bijective
#print axioms Quadrisecants.ContactFree.Adjoins.comp
#print axioms Quadrisecants.ContactFree.Adjoins.of_square
#print axioms Quadrisecants.ContactFree.Adjoins.of_gluing
#print axioms Quadrisecants.ContactFree.IsColimit.of_cover
#print axioms Quadrisecants.ContactFree.IsColimit.of_injective
#print axioms Quadrisecants.EndCollar.DenseCharts.cutHeight
#print axioms Quadrisecants.EndCollar.DenseFlat.cutHeight
#print axioms Quadrisecants.Family.ParamArc.cutHeight
#print axioms Quadrisecants.EndCollar.CutBall.height_eq
#print axioms Quadrisecants.EndCollar.CutBall.height_center
#print axioms Quadrisecants.EndCollar.CutBall.height_cont
#print axioms Quadrisecants.EndCollar.CutBall.from_axis
#print axioms Quadrisecants.EndCollar.CutBall.height_zero
#print axioms Quadrisecants.EndCollar.CutBall.flip_center
#print axioms Quadrisecants.EndCollar.CutBall.flip_solid
#print axioms Quadrisecants.EndCollar.CutBall.flip_height
#print axioms Quadrisecants.EndCollar.CutHeight.glue
#print axioms Quadrisecants.EndCollar.CutBall.axis_mem
#print axioms Quadrisecants.EndCollar.CutBall.axis_in_arc
#print axioms Quadrisecants.EndCollar.CutBall.shrink_sub
#print axioms Quadrisecants.EndCollar.CutHeight.levels
#print axioms Quadrisecants.EndCollar.CutHeight.shrink
#print axioms Quadrisecants.EndCollar.CutBall.directed
#print axioms Quadrisecants.EndCollar.CutHeight.pair
#print axioms Quadrisecants.EndCollar.abelian_between
#print axioms Quadrisecants.EndCollar.Chart.spatial_embedding
#print axioms Quadrisecants.EndCollar.Chart.near_missing
#print axioms Quadrisecants.EndCollar.Chart.sandwich
#print axioms Quadrisecants.EndCollar.Chart.abelian
#print axioms Quadrisecants.EndCollar.Intervals.attachment
#print axioms Quadrisecants.EndCollar.AttachedCompactification.cuts
#print axioms Quadrisecants.EndCollar.flat_of_attachments
#print axioms Quadrisecants.EndCollar.CutBall.compact
#print axioms Quadrisecants.EndCollar.CutBall.isOpen
#print axioms Quadrisecants.EndCollar.CutBall.center_mem
#print axioms Quadrisecants.EndCollar.CutBall.hole_subset
#print axioms Quadrisecants.EndCollar.CutBall.rim_subset
#print axioms Quadrisecants.EndCollar.CutBall.mem_hole
#print axioms Quadrisecants.EndCollar.CutBall.rim_eq
#print axioms Quadrisecants.EndCollar.CutBall.pole
#print axioms Quadrisecants.EndCollar.NormalChart.cutBall
#print axioms Quadrisecants.EndCollar.NormalChart.embed
#print axioms Quadrisecants.EndCollar.MissingBoundary.to_model
#print axioms Quadrisecants.EndCollar.restrict_injective
#print axioms Quadrisecants.EndCollar.restrict_near
#print axioms Quadrisecants.EndCollar.Retained.hasEnd
#print axioms Quadrisecants.EndCollar.HasEnd.abelian
#print axioms Quadrisecants.EndCollar.abelian_of_embedding
#print axioms Quadrisecants.EndCollar.local_of_collars
#print axioms Quadrisecants.EndCollar.local_of_embedded
#print axioms Quadrisecants.EndCollar.uniform_of_collars
#print axioms Quadrisecants.EndCollar.flat_of_collars
#print axioms Quadrisecants.EndCollar.thin
#print axioms Quadrisecants.EndCollar.neighborhood
#print axioms Quadrisecants.EndCollar.compact_outside
#print axioms Quadrisecants.EndCollar.CompactificationCriterion.attachments
#print axioms Quadrisecants.EndCollar.flat_of_compactification
#print axioms Quadrisecants.EndCollar.flat_of_boxes
#print axioms Quadrisecants.EndCollar.Contained.of_range
#print axioms Quadrisecants.EndCollar.Contained.pre
#print axioms Quadrisecants.EndCollar.Contained.post
#print axioms Quadrisecants.EndCollar.Contained.mono
#print axioms Quadrisecants.EndCollar.Contained.small
#print axioms Quadrisecants.EndCollar.Contained.small_in
#print axioms Quadrisecants.EndCollar.finiteAt_of_regions
#print axioms Quadrisecants.EndCollar.Window.retained_sub
#print axioms Quadrisecants.EndCollar.Window.compact_discard
#print axioms Quadrisecants.EndCollar.admitsCut_of_dense
#print axioms Quadrisecants.EndCollar.NormalChart.sdiff
#print axioms Quadrisecants.EndCollar.NormalChart.region
#print axioms Quadrisecants.EndCollar.fg_cyclic
#print axioms Quadrisecants.EndCollar.NormalChart.charts
#print axioms Quadrisecants.EndCollar.NormalChart.finiteAt
#print axioms Quadrisecants.EndCollar.spatial_embedding
#print axioms Quadrisecants.EndCollar.DenseFlat.charts
#print axioms Quadrisecants.EndCollar.flat_of_dense
#print axioms Quadrisecants.EndCollar.CutBall.closure_hole
#print axioms Quadrisecants.EndCollar.CutBall.two_poles
#print axioms Quadrisecants.EndCollar.CutBall.diameter
#print axioms Quadrisecants.EndCollar.CutBall.normal_ends
#print axioms Quadrisecants.EndCollar.cut_of_flat
#print axioms Quadrisecants.EndCollar.CutBall.puncture
#print axioms Quadrisecants.EndCollar.open_disks
#print axioms Quadrisecants.EndCollar.captures
#print axioms Quadrisecants.EndCollar.closure_disks
#print axioms Quadrisecants.EndCollar.Retained.of_planes
#print axioms Quadrisecants.EndCollar.CutBall.exterior_closed
#print axioms Quadrisecants.EndCollar.CutBall.mem_exterior
#print axioms Quadrisecants.EndCollar.CutBall.exterior_near
#print axioms Quadrisecants.EndCollar.CutBall.exterior_at
#print axioms Quadrisecants.EndCollar.CutBall.attachments
#print axioms Quadrisecants.EndCollar.Link.open_star
#print axioms Quadrisecants.EndCollar.Link.nonempty_live
#print axioms Quadrisecants.EndCollar.Link.connected_star
#print axioms Quadrisecants.EndCollar.Link.finite
#print axioms Quadrisecants.EndCollar.Link.filled_sdiff
#print axioms Quadrisecants.EndCollar.axis_chart
#print axioms Quadrisecants.EndCollar.normal_of_flat
#print axioms Quadrisecants.EndCollar.finiteAt_of_flat
#print axioms Quadrisecants.EndCollar.Retained.interior_charts
#print axioms Quadrisecants.EndCollar.Retained.end_charts
#print axioms Quadrisecants.EndCollar.Intervals.left_eq
#print axioms Quadrisecants.EndCollar.Intervals.right_eq
#print axioms Quadrisecants.EndCollar.Intervals.before
#print axioms Quadrisecants.EndCollar.Intervals.after
#print axioms Quadrisecants.EndCollar.Intervals.low
#print axioms Quadrisecants.EndCollar.Intervals.high
#print axioms Quadrisecants.EndCollar.Intervals.nondegenerate
#print axioms Quadrisecants.EndCollar.Intervals.within
#print axioms Quadrisecants.EndCollar.Intervals.exterior_mem
#print axioms Quadrisecants.EndCollar.Intervals.retained_eq
#print axioms Quadrisecants.EndCollar.finite_components_of_equiv
#print axioms Quadrisecants.EndCollar.fg_of_equiv
#print axioms Quadrisecants.EndCollar.FaceCharts.charts
#print axioms Quadrisecants.EndCollar.locally_of_faces
#print axioms Quadrisecants.EndCollar.CutBall.normal
#print axioms Quadrisecants.EndCollar.NormalChart.congr
#print axioms Quadrisecants.EndCollar.CutBall.normal_at
#print axioms Quadrisecants.EndCollar.abelian_punctures
#print axioms Quadrisecants.EndCollar.retract_disks
#print axioms Quadrisecants.EndCollar.Retained.finite_ends
#print axioms Quadrisecants.EndCollar.AdmitsCut.hasEnd
#print axioms Quadrisecants.EndCollar.local_of_cuts
#print axioms Quadrisecants.EndCollar.flat_of_cuts
#print axioms Quadrisecants.EndCollar.Retained.obstruction
#print axioms Quadrisecants.EndCollar.Retained.compact_preimage
#print axioms Quadrisecants.EndCollar.CutBall.rims_sub
#print axioms Quadrisecants.EndCollar.CutBall.open_rim
#print axioms Quadrisecants.EndCollar.CutBall.model_of_rims
#print axioms Quadrisecants.EndCollar.Window.sites_kept
#print axioms Quadrisecants.EndCollar.Window.select
#print axioms Quadrisecants.EndCollar.AbelianLoops.image
#print axioms Quadrisecants.EndCollar.AbelianLoops.of_equiv
#print axioms Quadrisecants.EndCollar.disk
#print axioms Quadrisecants.EndCollar.circle
#print axioms Quadrisecants.EndCollar.annulus
#print axioms Quadrisecants.EndCollar.SectionShape.abelian
#print axioms Quadrisecants.EndCollar.slab_abelian
#print axioms Quadrisecants.EndCollar.AbelianLoops.of_retract
#print axioms Quadrisecants.EndCollar.abelian_section
#print axioms Quadrisecants.EndCollar.Retained.of_sphere
#print axioms Quadrisecants.EndCollar.flat_of_embedded
#print axioms Quadrisecants.EndCollar.trivial_of_cover
#print axioms Quadrisecants.EndCollar.trivial_of_union
#print axioms Quadrisecants.EndCollar.small_of_fg
#print axioms Quadrisecants.EndCollar.finite_of_stars
#print axioms Quadrisecants.EndCollar.Retained.of_model
#print axioms Quadrisecants.EndCollar.EndCharts.finite
#print axioms Quadrisecants.EndCollar.retained_of_discarded
#print axioms Quadrisecants.EndCollar.Retained.of_end_charts
#print axioms Quadrisecants.EndCollar.Window.interior_sites
#print axioms Quadrisecants.EndCollar.Window.site_ne
#print axioms Quadrisecants.EndCollar.Window.nonempty_sites
#print axioms Quadrisecants.EndCollar.Window.two_sites
#print axioms Quadrisecants.EndCollar.window_of_dense
#print axioms Quadrisecants.EndCollar.Contained.of_one
#print axioms Quadrisecants.EndCollar.Contained.of_onto
#print axioms Quadrisecants.Family.LocalBox.finite_models
#print axioms Quadrisecants.EndCollar.uncenter
#print axioms Quadrisecants.EndCollar.FiniteAt.of_centered
#print axioms Quadrisecants.FiniteCover.fg_of_pairs
#print axioms Quadrisecants.FiniteCover.fg
#print axioms Quadrisecants.FiniteCover.small_of_factor
#print axioms Quadrisecants.FiniteCover.fg_components
#print axioms Quadrisecants.FiniteCover.fg_of_compact
#print axioms Quadrisecants.FiniteCover.Small.mono
#print axioms Quadrisecants.FiniteCover.passages
#print axioms Quadrisecants.FiniteCover.controls
#print axioms Quadrisecants.FiniteCover.all_pairs
#print axioms Quadrisecants.FiniteCover.subdivision
#print axioms Quadrisecants.FiniteCover.label_loop
#print axioms Quadrisecants.FiniteCover.label_trans
#print axioms Quadrisecants.FiniteCover.label_via
#print axioms Quadrisecants.Family.ParamArc.finite_center
#print axioms Quadrisecants.Wild.finite_interior
#print axioms Quadrisecants.Family.LocalBox.periods_of_finite
#print axioms Quadrisecants.Family.box_condition_of_finite
#print axioms Quadrisecants.Family.LocalBox.outside_cover
#print axioms Quadrisecants.Family.LocalBox.outside_open
#print axioms Quadrisecants.Family.LocalBox.seam_eq
#print axioms Quadrisecants.Family.LocalBox.seam_inside
#print axioms Quadrisecants.Family.LocalBox.seam_outside
#print axioms Quadrisecants.Family.LocalBox.seam_connected
#print axioms Quadrisecants.Family.LocalBox.exhausts
#print axioms Quadrisecants.Family.LocalBox.rebase_seam
#print axioms Quadrisecants.Family.LocalBox.rebase_inclusion
#print axioms Quadrisecants.EndCollar.FiniteAt.subarc
#print axioms Quadrisecants.Family.LocalBox.indicable
#print axioms Quadrisecants.Family.LocalBox.kernel_of_grid
#print axioms Quadrisecants.Family.LocalBox.abelian_of_grid
#print axioms Quadrisecants.Family.box_condition_of_grid
#print axioms Quadrisecants.Wild.flat_of_grid
#print axioms Quadrisecants.LiftedSplit.Grid.dyadic
#print axioms Quadrisecants.LiftedSplit.Grid.edges
#print axioms Quadrisecants.LiftedSplit.Grid.d₁
#print axioms Quadrisecants.LiftedSplit.Grid.dimension
#print axioms Quadrisecants.LiftedSplit.Grid.duality_of_detection
#print axioms Quadrisecants.LiftedSplit.Grid.below_tip
#print axioms Quadrisecants.LiftedSplit.Grid.tip_below
#print axioms Quadrisecants.LiftedSplit.Grid.below_eq_iff
#print axioms Quadrisecants.LiftedSplit.Grid.eq_below_iff
#print axioms Quadrisecants.LiftedSplit.Grid.tip_comm
#print axioms Quadrisecants.LiftedSplit.Grid.edgeBoundaryOver_single
#print axioms Quadrisecants.LiftedSplit.Grid.faceBoundaryOver_single
#print axioms Quadrisecants.LiftedSplit.Grid.edgeBoundary_single
#print axioms Quadrisecants.LiftedSplit.Grid.faceBoundary_single
#print axioms Quadrisecants.LiftedSplit.Grid.edgeBoundaryOver_apply
#print axioms Quadrisecants.LiftedSplit.Grid.faceBoundaryOver_apply
#print axioms Quadrisecants.LiftedSplit.Grid.edgeBoundary_faceBoundary_over
#print axioms Quadrisecants.LiftedSplit.Grid.faceBoundary_boundary_over
#print axioms Quadrisecants.LiftedSplit.Grid.faceBoundaryOver_eq_zero_iff
#print axioms Quadrisecants.LiftedSplit.Grid.edgeBoundary_apply
#print axioms Quadrisecants.LiftedSplit.Grid.faceBoundary_apply
#print axioms Quadrisecants.LiftedSplit.Grid.edgeBoundary_faceBoundary
#print axioms Quadrisecants.LiftedSplit.Grid.faceBoundary_boundary
#print axioms Quadrisecants.LiftedSplit.Grid.faceBoundary_eq_zero_iff
#print axioms Quadrisecants.LiftedSplit.Grid.refineVertex_single
#print axioms Quadrisecants.LiftedSplit.Grid.refineEdge_single
#print axioms Quadrisecants.LiftedSplit.Grid.tip_tip_corner
#print axioms Quadrisecants.LiftedSplit.Grid.edgeBoundary_refineEdge
#print axioms Quadrisecants.LiftedSplit.Grid.corner_iff
#print axioms Quadrisecants.LiftedSplit.Grid.tip_corner_iff
#print axioms Quadrisecants.LiftedSplit.Grid.refineEdge_apply
#print axioms Quadrisecants.LiftedSplit.Grid.refineVertex_corner
#print axioms Quadrisecants.LiftedSplit.Grid.refineVertex_apply
#print axioms Quadrisecants.LiftedSplit.Grid.refineVertex_injective
#print axioms Quadrisecants.LiftedSplit.Grid.refineEdge_corner
#print axioms Quadrisecants.LiftedSplit.Grid.refineEdge_injective
#print axioms Quadrisecants.LiftedSplit.Grid.external_below
#print axioms Quadrisecants.LiftedSplit.Grid.refineFace_diff
#print axioms Quadrisecants.LiftedSplit.Grid.faceBoundary_refineFace
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.exhausts_of_bounded
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.ball_exterior
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.exhausts_cut
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.realize_single
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.boundary_realize
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.start_mem
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.end_mem
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.segment_sub
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.supported
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.cycle
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.triangle
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.square
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.bisection
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.mem_of_units
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.realizes_boundary
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.realizes_refinement
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.reduce_refinement
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.red_zero
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.read_square
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.box_of_cell
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.route_eq
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.route_tip
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.locate_vertex
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.vert_locate
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.Inside.local_short
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.stages
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.presents_exists
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.Presents.unique
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.Presents.add
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.presents_forward
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.forward_natural
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.approx_unit
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.approx_triangle
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.boundaries_vanish
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.eq_of_units
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.approx_cell
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.approx_realize
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.approx_refinement
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.injective
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.integrate_eq
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.integrate_triangle
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.iterate_refine
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.lift_surjective
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.lift_injective
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.unit_supported
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.Inside.mono
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.inside_eventually
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.Inside.join
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.convex_reduce
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.lift_unit
#print axioms Quadrisecants.LiftedSplit.Grid.Polygon.surjective
#print axioms Quadrisecants.LiftedSplit.Grid.mem_children
#print axioms Quadrisecants.LiftedSplit.Grid.internal
#print axioms Quadrisecants.LiftedSplit.Grid.parent_corner
#print axioms Quadrisecants.LiftedSplit.Grid.refineCube_apply
#print axioms Quadrisecants.LiftedSplit.Grid.refineFace_apply
#print axioms Quadrisecants.LiftedSplit.Grid.boundary_refineCube
#print axioms Quadrisecants.LiftedSplit.Grid.coord_fromCoord
#print axioms Quadrisecants.LiftedSplit.Grid.fromCoord_coord
#print axioms Quadrisecants.LiftedSplit.Grid.coord_injective
#print axioms Quadrisecants.LiftedSplit.Grid.mem_cell
#print axioms Quadrisecants.LiftedSplit.Grid.mem_locate
#print axioms Quadrisecants.LiftedSplit.Grid.cell_cover
#print axioms Quadrisecants.LiftedSplit.Grid.cell_union
#print axioms Quadrisecants.LiftedSplit.Grid.cell_compact
#print axioms Quadrisecants.LiftedSplit.Grid.cell_convex
#print axioms Quadrisecants.LiftedSplit.Grid.cell_nonempty
#print axioms Quadrisecants.LiftedSplit.Grid.cell_dist
#print axioms Quadrisecants.LiftedSplit.Grid.cells_subordinate
#print axioms Quadrisecants.LiftedSplit.Grid.cell_fine
#print axioms Quadrisecants.LiftedSplit.Grid.cells_finite
#print axioms Quadrisecants.LiftedSplit.Grid.ray_away
#print axioms Quadrisecants.LiftedSplit.Grid.SupportedIn.fill_of_convex
#print axioms Quadrisecants.LiftedSplit.Grid.Dyadic.convex_two
#print axioms Quadrisecants.LiftedSplit.Grid.Dyadic.Evaluates.zero_iff
#print axioms Quadrisecants.LiftedSplit.Grid.Dyadic.Evaluates.unique
#print axioms Quadrisecants.LiftedSplit.Grid.Dyadic.Evaluates.add
#print axioms Quadrisecants.LiftedSplit.Grid.Dyadic.Evaluates.res
#print axioms Quadrisecants.LiftedSplit.Grid.Dyadic.evaluates
#print axioms Quadrisecants.LiftedSplit.Grid.Dyadic.value_spec
#print axioms Quadrisecants.LiftedSplit.Grid.Dyadic.value_res
#print axioms Quadrisecants.LiftedSplit.Grid.Dyadic.value_injective
#print axioms Quadrisecants.LiftedSplit.Grid.Dyadic.value_locally_constant
#print axioms Quadrisecants.LiftedSplit.Grid.Dyadic.value_onto
#print axioms Quadrisecants.LiftedSplit.Grid.Dyadic.point_res
#print axioms Quadrisecants.LiftedSplit.Grid.Dyadic.big
#print axioms Quadrisecants.LiftedSplit.Grid.Dyadic.empty
#print axioms Quadrisecants.LiftedSplit.Grid.Dyadic.injective_boundary
#print axioms Quadrisecants.LiftedSplit.Grid.cells_inside
#print axioms Quadrisecants.LiftedSplit.Grid.incident_step
#print axioms Quadrisecants.LiftedSplit.Grid.incident_splice
#print axioms Quadrisecants.LiftedSplit.Grid.incident_eq
#print axioms Quadrisecants.LiftedSplit.Grid.eventually_incident
#print axioms Quadrisecants.LiftedSplit.Grid.compact_cell_cover
#print axioms Quadrisecants.LiftedSplit.Grid.eventually_eq_cube
#print axioms Quadrisecants.LiftedSplit.Grid.locally_constant_cubes
#print axioms Quadrisecants.LiftedSplit.Grid.cubes_eq_of_preconnected
#print axioms Quadrisecants.LiftedSplit.Grid.Tracks.restrict
#print axioms Quadrisecants.LiftedSplit.Grid.Tracks.locally_constant
#print axioms Quadrisecants.LiftedSplit.Grid.Tracks.add
#print axioms Quadrisecants.LiftedSplit.Grid.Tracks.neg
#print axioms Quadrisecants.LiftedSplit.Grid.Tracks.sub
#print axioms Quadrisecants.LiftedSplit.Grid.Tracks.zero_iff
#print axioms Quadrisecants.LiftedSplit.Grid.Tracks.cycle
#print axioms Quadrisecants.LiftedSplit.Grid.Tracks.exists_of_function
#print axioms Quadrisecants.LiftedSplit.Grid.Dyadic.tracks
#print axioms Quadrisecants.LiftedSplit.Grid.coord_parent
#print axioms Quadrisecants.LiftedSplit.Grid.cell_parent
#print axioms Quadrisecants.LiftedSplit.Grid.cell_children
#print axioms Quadrisecants.LiftedSplit.Grid.cells_constant
#print axioms Quadrisecants.LiftedSplit.Grid.represent_cubes
#print axioms Quadrisecants.LiftedSplit.Grid.Represents.support
#print axioms Quadrisecants.LiftedSplit.Grid.Represents.restrict
#print axioms Quadrisecants.LiftedSplit.Grid.Represents.eq_zero_iff
#print axioms Quadrisecants.LiftedSplit.Grid.supported_faces_iff
#print axioms Quadrisecants.LiftedSplit.Grid.SupportedIn.represents
#print axioms Quadrisecants.LiftedSplit.Grid.SupportedIn.locally_constant
#print axioms Quadrisecants.LiftedSplit.Grid.SupportedIn.eventually_constant
#print axioms Quadrisecants.LiftedSplit.Grid.SupportedIn.zero_iff
#print axioms Quadrisecants.LiftedSplit.Grid.Represents.refine
#print axioms Quadrisecants.LiftedSplit.Grid.SupportedIn.refine_value
#print axioms Quadrisecants.LiftedSplit.Grid.cube_values_onto
#print axioms Quadrisecants.LiftedSplit.Grid.supportedIn_iff
#print axioms Quadrisecants.LiftedSplit.Grid.supportedIn_self
#print axioms Quadrisecants.LiftedSplit.Grid.compact_chainSupport
#print axioms Quadrisecants.LiftedSplit.Grid.SupportedIn.mono
#print axioms Quadrisecants.LiftedSplit.Grid.SupportedIn.add
#print axioms Quadrisecants.LiftedSplit.Grid.SupportedIn.neg
#print axioms Quadrisecants.LiftedSplit.Grid.SupportedIn.sub
#print axioms Quadrisecants.LiftedSplit.Grid.SupportedIn.zero
#print axioms Quadrisecants.LiftedSplit.Grid.SupportedIn.vanish
#print axioms Quadrisecants.LiftedSplit.Grid.SupportedIn.cube_boundary
#print axioms Quadrisecants.LiftedSplit.Grid.SupportedIn.face_boundary
#print axioms Quadrisecants.LiftedSplit.Grid.SupportedIn.edge_boundary
#print axioms Quadrisecants.LiftedSplit.Grid.chainSupport_boundary
#print axioms Quadrisecants.LiftedSplit.Grid.chainSupport_faceBoundary
#print axioms Quadrisecants.LiftedSplit.Grid.chainSupport_edgeBoundary
#print axioms Quadrisecants.LiftedSplit.Grid.Axis.index_injective
#print axioms Quadrisecants.LiftedSplit.Grid.coord_tip
#print axioms Quadrisecants.LiftedSplit.Grid.coord_below
#print axioms Quadrisecants.LiftedSplit.Grid.vertex_le_tip
#print axioms Quadrisecants.LiftedSplit.Grid.vertexCell_edge
#print axioms Quadrisecants.LiftedSplit.Grid.tipCell_edge
#print axioms Quadrisecants.LiftedSplit.Grid.faceCell_cell
#print axioms Quadrisecants.LiftedSplit.Grid.faceCell_below
#print axioms Quadrisecants.LiftedSplit.Grid.mem_faceCell
#print axioms Quadrisecants.LiftedSplit.Grid.edgeCell_cell
#print axioms Quadrisecants.LiftedSplit.Grid.edgeCell_face
#print axioms Quadrisecants.LiftedSplit.Grid.edgeCell_face_below
#print axioms Quadrisecants.LiftedSplit.Grid.edgeCell_compact
#print axioms Quadrisecants.LiftedSplit.Grid.edgeCell_convex
#print axioms Quadrisecants.LiftedSplit.Grid.edgeCell_nonempty
#print axioms Quadrisecants.LiftedSplit.Grid.faceCell_compact
#print axioms Quadrisecants.LiftedSplit.Grid.faceCell_convex
#print axioms Quadrisecants.LiftedSplit.Grid.faceCell_nonempty
#print axioms Quadrisecants.LiftedSplit.Grid.chainSupport_iterate
#print axioms Quadrisecants.LiftedSplit.Grid.chainSupport_eventually
#print axioms Quadrisecants.LiftedSplit.Grid.split_on_cells
#print axioms Quadrisecants.LiftedSplit.Grid.eventually_split_support
#print axioms Quadrisecants.LiftedSplit.Grid.vertexCell_compact
#print axioms Quadrisecants.LiftedSplit.Grid.split_cube
#print axioms Quadrisecants.LiftedSplit.Grid.split_face
#print axioms Quadrisecants.LiftedSplit.Grid.split_edge
#print axioms Quadrisecants.LiftedSplit.Grid.split_vertex
#print axioms Quadrisecants.LiftedSplit.Grid.coord_corner
#print axioms Quadrisecants.LiftedSplit.Grid.vertex_corner
#print axioms Quadrisecants.LiftedSplit.Grid.vertexCell_corner
#print axioms Quadrisecants.LiftedSplit.Grid.faceCell_parent
#print axioms Quadrisecants.LiftedSplit.Grid.edgeCell_first
#print axioms Quadrisecants.LiftedSplit.Grid.edgeCell_second
#print axioms Quadrisecants.LiftedSplit.Grid.edgeCell_parent
#print axioms Quadrisecants.LiftedSplit.Grid.edgeCell_children
#print axioms Quadrisecants.LiftedSplit.Grid.external_iff_coord
#print axioms Quadrisecants.LiftedSplit.Grid.faceCell_children
#print axioms Quadrisecants.LiftedSplit.Grid.mem_chainSupport
#print axioms Quadrisecants.LiftedSplit.Grid.chainSupport_refineCube
#print axioms Quadrisecants.LiftedSplit.Grid.chainSupport_refineFace
#print axioms Quadrisecants.LiftedSplit.Grid.refineEdge_tip_corner
#print axioms Quadrisecants.LiftedSplit.Grid.chainSupport_refineEdge
#print axioms Quadrisecants.LiftedSplit.Grid.chainSupport_refineVertex
#print axioms Quadrisecants.LiftedSplit.Grid.supportedIn_refineCube_iff
#print axioms Quadrisecants.LiftedSplit.Grid.SupportedIn.cube_refine
#print axioms Quadrisecants.LiftedSplit.Grid.supportedIn_refineFace_iff
#print axioms Quadrisecants.LiftedSplit.Grid.SupportedIn.face_refine
#print axioms Quadrisecants.LiftedSplit.Grid.supportedIn_refineEdge_iff
#print axioms Quadrisecants.LiftedSplit.Grid.SupportedIn.edge_refine
#print axioms Quadrisecants.LiftedSplit.Grid.supportedIn_refineVertex_iff
#print axioms Quadrisecants.LiftedSplit.Grid.SupportedIn.vertex_refine
#print axioms Quadrisecants.Indicate.relators
#print axioms Quadrisecants.Indicate.Lifts.indicable
#print axioms Quadrisecants.Indicate.compact_presentation
#print axioms Quadrisecants.Indicate.of_cofinal
#print axioms Quadrisecants.Indicate.inc_comp
#print axioms Quadrisecants.Indicate.compact_loop
#print axioms Quadrisecants.Indicate.compact_eq
#print axioms Quadrisecants.Indicate.compact_generators
#print axioms Quadrisecants.Indicate.of_cut
#print axioms Quadrisecants.Indicate.finite_faces
#print axioms Quadrisecants.Indicate.of_grid
#print axioms Quadrisecants.Indicate.of_bounded
#print axioms Quadrisecants.Indicate.relation_spine
#print axioms Quadrisecants.Indicate.spine_indicable
#print axioms Quadrisecants.Indicate.exists_close
#print axioms Quadrisecants.Indicate.Close.box
#print axioms Quadrisecants.Indicate.Close.product
#print axioms Quadrisecants.Indicate.Close.factors
#print axioms Quadrisecants.Indicate.cyclic_indicable
#print axioms Quadrisecants.Indicate.cyclic_exact
#print axioms Quadrisecants.Indicate.spine_injective
#print axioms Quadrisecants.Indicate.model_boundary
#print axioms Quadrisecants.Indicate.Tower.independent
#print axioms Quadrisecants.Indicate.spine_tower
#print axioms Quadrisecants.Indicate.Squares.Independent.inter
#print axioms Quadrisecants.Indicate.criterion_of_spines
#print axioms Quadrisecants.Indicate.Squares.Independent.restrict
#print axioms Quadrisecants.Indicate.Squares.ordinary_twist
#print axioms Quadrisecants.Indicate.Squares.gather_single
#print axioms Quadrisecants.Indicate.Squares.cover_boundary
#print axioms Quadrisecants.Indicate.Squares.Independent.cover
#print axioms Quadrisecants.Indicate.Squares.Independent.cyclic
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.mem_anchor
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.incident_vert
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.mem_star
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.star_vert
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.rule_exact
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.rule_primitive
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.traces_exist
#print axioms Quadrisecants.LiftedSplit.Bar.range_d₂
#print axioms Quadrisecants.LiftedSplit.Bar.zero_iff
#print axioms Quadrisecants.LiftedSplit.Bar.d₁_d₂
#print axioms Quadrisecants.LiftedSplit.Bar.d₂_d₃
#print axioms Quadrisecants.LiftedSplit.Bar.d₂_triangle
#print axioms Quadrisecants.LiftedSplit.separate
#print axioms Quadrisecants.LiftedSplit.caps_vanish
#print axioms Quadrisecants.LiftedSplit.Caps.vanish
#print axioms Quadrisecants.LiftedSplit.of_caps
#print axioms Quadrisecants.LiftedSplit.cone₂_cone₃
#print axioms Quadrisecants.LiftedSplit.signed_mkQ
#print axioms Quadrisecants.LiftedSplit.cycleInjective_of_h₂zero
#print axioms Quadrisecants.LiftedSplit.of_cone
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.project_eq
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.walk_self
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.move_square
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.Box.positive
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.tip_ne
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.Box.leg_eq
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.Box.walk_eq
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.Box.triangle
#print axioms Quadrisecants.LiftedSplit.Grid.step_outside
#print axioms Quadrisecants.LiftedSplit.Grid.ConnectedOutside.escapes
#print axioms Quadrisecants.LiftedSplit.Grid.ordinary_exact
#print axioms Quadrisecants.LiftedSplit.Grid.lower_face
#print axioms Quadrisecants.LiftedSplit.Grid.pivots
#print axioms Quadrisecants.LiftedSplit.Grid.twisted_exact
#print axioms Quadrisecants.LiftedSplit.Grid.boundary_injective
#print axioms Quadrisecants.LiftedSplit.Grid.closed_boundary
#print axioms Quadrisecants.LiftedSplit.Grid.closed_iff
#print axioms Quadrisecants.LiftedSplit.Grid.Region.mem_cycles
#print axioms Quadrisecants.LiftedSplit.Grid.Region.fills
#print axioms Quadrisecants.LiftedSplit.Grid.Region.degree_apply
#print axioms Quadrisecants.LiftedSplit.Grid.Region.degree_surjective
#print axioms Quadrisecants.LiftedSplit.Grid.Region.degree_zero_iff
#print axioms Quadrisecants.LiftedSplit.Grid.Region.degreeEquiv_mk
#print axioms Quadrisecants.LiftedSplit.Grid.Region.degree_transfer
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.LoopModel.realize_equiv
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.faces_of_cube
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.common_mesh
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.trace_spec
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.Deformation.moves
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.Deformation.product
#print axioms Quadrisecants.LiftedSplit.from_support
#print axioms Quadrisecants.LiftedSplit.side_filling
#print axioms Quadrisecants.LiftedSplit.Realization.caps
#print axioms Quadrisecants.LiftedSplit.caps_of_finite
#print axioms Quadrisecants.LiftedSplit.of_finite
#print axioms Quadrisecants.LiftedSplit.Grid.grad_finite
#print axioms Quadrisecants.LiftedSplit.Grid.boundary_apply
#print axioms Quadrisecants.LiftedSplit.Grid.enclosed
#print axioms Quadrisecants.LiftedSplit.Grid.primitive_zero
#print axioms Quadrisecants.LiftedSplit.Grid.primitive_x
#print axioms Quadrisecants.LiftedSplit.Grid.vanishes
#print axioms Quadrisecants.LiftedSplit.Grid.primitive_y
#print axioms Quadrisecants.LiftedSplit.Grid.primitive_z
#print axioms Quadrisecants.LiftedSplit.Grid.primitive_finite
#print axioms Quadrisecants.LiftedSplit.Grid.fill
#print axioms Quadrisecants.LiftedSplit.Grid.fill_over
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.matched_corner
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.ArbitrarilyFine.realization
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.ArbitrarilyFine.periods
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.flat_of_squares
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.bounds_moves
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.chains_single
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.triangle
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.read_compatible
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.forget_range
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.LoopModel.toPathModel
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.LoopModel.realize
#print axioms Quadrisecants.LiftedSplit.Chains.outside_edge_of_incidence
#print axioms Quadrisecants.LiftedSplit.Chains.OutsideConnected.escapes
#print axioms Quadrisecants.LiftedSplit.Chains.filling_supported
#print axioms Quadrisecants.LiftedSplit.Chains.ordinary_subcomplex
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.PathModel.fine
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.PathModel.realize
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.near_eventually
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.Traces.in_group
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.bridge_inside
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.Traces.read
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.lift_adjusted
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.adjusted_square
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.trace_read
#print axioms Quadrisecants.LiftedSplit.Grid.finite_region
#print axioms Quadrisecants.LiftedSplit.Grid.connected_region
#print axioms Quadrisecants.LiftedSplit.Grid.onSide_of_cell
#print axioms Quadrisecants.LiftedSplit.Grid.region_split
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.compatible_roads
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.read_lift
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.read_split
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.read_convex
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.read_loop
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.line_mem
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.vertex_vert
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.leg_adj_x
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.walk_induction
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.edgeLine_mem
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.Rule.Exact.line_eq
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.Rule.Exact.walk_eq
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.Rule.square
#print axioms Quadrisecants.LiftedSplit.Chains.reduce_apply
#print axioms Quadrisecants.LiftedSplit.Chains.reduce_mapRange
#print axioms Quadrisecants.LiftedSplit.Chains.reduce_comp
#print axioms Quadrisecants.LiftedSplit.Chains.reduce_surjective
#print axioms Quadrisecants.LiftedSplit.Chains.unit_triangular
#print axioms Quadrisecants.LiftedSplit.Chains.joint
#print axioms Quadrisecants.LiftedSplit.Chains.two_dimensional
#print axioms Quadrisecants.LiftedSplit.Chains.three_dimensional
#print axioms Quadrisecants.LiftedSplit.Chains.collapse
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.Traces.increment
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.Traces.along
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.traces_const
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.Traces.square
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.Traces.concat
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.weight_unit
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.weight_one
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.weight_comm
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.d_single
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.shell_apply
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.shell_zero
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.shell_unit
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.rim_shell
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.ordinary_d
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.faceMap_single
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.cubeMap_single
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.extends_shell
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.complex
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.reduce_domain
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.cycles
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.aug_shell
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.incidence
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.supported
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.Moves.eval
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.endpoint
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.chain_mul
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.chain_edge
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.chain_rim
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.bounds_of_moves
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.reads_chain
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.reads_rim
#print axioms Quadrisecants.Mesh.lift_apply
#print axioms Quadrisecants.Mesh.chains_map
#print axioms Quadrisecants.Mesh.Complex.cycle₂
#print axioms Quadrisecants.Mesh.Complex.cycle₁
#print axioms Quadrisecants.Mesh.Complex.bound₂
#print axioms Quadrisecants.Mesh.Complex.bound₁
#print axioms Quadrisecants.Mesh.Complex.supported₂
#print axioms Quadrisecants.Mesh.Complex.supported₁
#print axioms Quadrisecants.Mesh.Complex.closed₂
#print axioms Quadrisecants.Mesh.Complex.closed₁
#print axioms Quadrisecants.Mesh.model_localZero
#print axioms Quadrisecants.Mesh.Complex.connect_exists
#print axioms Quadrisecants.Mesh.Complex.Connect.unique
#print axioms Quadrisecants.Mesh.Complex.Connect.add
#print axioms Quadrisecants.Mesh.Complex.delta_spec
#print axioms Quadrisecants.Mesh.Complex.separated
#print axioms Quadrisecants.Mesh.Complex.glue
#print axioms Quadrisecants.Mesh.Model.mk_surjective
#print axioms Quadrisecants.Mesh.Model.mk_zero_iff
#print axioms Quadrisecants.Mesh.Model.mk_eq_iff
#print axioms Quadrisecants.Mesh.Model.map_mk
#print axioms Quadrisecants.Mesh.Complex.bd_eq
#print axioms Quadrisecants.Mesh.Complex.natural
#print axioms Quadrisecants.Mesh.Complex.exact₁
#print axioms Quadrisecants.Mesh.Complex.exact₂
#print axioms Quadrisecants.Mesh.stage_add
#print axioms Quadrisecants.Mesh.stage_mem
#print axioms Quadrisecants.Mesh.stage_eq
#print axioms Quadrisecants.Mesh.chains_mono
#print axioms Quadrisecants.Mesh.chains_inter
#print axioms Quadrisecants.Mesh.chains_split
#print axioms Quadrisecants.VanKampen.CollarCover.pushout_along
#print axioms Quadrisecants.Family.OpenCut.localCover
#print axioms Quadrisecants.Family.OpenCut.wholeCover
#print axioms Quadrisecants.Family.OpenCut.of_overlap
#print axioms Quadrisecants.Family.OpenCut.of_point
#print axioms Quadrisecants.VanKampen.CollarCover.restrict_cover
#print axioms Quadrisecants.VanKampen.CollarCover.restrict_first
#print axioms Quadrisecants.VanKampen.CollarCover.restrict_second
#print axioms Quadrisecants.VanKampen.CollarCover.restrict_ambient
#print axioms Quadrisecants.VanKampen.CollarCover.realize_along
#print axioms Quadrisecants.Family.OpenCut.periods_along
#print axioms Quadrisecants.Family.OpenCut.finite_range_along
#print axioms Quadrisecants.Family.OpenCut.finite_range_seam
#print axioms Quadrisecants.Family.OpenCut.finite_range
#print axioms Quadrisecants.Family.OpenCut.finite_range_of_grid
#print axioms Quadrisecants.PolygonGroup.moves_iff
#print axioms Quadrisecants.PolygonGroup.Class.equiv_apply
#print axioms Quadrisecants.PolygonGroup.Class.equiv_natural
#print axioms Quadrisecants.PolygonGroup.loopEquiv_apply
#print axioms Quadrisecants.PolygonGroup.loopEquiv_natural
#print axioms Quadrisecants.PolygonGroup.abelianLoop_of
#print axioms Quadrisecants.PolygonGroup.abelianLoop_injective
#print axioms Quadrisecants.PolygonGroup.abelianEquiv_of
#print axioms Quadrisecants.PolygonGroup.abelianEquiv_natural
#print axioms Quadrisecants.PolygonGroup.Class.based_trans
#print axioms Quadrisecants.PolygonGroup.Class.based_nil
#print axioms Quadrisecants.PolygonGroup.Class.based_injective
#print axioms Quadrisecants.PolygonGroup.boundary_single
#print axioms Quadrisecants.PolygonGroup.boundary_face
#print axioms Quadrisecants.PolygonGroup.Supported.mono
#print axioms Quadrisecants.PolygonGroup.Supported.zero
#print axioms Quadrisecants.PolygonGroup.Supported.single
#print axioms Quadrisecants.PolygonGroup.Supported.add
#print axioms Quadrisecants.PolygonGroup.Supported.neg
#print axioms Quadrisecants.PolygonGroup.Supported.sub
#print axioms Quadrisecants.PolygonGroup.cycles_mono
#print axioms Quadrisecants.PolygonGroup.boundaries_mono
#print axioms Quadrisecants.PolygonGroup.face_mem
#print axioms Quadrisecants.PolygonGroup.boundaries_le_cycles
#print axioms Quadrisecants.PolygonGroup.Walk.supported
#print axioms Quadrisecants.PolygonGroup.Walk.boundary_chain
#print axioms Quadrisecants.PolygonGroup.Chart.opens
#print axioms Quadrisecants.PolygonGroup.Chart.cover
#print axioms Quadrisecants.PolygonGroup.Chart.contains
#print axioms Quadrisecants.PolygonGroup.Class.surjective
#print axioms Quadrisecants.PolygonGroup.transfer_convex_zero
#print axioms Quadrisecants.PolygonGroup.transfer_point_zero
#print axioms Quadrisecants.PolygonGroup.cone_zero
#print axioms Quadrisecants.PolygonGroup.zero_of_cones
#print axioms Quadrisecants.PolygonGroup.convex_zero
#print axioms Quadrisecants.PolygonGroup.loop_realize
#print axioms Quadrisecants.PolygonGroup.loop_mul
#print axioms Quadrisecants.PolygonGroup.loop_natural
#print axioms Quadrisecants.PolygonGroup.loop_onto
#print axioms Quadrisecants.PolygonGroup.loop_kernel
#print axioms Quadrisecants.PolygonGroup.Edge.mono
#print axioms Quadrisecants.PolygonGroup.Triangle.mono
#print axioms Quadrisecants.PolygonGroup.Moves.map
#print axioms Quadrisecants.PolygonGroup.Walk.realize_map
#print axioms Quadrisecants.PolygonGroup.Class.map_mk
#print axioms Quadrisecants.PolygonGroup.Class.map_edge
#print axioms Quadrisecants.PolygonGroup.Class.map_nil
#print axioms Quadrisecants.PolygonGroup.Class.map_trans
#print axioms Quadrisecants.PolygonGroup.Class.realize_map
#print axioms Quadrisecants.PolygonGroup.Edge.stays
#print axioms Quadrisecants.PolygonGroup.eq_of_convex
#print axioms Quadrisecants.PolygonGroup.compose_of_convex
#print axioms Quadrisecants.PolygonGroup.Moves.sound
#print axioms Quadrisecants.PolygonGroup.Class.realize_mk
#print axioms Quadrisecants.PolygonGroup.Class.realize_nil
#print axioms Quadrisecants.PolygonGroup.Class.realize_edge
#print axioms Quadrisecants.PolygonGroup.Class.realize_trans
#print axioms Quadrisecants.PolygonGroup.Period.integral_chain
#print axioms Quadrisecants.PolygonGroup.Period.boundary_zero
#print axioms Quadrisecants.PolygonGroup.Period.based_loop
#print axioms Quadrisecants.PolygonGroup.Period.detect
#print axioms Quadrisecants.PolygonGroup.cone_avoids_point
#print axioms Quadrisecants.PolygonGroup.point_zero
#print axioms Quadrisecants.PolygonGroup.Class.homology_surjective
#print axioms Quadrisecants.PolygonGroup.Chart.ray
#print axioms Quadrisecants.PolygonGroup.Chart.label_step
#print axioms Quadrisecants.PolygonGroup.Chart.system
#print axioms Quadrisecants.PolygonGroup.Chart.transport_edge
#print axioms Quadrisecants.PolygonGroup.Chart.transport_realize
#print axioms Quadrisecants.PolygonGroup.Class.injective
#print axioms Quadrisecants.PolygonGroup.Edge.refl
#print axioms Quadrisecants.PolygonGroup.Edge.symm
#print axioms Quadrisecants.PolygonGroup.Edge.of_convex
#print axioms Quadrisecants.PolygonGroup.Triangle.of_convex
#print axioms Quadrisecants.PolygonGroup.Class.eq
#print axioms Quadrisecants.PolygonGroup.Class.induction
#print axioms Quadrisecants.PolygonGroup.Class.mk_trans
#print axioms Quadrisecants.PolygonGroup.Class.nil_trans
#print axioms Quadrisecants.PolygonGroup.Class.trans_nil
#print axioms Quadrisecants.PolygonGroup.Class.assoc
#print axioms Quadrisecants.PolygonGroup.Class.stationary
#print axioms Quadrisecants.PolygonGroup.Class.backtrack
#print axioms Quadrisecants.PolygonGroup.Class.triangle
#print axioms Quadrisecants.PolygonGroup.Class.exists_reverse
#print axioms Quadrisecants.PolygonGroup.Class.trans_reverse
#print axioms Quadrisecants.PolygonGroup.Class.reverse_trans
#print axioms Quadrisecants.PolygonGroup.Class.cancel_left
#print axioms Quadrisecants.PolygonGroup.Class.cancel_right
#print axioms Quadrisecants.PolygonGroup.reduce_zero
#print axioms Quadrisecants.PolygonGroup.reduce_eq
#print axioms Quadrisecants.PolygonGroup.reduce_triangle
#print axioms Quadrisecants.PolygonGroup.reduce_constant
#print axioms Quadrisecants.PolygonGroup.Moves.reduce_eq
#print axioms Quadrisecants.PolygonGroup.Walk.chain_map
#print axioms Quadrisecants.PolygonGroup.Class.weight_mk
#print axioms Quadrisecants.PolygonGroup.Class.weight_nil
#print axioms Quadrisecants.PolygonGroup.Class.weight_edge
#print axioms Quadrisecants.PolygonGroup.Class.weight_trans
#print axioms Quadrisecants.PolygonGroup.Class.weight_reverse
#print axioms Quadrisecants.PolygonGroup.Class.homology_mk
#print axioms Quadrisecants.PolygonGroup.Class.homology_eq
#print axioms Quadrisecants.PolygonGroup.Class.homology_zero
#print axioms Quadrisecants.PolygonGroup.Class.homology_trans
#print axioms Quadrisecants.PolygonGroup.Class.homology_map
#print axioms Quadrisecants.PuncturedFree.disk
#print axioms Quadrisecants.PuncturedFree.boundary
#print axioms Quadrisecants.PuncturedFree.free
#print axioms Quadrisecants.PuncturedFree.punctured
#print axioms Quadrisecants.PuncturedFree.annulus
#print axioms Quadrisecants.PuncturedFree.annulus_step
#print axioms Quadrisecants.PuncturedFree.exterior
#print axioms Quadrisecants.PuncturedFree.invert
#print axioms Quadrisecants.BoundaryGrid.Stage.Refines.membership
#print axioms Quadrisecants.PuncturedFree.move
#print axioms Quadrisecants.PuncturedFree.Shell.gt
#print axioms Quadrisecants.PuncturedFree.Shell.pos
#print axioms Quadrisecants.PuncturedFree.Shell.radial_dist
#print axioms Quadrisecants.PuncturedFree.Shell.recover
#print axioms Quadrisecants.PuncturedFree.Shell.slide
#print axioms Quadrisecants.PuncturedFree.connected
#print axioms Quadrisecants.PuncturedFree.separate
#print axioms Quadrisecants.PuncturedFree.split
#print axioms Quadrisecants.Separator.jump_eq
#print axioms Quadrisecants.Separator.transitions
#print axioms Quadrisecants.Separator.coordinates
#print axioms Quadrisecants.Separator.Band.cut
#print axioms Quadrisecants.smallCuts_of_bands
#print axioms Quadrisecants.Separator.ConstantOnPieces.eq
#print axioms Quadrisecants.Separator.total_one
#print axioms Quadrisecants.Separator.different
#print axioms Quadrisecants.Trace.System.parallel_section
#print axioms Quadrisecants.Separator.ConstantOnPieces.open_part
#print axioms Quadrisecants.Separator.Band.select
#print axioms Quadrisecants.Wild.straightening_of_cuts
#print axioms Quadrisecants.Wild.infinite_of_cuts
#print axioms Quadrisecants.Wild.infinite_of_bands
#print axioms Quadrisecants.LiftedSplit.Grid.complex
#print axioms Quadrisecants.Mesh.Complex.mv
#print axioms Quadrisecants.PolygonGroup.hurewicz
#print axioms Quadrisecants.Family.ArcRegion.abelianEquiv
#print axioms Quadrisecants.LiftedSplit.Grid.Twist.LoopModel.of_equiv
