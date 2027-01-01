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

