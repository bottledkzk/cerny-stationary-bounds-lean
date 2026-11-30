import CernyBounds.TwoWeights
import CernyBounds.Barrier
import CernyBounds.Example
import CernyBounds.Parity
import CernyBounds.OrbitGrowth
import CernyBounds.JointPath
import CernyBounds.CoreBudget
import CernyBounds.RunLengths

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let results := #[``CernyBounds.rt_le_levels, ``CernyBounds.reset_of_excess,
    ``CernyBounds.reset_of_three_doubled, ``CernyBounds.Benchmark.bound_barrier,
    ``CernyBounds.Benchmark.reset256_correct, ``CernyBounds.Example.quadratic,
    ``CernyBounds.Example.witness_resets, ``CernyBounds.Example.stationary,
    ``CernyBounds.tierSum_closed, ``CernyBounds.same_mass_at_cost,
    ``CernyBounds.rt_le_suffix_tiers, ``CernyBounds.reset_of_suffix_excess,
    ``CernyBounds.reset_of_suffix_excess_two, ``CernyBounds.reset_of_three_doubled_nine,
    ``CernyBounds.Benchmark.suffix_barrier, ``CernyBounds.rt_le_mass_budgets,
    ``CernyBounds.rt_le_parity, ``CernyBounds.even_pre_of_merge, ``CernyBounds.reset_of_short_odd_pair,
    ``CernyBounds.reset_of_short_odd_orbit, ``CernyBounds.reset_of_odd_three_cycle,
    ``CernyBounds.RunLengths.remaining_mass, ``CernyBounds.RunLengths.threshold_two,
    ``CernyBounds.constant_on_pair_orbit, ``CernyBounds.odd_orbit_of_cover, ``CernyBounds.half_mass_on_side,
    ``CernyBounds.JointPath.realize, ``CernyBounds.reset_of_joint_path, ``CernyBounds.bonus_pre_defect,
    ``CernyBounds.PathObstruction.two_gain_nine, ``CernyBounds.outside_size_count,
    ``CernyBounds.core_delay_sum, ``CernyBounds.half_cycle_budget,
    ``CernyBounds.two_vertex_sum, ``CernyBounds.two_vertex_budget]
  for result in results do
    for axiomName in ← collectAxioms result do
      unless allowed.contains axiomName do
        throwError "{result} depends on unexpected axiom {axiomName}"

#print axioms CernyBounds.rt_le_levels
#print axioms CernyBounds.reset_of_excess
#print axioms CernyBounds.reset_of_three_doubled
#print axioms CernyBounds.Benchmark.bound_barrier
#print axioms CernyBounds.Benchmark.reset256_correct
#print axioms CernyBounds.Example.quadratic
#print axioms CernyBounds.rt_le_suffix_tiers
#print axioms CernyBounds.reset_of_suffix_excess
#print axioms CernyBounds.reset_of_suffix_excess_two
#print axioms CernyBounds.reset_of_three_doubled_nine
#print axioms CernyBounds.Benchmark.suffix_barrier
#print axioms CernyBounds.reset_of_short_odd_pair
#print axioms CernyBounds.reset_of_short_odd_orbit
#print axioms CernyBounds.reset_of_odd_three_cycle
#print axioms CernyBounds.RunLengths.remaining_mass
#print axioms CernyBounds.RunLengths.threshold_two
#print axioms CernyBounds.odd_orbit_of_cover
#print axioms CernyBounds.half_mass_on_side
#print axioms CernyBounds.reset_of_joint_path
#print axioms CernyBounds.bonus_pre_defect
#print axioms CernyBounds.PathObstruction.two_gain_nine
#print axioms CernyBounds.outside_size_count
#print axioms CernyBounds.core_delay_sum
#print axioms CernyBounds.half_cycle_budget
#print axioms CernyBounds.two_vertex_sum
#print axioms CernyBounds.two_vertex_budget
