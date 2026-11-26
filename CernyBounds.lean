import CernyBounds.TwoWeights
import CernyBounds.Barrier
import CernyBounds.Example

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
    ``CernyBounds.Benchmark.suffix_barrier]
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
