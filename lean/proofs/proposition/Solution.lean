import Target
import PlanarProof

open Plane Allocation in
theorem wishpool_solution : wishpool_target_prop := by
  intro n hn G hc _
  constructor
  · intro sat p hp
    exact le_antisymm ((rank_le_edges G p).trans hc.le) (rank_lower hp hn sat)
  exact converse n hn G hc
