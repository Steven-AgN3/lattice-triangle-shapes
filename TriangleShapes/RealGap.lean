module

public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

/-! The comparison of the two real probabilities in the obtuse-event argument. -/

public section

open Filter
open scoped Topology

namespace TriangleShapes

/-- The two constants in the obtuse-event comparison differ by more than `1/810`. -/
theorem obtuse_gap :
    (1 : ℝ) / 810 < (37 : ℝ) / 54 - (9 - 12 * Real.log 2) := by
  linarith [Real.log_two_gt_d9]

/-- Once a real sequence has the obtuse-class limit, it cannot have the area-model limit. -/
theorem not_tendsto_area_obtuse_mass (p : ℕ → ℝ)
    (h : Tendsto p atTop (𝓝 ((37 : ℝ) / 54))) :
    ¬ Tendsto p atTop (𝓝 (9 - 12 * Real.log 2)) := by
  intro hUniform
  have hEq := tendsto_nhds_unique h hUniform
  linarith [obtuse_gap]

#print axioms obtuse_gap
#print axioms not_tendsto_area_obtuse_mass

end TriangleShapes
