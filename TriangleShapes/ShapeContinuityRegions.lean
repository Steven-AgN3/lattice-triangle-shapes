module

public import TriangleShapes.RealShape

/-!
# Continuity regions for the limiting shape law

A continuity set of the pushforward law pulls back to a Jordan region inside
the noncollinear window. Only the window frontier and the preimage of the
target frontier can contribute to the frontier of the restricted preimage.
-/

public section

open Bornology Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TriangleShapes

noncomputable section

/-- The noncollinear points of the window with shape in a given chart set. -/
@[expose]
def shapeTestWindow (s : Set (ℝ × ℝ)) : Set DifferenceCoordinates :=
  noncollinearWindow ∩ realShapeChart ⁻¹' s

theorem shapeTestWindow_subset_window (s : Set (ℝ × ℝ)) : shapeTestWindow s ⊆ triangleWindow :=
  inter_subset_left.trans noncollinearWindow_subset_window

theorem shapeTestWindow_first_ne_zero (s : Set (ℝ × ℝ)) :
    ∀ p ∈ shapeTestWindow s, p 0 ≠ 0 ∨ p 1 ≠ 0 :=
  fun p hp ↦ noncollinearWindow_first_ne_zero p hp.1

theorem shapeTestWindow_measurable {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    MeasurableSet (shapeTestWindow s) :=
  noncollinearWindow_measurable.inter (measurable_realShapeChart hs)

theorem shapeTestWindow_obtuse_eq : shapeTestWindow shapeChartObtuseEvent = obtuseWindow := by
  ext p
  change (p ∈ noncollinearWindow ∧ realShapeChart p ∈ shapeChartObtuseEvent) ↔
    (p ∈ noncollinearWindow ∧ p ∈ ⋃ i, {q | triangleVertexDot i q < 0})
  apply and_congr_right
  intro hp
  rw [Set.mem_iUnion]
  exact realShapeChart_obtuse_iff hp.2

/-- Normalized four-dimensional Lebesgue measure on the noncollinear window. -/
def normalizedWindowMeasure : Measure DifferenceCoordinates :=
  (volume noncollinearWindow)⁻¹ • volume.restrict noncollinearWindow

private theorem noncollinearWindow_volume_ne_zero : volume noncollinearWindow ≠ 0 := by
  intro h
  have hvol := volume_real_noncollinearWindow
  norm_num [measureReal_def, h] at hvol

private theorem noncollinearWindow_volume_ne_top : volume noncollinearWindow ≠ ∞ :=
  measure_ne_top_of_subset noncollinearWindow_subset_window
    (spanWindow_isBounded 1).measure_lt_top.ne

instance : IsProbabilityMeasure normalizedWindowMeasure where
  measure_univ := by
    rw [normalizedWindowMeasure, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel noncollinearWindow_volume_ne_zero noncollinearWindow_volume_ne_top

/-- The same normalized measure as a probability measure. -/
def normalizedWindowLaw : ProbabilityMeasure DifferenceCoordinates :=
  normalizedWindowMeasure.toProbabilityMeasure

theorem coe_normalizedWindowLaw : (normalizedWindowLaw : Measure DifferenceCoordinates) =
    normalizedWindowMeasure := by simp [normalizedWindowLaw]

/-- The limiting shape law is the pushforward of normalized window volume. -/
def limitingShapeLaw : ProbabilityMeasure (ℝ × ℝ) := normalizedWindowLaw.map realShapeChart

/-- Deleting the collinear locus leaves the pushforward of normalized volume unchanged. -/
theorem coe_limitingShapeLaw_eq_map_triangleWindow : (limitingShapeLaw : Measure (ℝ × ℝ)) =
    Measure.map realShapeChart ((volume triangleWindow)⁻¹ • volume.restrict triangleWindow) := by
  have h : noncollinearWindow =ᵐ[volume] triangleWindow := by
    have hdet : ∀ᵐ p ∂(volume : Measure DifferenceCoordinates), triangleDet p ≠ 0 :=
      ae_iff.mpr (by simpa only [not_ne_iff] using volume_triangleDet_zero)
    filter_upwards [hdet] with p hp
    change (p ∈ triangleWindow ∧ triangleDet p ≠ 0) ↔ p ∈ triangleWindow
    exact and_iff_left hp
  rw [limitingShapeLaw, ProbabilityMeasure.toMeasure_map, coe_normalizedWindowLaw,
    normalizedWindowMeasure, volume_noncollinearWindow, Measure.restrict_congr_set h]

theorem limitingShapeLaw_measure_apply {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    (limitingShapeLaw : Measure (ℝ × ℝ)) s =
      (volume noncollinearWindow)⁻¹ * volume (shapeTestWindow s) := by
  rw [limitingShapeLaw, ProbabilityMeasure.toMeasure_map, coe_normalizedWindowLaw,
    Measure.map_apply measurable_realShapeChart hs, normalizedWindowMeasure, smul_apply,
    Measure.restrict_apply (measurable_realShapeChart hs), smul_eq_mul, shapeTestWindow, inter_comm]

theorem limitingShapeLaw_measureReal_apply {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    (limitingShapeLaw : Measure (ℝ × ℝ)).real s = volume.real (shapeTestWindow s) / 9 := by
  rw [measureReal_def, limitingShapeLaw_measure_apply hs, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, volume_real_noncollinearWindow, div_eq_mul_inv, mul_comm]

theorem limitingShapeLaw_sortedSideChart_mass :
    (limitingShapeLaw : Measure (ℝ × ℝ)) sortedSideChart = 1 := by
  have h : shapeTestWindow sortedSideChart = noncollinearWindow :=
    inter_eq_left.mpr fun _ hp ↦ realShapeChart_mem_sortedSideChart hp.2
  rw [limitingShapeLaw_measure_apply sortedSideChart_measurable, h]
  exact ENNReal.inv_mul_cancel noncollinearWindow_volume_ne_zero noncollinearWindow_volume_ne_top

private theorem mem_frontier_of_chart_preimage {p : DifferenceCoordinates} {s : Set (ℝ × ℝ)}
    (hf : ContinuousAt realShapeChart p) (hp : p ∈ frontier (realShapeChart ⁻¹' s)) :
    realShapeChart p ∈ frontier s := by
  have hclosure (t : Set (ℝ × ℝ)) (ht : p ∈ closure (realShapeChart ⁻¹' t)) :
      realShapeChart p ∈ closure t := by
    refine mem_closure_iff_nhds.mpr fun v hv ↦ ?_
    obtain ⟨q, hq⟩ := mem_closure_iff_nhds.mp ht _ (tendsto_def.mp hf _ hv)
    exact ⟨realShapeChart q, hq.1, hq.2⟩
  rw [frontier_eq_closure_inter_closure] at hp ⊢
  exact ⟨hclosure s hp.1, hclosure sᶜ (by simpa only [preimage_compl] using hp.2)⟩

theorem shapeTestWindow_frontier_subset (s : Set (ℝ × ℝ)) :
    frontier (shapeTestWindow s) ⊆ frontier noncollinearWindow ∪ shapeTestWindow (frontier s) := by
  intro p hp
  by_cases hpWindow : p ∈ frontier noncollinearWindow
  · exact Or.inl hpWindow
  · have hclosure : p ∈ closure noncollinearWindow :=
      closure_mono inter_subset_left (frontier_subset_closure hp)
    have hmem : p ∈ noncollinearWindow := interior_subset (by
      by_contra hnot
      exact hpWindow ⟨hclosure, hnot⟩)
    have hpre : p ∈ frontier (realShapeChart ⁻¹' s) := by
      have hUnion := ((frontier_inter_subset noncollinearWindow (realShapeChart ⁻¹' s)).trans
        (union_subset_union inter_subset_left inter_subset_right)) hp
      exact hUnion.resolve_left hpWindow
    exact Or.inr ⟨hmem, mem_frontier_of_chart_preimage (continuousAt_realShapeChart hmem.2) hpre⟩

/-- A continuity set of the limiting law gives a zero-frontier-volume counting region. -/
theorem shapeTestWindow_frontier_volume {s : Set (ℝ × ℝ)}
    (hs : (limitingShapeLaw : Measure (ℝ × ℝ)) (frontier s) = 0) :
    volume (frontier (shapeTestWindow s)) = 0 := by
  rw [limitingShapeLaw_measure_apply isClosed_frontier.measurableSet] at hs
  have hpre : volume (shapeTestWindow (frontier s)) = 0 :=
    (mul_eq_zero.mp hs).resolve_left (by simpa using noncollinearWindow_volume_ne_top)
  exact measure_mono_null (shapeTestWindow_frontier_subset s)
    (measure_union_null noncollinearWindow_frontier_volume hpre)

#print axioms coe_limitingShapeLaw_eq_map_triangleWindow
#print axioms limitingShapeLaw_measureReal_apply
#print axioms limitingShapeLaw_sortedSideChart_mass
#print axioms shapeTestWindow_obtuse_eq
#print axioms shapeTestWindow_frontier_volume

end

end TriangleShapes
