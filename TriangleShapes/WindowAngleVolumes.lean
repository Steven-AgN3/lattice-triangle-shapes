module

public import TriangleShapes.TriangleRegions
public import TriangleShapes.WindowSymmetries

/-! The three vertex-angle events inside the window have equal volume and are disjoint. -/

public section

open Bornology MeasureTheory Set
open scoped ENNReal

namespace TriangleShapes

noncomputable section

private def vertexObtuseWindow (i : Fin 3) : Set DifferenceCoordinates :=
  triangleWindow ∩ {p | triangleVertexDot i p < 0}

private theorem dot_atFirstAnchor (p : DifferenceCoordinates) :
    triangleOriginDot (firstAnchor p) = triangleVertexDot 1 p := by
  rw [firstAnchor_apply]
  simp [triangleOriginDot, triangleVertexDot, triangleFirstSq]
  ring

private theorem firstDot_atSwap (p : DifferenceCoordinates) :
    triangleVertexDot 1 (swapVectors p) = triangleVertexDot 2 p := by
  rw [swapVectors_apply]
  simp [triangleVertexDot, triangleFirstSq, triangleSecondSq, triangleOriginDot]
  ring

private theorem first_vertexWindow_eq :
    vertexObtuseWindow 1 = firstAnchor ⁻¹' originObtuseWindow := by
  ext p
  change (p ∈ triangleWindow ∧ triangleVertexDot 1 p < 0) ↔
    firstAnchor p ∈ triangleWindow ∧ triangleOriginDot (firstAnchor p) < 0
  rw [firstAnchor_mem_spanWindow, dot_atFirstAnchor]

private theorem second_vertexWindow_eq :
    vertexObtuseWindow 2 = swapVectors ⁻¹' vertexObtuseWindow 1 := by
  ext p
  change (p ∈ triangleWindow ∧ triangleVertexDot 2 p < 0) ↔
    swapVectors p ∈ triangleWindow ∧ triangleVertexDot 1 (swapVectors p) < 0
  rw [swapVectors_mem_spanWindow, firstDot_atSwap]

private theorem vertexObtuseWindow_volume (i : Fin 3) :
    volume.real (vertexObtuseWindow i) = volume.real originObtuseWindow := by
  fin_cases i
  · rfl
  · change volume.real (vertexObtuseWindow 1) = _
    rw [first_vertexWindow_eq, measureReal_def, volume_preimage_firstAnchor, ← measureReal_def]
  · change volume.real (vertexObtuseWindow 2) = _
    rw [second_vertexWindow_eq, measureReal_def, volume_preimage_swapVectors,
      first_vertexWindow_eq, volume_preimage_firstAnchor, ← measureReal_def]

private theorem vertexObtuseWindow_pairwise :
    Pairwise fun i j ↦ Disjoint (vertexObtuseWindow i) (vertexObtuseWindow j) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro p hp hq
  have hi : triangleVertexDot i p < 0 := hp.2
  have hj : triangleVertexDot j p < 0 := hq.2
  have h₀₁ : 0 ≤ triangleVertexDot 0 p + triangleVertexDot 1 p := by
    change 0 ≤ triangleOriginDot p + (triangleFirstSq p - triangleOriginDot p)
    unfold triangleFirstSq
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  have h₀₂ : 0 ≤ triangleVertexDot 0 p + triangleVertexDot 2 p := by
    change 0 ≤ triangleOriginDot p + (triangleSecondSq p - triangleOriginDot p)
    unfold triangleSecondSq
    nlinarith [sq_nonneg (p 2), sq_nonneg (p 3)]
  have h₁₂ : 0 ≤ triangleVertexDot 1 p + triangleVertexDot 2 p := by
    change 0 ≤ triangleFirstSq p - triangleOriginDot p + (triangleSecondSq p - triangleOriginDot p)
    unfold triangleFirstSq triangleSecondSq triangleOriginDot
    nlinarith [sq_nonneg (p 0 - p 2), sq_nonneg (p 1 - p 3)]
  fin_cases i <;> fin_cases j <;> try exact hij rfl
  all_goals
    simp [triangleVertexDot] at hi hj h₀₁ h₀₂ h₁₂
    linarith

private theorem obtuseWindow_eq_iUnion_sdiff :
    obtuseWindow = (⋃ i, vertexObtuseWindow i) \ {p | triangleDet p = 0} := by
  ext p
  simp only [obtuseWindow, noncollinearWindow, vertexObtuseWindow, Set.mem_inter_iff,
    Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_sdiff]
  exact ⟨fun ⟨⟨hp, hdet⟩, ⟨i, hi⟩⟩ ↦ ⟨⟨i, hp, hi⟩, hdet⟩,
    fun ⟨⟨i, hp, hi⟩, hdet⟩ ↦ ⟨⟨hp, hdet⟩, ⟨i, hi⟩⟩⟩

/-- The union of the three obtuse-angle events has three times the origin event's volume. -/
theorem volume_real_obtuseWindow_eq_three_mul_origin :
    volume.real obtuseWindow = 3 * volume.real originObtuseWindow := by
  have hmeasurable (i : Fin 3) : MeasurableSet (vertexObtuseWindow i) :=
    (spanWindow_isClosed 1).measurableSet.inter
      (isOpen_lt (continuous_triangleVertexDot i) continuous_const).measurableSet
  have hfinite (i : Fin 3) : volume (vertexObtuseWindow i) ≠ ∞ :=
    measure_ne_top_of_subset inter_subset_left (spanWindow_isBounded 1).measure_lt_top.ne
  rw [measureReal_def, obtuseWindow_eq_iUnion_sdiff, measure_sdiff_null volume_triangleDet_zero,
    ← measureReal_def, measureReal_iUnion_fintype vertexObtuseWindow_pairwise hmeasurable hfinite]
  simp [vertexObtuseWindow_volume, Finset.sum_const]

#print axioms volume_real_obtuseWindow_eq_three_mul_origin

end

end TriangleShapes
