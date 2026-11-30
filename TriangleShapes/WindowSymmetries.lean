module

public import TriangleShapes.WindowCounting
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Real window symmetries for changing the anchor of a triangle. -/

public section

open MeasureTheory Set

namespace TriangleShapes

noncomputable section

/-- Change the anchor from `0` to `u`, sending `(u,v)` to `(-u,v-u)`. -/
def firstAnchor : DifferenceCoordinates →ₗ[ℝ] DifferenceCoordinates :=
  Matrix.toLin' !![-1, 0, 0, 0; 0, -1, 0, 0; -1, 0, 1, 0; 0, -1, 0, 1]

/-- Exchange the second and third vertices, keeping the anchor at `0`. -/
def swapVectors : DifferenceCoordinates →ₗ[ℝ] DifferenceCoordinates :=
  Matrix.toLin' !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]

theorem firstAnchor_apply (p : DifferenceCoordinates) :
    firstAnchor p = ![-p 0, -p 1, p 2 - p 0, p 3 - p 1] := by
  ext i
  fin_cases i <;>
    simp [firstAnchor, Matrix.toLin'_apply', Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      sub_eq_add_neg, add_comm]

theorem swapVectors_apply (p : DifferenceCoordinates) :
    swapVectors p = ![p 2, p 3, p 0, p 1] := by
  ext i
  fin_cases i <;> simp [swapVectors, Matrix.toLin'_apply', Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private theorem firstAnchor_involutive : Function.Involutive firstAnchor := by
  intro p
  rw [firstAnchor_apply, firstAnchor_apply]
  ext i
  fin_cases i <;> simp

private theorem swapVectors_involutive : Function.Involutive swapVectors := by
  intro p
  rw [swapVectors_apply, swapVectors_apply]
  ext i
  fin_cases i <;> simp

private theorem volume_preimage_of_linear_involutive
    (f : DifferenceCoordinates →ₗ[ℝ] DifferenceCoordinates) (hf : Function.Involutive f)
    (s : Set DifferenceCoordinates) : volume (f ⁻¹' s) = volume s := by
  have hcomp : f.comp f = LinearMap.id := LinearMap.ext hf
  have hsquare : f.det ^ 2 = 1 := by
    simpa only [pow_two, LinearMap.det_comp, LinearMap.det_id] using congrArg LinearMap.det hcomp
  have habs : |f.det| = 1 := by
    have h : f.det ^ 2 = (1 : ℝ) ^ 2 := by simpa using hsquare
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with hpos | hneg
    · simp [hpos]
    · simp [hneg]
  have hdet : f.det ≠ 0 := by
    intro hzero
    simp [hzero] at hsquare
  rw [Measure.addHaar_preimage_linearMap volume hdet, abs_inv, habs]
  simp

theorem volume_preimage_firstAnchor (s : Set DifferenceCoordinates) :
    volume (firstAnchor ⁻¹' s) = volume s :=
  volume_preimage_of_linear_involutive firstAnchor firstAnchor_involutive s

theorem volume_preimage_swapVectors (s : Set DifferenceCoordinates) :
    volume (swapVectors ⁻¹' s) = volume s :=
  volume_preimage_of_linear_involutive swapVectors swapVectors_involutive s

theorem firstAnchor_mem_spanWindow {r : ℝ} {p : DifferenceCoordinates} :
    firstAnchor p ∈ spanWindow r ↔ p ∈ spanWindow r := by
  have hmem (q : DifferenceCoordinates) (hq : q ∈ spanWindow r) : firstAnchor q ∈ spanWindow r := by
    obtain ⟨hcoord, hx, hy⟩ := mem_spanWindow.mp hq
    apply mem_spanWindow.mpr
    rw [firstAnchor_apply]
    refine ⟨fun i ↦ ?_, ?_, ?_⟩
    · fin_cases i
      · simpa using hcoord 0
      · simpa using hcoord 1
      · simpa [abs_sub_comm] using hx
      · simpa [abs_sub_comm] using hy
    · change |-q 0 - (q 2 - q 0)| ≤ r
      rw [show -q 0 - (q 2 - q 0) = -q 2 by ring, abs_neg]
      exact hcoord 2
    · change |-q 1 - (q 3 - q 1)| ≤ r
      rw [show -q 1 - (q 3 - q 1) = -q 3 by ring, abs_neg]
      exact hcoord 3
  exact ⟨fun h ↦ firstAnchor_involutive p ▸ hmem _ h, hmem p⟩

theorem swapVectors_mem_spanWindow {r : ℝ} {p : DifferenceCoordinates} :
    swapVectors p ∈ spanWindow r ↔ p ∈ spanWindow r := by
  have hmem (q : DifferenceCoordinates) (hq : q ∈ spanWindow r) : swapVectors q ∈ spanWindow r := by
    obtain ⟨hcoord, hx, hy⟩ := mem_spanWindow.mp hq
    apply mem_spanWindow.mpr
    rw [swapVectors_apply]
    refine ⟨fun i ↦ ?_, ?_, ?_⟩
    · fin_cases i
      · exact hcoord 2
      · exact hcoord 3
      · exact hcoord 0
      · exact hcoord 1
    · simpa [abs_sub_comm] using hx
    · simpa [abs_sub_comm] using hy
  exact ⟨fun h ↦ swapVectors_involutive p ▸ hmem _ h, hmem p⟩

#print axioms volume_preimage_firstAnchor
#print axioms volume_preimage_swapVectors
#print axioms firstAnchor_mem_spanWindow
#print axioms swapVectors_mem_spanWindow

end

end TriangleShapes
