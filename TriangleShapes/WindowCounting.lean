module

public import Mathlib.Analysis.BoxIntegral.UnitPartition
public import Mathlib.Analysis.Convex.Measure

/-!
The ordinary lattice-counting limit for the four-coordinate window of anchored triangles.
Coordinates 0 and 1 encode the first difference vector, and 2 and 3 the second.
-/

public section

open Bornology Filter MeasureTheory Set
open scoped Pointwise Topology

namespace TriangleShapes

noncomputable section

/-- The ordered real coordinates of two planar difference vectors. -/
abbrev DifferenceCoordinates := Fin 4 → ℝ

private def coord (i : Fin 4) : DifferenceCoordinates →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

/-- All three edge vectors of an anchored triangle have coordinate magnitudes at most `r`. -/
def spanWindow (r : ℝ) : Set DifferenceCoordinates :=
  Icc (fun _ ↦ -r) (fun _ ↦ r) ∩
    ((coord 0 - coord 2) ⁻¹' Icc (-r) r ∩ (coord 1 - coord 3) ⁻¹' Icc (-r) r)

theorem mem_spanWindow {r : ℝ} {p : DifferenceCoordinates} :
    p ∈ spanWindow r ↔
      (∀ i, |p i| ≤ r) ∧ |p 0 - p 2| ≤ r ∧ |p 1 - p 3| ≤ r := by
  simp only [spanWindow, Set.mem_inter_iff, Set.mem_Icc, Set.mem_preimage, coord,
    Pi.le_def, sub_apply, ContinuousLinearMap.proj_apply, abs_le, forall_and]

/-- The normalized window `K` in the lattice triangle proof. -/
abbrev triangleWindow : Set DifferenceCoordinates := spanWindow 1

theorem smul_mem_spanWindow_iff {r a : ℝ} {p : DifferenceCoordinates} (hr : 0 < r) :
    r • p ∈ spanWindow (r * a) ↔ p ∈ spanWindow a := by
  simp only [mem_spanWindow, Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_pos hr,
    mul_le_mul_iff_right₀ hr]

theorem scaled_triangleWindow {r : ℝ} (hr : 0 < r) : r • triangleWindow = spanWindow r := by
  ext p
  constructor
  · intro hp
    obtain ⟨q, hq, rfl⟩ := Set.mem_smul_set.mp hp
    simpa only [mul_one] using (smul_mem_spanWindow_iff hr).mpr hq
  · intro hp
    have hcancel : r • (r⁻¹ • p) = p := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    refine Set.mem_smul_set.mpr ⟨r⁻¹ • p, ?_, hcancel⟩
    apply (smul_mem_spanWindow_iff hr).mp
    rwa [hcancel, mul_one]

theorem spanWindow_isClosed (r : ℝ) : IsClosed (spanWindow r) := by
  exact isClosed_Icc.inter
    ((isClosed_Icc.preimage (coord 0 - coord 2).continuous).inter
      (isClosed_Icc.preimage (coord 1 - coord 3).continuous))

theorem spanWindow_isBounded (r : ℝ) : IsBounded (spanWindow r) :=
  (isCompact_Icc : IsCompact (Icc (fun _ : Fin 4 ↦ -r) (fun _ ↦ r))).isBounded.subset
    inter_subset_left

theorem spanWindow_convex (r : ℝ) : Convex ℝ (spanWindow r) := by
  exact (convex_Icc _ _).inter
    (((convex_Icc (-r) r).linear_preimage (coord 0 - coord 2).toLinearMap).inter
      ((convex_Icc (-r) r).linear_preimage (coord 1 - coord 3).toLinearMap))

theorem spanWindow_frontier_volume (r : ℝ) : volume (frontier (spanWindow r)) = 0 :=
  (spanWindow_convex r).addHaar_frontier volume

/-- The window contains the four-dimensional cube of side one. -/
theorem one_le_triangleWindow_volume : 1 ≤ volume triangleWindow := by
  let box : Set DifferenceCoordinates := Icc (fun _ ↦ -(1 / 2 : ℝ)) (fun _ ↦ 1 / 2)
  have hsub : box ⊆ triangleWindow := by
    intro p hp
    have hcoord (i : Fin 4) : |p i| ≤ (1 / 2 : ℝ) := abs_le.mpr ⟨hp.1 i, hp.2 i⟩
    have hdiff (i j : Fin 4) : |p i - p j| ≤ (1 : ℝ) := calc
      |p i - p j| ≤ |p i| + |p j| := by
        simpa only [← sub_eq_add_neg, abs_neg] using abs_add_le (p i) (-p j)
      _ ≤ 1 / 2 + 1 / 2 := add_le_add (hcoord i) (hcoord j)
      _ = 1 := by norm_num
    exact mem_spanWindow.mpr ⟨fun i ↦ (hcoord i).trans (by norm_num), hdiff 0 2, hdiff 1 3⟩
  have hbox : volume box = 1 := by
    dsimp only [box]
    rw [Real.volume_Icc_pi]
    norm_num
  rw [← hbox]
  exact measure_mono hsub

/-- The standard integer lattice, embedded in the four real coordinates. -/
@[expose]
def integerGrid : Set DifferenceCoordinates :=
  ↑(Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 4))))

theorem mem_integerGrid {p : DifferenceCoordinates} :
    p ∈ integerGrid ↔ ∀ i, ∃ z : ℤ, (z : ℝ) = p i := by
  simpa [integerGrid] using (BoxIntegral.unitPartition.mem_smul_span_iff (n := 1) (v := p))

private def scaleGridEquiv {r : ℝ} (hr : r ≠ 0) :
    ↑(triangleWindow ∩ r⁻¹ • integerGrid) ≃ ↑(r • triangleWindow ∩ integerGrid) :=
  Equiv.subtypeEquiv (Equiv.smulRight hr) (fun p ↦ by
    simp_rw [Set.mem_inter_iff, Equiv.smulRight_apply, Set.smul_mem_smul_set_iff₀ hr,
      ← Set.mem_inv_smul_set_iff₀ hr])

/-- Count the ordered integer difference pairs by intersecting the dilated body with the grid. -/
@[expose]
def ordinaryWindowCount (n : ℕ) : ℕ :=
  Nat.card ↑((n : ℝ) • triangleWindow ∩ integerGrid)

theorem normalized_window_grid_tendsto :
    Tendsto (fun n : ℕ ↦ (Nat.card ↑(triangleWindow ∩ (n : ℝ)⁻¹ • integerGrid) : ℝ) / n ^ 4)
      atTop (𝓝 (volume.real triangleWindow)) := by
  simpa [integerGrid] using tendsto_card_div_pow_atTop_volume triangleWindow
    (spanWindow_isBounded 1) (spanWindow_isClosed 1).measurableSet (spanWindow_frontier_volume 1)

/-- The unweighted count of ordinary integer difference vectors has the volume limit. -/
theorem ordinary_window_count_tendsto :
    Tendsto (fun n : ℕ ↦ (ordinaryWindowCount n : ℝ) / n ^ 4)
      atTop (𝓝 (volume.real triangleWindow)) := by
  apply Tendsto.congr' _ normalized_window_grid_tendsto
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : n ≠ 0 := Nat.ne_of_gt (Nat.succ_le_iff.mp hn)
  rw [ordinaryWindowCount, Nat.card_congr (scaleGridEquiv (Nat.cast_ne_zero.mpr hn'))]

#print axioms mem_spanWindow
#print axioms scaled_triangleWindow
#print axioms spanWindow_frontier_volume
#print axioms one_le_triangleWindow_volume
#print axioms mem_integerGrid
#print axioms ordinary_window_count_tendsto

end

end TriangleShapes
