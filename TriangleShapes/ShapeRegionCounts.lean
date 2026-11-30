module

public import TriangleShapes.ShapeCounting
public import TriangleShapes.TriangleRegions
public import TriangleShapes.GaussianPrimitiveCount

/-!
# The unweighted obtuse fraction

The weighted count by anchored primitive pairs differs from the shape-class count
times 48 only on the union of the three isosceles loci. That discrepancy vanishes
after normalizing by the fourth power of the square window radius.
-/

@[expose] public section

namespace TriangleShapes

open Filter MeasureTheory Set
open scoped Pointwise Topology

noncomputable section

private theorem primitiveCardinality_eq_shapePairCardinality (B : Set GaussianShape)
    (s : Set DifferenceCoordinates) (hs : s ⊆ triangleWindow) (n : ℕ) (hn : n ≠ 0)
    (hMatch : ∀ p : GaussianPair, (n : ℝ)⁻¹ • gaussianPairCoordinates p ∈ s ↔
      ∃ h : gaussianNoncollinear p, gaussianFits n p ∧ gaussianShapeOf p h ∈ B) :
    gaussianPrimitiveCount s n = (Nat.card (GaussianCountedPairs (n : ℝ) B) : ℝ) := by
  rw [gaussianPrimitiveCount_eq_natCard s hs n hn]
  apply congrArg (fun k : ℕ ↦ (k : ℝ))
  apply Nat.card_congr
  refine ⟨fun p ↦ ?_, fun p ↦ ?_, ?_, ?_⟩
  · have hh := (hMatch p.1).mp p.2.1
    exact ⟨⟨p.1, hh.choose⟩, p.2.2, hh.choose_spec.1, hh.choose_spec.2⟩
  · exact ⟨p.1.1, (hMatch p.1.1).mpr ⟨p.1.2, p.2.2.1, p.2.2.2⟩, p.2.1⟩
  · intro p
    exact Subtype.ext rfl
  · intro p
    exact Subtype.ext (Subtype.ext rfl)

private theorem nonScaleneCardinality_le_isosceles (B : Set GaussianShape) (n : ℕ) (hn : n ≠ 0) :
    (Nat.card {p : GaussianCountedPairs (n : ℝ) B // ¬ gaussianScalene p.1.1} : ℝ) ≤
      gaussianPrimitiveCount isoscelesWindow n := by
  rw [gaussianPrimitiveCount_eq_natCard isoscelesWindow isoscelesWindow_subset_window n hn]
  exact_mod_cast (show _ ≤ _ from by
    let T := {p : GaussianPair // (n : ℝ)⁻¹ • gaussianPairCoordinates p ∈ isoscelesWindow ∧
      IsCoprime p.1 p.2}
    change _ ≤ Nat.card T
    have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    let intoAllPairs : T → GaussianCountedPairs (n : ℝ) Set.univ := fun p ↦
      have hp := (scaled_gaussianPair_mem_isoscelesWindow_iff n hpos p.1).mp p.2.1
      ⟨⟨p.1, hp.2.1⟩, p.2.2, hp.1, trivial⟩
    let : Finite T := Finite.of_injective intoAllPairs
      (fun _ _ eq ↦ Subtype.ext (congrArg (fun p : GaussianCountedPairs (n : ℝ) Set.univ ↦ p.1.1) eq))
    let f : {p : GaussianCountedPairs (n : ℝ) B // ¬ gaussianScalene p.1.1} → T := fun p ↦
      ⟨p.1.1.1, (scaled_gaussianPair_mem_isoscelesWindow_iff n hpos p.1.1.1).mpr
        ⟨p.1.2.2.1, p.1.1.2, p.2⟩, p.1.2.1⟩
    exact Nat.card_le_card_of_injective f fun _ _ eq ↦
      Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun p : T ↦ p.1) eq))))

/-- The shape count in a Jordan region, with the 48-fold fiber size factored in. -/
theorem gaussian_shape_count_normalized_tendsto (B : Set GaussianShape) (s : Set DifferenceCoordinates)
    (hs : s ⊆ triangleWindow) (hfirst : ∀ x ∈ s, x 0 ≠ 0 ∨ x 1 ≠ 0)
    (hsm : MeasurableSet s) (hfrontier : volume (frontier s) = 0)
    (hMatch : ∀ (n : ℕ), n ≠ 0 → ∀ p : GaussianPair,
      (n : ℝ)⁻¹ • gaussianPairCoordinates p ∈ s ↔
        ∃ h : gaussianNoncollinear p, gaussianFits n p ∧ gaussianShapeOf p h ∈ B) :
    Tendsto (fun n : ℕ ↦ (48 * (Nat.card (GaussianCountedShapes (n : ℝ) B) : ℝ)) / (n : ℝ) ^ 4)
      atTop (𝓝 (gaussianPrimitiveDensity * volume.real s)) := by
  have hCount := gaussian_primitive_count_tendsto s hs hfirst hsm hfrontier
  have hBad := gaussian_primitive_count_tendsto isoscelesWindow isoscelesWindow_subset_window
    isoscelesWindow_first_ne_zero isoscelesWindow_measurable isoscelesWindow_frontier_volume
  rw [volume_real_isoscelesWindow, mul_zero] at hBad
  have hUpper : Tendsto (fun n : ℕ ↦ gaussianPrimitiveCount s n / (n : ℝ) ^ 4 +
      48 * (gaussianPrimitiveCount isoscelesWindow n / (n : ℝ) ^ 4))
      atTop (𝓝 (gaussianPrimitiveDensity * volume.real s)) := by
    simpa only [mul_zero, add_zero] using hCount.add (hBad.const_mul (48 : ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hCount hUpper
  · filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    have hp := primitiveCardinality_eq_shapePairCardinality B s hs n hn (hMatch n hn)
    have h := (gaussianShapeCount_compare (n : ℝ) B).1
    rw [hp]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast h
  · filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    have hp := primitiveCardinality_eq_shapePairCardinality B s hs n hn (hMatch n hn)
    have h := (gaussianShapeCount_compare (n : ℝ) B).2
    have hbad := nonScaleneCardinality_le_isosceles B n hn
    rw [← mul_div_assoc, ← add_div, hp]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hc : (48 : ℝ) * (Nat.card (GaussianCountedShapes (n : ℝ) B) : ℝ) ≤
        (Nat.card (GaussianCountedPairs (n : ℝ) B) : ℝ) +
          48 * (Nat.card {p : GaussianCountedPairs (n : ℝ) B // ¬ gaussianScalene p.1.1} : ℝ) := by
      exact_mod_cast h
    exact hc.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hbad (by norm_num : 0 ≤ (48 : ℝ))))

theorem gaussian_all_shape_count_normalized_tendsto :
    Tendsto (fun n : ℕ ↦ (48 * (Nat.card (GaussianCountedShapes (n : ℝ) Set.univ) : ℝ)) / (n : ℝ) ^ 4)
      atTop (𝓝 (gaussianPrimitiveDensity * volume.real noncollinearWindow)) := by
  apply gaussian_shape_count_normalized_tendsto _ _ noncollinearWindow_subset_window
    noncollinearWindow_first_ne_zero noncollinearWindow_measurable noncollinearWindow_frontier_volume
  intro n hn p
  rw [scaled_gaussianPair_mem_noncollinearWindow_iff n (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
  exact ⟨fun h ↦ ⟨h.2, h.1, trivial⟩, fun ⟨hnc, hfit, _⟩ ↦ ⟨hfit, hnc⟩⟩

theorem gaussian_obtuse_shape_count_normalized_tendsto :
    Tendsto (fun n : ℕ ↦ (48 *
      (Nat.card (GaussianCountedShapes (n : ℝ) {s | gaussianObtuseShape s}) : ℝ)) / (n : ℝ) ^ 4)
      atTop (𝓝 (gaussianPrimitiveDensity * volume.real obtuseWindow)) := by
  apply gaussian_shape_count_normalized_tendsto _ _ obtuseWindow_subset_window
    obtuseWindow_first_ne_zero obtuseWindow_measurable obtuseWindow_frontier_volume
  intro n hn p
  rw [scaled_gaussianPair_mem_obtuseWindow_iff n (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
  exact ⟨fun h ↦ ⟨h.2.1, h.1, h.2.2⟩, fun ⟨hnc, hfit, hobtuse⟩ ↦ ⟨hfit, hnc, hobtuse⟩⟩

/-- The fraction of unlabelled similarity classes realized by triangles in
the centered square `[-n,n]²` that are obtuse. -/
def gaussianObtuseShapeFraction (n : ℕ) : ℝ :=
  (Nat.card (GaussianCountedShapes (2 * (n : ℝ)) {s | gaussianObtuseShape s}) : ℝ) /
    (Nat.card (GaussianCountedShapes (2 * (n : ℝ)) Set.univ) : ℝ)

theorem gaussianObtuseShapeFraction_tendsto :
    Tendsto gaussianObtuseShapeFraction atTop (𝓝 (volume.real obtuseWindow / volume.real noncollinearWindow)) := by
  have hvol : volume.real noncollinearWindow ≠ 0 := by rw [volume_real_noncollinearWindow]; norm_num
  have hδ := gaussianPrimitiveDensity_pos.ne'
  have hs := gaussian_obtuse_shape_count_normalized_tendsto.div gaussian_all_shape_count_normalized_tendsto
    (mul_ne_zero hδ hvol)
  have hEven : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ show n ≤ 2 * n by omega) tendsto_id
  rw [mul_div_mul_left _ _ hδ] at hs
  apply Tendsto.congr' _ (hs.comp hEven)
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
  change (48 * (_ : ℝ) / ((2 * n : ℕ) : ℝ) ^ 4) / (48 * (_ : ℝ) / ((2 * n : ℕ) : ℝ) ^ 4) = _
  simp only [Nat.cast_mul, Nat.cast_ofNat, gaussianObtuseShapeFraction]
  have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hne : (48 : ℝ) / (2 * (n : ℝ)) ^ 4 ≠ 0 := by positivity
  have heq (x : ℝ) : 48 * x / (2 * (n : ℝ)) ^ 4 = (48 / (2 * (n : ℝ)) ^ 4) * x := by ring
  rw [heq, heq, mul_div_mul_left _ _ hne]

#print axioms gaussian_shape_count_normalized_tendsto
#print axioms gaussianObtuseShapeFraction_tendsto

end

end TriangleShapes
