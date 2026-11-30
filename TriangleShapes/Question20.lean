module

public import TriangleShapes.EmpiricalMeasure
public import TriangleShapes.ShapeChart
public import TriangleShapes.ShapeContinuityRegions
public import TriangleShapes.ShapeRegionCounts
import TriangleShapes.ObtuseWindowVolume
import TriangleShapes.WindowAngleVolumes
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! The negative answer to Question 20 of Aggarwal, Gupta, and Nair. -/

public section

open Filter MeasureTheory Set
open scoped Pointwise Topology

namespace TriangleShapes

noncomputable section

theorem volume_real_obtuseWindow : volume.real obtuseWindow = 37 / 6 := by
  have h : volume.real originObtuseWindow = 37 / 18 := by
    simpa only [originObtuseWindow, triangleOriginDot] using
      volume_real_triangleWindow_originDot_negative
  rw [volume_real_obtuseWindow_eq_three_mul_origin, h]
  norm_num

/-- The limiting fraction of obtuse classes when each class is counted once. -/
theorem gaussianObtuseShapeFraction_tendsto_exact :
    Tendsto gaussianObtuseShapeFraction atTop (𝓝 ((37 : ℝ) / 54)) := by
  have h := gaussianObtuseShapeFraction_tendsto
  rw [volume_real_obtuseWindow, volume_real_noncollinearWindow] at h
  convert h using 2
  norm_num

/-- The uniform measure on the similarity classes realized in the integer
square `[-n,n]²`, expressed in the sorted side-length coordinates `(b,a)`. -/
def latticeShapeLaw (n : ℕ) : ProbabilityMeasure (ℝ × ℝ) :=
  finiteEmpiricalLaw
    (fun s : GaussianCountedShapes (2 * (n : ℝ)) univ ↦ gaussianShapeChart s.1)
    (2 / 3, 2 / 3)

theorem gaussianShapes_nonempty_of_pos {n : ℕ} (hn : 0 < n) :
    Nonempty (GaussianCountedShapes (2 * (n : ℝ)) univ) := by
  let p : GaussianPair := (1, ⟨0, 1⟩)
  have hnc : gaussianNoncollinear p := by
    norm_num [gaussianNoncollinear, gaussianAreaDet, p]
  have hcoords : gaussianPairCoordinates p = ![(1 : ℝ), 0, 0, 1] := by
    ext i
    fin_cases i <;> norm_num [gaussianPairCoordinates, p]
  have hone : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : (1 : ℝ) ≤ 2 * (n : ℝ) := by linarith
  have hr0 : 0 ≤ 2 * (n : ℝ) := by positivity
  have hfit : gaussianFits (2 * (n : ℝ)) p := by
    rw [gaussianFits, hcoords, mem_spanWindow]
    refine ⟨fun i ↦ ?_, ?_, ?_⟩
    · fin_cases i <;> norm_num <;> assumption
    · simpa using hr
    · simpa using hr
  exact ⟨⟨gaussianShapeOf p hnc, ⟨⟨p, hnc, hfit, rfl⟩, trivial⟩⟩⟩

theorem eventually_gaussianShapes_nonempty :
    ∀ᶠ n : ℕ in atTop, Nonempty (GaussianCountedShapes (2 * (n : ℝ)) univ) :=
  (eventually_ne_atTop (0 : ℕ)).mono fun _ hn ↦ gaussianShapes_nonempty_of_pos (Nat.pos_of_ne_zero hn)

theorem latticeShapeLaw_measureReal (n : ℕ)
    [Nonempty (GaussianCountedShapes (2 * (n : ℝ)) univ)] (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) :
    (latticeShapeLaw n : Measure (ℝ × ℝ)).real s =
      (Nat.card (GaussianCountedShapes (2 * (n : ℝ)) {g | gaussianShapeChart g ∈ s}) : ℝ) /
        Nat.card (GaussianCountedShapes (2 * (n : ℝ)) univ) := by
  unfold latticeShapeLaw
  rw [finiteEmpiricalLaw_measureReal _ _ hs]
  let e : {g : GaussianCountedShapes (2 * (n : ℝ)) univ // gaussianShapeChart g.1 ∈ s} ≃
      GaussianCountedShapes (2 * (n : ℝ)) {g | gaussianShapeChart g ∈ s} :=
    { toFun := fun g ↦ ⟨g.1.1, ⟨g.1.2.1, g.2⟩⟩
      invFun := fun g ↦ ⟨⟨g.1, ⟨g.2.1, trivial⟩⟩, g.2.2⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [Nat.card_congr e]

theorem latticeShapeLaw_obtuse_tendsto :
    Tendsto (fun n ↦ (latticeShapeLaw n : Measure (ℝ × ℝ)).real shapeChartObtuseEvent)
      atTop (𝓝 ((37 : ℝ) / 54)) := by
  apply Tendsto.congr' _ gaussianObtuseShapeFraction_tendsto_exact
  filter_upwards [eventually_gaussianShapes_nonempty] with n hn
  have := hn
  rw [latticeShapeLaw_measureReal n _ shapeChartObtuseEvent_isOpen.measurableSet]
  have hset : {g | gaussianShapeChart g ∈ shapeChartObtuseEvent} = {g | gaussianObtuseShape g} := by
    ext g
    exact gaussianShapeChart_obtuse g
  rw [hset, gaussianObtuseShapeFraction]

private theorem latticeShapeLaw_tendsto_on_continuity_set {s : Set (ℝ × ℝ)}
    (hs : MeasurableSet s) (hnull : (limitingShapeLaw : Measure (ℝ × ℝ)) (frontier s) = 0) :
    Tendsto (fun n ↦ (latticeShapeLaw n : Measure (ℝ × ℝ)).real s) atTop
      (𝓝 ((limitingShapeLaw : Measure (ℝ × ℝ)).real s)) := by
  let B : Set GaussianShape := {g | gaussianShapeChart g ∈ s}
  have hMatch (n : ℕ) (hn : n ≠ 0) (p : GaussianPair) :
      (n : ℝ)⁻¹ • gaussianPairCoordinates p ∈ shapeTestWindow s ↔
        ∃ h : gaussianNoncollinear p, gaussianFits n p ∧ gaussianShapeOf p h ∈ B := by
    have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    change (((n : ℝ)⁻¹ • gaussianPairCoordinates p ∈ noncollinearWindow) ∧
        realShapeChart ((n : ℝ)⁻¹ • gaussianPairCoordinates p) ∈ s) ↔ _
    rw [scaled_gaussianPair_mem_noncollinearWindow_iff n hnR, realShapeChart_smul (inv_pos.mpr hnR)]
    constructor
    · rintro ⟨⟨hfit, hp⟩, hchart⟩
      refine ⟨hp, hfit, ?_⟩
      change gaussianShapeChart (gaussianShapeOf p hp) ∈ s
      rwa [gaussianShapeChart_eq_realShapeChart]
    · rintro ⟨hp, hfit, hchart⟩
      change gaussianShapeChart (gaussianShapeOf p hp) ∈ s at hchart
      rw [gaussianShapeChart_eq_realShapeChart] at hchart
      exact ⟨⟨hfit, hp⟩, hchart⟩
  have hcounts := gaussian_shape_count_normalized_tendsto B (shapeTestWindow s)
    (shapeTestWindow_subset_window s) (shapeTestWindow_first_ne_zero s)
    (shapeTestWindow_measurable hs) (shapeTestWindow_frontier_volume hnull) hMatch
  have hδ := gaussianPrimitiveDensity_pos.ne'
  have hvol : volume.real noncollinearWindow ≠ 0 := by
    rw [volume_real_noncollinearWindow]
    norm_num
  have hratio := hcounts.div gaussian_all_shape_count_normalized_tendsto (mul_ne_zero hδ hvol)
  rw [mul_div_mul_left _ _ hδ, volume_real_noncollinearWindow, ← limitingShapeLaw_measureReal_apply hs] at hratio
  have hEven : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ show n ≤ 2 * n by omega) tendsto_id
  apply Tendsto.congr' _ (hratio.comp hEven)
  filter_upwards [eventually_gaussianShapes_nonempty, eventually_ne_atTop (0 : ℕ)] with n hN hn
  have := hN
  rw [latticeShapeLaw_measureReal n s hs]
  change (48 * (_ : ℝ) / ((2 * n : ℕ) : ℝ) ^ 4) /
      (48 * (_ : ℝ) / ((2 * n : ℕ) : ℝ) ^ 4) = _
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hne : (48 : ℝ) / (2 * (n : ℝ)) ^ 4 ≠ 0 := by positivity
  have hfactor (x : ℝ) : 48 * x / (2 * (n : ℝ)) ^ 4 = (48 / (2 * (n : ℝ)) ^ 4) * x := by ring
  rw [hfactor, hfactor, mul_div_mul_left _ _ hne]

/-- The weak limit is the shape pushforward of normalized window volume. -/
theorem latticeShapeLaw_tendsto : Tendsto latticeShapeLaw atTop (𝓝 limitingShapeLaw) := by
  apply tendsto_of_forall_isClosed_limsup_le'
  apply limsup_measure_closed_le_of_forall_tendsto_measure
  intro s hs hnull
  refine (ENNReal.tendsto_toReal_iff
    (f := fun n : ℕ ↦ (latticeShapeLaw n : Measure (ℝ × ℝ)) s)
    (x := (limitingShapeLaw : Measure (ℝ × ℝ)) s)
    (fun n ↦ measure_ne_top (latticeShapeLaw n : Measure _) s)
    (measure_ne_top (limitingShapeLaw : Measure _) s)).mp ?_
  simpa only [measureReal_def] using latticeShapeLaw_tendsto_on_continuity_set hs hnull

theorem limitingShapeLaw_obtuse_mass :
    (limitingShapeLaw : Measure (ℝ × ℝ)).real shapeChartObtuseEvent = 37 / 54 := by
  rw [limitingShapeLaw_measureReal_apply shapeChartObtuseEvent_isOpen.measurableSet,
    shapeTestWindow_obtuse_eq, volume_real_obtuseWindow]
  norm_num

/-- Question 20. Equally weighted lattice triangle shapes do not converge
weakly to normalized area in the side-length coordinates. -/
theorem question20_negative : ¬ Tendsto latticeShapeLaw atTop (𝓝 normalizedSideAreaLaw) :=
  not_tendsto_normalizedSideAreaLaw_of_obtuse_limit _ latticeShapeLaw_obtuse_tendsto

#print axioms volume_real_obtuseWindow
#print axioms gaussianObtuseShapeFraction_tendsto_exact
#print axioms gaussianShapes_nonempty_of_pos
#print axioms latticeShapeLaw_obtuse_tendsto
#print axioms latticeShapeLaw_tendsto
#print axioms limitingShapeLaw_obtuse_mass
#print axioms question20_negative

end

end TriangleShapes
