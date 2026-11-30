module

public import TriangleShapes.ShapeCounting
public import TriangleShapes.RealShape

/-!
# The normalized side-length chart of a Gaussian shape

The side opposite each vertex gives the three lengths before sorting. The
coordinates `(b,a)` use the middle and shortest side after rescaling to
perimeter two, as in the reference area law.
-/

public section

namespace TriangleShapes

open ComplexConjugate

noncomputable section

def gaussianSideLength (p : GaussianPair) (i : Fin 3) : ℝ :=
  ![‖((p.1 - p.2 : GaussianInt) : ℂ)‖, ‖(p.2 : ℂ)‖, ‖(p.1 : ℂ)‖] i

private theorem gaussianSideLength_of_complement (p : GaussianPair) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    gaussianSideLength p i = ‖((gaussianVertices p j - gaussianVertices p k : GaussianInt) : ℂ)‖ := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all [gaussianSideLength, gaussianVertices, GaussianInt.toComplex_neg,
      GaussianInt.toComplex_sub, norm_sub_rev]

private theorem gaussianSideLength_sq_of_complement (p : GaussianPair) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    gaussianSideLength p i ^ 2 = (gaussianSquaredDistance p j k : ℝ) := by
  rw [gaussianSideLength_of_complement p hij hik hjk, Complex.sq_norm, gaussianSquaredDistance,
    GaussianInt.intCast_real_norm]

private theorem gaussianSideLength_nonneg (p : GaussianPair) (i : Fin 3) :
    0 ≤ gaussianSideLength p i := by
  fin_cases i <;> exact norm_nonneg _

private def gaussianPerimeter (p : GaussianPair) : ℝ := ∑ i : Fin 3, gaussianSideLength p i

private theorem gaussianPerimeter_pos (p : GaussianPair) (hnc : gaussianNoncollinear p) :
    0 < gaussianPerimeter p := by
  simp only [gaussianPerimeter, Fin.sum_univ_three]
  have hu : 0 < gaussianSideLength p 2 :=
    norm_pos_iff.mpr (mt GaussianInt.toComplex_eq_zero.mp (gaussianFirst_ne_zero hnc))
  linarith [gaussianSideLength_nonneg p 0, gaussianSideLength_nonneg p 1]

def gaussianNormalizedLength (p : GaussianPair) (i : Fin 3) : ℝ :=
  (2 / gaussianPerimeter p) * gaussianSideLength p i

theorem gaussianNormalizedLength_sum (p : GaussianPair) (hnc : gaussianNoncollinear p) :
    (∑ i : Fin 3, gaussianNormalizedLength p i) = 2 := by
  simp only [gaussianNormalizedLength, ← Finset.mul_sum]
  change 2 / gaussianPerimeter p * gaussianPerimeter p = 2
  exact div_mul_cancel₀ _ (gaussianPerimeter_pos p hnc).ne'

private theorem exists_other_two (i : Fin 3) : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  fin_cases i
  · exact ⟨1, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩

private theorem gaussianNormalizedLength_similar {p q : GaussianPair}
    (hnc : gaussianNoncollinear p) (h : gaussianShapeSimilar p q) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i, gaussianNormalizedLength q i = gaussianNormalizedLength p (σ i) := by
  obtain ⟨σ, k, hk, hdist⟩ := gaussianShapeSimilar_scaledDistances h
  have hscale (i : Fin 3) : gaussianSideLength q i = Real.sqrt k * gaussianSideLength p (σ i) := by
    obtain ⟨j, a, hij, hia, hja⟩ := exists_other_two i
    have heq : gaussianSideLength q i ^ 2 = (Real.sqrt k * gaussianSideLength p (σ i)) ^ 2 := by
      rw [gaussianSideLength_sq_of_complement q hij hia hja, hdist, mul_pow, Real.sq_sqrt hk.le,
        gaussianSideLength_sq_of_complement p (fun h ↦ hij (σ.injective h))
          (fun h ↦ hia (σ.injective h)) (fun h ↦ hja (σ.injective h))]
    simpa only [abs_of_nonneg (gaussianSideLength_nonneg q i),
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (gaussianSideLength_nonneg p (σ i)))]
      using (sq_eq_sq_iff_abs_eq_abs _ _).mp heq
  have hper : gaussianPerimeter q = Real.sqrt k * gaussianPerimeter p := by
    simp_rw [gaussianPerimeter, hscale, ← Finset.mul_sum]
    exact congrArg (Real.sqrt k * ·) (Equiv.sum_comp σ (gaussianSideLength p))
  refine ⟨σ, fun i ↦ ?_⟩
  rw [gaussianNormalizedLength, gaussianNormalizedLength, hper, hscale]
  field_simp [(Real.sqrt_pos.mpr hk).ne', (gaussianPerimeter_pos p hnc).ne']

private def minThree (f : Fin 3 → ℝ) : ℝ := min (f 0) (min (f 1) (f 2))
private def maxThree (f : Fin 3 → ℝ) : ℝ := max (f 0) (max (f 1) (f 2))

private theorem minThree_le (f : Fin 3 → ℝ) (i : Fin 3) : minThree f ≤ f i := by
  fin_cases i
  · exact min_le_left ..
  · exact (min_le_right ..).trans (min_le_left ..)
  · exact (min_le_right ..).trans (min_le_right ..)

private theorem le_maxThree (f : Fin 3 → ℝ) (i : Fin 3) : f i ≤ maxThree f := by
  fin_cases i
  · exact le_max_left ..
  · exact (le_max_left ..).trans (le_max_right ..)
  · exact (le_max_right ..).trans (le_max_right ..)

private theorem minThree_comp (f : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) : minThree (f ∘ σ) = minThree f := by
  have h (i : Fin 3) : minThree (f ∘ σ) ≤ f i := by
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using minThree_le (f ∘ σ) (σ.symm i)
  exact le_antisymm (le_min (h 0) (le_min (h 1) (h 2)))
    (le_min (minThree_le f (σ 0)) (le_min (minThree_le f (σ 1)) (minThree_le f (σ 2))))

private theorem maxThree_comp (f : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) : maxThree (f ∘ σ) = maxThree f := by
  have h (i : Fin 3) : f i ≤ maxThree (f ∘ σ) := by
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using le_maxThree (f ∘ σ) (σ.symm i)
  exact le_antisymm (max_le (le_maxThree f (σ 0)) (max_le (le_maxThree f (σ 1)) (le_maxThree f (σ 2))))
    (max_le (h 0) (max_le (h 1) (h 2)))

private def gaussianChartOfPair (p : GaussianPair) : ℝ × ℝ :=
  (2 - minThree (gaussianNormalizedLength p) - maxThree (gaussianNormalizedLength p),
      minThree (gaussianNormalizedLength p))

private theorem gaussianChartOfPair_eq_of_similar {p q : GaussianPair}
    (hnc : gaussianNoncollinear p) (h : gaussianShapeSimilar p q) :
    gaussianChartOfPair p = gaussianChartOfPair q := by
  obtain ⟨σ, hσ⟩ := gaussianNormalizedLength_similar hnc h
  have hfun : gaussianNormalizedLength q = gaussianNormalizedLength p ∘ σ := funext hσ
  unfold gaussianChartOfPair
  rw [hfun, minThree_comp, maxThree_comp]

/-- The normalized sorted side-length coordinates `(middle,shortest)`. -/
def gaussianShapeChart (s : GaussianShape) : ℝ × ℝ :=
  Quotient.liftOn s (fun p ↦ gaussianChartOfPair p.1)
    (fun p _ h ↦ gaussianChartOfPair_eq_of_similar p.2 h)

private theorem norm_gaussianInt (z : GaussianInt) :
    ‖(z : ℂ)‖ = √((z.re : ℝ) ^ 2 + (z.im : ℝ) ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply, ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]
  congr 1
  ring

/-- The quotient chart agrees with the corresponding real-coordinate calculation. -/
theorem gaussianShapeChart_eq_realShapeChart (p : GaussianPair) (hnc : gaussianNoncollinear p) :
    gaussianShapeChart (gaussianShapeOf p hnc) = realShapeChart (gaussianPairCoordinates p) := by
  let P := gaussianPairCoordinates p
  let f (i : Fin 3) := realTriangleSide i P
  let σ := Equiv.swap (0 : Fin 3) 2
  let s := f 0 + f 1 + f 2
  have hL : gaussianSideLength p = f ∘ σ := by
    funext i
    fin_cases i
    · change gaussianSideLength p 0 = f (σ 0)
      rw [show σ 0 = 2 by decide]
      change ‖((p.1 - p.2 : GaussianInt) : ℂ)‖ = √(triangleOppositeSq P)
      change _ = √(((p.1.re : ℝ) - (p.2.re : ℝ)) ^ 2 + ((p.1.im : ℝ) - (p.2.im : ℝ)) ^ 2)
      simpa only [Zsqrtd.re_sub, Zsqrtd.im_sub, Int.cast_sub] using norm_gaussianInt (p.1 - p.2)
    · change gaussianSideLength p 1 = f (σ 1)
      rw [show σ 1 = 1 by decide]
      exact norm_gaussianInt p.2
    · change gaussianSideLength p 2 = f (σ 2)
      rw [show σ 2 = 0 by decide]
      exact norm_gaussianInt p.1
  have hPerimeter : gaussianPerimeter p = s := by
    rw [gaussianPerimeter, hL]
    simpa only [Fin.sum_univ_three, Function.comp_apply, s] using Equiv.sum_comp σ f
  have hpos : 0 < s := hPerimeter ▸ gaussianPerimeter_pos p hnc
  have hscaled : gaussianNormalizedLength p = (fun i ↦ (2 / s) * f i) ∘ σ := by
    funext i
    simp only [gaussianNormalizedLength, hPerimeter, hL, Function.comp_apply]
  have hmin : minThree (gaussianNormalizedLength p) = (2 / s) * minThree f := by
    rw [hscaled, minThree_comp]
    simp only [minThree, mul_min_of_nonneg _ _ (div_nonneg two_pos.le hpos.le)]
  have hmax : maxThree (gaussianNormalizedLength p) = (2 / s) * maxThree f := by
    rw [hscaled, maxThree_comp]
    simp only [maxThree, mul_max_of_nonneg _ _ (div_nonneg two_pos.le hpos.le)]
  change gaussianChartOfPair p = realShapeChart P
  unfold gaussianChartOfPair
  rw [hmin, hmax]
  change (2 - (2 / s) * minThree f - (2 / s) * maxThree f, (2 / s) * minThree f) =
    (2 * (s - minThree f - maxThree f) / s, 2 * minThree f / s)
  apply Prod.ext
  · dsimp only
    field_simp
  · exact div_mul_eq_mul_div ..

theorem gaussianShapeChart_mem_sortedSideChart (s : GaussianShape) :
    gaussianShapeChart s ∈ sortedSideChart := by
  refine Quotient.inductionOn s fun p ↦ ?_
  change gaussianShapeChart (gaussianShapeOf p.1 p.2) ∈ sortedSideChart
  rw [gaussianShapeChart_eq_realShapeChart]
  exact realShapeChart_mem_sortedSideChart ((gaussianNoncollinear_iff_triangleDet_ne_zero p.1).mp p.2)

/-- The chart's obtuse set and the geometric obtuse predicate select the same shapes. -/
theorem gaussianShapeChart_obtuse (s : GaussianShape) :
    gaussianShapeChart s ∈ shapeChartObtuseEvent ↔ gaussianObtuseShape s := by
  refine Quotient.inductionOn s fun p ↦ ?_
  change gaussianShapeChart (gaussianShapeOf p.1 p.2) ∈ shapeChartObtuseEvent ↔ gaussianObtuse p.1
  rw [gaussianShapeChart_eq_realShapeChart]
  exact (realShapeChart_obtuse_iff ((gaussianNoncollinear_iff_triangleDet_ne_zero p.1).mp p.2)).trans
    (gaussianObtuse_iff_exists_negative_triangleVertexDot p.1).symm

#print axioms gaussianNormalizedLength_sum
#print axioms gaussianShapeChart
#print axioms gaussianShapeChart_eq_realShapeChart
#print axioms gaussianShapeChart_mem_sortedSideChart
#print axioms gaussianShapeChart_obtuse

end

end TriangleShapes
