module

public import TriangleShapes.WindowCounting
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
Weighted lattice Riemann sums for the sublattice obtained by multiplying both
Gaussian coordinates by a fixed factor.
-/

public section

open Bornology Filter MeasureTheory Set
open scoped Pointwise Topology

namespace TriangleShapes

noncomputable section

private def gaussianMatrix (a b : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let block : Matrix (Fin 2) (Fin 2) ℝ := !![a, -b; b, a]
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks block 0 0 block)

/-- Multiplication by `a + b i` on both complex coordinates of a difference pair. -/
def gaussianPairMul (a b : ℝ) : DifferenceCoordinates →ₗ[ℝ] DifferenceCoordinates :=
  Matrix.toLin' (gaussianMatrix a b)

private theorem gaussianMatrix_entries (a b : ℝ) :
    gaussianMatrix a b = !![a, -b, 0, 0; b, a, 0, 0; 0, 0, a, -b; 0, 0, b, a] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem gaussianPairMul_apply (a b : ℝ) (p : DifferenceCoordinates) :
    gaussianPairMul a b p =
      ![a * p 0 - b * p 1, b * p 0 + a * p 1, a * p 2 - b * p 3, b * p 2 + a * p 3] := by
  ext i
  fin_cases i <;>
    simp [gaussianPairMul, gaussianMatrix_entries, Matrix.toLin'_apply', Matrix.mulVec,
      dotProduct, Fin.sum_univ_four, sub_eq_add_neg]

theorem gaussianPairMul_det (a b : ℝ) : (gaussianPairMul a b).det = (a ^ 2 + b ^ 2) ^ 2 := by
  rw [gaussianPairMul, LinearMap.det_toLin', gaussianMatrix, Matrix.det_reindex_self,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_two_of, pow_two]
  ring

private theorem gaussianPairMul_det_ne {a b : ℝ} (h : 0 < a ^ 2 + b ^ 2) :
    (gaussianPairMul a b).det ≠ 0 := by
  rw [gaussianPairMul_det]
  exact pow_ne_zero _ h.ne'

/-- The image of the standard grid consists of pairs divisible by this fixed factor. -/
@[expose]
def gaussianScaledGrid (a b : ℝ) : Set DifferenceCoordinates :=
  gaussianPairMul a b '' integerGrid

private def gaussianPairMulEquiv {a b : ℝ} (h : 0 < a ^ 2 + b ^ 2) :
    DifferenceCoordinates ≃ₗ[ℝ] DifferenceCoordinates :=
  (gaussianPairMul a b).equivOfDetNeZero (gaussianPairMul_det_ne h)

private theorem gaussianPairMulEquiv_apply {a b : ℝ} (h : 0 < a ^ 2 + b ^ 2)
    (p : DifferenceCoordinates) : gaussianPairMulEquiv h p = gaussianPairMul a b p := rfl

private theorem gaussianPairMul_image_smul (a b r : ℝ) :
    gaussianPairMul a b '' (r • integerGrid) = r • gaussianScaledGrid a b := by
  ext p
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨gaussianPairMul a b q, ⟨q, hq, rfl⟩, (map_smul _ _ _).symm⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨r • q, ⟨q, hq, rfl⟩, map_smul _ _ _⟩

/-- Weighted sublattice sums on a bounded measurable region with null frontier. -/
theorem gaussian_scaled_grid_region_tendsto {a b : ℝ} (h : 0 < a ^ 2 + b ^ 2)
    (s : Set DifferenceCoordinates) (hsBounded : IsBounded s) (hsMeasurable : MeasurableSet s)
    (hsFrontier : volume (frontier s) = 0)
    (F : DifferenceCoordinates → ℝ) (hF : Continuous F) :
    Tendsto (fun n : ℕ ↦
      (∑' p : ↑(s ∩ (n : ℝ)⁻¹ • gaussianScaledGrid a b), F p) / n ^ 4)
      atTop (𝓝 (((a ^ 2 + b ^ 2) ^ 2)⁻¹ * ∫ x in s, F x)) := by
  let L := gaussianPairMul a b
  let e := (gaussianPairMulEquiv h).toContinuousLinearEquiv
  have he (p : DifferenceCoordinates) : e p = L p := gaussianPairMulEquiv_apply h p
  have heFun : (e : DifferenceCoordinates → DifferenceCoordinates) = L := funext he
  let B := L ⁻¹' s
  have hdet : L.det ≠ 0 := gaussianPairMul_det_ne h
  have hcontinuous := L.continuous_of_finiteDimensional
  have himage : B = e.symm '' s := by
    ext p
    constructor
    · intro hp
      refine ⟨e p, ?_, e.symm_apply_apply p⟩
      rw [he]
      exact hp
    · rintro ⟨q, hq, rfl⟩
      change L (e.symm q) ∈ s
      rwa [← he, e.apply_symm_apply]
  have hbounded : IsBounded B := by
    rw [himage]
    exact e.symm.toContinuousLinearMap.lipschitzWith.isBounded_image hsBounded
  have hopen : IsOpenMap L := heFun ▸ e.isOpenMap
  have hfrontier : volume (frontier B) = 0 := by
    rw [← hopen.preimage_frontier_eq_frontier_preimage hcontinuous s,
      Measure.addHaar_preimage_linearMap volume hdet, hsFrontier, mul_zero]
  have hlimit := tendsto_tsum_div_pow_atTop_integral B (F ∘ L)
    (hF.comp hcontinuous) hbounded (hsMeasurable.preimage hcontinuous.measurable) hfrontier
  have hintegral : (∫ x in B, F (L x)) =
      ((a ^ 2 + b ^ 2) ^ 2)⁻¹ * ∫ x in s, F x := by
    rw [← setIntegral_map hsMeasurable hF.aestronglyMeasurable hcontinuous.measurable.aemeasurable,
      Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet, Measure.restrict_smul,
      integral_smul_measure, show L.det = (a ^ 2 + b ^ 2) ^ 2 from gaussianPairMul_det a b,
      abs_of_nonneg (by positivity),
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  rw [show (∫ x in B, (F ∘ L) x) = ∫ x in B, F (L x) from rfl, hintegral] at hlimit
  have hlimit' : Tendsto
      (fun n : ℕ ↦ (∑' p : ↑(B ∩ (n : ℝ)⁻¹ • integerGrid), F (L p)) / n ^ 4)
      atTop (𝓝 (((a ^ 2 + b ^ 2) ^ 2)⁻¹ * ∫ x in s, F x)) := by
    simpa only [integerGrid, Function.comp_apply, Fintype.card_fin] using hlimit
  apply Tendsto.congr' _ hlimit'
  refine Filter.Eventually.of_forall fun n ↦ ?_
  let E := Equiv.subtypeEquiv e.toEquiv (fun p ↦ show
      p ∈ B ∩ (n : ℝ)⁻¹ • integerGrid ↔ e p ∈ s ∩ (n : ℝ)⁻¹ • gaussianScaledGrid a b from by
    rw [Set.mem_inter_iff, Set.mem_inter_iff, ← gaussianPairMul_image_smul]
    have hmem : e p ∈ gaussianPairMul a b '' ((n : ℝ)⁻¹ • integerGrid) ↔
        p ∈ (n : ℝ)⁻¹ • integerGrid := by
      rw [← heFun]
      exact e.injective.mem_set_image
    exact and_congr (by rw [he]; rfl) hmem.symm)
  exact congrArg (fun s : ℝ ↦ s / (n : ℝ) ^ 4) (E.tsum_eq (fun p ↦ F p))

/-- Embed an ordered Gaussian-integer pair into the four real coordinates of `K`. -/
@[expose]
def gaussianPairCoordinates (p : GaussianInt × GaussianInt) : DifferenceCoordinates :=
  ![(p.1.re : ℝ), (p.1.im : ℝ), (p.2.re : ℝ), (p.2.im : ℝ)]

theorem gaussianPairCoordinates_mem_integerGrid (p : GaussianInt × GaussianInt) :
    gaussianPairCoordinates p ∈ integerGrid := by
  apply mem_integerGrid.mpr
  intro i
  fin_cases i
  · exact ⟨p.1.re, rfl⟩
  · exact ⟨p.1.im, rfl⟩
  · exact ⟨p.2.re, rfl⟩
  · exact ⟨p.2.im, rfl⟩

theorem gaussianPairCoordinates_injective : Function.Injective gaussianPairCoordinates := by
  intro p q h
  have hc (i : Fin 4) := congrFun h i
  apply Prod.ext
  · apply Zsqrtd.ext
    · exact_mod_cast (show (p.1.re : ℝ) = q.1.re from hc 0)
    · exact_mod_cast (show (p.1.im : ℝ) = q.1.im from hc 1)
  · apply Zsqrtd.ext
    · exact_mod_cast (show (p.2.re : ℝ) = q.2.re from hc 2)
    · exact_mod_cast (show (p.2.im : ℝ) = q.2.im from hc 3)

theorem exists_gaussianPairCoordinates {p : DifferenceCoordinates} (hp : p ∈ integerGrid) :
    ∃ q : GaussianInt × GaussianInt, gaussianPairCoordinates q = p := by
  obtain ⟨u₁, hu₁⟩ := (mem_integerGrid.mp hp) 0
  obtain ⟨u₂, hu₂⟩ := (mem_integerGrid.mp hp) 1
  obtain ⟨v₁, hv₁⟩ := (mem_integerGrid.mp hp) 2
  obtain ⟨v₂, hv₂⟩ := (mem_integerGrid.mp hp) 3
  refine ⟨⟨⟨u₁, u₂⟩, ⟨v₁, v₂⟩⟩, ?_⟩
  funext i
  fin_cases i
  · exact hu₁
  · exact hu₂
  · exact hv₁
  · exact hv₂

theorem gaussianPairCoordinates_mul (d : GaussianInt) (p : GaussianInt × GaussianInt) :
    gaussianPairMul d.re d.im (gaussianPairCoordinates p) =
      gaussianPairCoordinates (d * p.1, d * p.2) := by
  rw [gaussianPairMul_apply]
  ext i
  fin_cases i <;> simp [gaussianPairCoordinates] <;> ring

theorem gaussianPairCoordinates_mem_gaussianScaledGrid_iff
    (d : GaussianInt) (p : GaussianInt × GaussianInt) :
    gaussianPairCoordinates p ∈ gaussianScaledGrid d.re d.im ↔ d ∣ p.1 ∧ d ∣ p.2 := by
  constructor
  · rintro ⟨q, hq, hmul⟩
    obtain ⟨r, rfl⟩ := exists_gaussianPairCoordinates hq
    rw [gaussianPairCoordinates_mul] at hmul
    have hp := gaussianPairCoordinates_injective hmul
    exact ⟨⟨r.1, (congrArg Prod.fst hp).symm⟩, ⟨r.2, (congrArg Prod.snd hp).symm⟩⟩
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    refine ⟨gaussianPairCoordinates (u, v), gaussianPairCoordinates_mem_integerGrid _, ?_⟩
    rw [gaussianPairCoordinates_mul]
    exact congrArg gaussianPairCoordinates (Prod.ext hu.symm hv.symm)

/-- A fixed nonzero Gaussian divisor contributes its inverse-covolume weight. -/
theorem gaussian_divisor_grid_tendsto (d : GaussianInt) (hd : d ≠ 0)
    (s : Set DifferenceCoordinates) (hsBounded : IsBounded s) (hsMeasurable : MeasurableSet s)
    (hsFrontier : volume (frontier s) = 0)
    (F : DifferenceCoordinates → ℝ) (hF : Continuous F) :
    Tendsto (fun n : ℕ ↦
      (∑' p : ↑(s ∩ (n : ℝ)⁻¹ • gaussianScaledGrid d.re d.im), F p) / n ^ 4)
      atTop (𝓝 (((d.norm : ℝ) ^ 2)⁻¹ * ∫ x in s, F x)) := by
  have hnorm : (d.norm : ℝ) = (d.re : ℝ) ^ 2 + (d.im : ℝ) ^ 2 := by
    unfold Zsqrtd.norm
    push_cast
    ring
  have hpos : 0 < (d.norm : ℝ) := by exact_mod_cast GaussianInt.norm_pos.mpr hd
  rw [hnorm]
  exact gaussian_scaled_grid_region_tendsto (hnorm ▸ hpos) s hsBounded hsMeasurable hsFrontier F hF

#print axioms gaussianPairMul_apply
#print axioms gaussianPairMul_det
#print axioms gaussian_scaled_grid_region_tendsto
#print axioms gaussianPairCoordinates_injective
#print axioms gaussianPairCoordinates_mem_gaussianScaledGrid_iff
#print axioms gaussian_divisor_grid_tendsto

end

end TriangleShapes
