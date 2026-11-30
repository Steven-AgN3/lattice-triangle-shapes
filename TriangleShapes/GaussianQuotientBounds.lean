module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import TriangleShapes.SieveLimit

/-!
# Gaussian quotient coordinates in the square window

If the two Gaussian products are in the coordinate square of radius `n`, the
quotient coordinates are bounded by `√2 * n / ‖d‖`. A nonzero first quotient
also forces this bound to be at least one.
-/

public section

namespace TriangleShapes

/-- Group the two real and imaginary Gaussian coordinate pairs in order. -/
@[expose]
def gaussianPairIntCoordinates (q : GaussianInt × GaussianInt) : Fin 4 → ℤ :=
  ![q.1.re, q.1.im, q.2.re, q.2.im]

theorem gaussianPairIntCoordinates_injective : Function.Injective gaussianPairIntCoordinates := by
  intro q r h
  have hc (i : Fin 4) := congrFun h i
  exact Prod.ext (Zsqrtd.ext (hc 0) (hc 1)) (Zsqrtd.ext (hc 2) (hc 3))

private theorem gaussianQuotientNorm_le (n : ℝ) (hn : 0 ≤ n) (d q : GaussianInt) (hd : d ≠ 0)
    (hRe : |((d * q).re : ℝ)| ≤ n) (hIm : |((d * q).im : ℝ)| ≤ n) :
    ‖(q : ℂ)‖ ≤ Real.sqrt 2 * n / ‖(d : ℂ)‖ := by
  have hsq : Complex.normSq ((d * q : GaussianInt) : ℂ) ≤ 2 * n ^ 2 := by
    rw [Complex.normSq_apply, ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]
    nlinarith [sq_le_sq' (abs_le.mp hRe).1 (abs_le.mp hRe).2,
      sq_le_sq' (abs_le.mp hIm).1 (abs_le.mp hIm).2]
  have hnorm : ‖((d * q : GaussianInt) : ℂ)‖ ≤ Real.sqrt 2 * n := by
    rw [Complex.norm_def]
    calc
      _ ≤ Real.sqrt (2 * n ^ 2) := Real.sqrt_le_sqrt hsq
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hn]
  have hd' : 0 < ‖(d : ℂ)‖ := norm_pos_iff.mpr (mt GaussianInt.toComplex_eq_zero.mp hd)
  apply (le_div_iff₀ hd').mpr
  simpa only [GaussianInt.toComplex_mul, Complex.norm_mul, mul_comm] using hnorm

/-- Actual Gaussian quotients satisfy the unit cutoff and the four-coordinate
box bound used for the uniform divisor majorant. -/
theorem gaussianQuotientPairBounds (n : ℝ) (hn : 0 ≤ n) (d : GaussianInt) (hd : d ≠ 0)
    (q : GaussianInt × GaussianInt) (hu : q.1 ≠ 0)
    (hproduct : ∀ i, |(gaussianPairIntCoordinates (d * q.1, d * q.2) i : ℝ)| ≤ n) :
    1 ≤ Real.sqrt 2 * n / ‖(d : ℂ)‖ ∧
      ∀ i, |(gaussianPairIntCoordinates q i : ℝ)| ≤ Real.sqrt 2 * n / ‖(d : ℂ)‖ := by
  have hnormu := gaussianQuotientNorm_le n hn d q.1 hd (hproduct 0) (hproduct 1)
  have hnormv := gaussianQuotientNorm_le n hn d q.2 hd (hproduct 2) (hproduct 3)
  have hu₁ : (1 : ℤ) ≤ q.1.norm := by
    have hp := GaussianInt.norm_pos.mpr hu
    omega
  have hnormu₁ : 1 ≤ ‖(q.1 : ℂ)‖ := Complex.one_le_normSq_iff.mp (by
    rw [← GaussianInt.intCast_real_norm]
    exact_mod_cast hu₁)
  refine ⟨hnormu₁.trans hnormu, fun i ↦ ?_⟩
  fin_cases i
  · change |(q.1.re : ℝ)| ≤ _
    rw [GaussianInt.intCast_re]
    exact (Complex.abs_re_le_norm (q.1 : ℂ)).trans hnormu
  · change |(q.1.im : ℝ)| ≤ _
    rw [GaussianInt.intCast_im]
    exact (Complex.abs_im_le_norm (q.1 : ℂ)).trans hnormu
  · change |(q.2.re : ℝ)| ≤ _
    rw [GaussianInt.intCast_re]
    exact (Complex.abs_re_le_norm (q.2 : ℂ)).trans hnormv
  · change |(q.2.im : ℝ)| ≤ _
    rw [GaussianInt.intCast_im]
    exact (Complex.abs_im_le_norm (q.2 : ℂ)).trans hnormv

/-- The normalized sum over distinct Gaussian quotients is uniformly bounded
when each contributing product lies in the coordinate window and the first
quotient does not vanish. -/
theorem abs_normalized_gaussian_quotient_tsum_le {X : Type*}
    (quotients : X → GaussianInt × GaussianInt) (hinj : Function.Injective quotients)
    (n : ℕ) (hn : n ≠ 0) (d : GaussianInt) (hd : d ≠ 0)
    (F : X → ℝ) (M : ℝ) (hM : 0 ≤ M) (hF : ∀ x, |F x| ≤ M)
    (hfirst : ∀ x, F x ≠ 0 → (quotients x).1 ≠ 0)
    (hproduct : ∀ x, F x ≠ 0 → ∀ i,
      |(gaussianPairIntCoordinates (d * (quotients x).1, d * (quotients x).2) i : ℝ)| ≤ n) :
    |(∑' x, F x) / (n : ℝ) ^ 4| ≤ 324 * M * gaussianSieveWeight d := by
  have hbound (x : X) (hx : F x ≠ 0) := gaussianQuotientPairBounds n (Nat.cast_nonneg n)
    d hd (quotients x) (hfirst x hx) (hproduct x hx)
  exact abs_normalized_tsum_le_of_gaussian_quotient_box (gaussianPairIntCoordinates ∘ quotients)
    (gaussianPairIntCoordinates_injective.comp hinj) n hn d hd F M hM hF
    (fun x hx ↦ (hbound x hx).1) (fun x hx ↦ (hbound x hx).2)

#print axioms gaussianPairIntCoordinates_injective
#print axioms gaussianQuotientPairBounds
#print axioms abs_normalized_gaussian_quotient_tsum_le

end TriangleShapes
