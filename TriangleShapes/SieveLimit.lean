module

public import Mathlib.Algebra.GroupWithZero.Associated
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Defs.Filter
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Complex.Module

/-!
# Dominated limit for the Gaussian sieve

The fourth inverse power of Gaussian modulus is summable. Tannery's theorem
therefore applies to normalized divisor counts with a uniform bound by that
weight, including after multiplication by the Gaussian Möbius coefficients.
-/

public section

open Filter
open scoped Topology

namespace TriangleShapes

noncomputable section

/-- The reciprocal of the four-dimensional covolume for multiplication by `d`
on two copies of the Gaussian lattice. -/
@[expose]
def gaussianSieveWeight (d : GaussianInt) : ℝ := (‖(d : ℂ)‖ ^ 4)⁻¹

/-- Mathlib's integral Gaussian norm is already squared Euclidean modulus. -/
theorem gaussianSieveWeight_eq_inv_norm_sq (d : GaussianInt) :
    gaussianSieveWeight d = ((d.norm : ℝ) ^ 2)⁻¹ := by
  rw [gaussianSieveWeight, GaussianInt.intCast_real_norm, Complex.normSq_eq_norm_sq, ← pow_mul]

/-- One chosen Gaussian integer from each associate class. -/
def gaussianAssociateRepresentative (d : Associates GaussianInt) : GaussianInt :=
  (Associates.exists_rep d).choose

@[simp]
theorem mk_gaussianAssociateRepresentative (d : Associates GaussianInt) :
    Associates.mk (gaussianAssociateRepresentative d) = d :=
  (Associates.exists_rep d).choose_spec

theorem gaussianAssociateRepresentative_injective :
    Function.Injective gaussianAssociateRepresentative := by
  intro a b hab
  simpa only [mk_gaussianAssociateRepresentative] using congrArg Associates.mk hab

theorem gaussianAssociateRepresentative_ne_zero {d : Associates GaussianInt} (hd : d ≠ 0) :
    gaussianAssociateRepresentative d ≠ 0 := by
  apply Associates.mk_ne_zero.mp
  simpa only [mk_gaussianAssociateRepresentative] using hd

private abbrev gaussianLattice : Submodule ℤ ℂ :=
  Submodule.span ℤ (Set.range Complex.basisOneI)

private def gaussianLatticePoint (d : GaussianInt) : gaussianLattice := by
  refine ⟨(d : ℂ), (Complex.basisOneI.mem_span_iff_repr_mem ℤ _).mpr ?_⟩
  intro i
  fin_cases i
  · exact ⟨d.re, by simp⟩
  · exact ⟨d.im, by simp⟩

/-- The Gaussian divisor weights are absolutely summable, by the lattice
p-series theorem in real dimension two. The zero term is zero in Lean's
convention for inverse, and is discarded in the divisor sum itself. -/
theorem summable_gaussianSieveWeight : Summable gaussianSieveWeight := by
  have hdim : Module.finrank ℤ gaussianLattice < 4 := by
    rw [ZLattice.rank ℝ gaussianLattice, Module.finrank_eq_card_basis Complex.basisOneI]
    decide
  have hs := ZLattice.summable_norm_pow_inv gaussianLattice 4 hdim
  have hinj : Function.Injective gaussianLatticePoint :=
    fun _ _ h ↦ GaussianInt.toComplex_injective (congrArg Subtype.val h)
  exact (hs.comp_injective hinj).congr fun d ↦ by
    change ‖(d : ℂ)‖⁻¹ ^ 4 = (‖(d : ℂ)‖ ^ 4)⁻¹
    rw [inv_pow]

/-- A family indexed by distinct integer points in a coordinate box has a
uniform bound for its weighted sum. This is the finite divisor-quotient count
bound with `A` the maximum magnitude of a quotient coordinate. -/
theorem abs_tsum_le_of_integer_box {X : Type*} (coordinates : X → Fin 4 → ℤ)
    (hinj : Function.Injective coordinates) (A M : ℝ) (hA : 1 ≤ A) (hM : 0 ≤ M)
    (hcoordinate : ∀ x i, |(coordinates x i : ℝ)| ≤ A) (F : X → ℝ)
    (hF : ∀ x, |F x| ≤ M) : |∑' x, F x| ≤ 81 * M * A ^ 4 := by
  let interval := Finset.Icc (-⌊A⌋) ⌊A⌋
  let embed : X → Fin 4 → ↥interval := fun x i ↦ ⟨coordinates x i, by
    have h := abs_le.mp (hcoordinate x i)
    have hlow : ⌈-A⌉ ≤ coordinates x i := Int.ceil_le.mpr h.1
    rw [Int.ceil_neg] at hlow
    apply Finset.mem_Icc.mpr
    exact ⟨hlow, Int.le_floor.mpr h.2⟩⟩
  have hembed : Function.Injective embed := fun _ _ h ↦
    hinj (funext fun i ↦ congrArg Subtype.val (congrFun h i))
  let : Fintype X := Fintype.ofInjective embed hembed
  have hcard : Fintype.card X ≤ interval.card ^ 4 := by
    simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using
      Fintype.card_le_of_injective embed hembed
  have hfloor : (0 : ℤ) ≤ ⌊A⌋ := Int.floor_nonneg.mpr (by linarith)
  have hi : (interval.card : ℤ) = ⌊A⌋ + 1 - (-⌊A⌋) :=
    Int.card_Icc_of_le (-⌊A⌋) ⌊A⌋ (by omega)
  have hir : (interval.card : ℝ) = (⌊A⌋ : ℝ) + 1 - -(⌊A⌋ : ℝ) := by exact_mod_cast hi
  have hsize : (interval.card : ℝ) ≤ 3 * A := by
    linarith [Int.floor_le A]
  have hcard' : (Fintype.card X : ℝ) ≤ (interval.card : ℝ) ^ 4 := by exact_mod_cast hcard
  rw [tsum_fintype]
  calc
    |∑ x, F x| ≤ ∑ x, |F x| := by simpa only [Real.norm_eq_abs] using norm_sum_le _ F
    _ ≤ ∑ _ : X, M := Finset.sum_le_sum fun x _ ↦ hF x
    _ = (Fintype.card X : ℝ) * M := by simp
    _ ≤ (3 * A) ^ 4 * M := mul_le_mul_of_nonneg_right
      (hcard'.trans (pow_le_pow_left₀ (by positivity) hsize 4)) hM
    _ = 81 * M * A ^ 4 := by ring

/-- The integer-box bound normalized at a positive scale `n`. The relevant
quotient radius for the square window is `√2 * n / ‖d‖`. Only nonzero terms
need satisfy the coordinate bound, and a radius below one forces a zero sum. -/
theorem abs_normalized_tsum_le_of_gaussian_quotient_box {X : Type*}
    (coordinates : X → Fin 4 → ℤ) (hinj : Function.Injective coordinates)
    (n : ℕ) (hn : n ≠ 0) (d : GaussianInt) (hd : d ≠ 0)
    (F : X → ℝ) (M : ℝ) (hM : 0 ≤ M) (hF : ∀ x, |F x| ≤ M)
    (hA : ∀ x, F x ≠ 0 → 1 ≤ Real.sqrt 2 * n / ‖(d : ℂ)‖)
    (hcoordinate : ∀ x, F x ≠ 0 → ∀ i,
      |(coordinates x i : ℝ)| ≤ Real.sqrt 2 * n / ‖(d : ℂ)‖) :
    |(∑' x, F x) / (n : ℝ) ^ 4| ≤ 324 * M * gaussianSieveWeight d := by
  by_cases hradius : 1 ≤ Real.sqrt 2 * n / ‖(d : ℂ)‖
  · have hs := abs_tsum_le_of_integer_box (X := Function.support F)
      (coordinates ∘ Subtype.val) (hinj.comp Subtype.val_injective)
      _ M hradius hM (fun x i ↦ hcoordinate x x.property i) (fun x ↦ F x) (fun x ↦ hF x)
    rw [tsum_subtype_support] at hs
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hd' : ‖(d : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (mt GaussianInt.toComplex_eq_zero.mp hd)
    have hsqrt : (Real.sqrt 2) ^ 4 = 4 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ 4)]
    calc
      _ ≤ 81 * M * (Real.sqrt 2 * n / ‖(d : ℂ)‖) ^ 4 / (n : ℝ) ^ 4 :=
        div_le_div_of_nonneg_right hs (by positivity)
      _ = _ := by
        simp only [div_pow, mul_pow, hsqrt, gaussianSieveWeight]
        field_simp
        ring
  · have hFzero (x : X) : F x = 0 := by
      by_contra hx
      exact hradius (hA x hx)
    simp only [hFzero, tsum_zero, zero_div, abs_zero, gaussianSieveWeight]
    positivity

/-- Use one Gaussian representative per nonzero associate class, or any other
injective index system of divisors. Once fixed-divisor convergence and a
uniform bound have been proved, the limits can be summed with real coefficients
of magnitude at most one. -/
theorem tendsto_gaussianSieveSum {ι : Type*} (representative : ι → GaussianInt)
    (hinj : Function.Injective representative) (coefficient : ι → ℝ)
    (hcoefficient : ∀ i, |coefficient i| ≤ 1) (count : ℕ → ι → ℝ) (mass C : ℝ)
    (hpointwise : ∀ i, Tendsto (fun n ↦ count n i) atTop
      (𝓝 (gaussianSieveWeight (representative i) * mass)))
    (hbound : ∀ᶠ n in atTop, ∀ i, |count n i| ≤ C * gaussianSieveWeight (representative i)) :
    Tendsto (fun n ↦ ∑' i, coefficient i * count n i) atTop
      (𝓝 ((∑' i, coefficient i * gaussianSieveWeight (representative i)) * mass)) := by
  have hs := (summable_gaussianSieveWeight.comp_injective hinj).mul_left C
  have hlim (i : ι) := (hpointwise i).const_mul (coefficient i)
  have hdom : ∀ᶠ n in atTop, ∀ i,
      ‖coefficient i * count n i‖ ≤ C * gaussianSieveWeight (representative i) := by
    filter_upwards [hbound] with n hn i
    calc
      ‖coefficient i * count n i‖ = |coefficient i| * |count n i| := by
        rw [Real.norm_eq_abs, abs_mul]
      _ ≤ 1 * |count n i| := mul_le_mul_of_nonneg_right (hcoefficient i) (abs_nonneg _)
      _ ≤ C * gaussianSieveWeight (representative i) := by simpa only [one_mul] using hn i
  simpa only [← mul_assoc, tsum_mul_right] using
    (tendsto_tsum_of_dominated_convergence hs hlim hdom)

#print axioms summable_gaussianSieveWeight
#print axioms gaussianSieveWeight_eq_inv_norm_sq
#print axioms mk_gaussianAssociateRepresentative
#print axioms gaussianAssociateRepresentative_injective
#print axioms gaussianAssociateRepresentative_ne_zero
#print axioms abs_tsum_le_of_integer_box
#print axioms abs_normalized_tsum_le_of_gaussian_quotient_box
#print axioms tendsto_gaussianSieveSum

end

end TriangleShapes
