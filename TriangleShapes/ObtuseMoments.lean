module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Lebesgue moments in the obtuse-probability computation

The product of the two coordinates on the unit simplex has the moments needed
for comparison with the product of two uniform coordinates on the unit square.
-/

public section

open MeasureTheory Set
open scoped Interval

namespace TriangleShapes

private theorem continuous_pow_succ_mul_log (k : ℕ) :
    Continuous (fun x : ℝ ↦ x ^ (k + 1) * Real.log x) := by
  simp_rw [pow_succ, mul_assoc]
  exact (continuous_id.pow k).mul Real.continuous_mul_log

/-- The logarithmic monomial integral, including convergence at zero. -/
theorem integral_pow_succ_mul_log (k : ℕ) :
    (∫ x : ℝ in 0..1, x ^ (k + 1) * Real.log x) = -1 / (k + 2 : ℝ) ^ 2 := by
  let c : ℝ := k + 2
  let F (x : ℝ) := x ^ (k + 2) * Real.log x / c - x ^ (k + 2) / c ^ 2
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hcont : Continuous F :=
    ((continuous_pow_succ_mul_log (k + 1)).div_const _).sub
      ((continuous_id.pow (k + 2)).div_const _)
  have hderiv (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt F (x ^ (k + 1) * Real.log x) x := by
    have hx₀ : x ≠ 0 := hx.1.ne'
    have hpow := hasDerivAt_pow (k + 2) x
    have hlog := Real.hasDerivAt_log hx₀
    convert ((hpow.mul hlog).div_const c).sub (hpow.div_const (c ^ 2)) using 1
    rw [show k + 2 - 1 = k + 1 by omega, pow_succ x (k + 1)]
    push_cast
    field_simp
    dsimp only [c]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hcont.continuousOn hderiv
    ((continuous_pow_succ_mul_log k).intervalIntegrable 0 1)]
  simp [F, c, neg_div]

/-- The unit right simplex in the coordinate plane. -/
@[expose]
def closedUnitSimplex : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

private theorem closedUnitSimplex_compact : IsCompact closedUnitSimplex := by
  have h : closedUnitSimplex = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∩
      {p : ℝ × ℝ | p.1 + p.2 ≤ 1} := by
    ext p
    simp only [closedUnitSimplex, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_Icc]
    constructor
    · rintro ⟨ha, hb, hab⟩
      exact ⟨⟨⟨ha, by linarith⟩, ⟨hb, by linarith⟩⟩, hab⟩
    · rintro ⟨⟨ha, hb⟩, hab⟩
      exact ⟨ha.1, hb.1, hab⟩
  rw [h]
  exact (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le (continuous_fst.add continuous_snd) continuous_const)

private theorem mem_closedUnitSimplex_fst {a b : ℝ} (h : (a, b) ∈ closedUnitSimplex) :
    a ∈ Icc (0 : ℝ) 1 := by
  rcases h with ⟨ha, hb, hab⟩
  exact ⟨ha, by linarith⟩

/-- Fubini's formula for a continuous function on the closed unit simplex. -/
theorem integral_closedUnitSimplex_eq_iterated (F : ℝ × ℝ → ℝ) (hF : Continuous F) :
    (∫ p in closedUnitSimplex, F p) = ∫ a : ℝ in 0..1, ∫ b : ℝ in 0..(1 - a), F (a, b) := by
  have hm := closedUnitSimplex_compact.measurableSet
  have hi : Integrable (closedUnitSimplex.indicator F)
      ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hF.continuousOn.integrableOn_compact closedUnitSimplex_compact).integrable_indicator hm
  rw [← integral_indicator hm, Measure.volume_eq_prod, integral_prod _ hi]
  have hslice (a : ℝ) : (∫ b : ℝ, closedUnitSimplex.indicator F (a, b)) =
      (Icc (0 : ℝ) 1).indicator (fun x ↦ ∫ b : ℝ in 0..(1 - x), F (x, b)) a := by
    by_cases ha : a ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem ha, intervalIntegral.integral_of_le (sub_nonneg.mpr ha.2),
        ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
      congr 1
      funext b
      have hmem : (a, b) ∈ closedUnitSimplex ↔ b ∈ Icc 0 (1 - a) := by
        simp only [closedUnitSimplex, mem_ofPred_eq, mem_Icc, ha.1, true_and]
        exact and_congr_right fun _ ↦ by constructor <;> intro h <;> linarith
      by_cases hb : b ∈ Icc 0 (1 - a)
      · rw [indicator_of_mem (hmem.mpr hb), indicator_of_mem hb]
      · rw [indicator_of_notMem (fun h ↦ hb (hmem.mp h)), indicator_of_notMem hb]
    · rw [indicator_of_notMem ha]
      have hz (b : ℝ) : (a, b) ∉ closedUnitSimplex := fun h ↦ ha (mem_closedUnitSimplex_fst h)
      simp only [indicator_of_notMem (hz _), integral_zero]
  simp_rw [hslice]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]

private theorem integral_closedUnitSimplex_factor (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ p in closedUnitSimplex, f p.1 * p.2) = ∫ a : ℝ in 0..1, f a * (1 - a) ^ 2 / 2 := by
  rw [integral_closedUnitSimplex_eq_iterated (fun p ↦ f p.1 * p.2) (by fun_prop)]
  have hinner (a : ℝ) : (∫ b : ℝ in 0..(1 - a), f a * b) = f a * (1 - a) ^ 2 / 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  simp_rw [hinner]

/-- The unnormalized first product moment on the unit simplex. -/
theorem integral_closedUnitSimplex_product :
    (∫ p in closedUnitSimplex, p.1 * p.2) = 1 / 24 := by
  change (∫ p in closedUnitSimplex, id p.1 * p.2) = _
  rw [integral_closedUnitSimplex_factor id continuous_id]
  have hsplit : (fun a : ℝ ↦ id a * (1 - a) ^ 2 / 2) =
      (fun a : ℝ ↦ (1 / 2) * a - a ^ 2 + (1 / 2) * a ^ 3) := by
    funext a
    simp only [id_eq]
    ring
  rw [hsplit, intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_pow, integral_pow]
  · norm_num
  all_goals apply Continuous.intervalIntegrable; fun_prop

private theorem integral_closedUnitSimplex_swap (f : ℝ × ℝ → ℝ) :
    (∫ p in closedUnitSimplex, f p.swap) = ∫ p in closedUnitSimplex, f p := by
  have hset : Prod.swap ⁻¹' closedUnitSimplex = closedUnitSimplex := by
    ext p
    simp only [mem_preimage, closedUnitSimplex, mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap,
      add_comm p.2 p.1, and_left_comm]
  have hpres : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  simpa only [hset] using
    hpres.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding f closedUnitSimplex

private theorem integral_logMoment_factor :
    (∫ a : ℝ in 0..1, (a * Real.log a) * (1 - a) ^ 2 / 2) = -13 / 288 := by
  have hsplit : (fun a : ℝ ↦ (a * Real.log a) * (1 - a) ^ 2 / 2) =
      (fun a : ℝ ↦ (1 / 2) * (a * Real.log a) - a ^ 2 * Real.log a +
        (1 / 2) * (a ^ 3 * Real.log a)) := by
    funext a
    ring
  have h₁ : (∫ a : ℝ in 0..1, a * Real.log a) = -1 / 4 := by
    convert integral_pow_succ_mul_log 0 using 1 <;> norm_num
  have h₂ : (∫ a : ℝ in 0..1, a ^ 2 * Real.log a) = -1 / 9 := by
    convert integral_pow_succ_mul_log 1 using 1
    norm_num
  have h₃ : (∫ a : ℝ in 0..1, a ^ 3 * Real.log a) = -1 / 16 := by
    convert integral_pow_succ_mul_log 2 using 1
    norm_num
  have c₁ := Real.continuous_mul_log
  have c₂ : Continuous (fun a : ℝ ↦ a ^ 2 * Real.log a) := continuous_pow_succ_mul_log 1
  have c₃ : Continuous (fun a : ℝ ↦ a ^ 3 * Real.log a) := continuous_pow_succ_mul_log 2
  rw [hsplit, intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h₁, h₂, h₃]
  · norm_num
  all_goals apply Continuous.intervalIntegrable; fun_prop

/-- The unnormalized logarithmic product moment on the unit simplex. -/
theorem integral_closedUnitSimplex_product_log :
    (∫ p in closedUnitSimplex, (p.1 * p.2) * Real.log (p.1 * p.2)) = -13 / 144 := by
  let g (p : ℝ × ℝ) := (p.1 * Real.log p.1) * p.2
  have hg : Continuous g := (Real.continuous_mul_log.comp continuous_fst).mul continuous_snd
  have hgc : Continuous (fun p : ℝ × ℝ ↦ g p.swap) := hg.comp continuous_swap
  have hsplit : (fun p : ℝ × ℝ ↦ (p.1 * p.2) * Real.log (p.1 * p.2)) =
      (fun p ↦ g p + g p.swap) := by
    funext p
    by_cases h₁ : p.1 = 0
    · simp [g, h₁]
    by_cases h₂ : p.2 = 0
    · simp [g, h₂]
    rw [Real.log_mul h₁ h₂]
    dsimp only [g, Prod.fst_swap, Prod.snd_swap]
    ring
  rw [hsplit, integral_add (hg.continuousOn.integrableOn_compact closedUnitSimplex_compact)
    (hgc.continuousOn.integrableOn_compact closedUnitSimplex_compact), integral_closedUnitSimplex_swap]
  have hm : (∫ p in closedUnitSimplex, g p) = -13 / 288 :=
    (integral_closedUnitSimplex_factor (fun a ↦ a * Real.log a) Real.continuous_mul_log).trans
      integral_logMoment_factor
  rw [hm]
  norm_num

/-- The mixed moment entering the comparison of the two coordinate products. -/
theorem integral_closedUnitSimplex_mixedMoment :
    (∫ p in closedUnitSimplex, (p.1 * p.2) * (1 - Real.log (p.1 * p.2))) = 19 / 144 := by
  have h : (fun p : ℝ × ℝ ↦ (p.1 * p.2) * (1 - Real.log (p.1 * p.2))) =
      (fun p ↦ p.1 * p.2 - (p.1 * p.2) * Real.log (p.1 * p.2)) := by
    funext p
    ring
  have hprod : Continuous (fun p : ℝ × ℝ ↦ p.1 * p.2) := by fun_prop
  have hlog : Continuous (fun p : ℝ × ℝ ↦ (p.1 * p.2) * Real.log (p.1 * p.2)) :=
    Real.continuous_mul_log.comp hprod
  rw [h, integral_sub (hprod.continuousOn.integrableOn_compact closedUnitSimplex_compact)
    (hlog.continuousOn.integrableOn_compact closedUnitSimplex_compact),
    integral_closedUnitSimplex_product, integral_closedUnitSimplex_product_log]
  norm_num

/-- The unit simplex occupies half the unit square. -/
theorem volume_real_closedUnitSimplex : volume.real closedUnitSimplex = 1 / 2 := by
  have hm := closedUnitSimplex_compact.measurableSet
  rw [← integral_indicator_one hm, integral_indicator hm,
    integral_closedUnitSimplex_eq_iterated (1 : ℝ × ℝ → ℝ) continuous_const]
  simp only [Pi.one_apply, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  have hone : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have hid : IntervalIntegrable (fun x : ℝ ↦ x) volume 0 1 :=
    continuous_id.intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub hone hid, intervalIntegral.integral_const, integral_id]
  norm_num

/-- The mixed moment with area-normalized measure on the unit simplex. -/
theorem normalized_closedUnitSimplex_mixedMoment :
    (∫ p in closedUnitSimplex, (p.1 * p.2) * (1 - Real.log (p.1 * p.2))) /
      volume.real closedUnitSimplex = 19 / 72 := by
  rw [integral_closedUnitSimplex_mixedMoment, volume_real_closedUnitSimplex]
  norm_num

/-- The open positive unit square with the coordinate product restricted by `t`. -/
@[expose]
def positiveProductBelow (t : ℝ) : Set (ℝ × ℝ) :=
  (Ioo 0 1 ×ˢ Ioo 0 1) ∩ {p | p.1 * p.2 < t}

private theorem positiveProductBelow_measurable (t : ℝ) : MeasurableSet (positiveProductBelow t) :=
  (measurableSet_Ioo.prod measurableSet_Ioo).inter
    (isOpen_lt (continuous_fst.mul continuous_snd) continuous_const).measurableSet

private theorem positiveProductBelow_slice (t a : ℝ) (ht : 0 < t) :
    (∫ b : ℝ, (positiveProductBelow t).indicator (1 : ℝ × ℝ → ℝ) (a, b)) =
      (Ioo 0 1).indicator (fun x ↦ min 1 (t / x)) a := by
  by_cases ha : a ∈ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem ha]
    have hmem (b : ℝ) : (a, b) ∈ positiveProductBelow t ↔ b ∈ Ioo 0 (min 1 (t / a)) := by
      rw [mem_Ioo, lt_min_iff]
      simp only [positiveProductBelow, mem_inter_iff, mem_ofPred_eq, mem_prod, ha, true_and, mem_Ioo]
      have hb : a * b < t ↔ b < t / a := by rw [lt_div_iff₀ ha.1, mul_comm b a]
      rw [hb]
      exact and_assoc
    have hind : (fun b : ℝ ↦ (positiveProductBelow t).indicator (1 : ℝ × ℝ → ℝ) (a, b)) =
        (Ioo 0 (min 1 (t / a))).indicator 1 := by
      funext b
      by_cases hb : b ∈ Ioo 0 (min 1 (t / a))
      · simp only [indicator_of_mem ((hmem b).mpr hb), indicator_of_mem hb, Pi.one_apply]
      · rw [indicator_of_notMem (fun h ↦ hb ((hmem b).mp h)), indicator_of_notMem hb]
    rw [hind, integral_indicator_one measurableSet_Ioo,
      Real.volume_real_Ioo_of_le (le_min zero_le_one (div_nonneg ht.le ha.1.le)), sub_zero]
  · rw [indicator_of_notMem ha]
    have hz (b : ℝ) : (a, b) ∉ positiveProductBelow t := fun h ↦ ha h.1.1
    simp only [indicator_of_notMem (hz _), integral_zero]

/-- The product of two uniform positive coordinates has distribution function
`t * (1 - log t)` on the open unit interval. -/
theorem volume_real_positiveProductBelow {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) :
    volume.real (positiveProductBelow t) = t * (1 - Real.log t) := by
  have hsub : positiveProductBelow t ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    fun _ hp ↦ ⟨Ioo_subset_Icc_self hp.1.1, Ioo_subset_Icc_self hp.1.2⟩
  have hcompact : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hs := positiveProductBelow_measurable t
  have him : Integrable ((positiveProductBelow t).indicator (1 : ℝ × ℝ → ℝ))
      ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact ((continuousOn_const.integrableOn_compact hcompact).mono_set hsub).integrable_indicator hs
  rw [← integral_indicator_one hs, Measure.volume_eq_prod, integral_prod _ him]
  simp_rw [positiveProductBelow_slice t _ ht]
  have hsplit : (Ioo (0 : ℝ) 1).indicator (fun x ↦ min 1 (t / x)) =
      (fun x ↦ (Ioc 0 t).indicator 1 x + (Ioo t 1).indicator (fun y ↦ t / y) x) := by
    funext x
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hx]
      by_cases hxt : x ≤ t
      · have hdiv : 1 ≤ t / x := (le_div_iff₀ hx.1).mpr (by simpa only [one_mul] using hxt)
        rw [indicator_of_mem (show x ∈ Ioc 0 t from ⟨hx.1, hxt⟩),
          indicator_of_notMem (show x ∉ Ioo t 1 from fun h ↦ (not_lt_of_ge hxt) h.1),
          min_eq_left hdiv, add_zero, Pi.one_apply]
      · have htx := lt_of_not_ge hxt
        have hdiv : t / x ≤ 1 := (div_le_iff₀ hx.1).mpr (by simpa only [one_mul] using htx.le)
        rw [indicator_of_notMem (show x ∉ Ioc 0 t from fun h ↦ hxt h.2),
          indicator_of_mem (show x ∈ Ioo t 1 from ⟨htx, hx.2⟩), min_eq_right hdiv, zero_add]
    · have hout₁ : x ∉ Ioc 0 t := fun h ↦ hx ⟨h.1, h.2.trans_lt ht₁⟩
      have hout₂ : x ∉ Ioo t 1 := fun h ↦ hx ⟨ht.trans h.1, h.2⟩
      rw [indicator_of_notMem hx, indicator_of_notMem hout₁, indicator_of_notMem hout₂, add_zero]
  have hi₁ : Integrable ((Ioc 0 t).indicator (1 : ℝ → ℝ)) volume :=
    ((continuousOn_const.integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
  have hcont : ContinuousOn (fun x : ℝ ↦ t / x) (Icc t 1) :=
    continuousOn_const.div continuousOn_id (fun x hx ↦ (ht.trans_le hx.1).ne')
  have hi₂ : Integrable ((Ioo t 1).indicator (fun x ↦ t / x)) volume :=
    ((hcont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self).integrable_indicator
      measurableSet_Ioo
  rw [hsplit, integral_add hi₁ hi₂, integral_indicator_one measurableSet_Ioc,
    Real.volume_real_Ioc_of_le ht.le, sub_zero, integral_indicator measurableSet_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht₁.le]
  have hre : (fun x : ℝ ↦ t / x) = (fun x ↦ t * (1 / x)) := by
    funext x
    rw [mul_one_div]
  rw [hre, intervalIntegral.integral_const_mul, integral_one_div_of_pos ht zero_lt_one,
    Real.log_div one_ne_zero ht.ne', Real.log_one]
  ring

#print axioms integral_pow_succ_mul_log
#print axioms integral_closedUnitSimplex_eq_iterated
#print axioms integral_closedUnitSimplex_product
#print axioms integral_closedUnitSimplex_product_log
#print axioms integral_closedUnitSimplex_mixedMoment
#print axioms volume_real_closedUnitSimplex
#print axioms normalized_closedUnitSimplex_mixedMoment
#print axioms volume_real_positiveProductBelow

end TriangleShapes
