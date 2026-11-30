module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
The area law for normalized side lengths. The chart stores `(b,a)` so that
vertical slices are indexed by the second side length in the manuscript.
-/

public section

open MeasureTheory Set
open scoped ENNReal Interval

namespace TriangleShapes

noncomputable section

private def sliceRegion (lo hi : ℝ) (upper : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioo lo hi ∧ p.2 ∈ Ioo (1 - p.1) (upper p.1)}

/-- All labelled side lengths are positive, below one, and sum to two. The
unrecorded side length is `2 - p.2 - p.1`. -/
def labelledSideChart : Set (ℝ × ℝ) := sliceRegion 0 1 (fun _ ↦ 1)

private def obtuseSliceUpper (b : ℝ) : ℝ := 2 * (1 - b) / (2 - b)

/-- The locus in the labelled chart where the angle opposite the third side is obtuse. -/
def obtuseAtThirdChart : Set (ℝ × ℝ) := sliceRegion 0 1 obtuseSliceUpper

private theorem obtained_upper_continuous : ContinuousOn obtuseSliceUpper (Icc 0 1) := by
  unfold obtuseSliceUpper
  apply (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn.div
    (continuous_const.sub continuous_id).continuousOn
  intro b hb
  change 2 - b ≠ 0
  linarith [hb.2]

private theorem obtuseSliceUpper_measurable : Measurable obtuseSliceUpper := by
  unfold obtuseSliceUpper
  fun_prop

private theorem sliceRegion_measurable {lo hi : ℝ} {upper : ℝ → ℝ} (hu : Measurable upper) :
    MeasurableSet (sliceRegion lo hi upper) := by
  change MeasurableSet (Prod.fst ⁻¹' Ioo lo hi ∩
    ({p : ℝ × ℝ | 1 - p.1 < p.2} ∩ {p : ℝ × ℝ | p.2 < upper p.1}))
  exact (measurable_fst measurableSet_Ioo).inter
    ((measurableSet_lt (measurable_const.sub measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd (hu.comp measurable_fst)))

private theorem sliceRegion_volume {lo hi : ℝ} (hle : lo ≤ hi) (upper : ℝ → ℝ)
    (hu : Measurable upper) (hc : ContinuousOn upper (Icc lo hi))
    (hlow : ∀ b ∈ Ioo lo hi, 1 - b ≤ upper b) :
    volume.real (sliceRegion lo hi upper) = ∫ b in lo..hi, (upper b - (1 - b)) := by
  let len : ℝ → ℝ := fun b ↦ upper b - (1 - b)
  have hc' : ContinuousOn len (Icc lo hi) :=
    hc.sub (continuous_const.sub continuous_id).continuousOn
  have hInt : IntegrableOn len (Ioo lo hi) volume :=
    (hc'.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hNonneg : 0 ≤ᵐ[volume.restrict (Ioo lo hi)] len := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with b hb
    exact sub_nonneg.mpr (hlow b hb)
  have hslices (b : ℝ) : (volume : Measure ℝ) (Prod.mk b ⁻¹' sliceRegion lo hi upper) =
      (Ioo lo hi).indicator (fun x ↦ ENNReal.ofReal (len x)) b := by
    by_cases hb : b ∈ Ioo lo hi
    · rw [indicator_of_mem hb, ← Real.volume_Ioo]
      congr 1
      ext a
      change (b ∈ Ioo lo hi ∧ a ∈ Ioo (1 - b) (upper b)) ↔ a ∈ Ioo (1 - b) (upper b)
      exact and_iff_right hb
    · rw [indicator_of_notMem hb]
      have hempty : Prod.mk b ⁻¹' sliceRegion lo hi upper = ∅ := by
        ext a
        change (b ∈ Ioo lo hi ∧ a ∈ Ioo (1 - b) (upper b)) ↔ False
        exact ⟨fun h ↦ hb h.1, False.elim⟩
      rw [hempty, measure_empty]
  change ((volume : Measure ℝ).prod volume).real (sliceRegion lo hi upper) = _
  rw [measureReal_def, Measure.prod_apply (sliceRegion_measurable hu), lintegral_congr hslices,
    lintegral_indicator measurableSet_Ioo, ← ofReal_integral_eq_lintegral_ofReal hInt hNonneg,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hNonneg),
    intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]

theorem labelledSideChart_volume : volume.real labelledSideChart = 1 / 2 := by
  rw [labelledSideChart, sliceRegion_volume zero_le_one _ measurable_const continuousOn_const (by
    intro b hb
    linarith [hb.1])]
  have heq (b : ℝ) : 1 - (1 - b) = b := by ring
  simp [heq]

theorem mem_obtuseAtThirdChart {p : ℝ × ℝ} :
    p ∈ obtuseAtThirdChart ↔ p ∈ labelledSideChart ∧ (2 - p.2 - p.1) ^ 2 > p.2 ^ 2 + p.1 ^ 2 := by
  by_cases hb : p.1 ∈ Ioo (0 : ℝ) 1
  · have hpos : 0 < 2 - p.1 := by linarith [hb.2]
    have hu : obtuseSliceUpper p.1 < 1 := by
      rw [obtuseSliceUpper, div_lt_iff₀ hpos]
      linarith [hb.1]
    have hrew : (2 - p.2 - p.1) ^ 2 - (p.2 ^ 2 + p.1 ^ 2) =
        2 * (2 * (1 - p.1) - p.2 * (2 - p.1)) := by ring
    have hbound : p.2 < obtuseSliceUpper p.1 ↔ p.2 ^ 2 + p.1 ^ 2 < (2 - p.2 - p.1) ^ 2 := by
      rw [obtuseSliceUpper, lt_div_iff₀ hpos]
      constructor <;> intro hineq <;> nlinarith only [hrew, hineq]
    exact ⟨fun h ↦ ⟨⟨hb, h.2.1, h.2.2.trans hu⟩, hbound.mp h.2.2⟩,
      fun h ↦ ⟨hb, h.1.2.1, hbound.mpr h.2⟩⟩
  · exact ⟨fun h ↦ (hb h.1).elim, fun h ↦ (hb h.1.1).elim⟩

private theorem obtuseSlice_integral :
    (∫ b in (0 : ℝ)..1, (obtuseSliceUpper b - (1 - b))) = 3 / 2 - 2 * Real.log 2 := by
  have hid : EqOn (fun b ↦ obtuseSliceUpper b - (1 - b))
      (fun b ↦ (1 + b) - 2 * (2 - b)⁻¹) [[(0 : ℝ), 1]] := by
    intro b hb
    have hb' : b ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using hb
    dsimp [obtuseSliceUpper]
    have hden : 2 - b ≠ 0 := by linarith [hb'.2]
    field_simp [hden]
    ring
  have hinv : ContinuousOn (fun b : ℝ ↦ (2 - b)⁻¹) [[(0 : ℝ), 1]] := by
    apply (continuous_const.sub continuous_id).continuousOn.inv₀
    intro b hb
    have hb' : b ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using hb
    change 2 - b ≠ 0
    linarith [hb'.2]
  have hconst : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 :=
    continuous_const.intervalIntegrable _ _
  have hidInt : IntervalIntegrable (fun b : ℝ ↦ b) volume 0 1 := continuous_id.intervalIntegrable _ _
  have hreparam : (∫ b in (0 : ℝ)..1, (2 - b)⁻¹) = Real.log 2 := by
    rw [intervalIntegral.integral_comp_sub_left]
    norm_num [integral_inv_of_pos]
  rw [intervalIntegral.integral_congr hid,
    intervalIntegral.integral_sub (hconst.add hidInt) (hinv.intervalIntegrable.const_mul 2),
    intervalIntegral.integral_add hconst hidInt, intervalIntegral.integral_const_mul, hreparam]
  norm_num

theorem obtuseAtThirdChart_volume : volume.real obtuseAtThirdChart = 3 / 2 - 2 * Real.log 2 := by
  rw [obtuseAtThirdChart, sliceRegion_volume zero_le_one _ obtuseSliceUpper_measurable
    obtained_upper_continuous]
  · exact obtuseSlice_integral
  · intro b hb
    have hden : 0 < 2 - b := by linarith [hb.2]
    rw [obtuseSliceUpper, le_div_iff₀ hden]
    nlinarith [mul_nonneg hb.1.le (sub_nonneg.mpr hb.2.le)]

/-- The original paper's sorted side-length chart, with the coordinates stored as `(b,a)`. -/
def sortedSideChart : Set (ℝ × ℝ) :=
  {p | p ∈ labelledSideChart ∧ p.2 ≤ p.1 ∧ p.1 ≤ 2 - p.2 - p.1}

theorem mem_labelledSideChart {p : ℝ × ℝ} :
    p ∈ labelledSideChart ↔ (0 < p.1 ∧ p.1 < 1) ∧ 1 - p.1 < p.2 ∧ p.2 < 1 := Iff.rfl

theorem mem_sortedSideChart {p : ℝ × ℝ} :
    p ∈ sortedSideChart ↔ p ∈ labelledSideChart ∧ p.2 ≤ p.1 ∧ p.1 ≤ 2 - p.2 - p.1 := Iff.rfl

theorem sortedSideChart_measurable : MeasurableSet sortedSideChart :=
  (sliceRegion_measurable measurable_const).inter
    ((measurableSet_le measurable_snd measurable_fst).inter
      (measurableSet_le measurable_fst (by fun_prop)))

private theorem labelledSideChart_measure_lt_top : volume labelledSideChart < ∞ := by
  apply lt_of_le_of_lt (measure_mono (t := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ?_)
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  intro p hp
  obtain ⟨⟨hb0, hb1⟩, hab, ha1⟩ := mem_labelledSideChart.mp hp
  exact ⟨⟨hb0.le, hb1.le⟩, ⟨by linarith, ha1.le⟩⟩

private theorem volume_graph_eq_zero (f : ℝ → ℝ) (hf : Measurable f) :
    volume {p : ℝ × ℝ | p.2 = f p.1} = 0 := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.2 = f p.1} :=
    measurableSet_eq_fun measurable_snd (hf.comp measurable_fst)
  change ((volume : Measure ℝ).prod volume) {p : ℝ × ℝ | p.2 = f p.1} = 0
  rw [Measure.prod_apply hmeas]
  have hs (b : ℝ) : Prod.mk b ⁻¹' {p : ℝ × ℝ | p.2 = f p.1} = {f b} := rfl
  simp [hs]

private def strictChartUpper (b : ℝ) : ℝ := min b (2 - 2 * b)

private theorem sortedSideChart_ae_eq_strict :
    sortedSideChart =ᵐ[volume] sliceRegion (1 / 2) 1 strictChartUpper := by
  have hne₁ : ∀ᵐ p : ℝ × ℝ ∂volume, p.2 ≠ p.1 :=
    ae_iff.mpr (by simpa only [not_ne_iff, id_eq] using volume_graph_eq_zero id measurable_id)
  have hne₂ : ∀ᵐ p : ℝ × ℝ ∂volume, p.2 ≠ 2 - 2 * p.1 :=
    ae_iff.mpr (by simpa only [not_ne_iff] using volume_graph_eq_zero (fun b ↦ 2 - 2 * b) (by fun_prop))
  filter_upwards [hne₁, hne₂] with p h₁ h₂
  change p ∈ sortedSideChart ↔ p.1 ∈ Ioo (1 / 2) 1 ∧ p.2 ∈ Ioo (1 - p.1) (strictChartUpper p.1)
  rw [mem_sortedSideChart, mem_labelledSideChart]
  constructor
  · rintro ⟨⟨⟨_, hb1⟩, ha0, _⟩, hab, hbc⟩
    exact ⟨⟨by linarith, hb1⟩, ha0, lt_min (lt_of_le_of_ne hab h₁)
      (lt_of_le_of_ne (by linarith) h₂)⟩
  · rintro ⟨⟨hb0, hb1⟩, ha0, ham⟩
    obtain ⟨hab, hac⟩ := lt_min_iff.mp ham
    exact ⟨⟨⟨by linarith, hb1⟩, ha0, hab.trans hb1⟩, hab.le, by linarith⟩

private theorem integral_affine (a b m c : ℝ) :
    (∫ x in a..b, (m * x + c)) = m * ((b ^ 2 - a ^ 2) / 2) + (b - a) * c := by
  have hm : IntervalIntegrable (fun x : ℝ ↦ m * x) volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable a b
  rw [intervalIntegral.integral_add hm
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_const, smul_eq_mul]

private theorem strictSlice_integral :
    (∫ b in (1 / 2 : ℝ)..1, (strictChartUpper b - (1 - b))) = 1 / 12 := by
  have hc : Continuous (fun b ↦ strictChartUpper b - (1 - b)) := by
    unfold strictChartUpper
    exact (continuous_id.min (by fun_prop)).sub (by fun_prop)
  have hlow : EqOn (fun b ↦ strictChartUpper b - (1 - b)) (fun b ↦ 2 * b + (-1))
      [[(1 / 2 : ℝ), 2 / 3]] := by
    intro b hb
    rw [uIcc_of_le (by norm_num)] at hb
    dsimp [strictChartUpper]
    rw [min_eq_left (by linarith [hb.2])]
    ring
  have hhigh : EqOn (fun b ↦ strictChartUpper b - (1 - b)) (fun b ↦ (-1) * b + 1)
      [[(2 / 3 : ℝ), 1]] := by
    intro b hb
    rw [uIcc_of_le (by norm_num)] at hb
    dsimp [strictChartUpper]
    rw [min_eq_right (by linarith [hb.1])]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (1 / 2) (2 / 3)) (hc.intervalIntegrable (2 / 3) 1),
    intervalIntegral.integral_congr hlow, intervalIntegral.integral_congr hhigh,
    integral_affine, integral_affine]
  norm_num

theorem sortedSideChart_volume : volume.real sortedSideChart = 1 / 12 := by
  have hc : Continuous strictChartUpper := continuous_id.min (by fun_prop)
  rw [measureReal_def, measure_congr sortedSideChart_ae_eq_strict, ← measureReal_def,
    sliceRegion_volume (by norm_num) _ hc.measurable hc.continuousOn]
  · exact strictSlice_integral
  · intro b hb
    exact le_min (by linarith [hb.1]) (by linarith [hb.2])

private theorem swap_mem_obtuseAtThirdChart (p : ℝ × ℝ) :
    Prod.swap p ∈ obtuseAtThirdChart ↔ p ∈ obtuseAtThirdChart := by
  rw [mem_obtuseAtThirdChart, mem_obtuseAtThirdChart, mem_labelledSideChart, mem_labelledSideChart]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [show 2 - p.1 - p.2 = 2 - p.2 - p.1 by ring,
    add_comm (p.1 ^ 2) (p.2 ^ 2)]
  apply and_congr_left'
  constructor <;> rintro ⟨⟨h₀, h₁⟩, h₂, h₃⟩ <;>
    exact ⟨⟨by linarith, h₃⟩, by linarith, h₁⟩

private theorem middle_le_third_of_obtuse {p : ℝ × ℝ} (hp : p ∈ obtuseAtThirdChart) :
    p.1 ≤ 2 - p.2 - p.1 := by
  obtain ⟨hc, hobtuse⟩ := mem_obtuseAtThirdChart.mp hp
  obtain ⟨⟨hb0, hb1⟩, _, ha1⟩ := mem_labelledSideChart.mp hc
  by_contra! h
  have hpos : 0 < p.1 + (2 - p.2 - p.1) := by linarith
  have hprod := mul_pos (sub_pos.mpr h) hpos
  nlinarith [sq_nonneg p.2]

/-- The obtuse event restricted to the sorted normalized side chart. -/
def sortedObtuseChart : Set (ℝ × ℝ) := sortedSideChart ∩ obtuseAtThirdChart

theorem sortedObtuseChart_volume : volume.real sortedObtuseChart = 3 / 4 - Real.log 2 := by
  let A : Set (ℝ × ℝ) := {p | p ∈ obtuseAtThirdChart ∧ p.2 < p.1}
  let B : Set (ℝ × ℝ) := {p | p ∈ obtuseAtThirdChart ∧ p.1 < p.2}
  have hmeas := sliceRegion_measurable (lo := 0) (hi := 1) obtuseSliceUpper_measurable
  have hA : MeasurableSet A := hmeas.inter (measurableSet_lt measurable_snd measurable_fst)
  have hB : MeasurableSet B := hmeas.inter (measurableSet_lt measurable_fst measurable_snd)
  have hswap : Prod.swap ⁻¹' A = B := by
    ext p
    change (Prod.swap p ∈ obtuseAtThirdChart ∧ p.1 < p.2) ↔
      (p ∈ obtuseAtThirdChart ∧ p.1 < p.2)
    rw [swap_mem_obtuseAtThirdChart]
  have hmp : MeasurePreserving Prod.swap (volume : Measure (ℝ × ℝ)) volume :=
    Measure.measurePreserving_swap
  have hsame : (volume : Measure (ℝ × ℝ)).real B = volume.real A := by
    rw [measureReal_def, measureReal_def, ← hswap, ← Measure.map_apply hmp.measurable hA, hmp.map_eq]
  have hfinite (S : Set (ℝ × ℝ)) (hS : S ⊆ obtuseAtThirdChart) : volume S ≠ ∞ := by
    have hsub : S ⊆ labelledSideChart := fun p hp ↦ (mem_obtuseAtThirdChart.mp (hS hp)).1
    exact (lt_of_le_of_lt (measure_mono hsub) labelledSideChart_measure_lt_top).ne
  have hd : Disjoint A B := Set.disjoint_left.mpr fun _ h₁ h₂ ↦ lt_asymm h₁.2 h₂.2
  have hdifferent : ∀ᵐ p : ℝ × ℝ ∂volume, p.2 ≠ p.1 :=
    ae_iff.mpr (by simpa only [not_ne_iff, id_eq] using volume_graph_eq_zero id measurable_id)
  have hpartition : A ∪ B =ᵐ[volume] obtuseAtThirdChart := by
    filter_upwards [hdifferent] with p hp
    change ((p ∈ obtuseAtThirdChart ∧ p.2 < p.1) ∨ (p ∈ obtuseAtThirdChart ∧ p.1 < p.2)) ↔
      p ∈ obtuseAtThirdChart
    refine ⟨fun h ↦ h.elim And.left And.left, fun h ↦ ?_⟩
    rcases lt_or_gt_of_ne hp with hlt | hgt
    · exact Or.inl ⟨h, hlt⟩
    · exact Or.inr ⟨h, hgt⟩
  have hsorted : sortedObtuseChart =ᵐ[volume] A := by
    filter_upwards [hdifferent] with p hp
    change (p ∈ sortedSideChart ∧ p ∈ obtuseAtThirdChart) ↔
      (p ∈ obtuseAtThirdChart ∧ p.2 < p.1)
    rw [mem_sortedSideChart]
    exact ⟨fun h ↦ ⟨h.2, lt_of_le_of_ne h.1.2.1 hp⟩, fun h ↦
      ⟨⟨(mem_obtuseAtThirdChart.mp h.1).1, h.2.le, middle_le_third_of_obtuse h.1⟩, h.1⟩⟩
  have htotal := measureReal_congr hpartition
  rw [measureReal_union hd hB (hfinite A fun _ hp ↦ hp.1) (hfinite B fun _ hp ↦ hp.1),
    hsame, obtuseAtThirdChart_volume] at htotal
  rw [measureReal_congr hsorted]
  linarith only [htotal]

theorem normalizedAreaObtuseProbability_eq :
    volume.real sortedObtuseChart / volume.real sortedSideChart = 9 - 12 * Real.log 2 := by
  rw [sortedObtuseChart_volume, sortedSideChart_volume]
  ring

/-- Normalized Lebesgue area on the side-length chart in Question 20. -/
def normalizedSideAreaMeasure : Measure (ℝ × ℝ) :=
  (volume sortedSideChart)⁻¹ • volume.restrict sortedSideChart

private theorem volume_sorted_ne_zero : volume sortedSideChart ≠ 0 := by
  intro h
  have hvol := sortedSideChart_volume
  norm_num [measureReal_def, h] at hvol

private theorem volume_sorted_ne_top : volume sortedSideChart ≠ ∞ :=
  (lt_of_le_of_lt (measure_mono fun _ hp ↦ (mem_sortedSideChart.mp hp).1)
    labelledSideChart_measure_lt_top).ne

instance : IsProbabilityMeasure normalizedSideAreaMeasure where
  measure_univ := by
    rw [normalizedSideAreaMeasure, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel volume_sorted_ne_zero volume_sorted_ne_top

def normalizedSideAreaLaw : ProbabilityMeasure (ℝ × ℝ) := normalizedSideAreaMeasure.toProbabilityMeasure

theorem coe_normalizedSideAreaLaw : (normalizedSideAreaLaw : Measure (ℝ × ℝ)) =
    normalizedSideAreaMeasure := by simp [normalizedSideAreaLaw]

/-- The strict obtuseness condition for a sorted side-length point `(b,a)`. -/
def shapeChartObtuseEvent : Set (ℝ × ℝ) :=
  {p | p.2 ^ 2 + p.1 ^ 2 < (2 - p.2 - p.1) ^ 2}

theorem mem_shapeChartObtuseEvent {p : ℝ × ℝ} :
    p ∈ shapeChartObtuseEvent ↔ p.2 ^ 2 + p.1 ^ 2 < (2 - p.2 - p.1) ^ 2 := by
  unfold shapeChartObtuseEvent
  rfl

theorem shapeChartObtuseEvent_isOpen : IsOpen shapeChartObtuseEvent :=
  isOpen_lt (by fun_prop) (by fun_prop)

private theorem chart_event_inter : shapeChartObtuseEvent ∩ sortedSideChart = sortedObtuseChart := by
  ext p
  change (_ ∧ p ∈ sortedSideChart) ↔ (p ∈ sortedSideChart ∧ p ∈ obtuseAtThirdChart)
  rw [mem_obtuseAtThirdChart]
  exact ⟨fun h ↦ ⟨h.2, (mem_sortedSideChart.mp h.2).1, h.1⟩, fun h ↦ ⟨h.2.2, h.1⟩⟩

theorem normalizedSideAreaMeasure_obtuse_mass :
    normalizedSideAreaMeasure.real shapeChartObtuseEvent = 9 - 12 * Real.log 2 := by
  rw [measureReal_def, normalizedSideAreaMeasure, smul_apply,
    Measure.restrict_apply shapeChartObtuseEvent_isOpen.measurableSet, smul_eq_mul, chart_event_inter,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def,
    mul_comm, ← div_eq_mul_inv]
  exact normalizedAreaObtuseProbability_eq

theorem normalizedSideAreaMeasure_obtuse_frontier :
    normalizedSideAreaMeasure (frontier shapeChartObtuseEvent) = 0 := by
  have hfront : frontier shapeChartObtuseEvent ⊆
      {p | p.2 ^ 2 + p.1 ^ 2 = (2 - p.2 - p.1) ^ 2} :=
    frontier_lt_subset_eq (by fun_prop) (by fun_prop)
  have hgraph : frontier shapeChartObtuseEvent ∩ sortedSideChart ⊆
      {p | p.2 = obtuseSliceUpper p.1} := by
    intro p hp
    have heq := hfront hp.1
    have hb := (mem_labelledSideChart.mp (mem_sortedSideChart.mp hp.2).1).1.2
    have hden : 2 - p.1 ≠ 0 := by linarith
    change p.2 = obtuseSliceUpper p.1
    rw [obtuseSliceUpper, eq_div_iff hden]
    change p.2 ^ 2 + p.1 ^ 2 = (2 - p.2 - p.1) ^ 2 at heq
    nlinarith only [heq]
  have hvol : volume (frontier shapeChartObtuseEvent ∩ sortedSideChart) = 0 :=
    measure_mono_null hgraph (volume_graph_eq_zero _ obtuseSliceUpper_measurable)
  rw [normalizedSideAreaMeasure, smul_apply, Measure.restrict_apply isClosed_frontier.measurableSet,
    hvol, smul_zero]

#print axioms labelledSideChart_volume
#print axioms mem_obtuseAtThirdChart
#print axioms obtuseAtThirdChart_volume
#print axioms sortedSideChart_volume
#print axioms sortedObtuseChart_volume
#print axioms normalizedAreaObtuseProbability_eq
#print axioms normalizedSideAreaMeasure_obtuse_mass
#print axioms normalizedSideAreaMeasure_obtuse_frontier

end

end TriangleShapes
