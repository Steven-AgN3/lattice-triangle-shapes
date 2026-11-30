module

public import TriangleShapes.AreaModel
import TriangleShapes.RealGap
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! The finite empirical law and the continuity-set test for Question 20. -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TriangleShapes

noncomputable section

variable {X : Type*} {Y : Type*} [MeasurableSpace Y]

private def finiteAtomMeasure (f : X → Y) : Measure Y :=
  (Nat.card X : ℝ≥0∞)⁻¹ • Measure.sum (fun x ↦ Measure.dirac (f x))

private theorem finiteAtomMeasure_isProbabilityMeasure [Finite X] [Nonempty X] (f : X → Y) :
    IsProbabilityMeasure (finiteAtomMeasure f) := by
  let _ := Fintype.ofFinite X
  constructor
  rw [finiteAtomMeasure, smul_apply, Measure.sum_apply _ MeasurableSet.univ, smul_eq_mul,
    tsum_fintype, Nat.card_eq_fintype_card]
  have hcard : (Fintype.card X : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simpa only [measure_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using
    ENNReal.inv_mul_cancel hcard (ENNReal.natCast_ne_top _)

/-- Every member of a nonempty finite index type receives the same weight.
The fallback is used only on an empty class set. -/
def finiteEmpiricalLaw [Finite X] (f : X → Y) (fallback : Y) : ProbabilityMeasure Y := by
  classical
  exact if h : Nonempty X then
    haveI := h
    ⟨finiteAtomMeasure f, finiteAtomMeasure_isProbabilityMeasure f⟩
  else
    ⟨Measure.dirac fallback, Measure.dirac.isProbabilityMeasure⟩

theorem finiteEmpiricalLaw_measureReal [Finite X] [Nonempty X] (f : X → Y) (fallback : Y)
    {s : Set Y} (hs : MeasurableSet s) :
    (finiteEmpiricalLaw f fallback : Measure Y).real s =
      (Nat.card {x : X // f x ∈ s} : ℝ) / Nat.card X := by
  classical
  let _ := Fintype.ofFinite X
  have hf : (finiteEmpiricalLaw f fallback : Measure Y) = finiteAtomMeasure f := by
    simp [finiteEmpiricalLaw, (inferInstance : Nonempty X)]
  rw [hf, measureReal_def, finiteAtomMeasure, smul_apply, Measure.sum_apply _ hs, smul_eq_mul, tsum_fintype]
  have hsum : (∑ x, Measure.dirac (f x) s) = (Nat.card {x : X // f x ∈ s} : ℝ≥0∞) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    calc
      _ = ∑ x, if f x ∈ s then (1 : ℝ≥0∞) else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : f x ∈ s <;> simp [Measure.dirac_apply' _ hs, hx]
      _ = ∑ x ∈ Finset.univ.filter (fun x ↦ f x ∈ s), (1 : ℝ≥0∞) := (Finset.sum_filter _ _).symm
      _ = _ := by simp [nsmul_eq_mul]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    mul_comm, ← div_eq_mul_inv]

/-- The one continuity-set test that rules out the area law. -/
theorem not_tendsto_normalizedSideAreaLaw_of_obtuse_limit
    (empirical : ℕ → ProbabilityMeasure (ℝ × ℝ))
    (h : Tendsto (fun n ↦ (empirical n : Measure (ℝ × ℝ)).real shapeChartObtuseEvent)
      atTop (𝓝 ((37 : ℝ) / 54))) :
    ¬ Tendsto empirical atTop (𝓝 normalizedSideAreaLaw) := by
  intro hTendsto
  have hfront : (normalizedSideAreaLaw : Measure (ℝ × ℝ)) (frontier shapeChartObtuseEvent) = 0 :=
    by simpa only [coe_normalizedSideAreaLaw] using normalizedSideAreaMeasure_obtuse_frontier
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hTendsto hfront
  have hfinite := measure_ne_top (normalizedSideAreaLaw : Measure (ℝ × ℝ)) shapeChartObtuseEvent
  have hreal := (ENNReal.tendsto_toReal hfinite).comp ht
  rw [coe_normalizedSideAreaLaw] at hreal
  change Tendsto (fun n ↦ (empirical n : Measure (ℝ × ℝ)).real shapeChartObtuseEvent)
    atTop (𝓝 (normalizedSideAreaMeasure.real shapeChartObtuseEvent)) at hreal
  rw [normalizedSideAreaMeasure_obtuse_mass] at hreal
  exact not_tendsto_area_obtuse_mass _ h hreal

#print axioms finiteEmpiricalLaw_measureReal
#print axioms not_tendsto_normalizedSideAreaLaw_of_obtuse_limit

end

end TriangleShapes
