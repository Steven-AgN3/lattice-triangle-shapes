module

public import TriangleShapes.ObtuseMoments
public import TriangleShapes.WindowCounting
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Product comparisons in the obtuse window

The mixed-sign case compares a coordinate product on the unit simplex with
an independent coordinate product on the open unit square.
-/

public section

open MeasureTheory Set

namespace TriangleShapes

/-- The open positive unit square. -/
@[expose]
def positiveUnitSquare : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 1

/-- One of the mixed-sign product comparisons after reflecting to positive coordinates. -/
@[expose]
def mixedProductComparison : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (closedUnitSimplex ×ˢ positiveUnitSquare) ∩
    {p | p.2.1 * p.2.2 < p.1.1 * p.1.2}

private theorem closedUnitSimplex_subset_square :
    closedUnitSimplex ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  intro p hp
  rcases hp with ⟨h₁, h₂, hsum⟩
  exact ⟨⟨h₁, by linarith⟩, ⟨h₂, by linarith⟩⟩

private theorem closedUnitSimplex_measurable : MeasurableSet closedUnitSimplex := by
  exact ((isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const))).measurableSet

private theorem mixedProductComparison_measurable : MeasurableSet mixedProductComparison := by
  refine (closedUnitSimplex_measurable.prod (measurableSet_Ioo.prod measurableSet_Ioo)).inter ?_
  exact (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet

private theorem mixedProductComparison_slice_volume (a : ℝ × ℝ) :
    (∫ b : ℝ × ℝ, mixedProductComparison.indicator
      (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (a, b)) =
      closedUnitSimplex.indicator (fun p ↦ (p.1 * p.2) * (1 - Real.log (p.1 * p.2))) a := by
  by_cases ha : a ∈ closedUnitSimplex
  · rw [indicator_of_mem ha]
    have hmem (b : ℝ × ℝ) : (a, b) ∈ mixedProductComparison ↔
        b ∈ positiveProductBelow (a.1 * a.2) := by
      simp only [mixedProductComparison, positiveUnitSquare, positiveProductBelow, mem_inter_iff,
        mem_prod, ha, true_and, mem_ofPred_eq]
    have hind : (fun b : ℝ × ℝ ↦ mixedProductComparison.indicator
        (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (a, b)) =
        (positiveProductBelow (a.1 * a.2)).indicator 1 := by
      funext b
      by_cases hb : b ∈ positiveProductBelow (a.1 * a.2)
      · simp only [indicator_of_mem ((hmem b).mpr hb), indicator_of_mem hb, Pi.one_apply]
      · rw [indicator_of_notMem (fun h ↦ hb ((hmem b).mp h)), indicator_of_notMem hb]
    rw [hind]
    have hnonneg : 0 ≤ a.1 * a.2 := mul_nonneg ha.1 ha.2.1
    rcases hnonneg.eq_or_lt with hzero | hpos
    · rw [← hzero]
      have hEmpty : positiveProductBelow 0 = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        rintro b ⟨⟨hb₁, hb₂⟩, hb⟩
        exact (not_lt_of_ge (mul_pos hb₁.1 hb₂.1).le) hb
      simp [hEmpty]
    · have hsum : (a.1 + a.2) ^ 2 ≤ 1 ^ 2 :=
        pow_le_pow_left₀ (add_nonneg ha.1 ha.2.1) ha.2.2 2
      have hm : a.1 * a.2 < 1 := by nlinarith [sq_nonneg (a.1 - a.2)]
      have hs : MeasurableSet (positiveProductBelow (a.1 * a.2)) :=
        (measurableSet_Ioo.prod measurableSet_Ioo).inter
          (isOpen_lt (continuous_fst.mul continuous_snd) continuous_const).measurableSet
      rw [integral_indicator_one hs, volume_real_positiveProductBelow hpos hm]
  · rw [indicator_of_notMem ha]
    have hz (b : ℝ × ℝ) : (a, b) ∉ mixedProductComparison := fun h ↦ ha h.1.1
    simp only [indicator_of_notMem (hz _), integral_zero]

/-- The mixed comparison region has actual four-dimensional Lebesgue volume `19/144`. -/
theorem volume_real_mixedProductComparison : volume.real mixedProductComparison = 19 / 144 := by
  let B := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hB : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hsub : mixedProductComparison ⊆ B ×ˢ B := fun _ h ↦
    ⟨closedUnitSimplex_subset_square h.1.1,
      ⟨Ioo_subset_Icc_self h.1.2.1, Ioo_subset_Icc_self h.1.2.2⟩⟩
  have hs := mixedProductComparison_measurable
  have hi : Integrable (mixedProductComparison.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ))
      ((volume : Measure (ℝ × ℝ)).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact ((continuousOn_const.integrableOn_compact (hB.prod hB)).mono_set hsub).integrable_indicator hs
  rw [← integral_indicator_one hs, Measure.volume_eq_prod, integral_prod _ hi]
  simp_rw [mixedProductComparison_slice_volume]
  rw [integral_indicator closedUnitSimplex_measurable, integral_closedUnitSimplex_mixedMoment]

/-- One planar hexagon of the normalized square window. -/
@[expose]
def triangleWindowHexagon : Set (ℝ × ℝ) :=
  {p | |p.1| ≤ 1 ∧ |p.2| ≤ 1 ∧ |p.1 - p.2| ≤ 1}

private def positiveSimplex : Set (ℝ × ℝ) :=
  closedUnitSimplex ∩ (Ioi 0 ×ˢ Ioi 0)

private def flipFirst : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
  (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ)

private def flipSecond : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
  (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg ℝ)

private def flipBoth : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
  (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.neg ℝ)

private theorem real_neg_preserves_volume :
    MeasurePreserving (fun x : ℝ ↦ -x) volume volume := by
  refine ⟨measurable_neg, ?_⟩
  simpa using Real.map_volume_mul_left (a := -1) (by norm_num)

private theorem flipFirst_preserves_volume : MeasurePreserving flipFirst volume volume := by
  rw [Measure.volume_eq_prod]
  exact real_neg_preserves_volume.prod (MeasurePreserving.id (volume : Measure ℝ))

private theorem flipSecond_preserves_volume : MeasurePreserving flipSecond volume volume := by
  rw [Measure.volume_eq_prod]
  exact (MeasurePreserving.id (volume : Measure ℝ)).prod real_neg_preserves_volume

private theorem flipBoth_preserves_volume : MeasurePreserving flipBoth volume volume := by
  rw [Measure.volume_eq_prod]
  exact real_neg_preserves_volume.prod real_neg_preserves_volume

private def plusQuadrants : Set (ℝ × ℝ) :=
  positiveUnitSquare ∪ (flipBoth ⁻¹' positiveUnitSquare)

private def minusQuadrants : Set (ℝ × ℝ) :=
  (flipFirst ⁻¹' positiveSimplex) ∪ (flipSecond ⁻¹' positiveSimplex)

private theorem ae_planar_coordinates_ne (r : ℝ) :
    ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ r ∧ p.2 ≠ r := by
  rw [Measure.volume_eq_prod]
  exact (Measure.quasiMeasurePreserving_fst.ae (volume.ae_ne r)).and
    (Measure.quasiMeasurePreserving_snd.ae (volume.ae_ne r))

private theorem restrict_positiveSimplex : volume.restrict positiveSimplex =
    volume.restrict closedUnitSimplex := by
  apply Measure.restrict_congr_set
  filter_upwards [ae_planar_coordinates_ne 0] with p hp
  exact ⟨And.left, fun h ↦ ⟨h, lt_of_le_of_ne h.1 hp.1.symm, lt_of_le_of_ne h.2.1 hp.2.symm⟩⟩

private theorem triangleWindowHexagon_ae_eq_quadrants :
    triangleWindowHexagon =ᵐ[volume] plusQuadrants ∪ minusQuadrants := by
  filter_upwards [ae_planar_coordinates_ne 0, ae_planar_coordinates_ne 1,
    ae_planar_coordinates_ne (-1)] with p h₀ h₁ hm1
  rcases p with ⟨x, y⟩
  change (|x| ≤ 1 ∧ |y| ≤ 1 ∧ |x - y| ≤ 1) ↔
    ((x ∈ Ioo 0 1 ∧ y ∈ Ioo 0 1) ∨ (-x ∈ Ioo 0 1 ∧ -y ∈ Ioo 0 1)) ∨
      (((-x, y) ∈ closedUnitSimplex ∧ 0 < -x ∧ 0 < y) ∨
        ((x, -y) ∈ closedUnitSimplex ∧ 0 < x ∧ 0 < -y))
  simp only [closedUnitSimplex, abs_le, mem_Ioo, mem_ofPred_eq] at *
  grind

private theorem positiveUnitSquare_measurable : MeasurableSet positiveUnitSquare :=
  measurableSet_Ioo.prod measurableSet_Ioo

private theorem positiveSimplex_measurable : MeasurableSet positiveSimplex :=
  closedUnitSimplex_measurable.inter (measurableSet_Ioi.prod measurableSet_Ioi)

private theorem pos_product_of_mem_plusQuadrants {p : ℝ × ℝ} (h : p ∈ plusQuadrants) :
    0 < p.1 * p.2 := by
  rcases h with h | h
  · exact mul_pos h.1.1 h.2.1
  · exact mul_pos_of_neg_of_neg (neg_pos.mp h.1.1) (neg_pos.mp h.2.1)

private theorem neg_product_of_mem_minusQuadrants {p : ℝ × ℝ} (h : p ∈ minusQuadrants) :
    p.1 * p.2 < 0 := by
  rcases h with h | h
  · exact mul_neg_of_neg_of_pos (neg_pos.mp h.2.1) h.2.2
  · exact mul_neg_of_pos_of_neg h.2.1 (neg_pos.mp h.2.2)

private theorem restrict_triangleWindowHexagon :
    volume.restrict triangleWindowHexagon =
      (volume.restrict positiveUnitSquare + volume.restrict (flipBoth ⁻¹' positiveUnitSquare)) +
      (volume.restrict (flipFirst ⁻¹' positiveSimplex) + volume.restrict (flipSecond ⁻¹' positiveSimplex)) := by
  have hd₁ : Disjoint positiveUnitSquare (flipBoth ⁻¹' positiveUnitSquare) := disjoint_left.mpr fun _ h k ↦
    (not_lt_of_ge h.1.1.le) (neg_pos.mp k.1.1)
  have hd₂ : Disjoint (flipFirst ⁻¹' positiveSimplex) (flipSecond ⁻¹' positiveSimplex) :=
    disjoint_left.mpr fun _ h k ↦ (not_lt_of_ge k.2.1.le) (neg_pos.mp h.2.1)
  have hd₃ : Disjoint plusQuadrants minusQuadrants := disjoint_left.mpr fun _ h k ↦
    (not_lt_of_ge (pos_product_of_mem_plusQuadrants h).le) (neg_product_of_mem_minusQuadrants k)
  have hm₁ := flipBoth.measurable positiveUnitSquare_measurable
  have hm₂ := flipSecond.measurable positiveSimplex_measurable
  have hm₃ : MeasurableSet minusQuadrants :=
    (flipFirst.measurable positiveSimplex_measurable).union hm₂
  rw [Measure.restrict_congr_set triangleWindowHexagon_ae_eq_quadrants, Measure.restrict_union hd₃ hm₃]
  rw [plusQuadrants, minusQuadrants, Measure.restrict_union hd₁ hm₁, Measure.restrict_union hd₂ hm₂]

private def coordinateProduct (p : ℝ × ℝ) : ℝ := p.1 * p.2

private theorem coordinateProduct_measurable : Measurable coordinateProduct :=
  (continuous_fst.mul continuous_snd).measurable

private noncomputable def positiveProductLaw : Measure ℝ :=
  Measure.map coordinateProduct (volume.restrict positiveUnitSquare)

private noncomputable def negativeProductLaw : Measure ℝ :=
  Measure.map (fun p : ℝ × ℝ ↦ -coordinateProduct p) (volume.restrict closedUnitSimplex)

private theorem map_coordinateProduct_flip (e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ))
    (he : MeasurePreserving e volume volume) (s : Set (ℝ × ℝ))
    (g : ℝ × ℝ → ℝ) (hg : Measurable g) (hg_eq : ∀ p, g (e p) = coordinateProduct p) :
    Measure.map coordinateProduct (volume.restrict (e ⁻¹' s)) =
      Measure.map g (volume.restrict s) := by
  rw [← (he.restrict_preimage_emb e.measurableEmbedding s).map_eq, Measure.map_map hg e.measurable]
  congr 1
  exact (funext hg_eq).symm

private theorem hexagonProductLaw : Measure.map coordinateProduct (volume.restrict triangleWindowHexagon) =
    (positiveProductLaw + positiveProductLaw) + (negativeProductLaw + negativeProductLaw) := by
  rw [restrict_triangleWindowHexagon]
  simp_rw [Measure.map_add _ _ coordinateProduct_measurable]
  have hboth := map_coordinateProduct_flip flipBoth flipBoth_preserves_volume positiveUnitSquare
    coordinateProduct coordinateProduct_measurable (fun p ↦ by
      change (-p.1) * (-p.2) = _
      simp [coordinateProduct])
  have hfirst := map_coordinateProduct_flip flipFirst flipFirst_preserves_volume positiveSimplex
    (fun p ↦ -coordinateProduct p) coordinateProduct_measurable.neg (fun p ↦ by
      change -((-p.1) * p.2) = _
      simp [coordinateProduct])
  have hsecond := map_coordinateProduct_flip flipSecond flipSecond_preserves_volume positiveSimplex
    (fun p ↦ -coordinateProduct p) coordinateProduct_measurable.neg (fun p ↦ by
      change -(p.1 * (-p.2)) = _
      simp [coordinateProduct])
  rw [hboth, hfirst, hsecond, restrict_positiveSimplex]
  rfl

private theorem finite_positiveProductLaw : IsFiniteMeasure positiveProductLaw := by
  have hB : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hsub : positiveUnitSquare ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    fun _ hp ↦ ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
  have : IsFiniteMeasure (volume.restrict positiveUnitSquare) := isFiniteMeasure_restrict.mpr
    (measure_ne_top_of_subset hsub (hB.measure_lt_top (μ := volume)).ne)
  unfold positiveProductLaw
  infer_instance

private theorem finite_negativeProductLaw : IsFiniteMeasure negativeProductLaw := by
  have hB : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have : IsFiniteMeasure (volume.restrict closedUnitSimplex) := isFiniteMeasure_restrict.mpr
    (measure_ne_top_of_subset closedUnitSimplex_subset_square (hB.measure_lt_top (μ := volume)).ne)
  unfold negativeProductLaw
  infer_instance

private def belowZeroSum : Set (ℝ × ℝ) := {p | p.1 + p.2 < 0}

private theorem belowZeroSum_measurable : MeasurableSet belowZeroSum :=
  (isOpen_lt (continuous_fst.add continuous_snd) continuous_const).measurableSet

private theorem productLaws_belowZeroSum (s t : Set (ℝ × ℝ)) (f g : ℝ × ℝ → ℝ)
    (hf : Measurable f) (hg : Measurable g) :
    ((Measure.map f (volume.restrict s)).prod (Measure.map g (volume.restrict t))).real belowZeroSum =
      volume.real ((s ×ˢ t) ∩ Prod.map f g ⁻¹' belowZeroSum) := by
  have hm : Measurable (Prod.map f g) :=
    (hf.comp measurable_fst).prodMk (hg.comp measurable_snd)
  rw [Measure.map_prod_map _ _ hf hg, measureReal_def, Measure.map_apply hm belowZeroSum_measurable,
    Measure.prod_restrict, Measure.restrict_apply (hm belowZeroSum_measurable),
    ← Measure.volume_eq_prod, inter_comm]
  rfl

private theorem positiveProductLaw_twice_belowZeroSum :
    (positiveProductLaw.prod positiveProductLaw).real belowZeroSum = 0 := by
  unfold positiveProductLaw
  rw [productLaws_belowZeroSum _ _ _ _ coordinateProduct_measurable coordinateProduct_measurable]
  have h : (positiveUnitSquare ×ˢ positiveUnitSquare) ∩
      Prod.map coordinateProduct coordinateProduct ⁻¹' belowZeroSum = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro p ⟨⟨h₁, h₂⟩, hn⟩
    exact (not_lt_of_ge (add_pos (mul_pos h₁.1.1 h₁.2.1) (mul_pos h₂.1.1 h₂.2.1)).le) hn
  rw [h, measureReal_empty]

private theorem negativeProductLaw_twice_belowZeroSum :
    (negativeProductLaw.prod negativeProductLaw).real belowZeroSum = 1 / 4 := by
  have hm : Measurable (fun p : ℝ × ℝ ↦ -coordinateProduct p) := coordinateProduct_measurable.neg
  unfold negativeProductLaw
  rw [← restrict_positiveSimplex, productLaws_belowZeroSum _ _ _ _ hm hm]
  have h : (positiveSimplex ×ˢ positiveSimplex) ∩ Prod.map
      (fun p ↦ -coordinateProduct p) (fun p ↦ -coordinateProduct p) ⁻¹' belowZeroSum =
      positiveSimplex ×ˢ positiveSimplex := by
    apply inter_eq_left.mpr
    rintro p ⟨ha, hb⟩
    change -(p.1.1 * p.1.2) + -(p.2.1 * p.2.2) < 0
    exact add_neg (neg_neg_of_pos (mul_pos ha.2.1 ha.2.2)) (neg_neg_of_pos (mul_pos hb.2.1 hb.2.2))
  have hvol : volume.real positiveSimplex = 1 / 2 := by
    rw [← measureReal_restrict_apply_univ, restrict_positiveSimplex, measureReal_restrict_apply_univ,
      volume_real_closedUnitSimplex]
  rw [h, Measure.volume_eq_prod, measureReal_prod_prod, hvol]
  norm_num

private theorem negativePositiveProductLaw_belowZeroSum :
    (negativeProductLaw.prod positiveProductLaw).real belowZeroSum = 19 / 144 := by
  have hm : Measurable (fun p : ℝ × ℝ ↦ -coordinateProduct p) := coordinateProduct_measurable.neg
  unfold negativeProductLaw positiveProductLaw
  rw [productLaws_belowZeroSum _ _ _ _ hm coordinateProduct_measurable]
  have h : (closedUnitSimplex ×ˢ positiveUnitSquare) ∩ Prod.map
      (fun p ↦ -coordinateProduct p) coordinateProduct ⁻¹' belowZeroSum = mixedProductComparison := by
    ext p
    apply and_congr_right
    intro _
    change -(p.1.1 * p.1.2) + p.2.1 * p.2.2 < 0 ↔ p.2.1 * p.2.2 < p.1.1 * p.1.2
    constructor <;> intro h <;> linarith
  rw [h, volume_real_mixedProductComparison]

private theorem positiveNegativeProductLaw_belowZeroSum :
    (positiveProductLaw.prod negativeProductLaw).real belowZeroSum = 19 / 144 := by
  have : IsFiniteMeasure positiveProductLaw := finite_positiveProductLaw
  have : IsFiniteMeasure negativeProductLaw := finite_negativeProductLaw
  have hs := Measure.measurePreserving_swap (μ := negativeProductLaw) (ν := positiveProductLaw)
  have hset : Prod.swap ⁻¹' belowZeroSum = belowZeroSum := by
    ext p
    change p.2 + p.1 < 0 ↔ p.1 + p.2 < 0
    rw [add_comm]
  rw [measureReal_def, ← hs.map_eq, Measure.map_apply measurable_swap belowZeroSum_measurable, hset,
    ← measureReal_def, negativePositiveProductLaw_belowZeroSum]

/-- The origin-obtuse region after grouping the four coordinates into two hexagons. -/
@[expose]
def groupedOriginObtuse : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (triangleWindowHexagon ×ˢ triangleWindowHexagon) ∩
    {p | p.1.1 * p.1.2 + p.2.1 * p.2.2 < 0}

/-- The grouped origin-obtuse region has volume `37/18`. -/
theorem volume_real_groupedOriginObtuse : volume.real groupedOriginObtuse = 37 / 18 := by
  change volume.real ((triangleWindowHexagon ×ˢ triangleWindowHexagon) ∩
    Prod.map coordinateProduct coordinateProduct ⁻¹' belowZeroSum) = _
  rw [← productLaws_belowZeroSum _ _ _ _ coordinateProduct_measurable coordinateProduct_measurable,
    hexagonProductLaw]
  have : IsFiniteMeasure positiveProductLaw := finite_positiveProductLaw
  have : IsFiniteMeasure negativeProductLaw := finite_negativeProductLaw
  have hadd₁ (μ ν τ : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure τ] :
      ((μ + ν).prod τ).real belowZeroSum = (μ.prod τ).real belowZeroSum + (ν.prod τ).real belowZeroSum := by
    rw [Measure.add_prod, measureReal_add_apply]
  have hadd₂ (μ ν τ : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure τ] :
      (μ.prod (ν + τ)).real belowZeroSum = (μ.prod ν).real belowZeroSum + (μ.prod τ).real belowZeroSum := by
    rw [Measure.prod_add, measureReal_add_apply]
  simp_rw [hadd₁, hadd₂,
    positiveProductLaw_twice_belowZeroSum, negativeProductLaw_twice_belowZeroSum,
    negativePositiveProductLaw_belowZeroSum, positiveNegativeProductLaw_belowZeroSum]
  norm_num

private def groupWindowCoordinates : DifferenceCoordinates ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) 0).trans
    (((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 1)).trans
      (MeasurableEquiv.prodAssoc.symm.trans
        ((MeasurableEquiv.refl (ℝ × ℝ)).prodCongr (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)))))

private theorem groupWindowCoordinates_preserves_volume :
    MeasurePreserving groupWindowCoordinates volume volume := by
  have h₁ := volume_preserving_piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) 0
  have h₂ := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 1)
  have h₃ : MeasurePreserving
      (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ × (Fin 2 → ℝ)).symm :=
    volume_preserving_prodAssoc.symm MeasurableEquiv.prodAssoc
  have h₄ := (MeasurePreserving.id (volume : Measure (ℝ × ℝ))).prod
    (volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ))
  exact (h₄.comp (h₃.comp h₂)).comp h₁

private theorem groupWindowCoordinates_apply (p : DifferenceCoordinates) :
    groupWindowCoordinates p = ((p 0, p 2), (p 1, p 3)) := rfl

private theorem groupWindowCoordinates_preimage :
    groupWindowCoordinates ⁻¹' groupedOriginObtuse =
      triangleWindow ∩ {p | p 0 * p 2 + p 1 * p 3 < 0} := by
  ext p
  simp only [mem_preimage, groupWindowCoordinates_apply, groupedOriginObtuse, mem_inter_iff,
    mem_prod, triangleWindowHexagon, mem_ofPred_eq, mem_spanWindow]
  constructor
  · rintro ⟨⟨⟨h₀, h₂, hx⟩, ⟨h₁, h₃, hy⟩⟩, hneg⟩
    refine ⟨⟨fun i ↦ ?_, hx, hy⟩, hneg⟩
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
  · rintro ⟨⟨h, hx, hy⟩, hneg⟩
    exact ⟨⟨⟨h 0, h 2, hx⟩, ⟨h 1, h 3, hy⟩⟩, hneg⟩

/-- The origin has obtuse dot product on volume `37/18` inside the actual four-coordinate body. -/
theorem volume_real_triangleWindow_originDot_negative :
    volume.real (triangleWindow ∩ {p | p 0 * p 2 + p 1 * p 3 < 0}) = 37 / 18 := by
  have hhex : MeasurableSet triangleWindowHexagon :=
    ((isClosed_le continuous_fst.abs continuous_const).inter
      ((isClosed_le continuous_snd.abs continuous_const).inter
        (isClosed_le (continuous_fst.sub continuous_snd).abs continuous_const))).measurableSet
  have hregion : MeasurableSet groupedOriginObtuse := by
    refine (hhex.prod hhex).inter ?_
    exact (isOpen_lt (by fun_prop) continuous_const).measurableSet
  rw [← groupWindowCoordinates_preimage, measureReal_def,
    groupWindowCoordinates_preserves_volume.measure_preimage hregion.nullMeasurableSet,
    ← measureReal_def, volume_real_groupedOriginObtuse]

#print axioms volume_real_mixedProductComparison
#print axioms volume_real_groupedOriginObtuse
#print axioms volume_real_triangleWindow_originDot_negative

end TriangleShapes
