module

public import TriangleShapes.ShapeOrbits
public import TriangleShapes.ExactWindowCount
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Regions cut out by the geometry of an anchored triangle

The four coordinates are the real and imaginary parts of the two differences
from the first vertex. All exceptional sets are tested by their coordinate
sections in the product Lebesgue measure.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Pointwise

namespace TriangleShapes

noncomputable section

private theorem volume_zero_of_coordinate_sections {n : ℕ} (i : Fin (n + 1))
    (s : Set (Fin (n + 1) → ℝ)) (hs : MeasurableSet s)
    (h : ∀ᵐ y ∂(volume : Measure (Fin n → ℝ)),
      (volume : Measure ℝ) {x | i.insertNth x y ∈ s} = 0) : volume s = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
  let f : (Fin n → ℝ) × ℝ → Fin (n + 1) → ℝ := e.symm ∘ Prod.swap
  have hf : MeasurePreserving f
      ((volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ)) volume :=
    ((volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) i).symm e).comp Measure.measurePreserving_swap
  rw [← hf.measure_preimage hs.nullMeasurableSet]
  apply Measure.measure_prod_null_of_ae_null (hs.preimage hf.measurable)
  filter_upwards [h] with y hy
  change (volume : Measure ℝ) {x | i.insertNth x y ∈ s} = 0
  exact hy

private theorem volume_zero_coordinate {n : ℕ} (i : Fin (n + 1)) :
    (volume : Measure (Fin (n + 1) → ℝ)) {p | p i = 0} = 0 := by
  apply volume_zero_of_coordinate_sections i _
    (isClosed_eq (continuous_apply i) continuous_const).measurableSet
  exact Eventually.of_forall fun y ↦ by simp

private theorem volume_zero_linear (a b : ℝ) (ha : a ≠ 0) :
    (volume : Measure ℝ) {x | a * x + b = 0} = 0 := by
  apply measure_mono_null (t := {-b / a}) _ (measure_singleton _)
  intro x hx
  change a * x + b = 0 at hx
  rw [Set.mem_singleton_iff, eq_div_iff ha]
  linarith

private theorem volume_zero_quadratic (a b c : ℝ) (ha : a ≠ 0) :
    (volume : Measure ℝ) {x | a * x ^ 2 + b * x + c = 0} = 0 := by
  let s : Set ℝ := {x | a * x ^ 2 + b * x + c = 0}
  change volume s = 0
  rcases s.eq_empty_or_nonempty with hs | ⟨r, hr⟩
  · simp [hs]
  · apply measure_mono_null (t := {r, -b / a - r}) _
      ((finite_singleton _).insert _ |>.measure_zero volume)
    intro x hx
    have hfactor : (x - r) * (a * (x + r) + b) = 0 := by
      change a * x ^ 2 + b * x + c = 0 at hx
      change a * r ^ 2 + b * r + c = 0 at hr
      linear_combination hx - hr
    rcases mul_eq_zero.mp hfactor with h | h
    · exact mem_insert_iff.mpr (Or.inl (sub_eq_zero.mp h))
    · have heq : x + r = -b / a := (eq_div_iff ha).mpr (by linarith)
      exact mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr (by linarith)))

/-- The signed double area of the triangle anchored at the origin. -/
def triangleDet (p : DifferenceCoordinates) : ℝ := p 0 * p 3 - p 1 * p 2

/-- The scalar product of the two outgoing edges at the origin. -/
def triangleOriginDot (p : DifferenceCoordinates) : ℝ := p 0 * p 2 + p 1 * p 3

def triangleFirstSq (p : DifferenceCoordinates) : ℝ := p 0 ^ 2 + p 1 ^ 2

def triangleSecondSq (p : DifferenceCoordinates) : ℝ := p 2 ^ 2 + p 3 ^ 2

def triangleOppositeSq (p : DifferenceCoordinates) : ℝ :=
  (p 0 - p 2) ^ 2 + (p 1 - p 3) ^ 2

/-- The scalar products at the three vertices, in vertex order. -/
def triangleVertexDot (i : Fin 3) (p : DifferenceCoordinates) : ℝ :=
  ![triangleOriginDot p, triangleFirstSq p - triangleOriginDot p,
    triangleSecondSq p - triangleOriginDot p] i

/-- The three squared side length differences, one for each pair of sides. -/
def triangleSideDifference (i : Fin 3) (p : DifferenceCoordinates) : ℝ :=
  ![triangleFirstSq p - triangleSecondSq p, triangleFirstSq p - triangleOppositeSq p,
    triangleSecondSq p - triangleOppositeSq p] i

def noncollinearWindow : Set DifferenceCoordinates := triangleWindow ∩ {p | triangleDet p ≠ 0}

/-- The original square window with an obtuse angle at the anchor. -/
def originObtuseWindow : Set DifferenceCoordinates := triangleWindow ∩ {p | triangleOriginDot p < 0}

def obtuseWindow : Set DifferenceCoordinates :=
  noncollinearWindow ∩ ⋃ i, {p | triangleVertexDot i p < 0}

def isoscelesWindow : Set DifferenceCoordinates :=
  noncollinearWindow ∩ ⋃ i, {p | triangleSideDifference i p = 0}

theorem continuous_triangleDet : Continuous triangleDet := by
  unfold triangleDet
  fun_prop

theorem continuous_triangleOriginDot : Continuous triangleOriginDot := by
  unfold triangleOriginDot
  fun_prop

theorem continuous_triangleVertexDot (i : Fin 3) : Continuous (triangleVertexDot i) := by
  fin_cases i
  · exact continuous_triangleOriginDot
  · change Continuous (fun p ↦ triangleFirstSq p - triangleOriginDot p)
    unfold triangleFirstSq triangleOriginDot
    fun_prop
  · change Continuous (fun p ↦ triangleSecondSq p - triangleOriginDot p)
    unfold triangleSecondSq triangleOriginDot
    fun_prop

theorem continuous_triangleSideDifference (i : Fin 3) : Continuous (triangleSideDifference i) := by
  fin_cases i
  · change Continuous (fun p ↦ triangleFirstSq p - triangleSecondSq p)
    unfold triangleFirstSq triangleSecondSq
    fun_prop
  · change Continuous (fun p ↦ triangleFirstSq p - triangleOppositeSq p)
    unfold triangleFirstSq triangleOppositeSq
    fun_prop
  · change Continuous (fun p ↦ triangleSecondSq p - triangleOppositeSq p)
    unfold triangleSecondSq triangleOppositeSq
    fun_prop

private theorem insertAtZero (x : ℝ) (y : Fin 3 → ℝ) :
    (0 : Fin 4).insertNth x y = ![x, y 0, y 1, y 2] := by
  ext i
  fin_cases i
  · exact Fin.insertNth_apply_same _ _ _
  · change Fin.insertNth (α := fun _ : Fin 4 ↦ ℝ) 0 x y ((0 : Fin 4).succAbove 0) = y 0
    rw [Fin.insertNth_apply_succAbove]
  · change Fin.insertNth (α := fun _ : Fin 4 ↦ ℝ) 0 x y ((0 : Fin 4).succAbove 1) = y 1
    rw [Fin.insertNth_apply_succAbove]
  · change Fin.insertNth (α := fun _ : Fin 4 ↦ ℝ) 0 x y ((0 : Fin 4).succAbove 2) = y 2
    rw [Fin.insertNth_apply_succAbove]

private theorem insertAtTwo (x : ℝ) (y : Fin 3 → ℝ) :
    (2 : Fin 4).insertNth x y = ![y 0, y 1, x, y 2] := by
  ext i
  fin_cases i
  · change Fin.insertNth (α := fun _ : Fin 4 ↦ ℝ) 2 x y ((2 : Fin 4).succAbove 0) = y 0
    rw [Fin.insertNth_apply_succAbove]
  · change Fin.insertNth (α := fun _ : Fin 4 ↦ ℝ) 2 x y ((2 : Fin 4).succAbove 1) = y 1
    rw [Fin.insertNth_apply_succAbove]
  · exact Fin.insertNth_apply_same _ _ _
  · change Fin.insertNth (α := fun _ : Fin 4 ↦ ℝ) 2 x y ((2 : Fin 4).succAbove 2) = y 2
    rw [Fin.insertNth_apply_succAbove]

private theorem ae_coordinate_ne_zero (i : Fin 3) :
    ∀ᵐ y ∂(volume : Measure (Fin 3 → ℝ)), y i ≠ 0 := by
  rw [ae_iff]
  simpa only [ne_eq, not_not] using volume_zero_coordinate i

private theorem volume_zero_of_quadratic_sections (i : Fin 4) (f : DifferenceCoordinates → ℝ)
    (hf : Continuous f) (a : ℝ) (b c : (Fin 3 → ℝ) → ℝ)
    (hcoeff : ∀ᵐ y ∂(volume : Measure (Fin 3 → ℝ)), a ≠ 0 ∨ b y ≠ 0)
    (heq : ∀ x y, f (i.insertNth x y) = a * x ^ 2 + b y * x + c y) :
    volume {p | f p = 0} = 0 := by
  apply volume_zero_of_coordinate_sections i _ (isClosed_eq hf continuous_const).measurableSet
  filter_upwards [hcoeff] with y hy
  change (volume : Measure ℝ) {x | f (i.insertNth x y) = 0} = 0
  simp only [heq]
  by_cases ha : a = 0
  · simpa only [ha, zero_mul, zero_add] using
      volume_zero_linear (b y) (c y) (hy.resolve_left fun hne ↦ hne ha)
  · exact volume_zero_quadratic a (b y) (c y) ha

/-- The collinear locus has four-dimensional Lebesgue measure zero. -/
theorem volume_triangleDet_zero : volume {p | triangleDet p = 0} = 0 := by
  apply volume_zero_of_quadratic_sections 0 triangleDet continuous_triangleDet 0
    (fun y ↦ y 2) (fun y ↦ -(y 0 * y 1))
  · exact (ae_coordinate_ne_zero 2).mono fun _ h ↦ Or.inr h
  · intro x y
    rw [insertAtZero]
    simp [triangleDet, sub_eq_add_neg, mul_comm]

theorem volume_triangleOriginDot_zero : volume {p | triangleOriginDot p = 0} = 0 := by
  apply volume_zero_of_quadratic_sections 0 triangleOriginDot continuous_triangleOriginDot 0
    (fun y ↦ y 1) (fun y ↦ y 0 * y 2)
  · exact (ae_coordinate_ne_zero 1).mono fun _ h ↦ Or.inr h
  · intro x y
    rw [insertAtZero]
    simp [triangleOriginDot, mul_comm]

/-- For each vertex, the locus of right angles has measure zero. -/
theorem volume_triangleVertexDot_zero (i : Fin 3) : volume {p | triangleVertexDot i p = 0} = 0 := by
  fin_cases i
  · exact volume_triangleOriginDot_zero
  · apply volume_zero_of_quadratic_sections 0 _ (continuous_triangleVertexDot 1) 1
      (fun y ↦ -y 1) (fun y ↦ y 0 ^ 2 - y 0 * y 2)
    · exact Eventually.of_forall fun _ ↦ Or.inl one_ne_zero
    · intro x y
      rw [insertAtZero]
      simp [triangleVertexDot, triangleFirstSq, triangleOriginDot]
      ring
  · apply volume_zero_of_quadratic_sections 2 _ (continuous_triangleVertexDot 2) 1
      (fun y ↦ -y 0) (fun y ↦ y 2 ^ 2 - y 1 * y 2)
    · exact Eventually.of_forall fun _ ↦ Or.inl one_ne_zero
    · intro x y
      rw [insertAtTwo]
      simp [triangleVertexDot, triangleSecondSq, triangleOriginDot]
      ring

/-- Each equality of two squared side lengths is a null set. -/
theorem volume_triangleSideDifference_zero (i : Fin 3) :
    volume {p | triangleSideDifference i p = 0} = 0 := by
  fin_cases i
  · apply volume_zero_of_quadratic_sections 0 _ (continuous_triangleSideDifference 0) 1
      (fun _ ↦ 0) (fun y ↦ y 0 ^ 2 - y 1 ^ 2 - y 2 ^ 2)
    · exact Eventually.of_forall fun _ ↦ Or.inl one_ne_zero
    · intro x y
      rw [insertAtZero]
      simp [triangleSideDifference, triangleFirstSq, triangleSecondSq]
      ring
  · apply volume_zero_of_quadratic_sections 2 _ (continuous_triangleSideDifference 1) (-1)
      (fun y ↦ 2 * y 0) (fun y ↦ y 1 ^ 2 - (y 1 - y 2) ^ 2)
    · exact Eventually.of_forall fun _ ↦ Or.inl (by norm_num)
    · intro x y
      rw [insertAtTwo]
      simp [triangleSideDifference, triangleFirstSq, triangleOppositeSq]
      ring
  · apply volume_zero_of_quadratic_sections 0 _ (continuous_triangleSideDifference 2) (-1)
      (fun y ↦ 2 * y 1) (fun y ↦ y 2 ^ 2 - (y 0 - y 2) ^ 2)
    · exact Eventually.of_forall fun _ ↦ Or.inl (by norm_num)
    · intro x y
      rw [insertAtZero]
      simp [triangleSideDifference, triangleSecondSq, triangleOppositeSq]
      ring

private theorem frontier_inter_volume (s t : Set DifferenceCoordinates)
    (hs : volume (frontier s) = 0) (ht : volume (frontier t) = 0) :
    volume (frontier (s ∩ t)) = 0 := by
  apply measure_mono_null (t := frontier s ∪ frontier t) _ (measure_union_null hs ht)
  exact (frontier_inter_subset s t).trans (union_subset_union inter_subset_left inter_subset_right)

private theorem frontier_iUnion_fin_volume (s : Fin 3 → Set DifferenceCoordinates)
    (hs : ∀ i, volume (frontier (s i)) = 0) : volume (frontier (⋃ i, s i)) = 0 := by
  apply measure_mono_null (t := ⋃ i, frontier (s i)) _ (measure_iUnion_null hs)
  simpa only [Finset.mem_univ, iUnion_true] using Finset.frontier_biUnion_subset Finset.univ s

private theorem frontier_eq_zero_volume (f : DifferenceCoordinates → ℝ) (hf : Continuous f)
    (h : volume {p | f p = 0} = 0) : volume (frontier {p | f p = 0}) = 0 := by
  apply measure_mono_null _ h
  simpa only [(isClosed_eq hf continuous_const).closure_eq] using
    (frontier_subset_closure : frontier {p | f p = 0} ⊆ closure {p | f p = 0})

private theorem frontier_lt_zero_volume (f : DifferenceCoordinates → ℝ) (hf : Continuous f)
    (h : volume {p | f p = 0} = 0) : volume (frontier {p | f p < 0}) = 0 :=
  measure_mono_null (frontier_lt_subset_eq hf continuous_const) h

theorem noncollinearWindow_subset_window : noncollinearWindow ⊆ triangleWindow := inter_subset_left

theorem obtuseWindow_subset_window : obtuseWindow ⊆ triangleWindow :=
  inter_subset_left.trans noncollinearWindow_subset_window

theorem isoscelesWindow_subset_window : isoscelesWindow ⊆ triangleWindow :=
  inter_subset_left.trans noncollinearWindow_subset_window

theorem noncollinearWindow_first_ne_zero : ∀ p ∈ noncollinearWindow, p 0 ≠ 0 ∨ p 1 ≠ 0 := by
  intro p hp
  by_contra! h
  exact hp.2 (by simp [triangleDet, h.1, h.2])

theorem obtuseWindow_first_ne_zero : ∀ p ∈ obtuseWindow, p 0 ≠ 0 ∨ p 1 ≠ 0 :=
  fun p hp ↦ noncollinearWindow_first_ne_zero p hp.1

theorem isoscelesWindow_first_ne_zero : ∀ p ∈ isoscelesWindow, p 0 ≠ 0 ∨ p 1 ≠ 0 :=
  fun p hp ↦ noncollinearWindow_first_ne_zero p hp.1

theorem noncollinearWindow_measurable : MeasurableSet noncollinearWindow :=
  (spanWindow_isClosed 1).measurableSet.inter
    (isClosed_eq continuous_triangleDet continuous_const).measurableSet.compl

theorem originObtuseWindow_measurable : MeasurableSet originObtuseWindow :=
  (spanWindow_isClosed 1).measurableSet.inter
    (isOpen_lt continuous_triangleOriginDot continuous_const).measurableSet

theorem obtuseWindow_measurable : MeasurableSet obtuseWindow :=
  noncollinearWindow_measurable.inter (MeasurableSet.iUnion fun i ↦
    (isOpen_lt (continuous_triangleVertexDot i) continuous_const).measurableSet)

theorem isoscelesWindow_measurable : MeasurableSet isoscelesWindow :=
  noncollinearWindow_measurable.inter (MeasurableSet.iUnion fun i ↦
    (isClosed_eq (continuous_triangleSideDifference i) continuous_const).measurableSet)

theorem noncollinearWindow_frontier_volume : volume (frontier noncollinearWindow) = 0 := by
  apply frontier_inter_volume _ _ (spanWindow_frontier_volume 1)
  change volume (frontier ({p | triangleDet p = 0}ᶜ : Set DifferenceCoordinates)) = 0
  rw [frontier_compl]
  exact frontier_eq_zero_volume triangleDet continuous_triangleDet volume_triangleDet_zero

theorem originObtuseWindow_frontier_volume : volume (frontier originObtuseWindow) = 0 :=
  frontier_inter_volume _ _ (spanWindow_frontier_volume 1)
    (frontier_lt_zero_volume triangleOriginDot continuous_triangleOriginDot volume_triangleOriginDot_zero)

theorem obtuseWindow_frontier_volume : volume (frontier obtuseWindow) = 0 :=
  frontier_inter_volume _ _ noncollinearWindow_frontier_volume <|
    frontier_iUnion_fin_volume _ fun i ↦ frontier_lt_zero_volume _
      (continuous_triangleVertexDot i) (volume_triangleVertexDot_zero i)

theorem isoscelesWindow_frontier_volume : volume (frontier isoscelesWindow) = 0 :=
  frontier_inter_volume _ _ noncollinearWindow_frontier_volume <|
    frontier_iUnion_fin_volume _ fun i ↦ frontier_eq_zero_volume _
      (continuous_triangleSideDifference i) (volume_triangleSideDifference_zero i)

theorem volume_rightAngleLocus :
    volume (⋃ i, {p | triangleVertexDot i p = 0}) = 0 :=
  measure_iUnion_null volume_triangleVertexDot_zero

theorem volume_noncollinearWindow : volume noncollinearWindow = volume triangleWindow := by
  change volume (triangleWindow \ {p | triangleDet p = 0}) = volume triangleWindow
  exact measure_sdiff_null volume_triangleDet_zero

theorem volume_real_noncollinearWindow : volume.real noncollinearWindow = 9 := by
  rw [measureReal_def, volume_noncollinearWindow, ← measureReal_def, triangleWindow_volume_real]

theorem volume_isoscelesWindow : volume isoscelesWindow = 0 :=
  measure_mono_null inter_subset_right (measure_iUnion_null volume_triangleSideDifference_zero)

theorem volume_real_isoscelesWindow : volume.real isoscelesWindow = 0 := by
  simp [measureReal_def, volume_isoscelesWindow]

theorem triangleDet_smul (r : ℝ) (p : DifferenceCoordinates) :
    triangleDet (r • p) = r ^ 2 * triangleDet p := by
  simp [triangleDet, Pi.smul_apply]
  ring

theorem triangleVertexDot_smul (i : Fin 3) (r : ℝ) (p : DifferenceCoordinates) :
    triangleVertexDot i (r • p) = r ^ 2 * triangleVertexDot i p := by
  fin_cases i <;>
    simp [triangleVertexDot, triangleOriginDot, triangleFirstSq, triangleSecondSq, Pi.smul_apply] <;> ring

theorem triangleSideDifference_smul (i : Fin 3) (r : ℝ) (p : DifferenceCoordinates) :
    triangleSideDifference i (r • p) = r ^ 2 * triangleSideDifference i p := by
  fin_cases i <;>
    simp [triangleSideDifference, triangleFirstSq, triangleSecondSq, triangleOppositeSq, Pi.smul_apply] <;>
    ring

theorem gaussianNoncollinear_iff_triangleDet_ne_zero (p : GaussianPair) :
    gaussianNoncollinear p ↔ triangleDet (gaussianPairCoordinates p) ≠ 0 := by
  have hcast : (gaussianAreaDet p : ℝ) = triangleDet (gaussianPairCoordinates p) := by
    simp [gaussianAreaDet, triangleDet, gaussianPairCoordinates]
  rw [← hcast, gaussianNoncollinear]
  norm_cast

private theorem cast_distance_01 (p : GaussianPair) :
    (gaussianSquaredDistance p 0 1 : ℝ) = triangleFirstSq (gaussianPairCoordinates p) := by
  rw [gaussianSquaredDistance_comm p 0 1]
  simp [gaussianSquaredDistance, gaussianVertices, Zsqrtd.norm_def, triangleFirstSq,
    gaussianPairCoordinates]
  ring

private theorem cast_distance_02 (p : GaussianPair) :
    (gaussianSquaredDistance p 0 2 : ℝ) = triangleSecondSq (gaussianPairCoordinates p) := by
  rw [gaussianSquaredDistance_comm p 0 2]
  simp [gaussianSquaredDistance, gaussianVertices, Zsqrtd.norm_def, triangleSecondSq,
    gaussianPairCoordinates]
  ring

private theorem cast_distance_12 (p : GaussianPair) :
    (gaussianSquaredDistance p 1 2 : ℝ) = triangleOppositeSq (gaussianPairCoordinates p) := by
  simp [gaussianSquaredDistance, gaussianVertices, Zsqrtd.norm_def, triangleOppositeSq,
    gaussianPairCoordinates]
  ring

theorem gaussianScalene_iff_triangleSideDifference_ne_zero (p : GaussianPair) :
    gaussianScalene p ↔ ∀ i, triangleSideDifference i (gaussianPairCoordinates p) ≠ 0 := by
  have h₀ : triangleSideDifference 0 (gaussianPairCoordinates p) ≠ 0 ↔
      gaussianSquaredDistance p 0 1 ≠ gaussianSquaredDistance p 0 2 := by
    change triangleFirstSq _ - triangleSecondSq _ ≠ 0 ↔ _
    rw [← cast_distance_01, ← cast_distance_02, sub_ne_zero]
    norm_cast
  have h₁ : triangleSideDifference 1 (gaussianPairCoordinates p) ≠ 0 ↔
      gaussianSquaredDistance p 0 1 ≠ gaussianSquaredDistance p 1 2 := by
    change triangleFirstSq _ - triangleOppositeSq _ ≠ 0 ↔ _
    rw [← cast_distance_01, ← cast_distance_12, sub_ne_zero]
    norm_cast
  have h₂ : triangleSideDifference 2 (gaussianPairCoordinates p) ≠ 0 ↔
      gaussianSquaredDistance p 0 2 ≠ gaussianSquaredDistance p 1 2 := by
    change triangleSecondSq _ - triangleOppositeSq _ ≠ 0 ↔ _
    rw [← cast_distance_02, ← cast_distance_12, sub_ne_zero]
    norm_cast
  refine ⟨fun h i ↦ ?_, fun h ↦ ⟨h₀.mp (h 0), h₁.mp (h 1), h₂.mp (h 2)⟩⟩
  fin_cases i
  · exact h₀.mpr h.1
  · exact h₁.mpr h.2.1
  · exact h₂.mpr h.2.2

theorem gaussianObtuse_iff_three_distances (p : GaussianPair) :
    gaussianObtuse p ↔
      gaussianSquaredDistance p 0 1 + gaussianSquaredDistance p 0 2 < gaussianSquaredDistance p 1 2 ∨
      gaussianSquaredDistance p 0 1 + gaussianSquaredDistance p 1 2 < gaussianSquaredDistance p 0 2 ∨
      gaussianSquaredDistance p 0 2 + gaussianSquaredDistance p 1 2 < gaussianSquaredDistance p 0 1 := by
  have hself (i : Fin 3) : gaussianSquaredDistance p i i = 0 := by simp [gaussianSquaredDistance]
  have h₁₀ := gaussianSquaredDistance_comm p 1 0
  have h₂₀ := gaussianSquaredDistance_comm p 2 0
  have h₂₁ := gaussianSquaredDistance_comm p 2 1
  have hnonneg (i j : Fin 3) : 0 ≤ gaussianSquaredDistance p i j := GaussianInt.norm_nonneg _
  have hn₁ := hnonneg 0 1
  have hn₂ := hnonneg 0 2
  have hn₃ := hnonneg 1 2
  constructor
  · rintro ⟨i, j, k, h⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [hself, h₁₀, h₂₀, h₂₁] at h <;> omega
  · rintro (h | h | h)
    · exact ⟨0, 1, 2, h⟩
    · exact ⟨1, 0, 2, by simpa only [h₁₀] using h⟩
    · exact ⟨2, 0, 1, by simpa only [h₂₀, h₂₁] using h⟩

private theorem exists_negative_triangleVertexDot_iff (p : DifferenceCoordinates) :
    (∃ i, triangleVertexDot i p < 0) ↔
      triangleFirstSq p + triangleSecondSq p < triangleOppositeSq p ∨
      triangleFirstSq p + triangleOppositeSq p < triangleSecondSq p ∨
      triangleSecondSq p + triangleOppositeSq p < triangleFirstSq p := by
  have heq : triangleOppositeSq p =
      triangleFirstSq p + triangleSecondSq p - 2 * triangleOriginDot p := by
    unfold triangleOppositeSq triangleFirstSq triangleSecondSq triangleOriginDot
    ring
  rw [heq]
  constructor
  · rintro ⟨i, h⟩
    fin_cases i
    · left
      change triangleOriginDot p < 0 at h
      linarith
    · right; left
      change triangleFirstSq p - triangleOriginDot p < 0 at h
      linarith
    · right; right
      change triangleSecondSq p - triangleOriginDot p < 0 at h
      linarith
  · rintro (h | h | h)
    · refine ⟨0, ?_⟩
      change triangleOriginDot p < 0
      linarith
    · refine ⟨1, ?_⟩
      change triangleFirstSq p - triangleOriginDot p < 0
      linarith
    · refine ⟨2, ?_⟩
      change triangleSecondSq p - triangleOriginDot p < 0
      linarith

theorem gaussianObtuse_iff_exists_negative_triangleVertexDot (p : GaussianPair) :
    gaussianObtuse p ↔ ∃ i, triangleVertexDot i (gaussianPairCoordinates p) < 0 := by
  rw [gaussianObtuse_iff_three_distances, exists_negative_triangleVertexDot_iff,
    ← cast_distance_01, ← cast_distance_02, ← cast_distance_12]
  norm_cast

theorem scaled_gaussianPair_mem_noncollinearWindow_iff (n : ℝ) (hn : 0 < n) (p : GaussianPair) :
    (n⁻¹ • gaussianPairCoordinates p ∈ noncollinearWindow) ↔ gaussianFits n p ∧ gaussianNoncollinear p := by
  have hspan : n⁻¹ • gaussianPairCoordinates p ∈ triangleWindow ↔ gaussianFits n p := by
    rw [gaussianFits, ← scaled_triangleWindow hn, Set.mem_smul_set_iff_inv_smul_mem₀ hn.ne']
  have hne : (n⁻¹) ^ 2 ≠ 0 := pow_ne_zero _ (inv_ne_zero hn.ne')
  simp only [noncollinearWindow, Set.mem_inter_iff, Set.mem_ofPred_eq, hspan, triangleDet_smul,
    mul_ne_zero_iff,
    gaussianNoncollinear_iff_triangleDet_ne_zero]
  exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hne, h.2⟩⟩

theorem scaled_gaussianPair_mem_obtuseWindow_iff (n : ℝ) (hn : 0 < n) (p : GaussianPair) :
    (n⁻¹ • gaussianPairCoordinates p ∈ obtuseWindow) ↔
      gaussianFits n p ∧ gaussianNoncollinear p ∧ gaussianObtuse p := by
  have hpos : 0 < (n⁻¹) ^ 2 := pow_pos (inv_pos.mpr hn) _
  have hneg (x : ℝ) : (n⁻¹) ^ 2 * x < 0 ↔ x < 0 := by
    constructor
    · intro hx
      by_contra! h
      exact (not_lt_of_ge (mul_nonneg hpos.le h)) hx
    · exact mul_neg_of_pos_of_neg hpos
  simp only [obtuseWindow, Set.mem_inter_iff, scaled_gaussianPair_mem_noncollinearWindow_iff n hn,
    Set.mem_iUnion, Set.mem_ofPred_eq, triangleVertexDot_smul, hneg,
    gaussianObtuse_iff_exists_negative_triangleVertexDot, and_assoc]

theorem scaled_gaussianPair_mem_isoscelesWindow_iff (n : ℝ) (hn : 0 < n) (p : GaussianPair) :
    (n⁻¹ • gaussianPairCoordinates p ∈ isoscelesWindow) ↔
      gaussianFits n p ∧ gaussianNoncollinear p ∧ ¬ gaussianScalene p := by
  have hne : (n⁻¹) ^ 2 ≠ 0 := pow_ne_zero _ (inv_ne_zero hn.ne')
  simp only [isoscelesWindow, Set.mem_inter_iff, scaled_gaussianPair_mem_noncollinearWindow_iff n hn,
    Set.mem_iUnion, Set.mem_ofPred_eq, triangleSideDifference_smul, mul_eq_zero, hne,
    false_or, gaussianScalene_iff_triangleSideDifference_ne_zero,
    not_forall, not_ne_iff, and_assoc]

#print axioms volume_triangleDet_zero
#print axioms volume_rightAngleLocus
#print axioms volume_triangleSideDifference_zero
#print axioms noncollinearWindow_frontier_volume
#print axioms originObtuseWindow_frontier_volume
#print axioms obtuseWindow_frontier_volume
#print axioms isoscelesWindow_frontier_volume
#print axioms volume_real_noncollinearWindow
#print axioms volume_real_isoscelesWindow
#print axioms scaled_gaussianPair_mem_noncollinearWindow_iff
#print axioms scaled_gaussianPair_mem_obtuseWindow_iff
#print axioms scaled_gaussianPair_mem_isoscelesWindow_iff
#print axioms gaussianObtuse_iff_three_distances

end

end TriangleShapes
