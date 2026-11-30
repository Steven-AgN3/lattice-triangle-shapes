module

public import TriangleShapes.TriangleRegions
public import TriangleShapes.AreaModel

/-! The sorted, normalized side-length chart of a real anchored triangle. -/

@[expose] public section

open MeasureTheory Set
open scoped Pointwise

namespace TriangleShapes

noncomputable section

/-- The three nonnegative lengths of the edges `0–u`, `0–v`, and `u–v`. -/
def realTriangleSide (i : Fin 3) (p : DifferenceCoordinates) : ℝ :=
  ![√(triangleFirstSq p), √(triangleSecondSq p), √(triangleOppositeSq p)] i

/-- Sort the lengths, normalize their sum to two, and record `(b,a)`. -/
def realShapeChart (p : DifferenceCoordinates) : ℝ × ℝ :=
  let x := realTriangleSide 0 p
  let y := realTriangleSide 1 p
  let z := realTriangleSide 2 p
  let perimeter := x + y + z
  let a := min x (min y z)
  let c := max x (max y z)
  (2 * (perimeter - a - c) / perimeter, 2 * a / perimeter)

theorem realTriangleSide_nonneg (i : Fin 3) (p : DifferenceCoordinates) :
    0 ≤ realTriangleSide i p := by
  fin_cases i <;> simp [realTriangleSide, Real.sqrt_nonneg]

theorem continuous_realTriangleSide (i : Fin 3) : Continuous (realTriangleSide i) := by
  fin_cases i <;> unfold realTriangleSide triangleFirstSq triangleSecondSq triangleOppositeSq <;>
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_succ] <;> fun_prop

theorem measurable_realShapeChart : Measurable realShapeChart := by
  have hc (i : Fin 3) : Measurable (realTriangleSide i) := (continuous_realTriangleSide i).measurable
  unfold realShapeChart
  fun_prop

private theorem firstSq_pos {p : DifferenceCoordinates} (hp : triangleDet p ≠ 0) :
    0 < triangleFirstSq p := by
  unfold triangleFirstSq
  by_cases hx : p 0 = 0
  · have hy : p 1 ≠ 0 := by
      intro hy
      simp [triangleDet, hx, hy] at hp
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)

theorem realTriangle_perimeter_pos {p : DifferenceCoordinates} (hp : triangleDet p ≠ 0) :
    0 < realTriangleSide 0 p + realTriangleSide 1 p + realTriangleSide 2 p := by
  have hl : 0 < realTriangleSide 0 p := Real.sqrt_pos.mpr (firstSq_pos hp)
  linarith [realTriangleSide_nonneg 1 p, realTriangleSide_nonneg 2 p]

theorem continuousAt_realShapeChart {p : DifferenceCoordinates} (hp : triangleDet p ≠ 0) :
    ContinuousAt realShapeChart p := by
  have hc (i : Fin 3) : ContinuousAt (realTriangleSide i) p := (continuous_realTriangleSide i).continuousAt
  have hden := (realTriangle_perimeter_pos hp).ne'
  unfold realShapeChart
  fun_prop

theorem realTriangleSide_smul {r : ℝ} (hr : 0 ≤ r) (p : DifferenceCoordinates) (i : Fin 3) :
    realTriangleSide i (r • p) = r * realTriangleSide i p := by
  have hroot (a : ℝ) : √(r ^ 2 * a) = r * √a := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr]
  fin_cases i
  · change √(triangleFirstSq (r • p)) = r * √(triangleFirstSq p)
    rw [show triangleFirstSq (r • p) = r ^ 2 * triangleFirstSq p by
      simp [triangleFirstSq, Pi.smul_apply]; ring, hroot]
  · change √(triangleSecondSq (r • p)) = r * √(triangleSecondSq p)
    rw [show triangleSecondSq (r • p) = r ^ 2 * triangleSecondSq p by
      simp [triangleSecondSq, Pi.smul_apply]; ring, hroot]
  · change √(triangleOppositeSq (r • p)) = r * √(triangleOppositeSq p)
    rw [show triangleOppositeSq (r • p) = r ^ 2 * triangleOppositeSq p by
      simp [triangleOppositeSq, Pi.smul_apply]; ring, hroot]

theorem realShapeChart_smul {r : ℝ} (hr : 0 < r) (p : DifferenceCoordinates) :
    realShapeChart (r • p) = realShapeChart p := by
  simp only [realShapeChart, realTriangleSide_smul hr.le, ← mul_min_of_nonneg _ _ hr.le,
    ← mul_max_of_nonneg _ _ hr.le, ← mul_add, ← mul_sub]
  apply Prod.ext <;> dsimp <;> rw [← mul_left_comm r 2, mul_div_mul_left _ _ hr.ne']

private theorem sorted_middle (x y z : ℝ) :
    let a := min x (min y z)
    let c := max x (max y z)
    a ≤ x + y + z - a - c ∧ x + y + z - a - c ≤ c := by
  dsimp only
  simp only [min_def, max_def]
  split_ifs <;> constructor <;> linarith

private theorem sorted_sq_total (x y z : ℝ) :
    let a := min x (min y z)
    let c := max x (max y z)
    a ^ 2 + (x + y + z - a - c) ^ 2 + c ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  dsimp only
  simp only [min_def, max_def]
  split_ifs <;> first | (exfalso; linarith) | ring

private theorem realTriangleSide_sq (p : DifferenceCoordinates) :
    (realTriangleSide 0 p) ^ 2 = triangleFirstSq p ∧
    (realTriangleSide 1 p) ^ 2 = triangleSecondSq p ∧
    (realTriangleSide 2 p) ^ 2 = triangleOppositeSq p := by
  change (√(triangleFirstSq p)) ^ 2 = _ ∧ (√(triangleSecondSq p)) ^ 2 = _ ∧
    (√(triangleOppositeSq p)) ^ 2 = _
  refine ⟨Real.sq_sqrt ?_, Real.sq_sqrt ?_, Real.sq_sqrt ?_⟩
  · unfold triangleFirstSq; positivity
  · unfold triangleSecondSq; positivity
  · unfold triangleOppositeSq; positivity

private theorem realTriangle_strict_inequalities {p : DifferenceCoordinates} (hp : triangleDet p ≠ 0) :
    let x := realTriangleSide 0 p
    let y := realTriangleSide 1 p
    let z := realTriangleSide 2 p
    0 < x ∧ 0 < y ∧ 0 < z ∧ z < x + y ∧ x < y + z ∧ y < x + z := by
  let x := realTriangleSide 0 p
  let y := realTriangleSide 1 p
  let z := realTriangleSide 2 p
  let d := triangleOriginDot p
  change 0 < x ∧ 0 < y ∧ 0 < z ∧ z < x + y ∧ x < y + z ∧ y < x + z
  obtain ⟨hx, hy, hz⟩ := realTriangleSide_sq p
  have hxn : 0 ≤ x := realTriangleSide_nonneg 0 p
  have hyn : 0 ≤ y := realTriangleSide_nonneg 1 p
  have hzn : 0 ≤ z := realTriangleSide_nonneg 2 p
  have hgram : (x * y) ^ 2 - d ^ 2 = (triangleDet p) ^ 2 := by
    rw [mul_pow, show x ^ 2 = triangleFirstSq p from hx, show y ^ 2 = triangleSecondSq p from hy]
    dsimp [d, triangleOriginDot, triangleFirstSq, triangleSecondSq, triangleDet]
    ring
  have hdabs : |d| < x * y := by
    by_contra! h
    have hpow := pow_le_pow_left₀ (mul_nonneg hxn hyn) h 2
    rw [sq_abs] at hpow
    linarith [sq_pos_of_ne_zero hp]
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hdabs
  have hzformula : z ^ 2 = x ^ 2 + y ^ 2 - 2 * d := by
    rw [show z ^ 2 = triangleOppositeSq p from hz,
      show x ^ 2 = triangleFirstSq p from hx, show y ^ 2 = triangleSecondSq p from hy]
    dsimp [d, triangleOriginDot, triangleOppositeSq, triangleFirstSq, triangleSecondSq]
    ring
  have hxpos : 0 < x := by
    by_contra! h
    have heq : x = 0 := le_antisymm h hxn
    simp [heq] at hdabs
    exact (not_lt_of_ge (abs_nonneg d)) hdabs
  have hypos : 0 < y := by
    by_contra! h
    have heq : y = 0 := le_antisymm h hyn
    simp [heq] at hdabs
    exact (not_lt_of_ge (abs_nonneg d)) hdabs
  have hzlt : z < x + y := by
    by_contra! h
    have he := pow_le_pow_left₀ (add_nonneg hxn hyn) h 2
    nlinarith only [he, hzformula, hlo]
  have hxlt : x < y + z := by
    by_contra! h
    have he := pow_le_pow_left₀ hzn (show z ≤ x - y by linarith) 2
    nlinarith only [he, hzformula, hhi]
  have hylt : y < x + z := by
    by_contra! h
    have he := pow_le_pow_left₀ hzn (show z ≤ y - x by linarith) 2
    nlinarith only [he, hzformula, hhi]
  exact ⟨hxpos, hypos, by linarith, hzlt, hxlt, hylt⟩

/-- Every noncollinear anchored triangle produces a point of the sorted side chart. -/
theorem realShapeChart_mem_sortedSideChart {p : DifferenceCoordinates} (hp : triangleDet p ≠ 0) :
    realShapeChart p ∈ sortedSideChart := by
  let x := realTriangleSide 0 p
  let y := realTriangleSide 1 p
  let z := realTriangleSide 2 p
  let s := x + y + z
  let a := min x (min y z)
  let c := max x (max y z)
  let b := s - a - c
  obtain ⟨hx, hy, hz, htz, htx, hty⟩ := realTriangle_strict_inequalities hp
  have hs : 0 < s := realTriangle_perimeter_pos hp
  have ha : 0 < a := lt_min hx (lt_min hy hz)
  have hab : a ≤ b := (sorted_middle x y z).1
  have hbc : b ≤ c := (sorted_middle x y z).2
  have hc : c < s / 2 := max_lt (by dsimp [s, x, y, z] at *; linarith)
    (max_lt (by dsimp [s, x, y, z] at *; linarith) (by dsimp [s, x, y, z] at *; linarith))
  let A := 2 * a / s
  let B := 2 * b / s
  let C := 2 * c / s
  have hA : 0 < A := div_pos (mul_pos (by norm_num) ha) hs
  have hAB : A ≤ B := div_le_div_of_nonneg_right (by linarith only [hab]) hs.le
  have hBC : B ≤ C := div_le_div_of_nonneg_right (by linarith only [hbc]) hs.le
  have hC : C < 1 := (div_lt_iff₀ hs).mpr (by linarith only [hc])
  have hsum : A + B + C = 2 := by
    dsimp [A, B, C, b]
    field_simp [hs.ne']
    ring
  change (B, A) ∈ sortedSideChart
  rw [mem_sortedSideChart, mem_labelledSideChart]
  exact ⟨⟨⟨hA.trans_le hAB, hBC.trans_lt hC⟩, by linarith only [hsum, hC],
      (hAB.trans hBC).trans_lt hC⟩, hAB, by linarith only [hsum, hBC]⟩

theorem realShapeChart_obtuse_iff {p : DifferenceCoordinates} (hp : triangleDet p ≠ 0) :
    realShapeChart p ∈ shapeChartObtuseEvent ↔ ∃ i, triangleVertexDot i p < 0 := by
  let x := realTriangleSide 0 p
  let y := realTriangleSide 1 p
  let z := realTriangleSide 2 p
  let s := x + y + z
  let a := min x (min y z)
  let c := max x (max y z)
  let b := s - a - c
  let A := 2 * a / s
  let B := 2 * b / s
  let C := 2 * c / s
  have hs : 0 < s := realTriangle_perimeter_pos hp
  have hsum : A + B + C = 2 := by
    dsimp [A, B, C, b]
    field_simp [hs.ne']
    ring
  have hxy : (B ^ 2 + A ^ 2 < C ^ 2) ↔ b ^ 2 + a ^ 2 < c ^ 2 := by
    dsimp only [A, B, C]
    simp only [div_pow, mul_pow, ← add_div]
    rw [div_lt_div_iff_of_pos_right (sq_pos_of_pos hs)]
    constructor <;> intro he <;> nlinarith only [he]
  have hsq : a ^ 2 + b ^ 2 + c ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := sorted_sq_total x y z
  obtain ⟨hx, hy, hz⟩ := realTriangleSide_sq p
  change x ^ 2 = triangleFirstSq p at hx
  change y ^ 2 = triangleSecondSq p at hy
  change z ^ 2 = triangleOppositeSq p at hz
  have hop : triangleOppositeSq p = triangleFirstSq p + triangleSecondSq p -
      2 * triangleOriginDot p := by
    unfold triangleOppositeSq triangleFirstSq triangleSecondSq triangleOriginDot
    ring
  have h0 : triangleVertexDot 0 p < 0 ↔ x ^ 2 + y ^ 2 < z ^ 2 := by
    change triangleOriginDot p < 0 ↔ _
    constructor <;> intro he <;> nlinarith only [hop, hx, hy, hz, he]
  have h1 : triangleVertexDot 1 p < 0 ↔ x ^ 2 + z ^ 2 < y ^ 2 := by
    change triangleFirstSq p - triangleOriginDot p < 0 ↔ _
    constructor <;> intro he <;> nlinarith only [hop, hx, hy, hz, he]
  have h2 : triangleVertexDot 2 p < 0 ↔ y ^ 2 + z ^ 2 < x ^ 2 := by
    change triangleSecondSq p - triangleOriginDot p < 0 ↔ _
    constructor <;> intro he <;> nlinarith only [hop, hx, hy, hz, he]
  rw [mem_shapeChartObtuseEvent]
  change (A ^ 2 + B ^ 2 < (2 - A - B) ^ 2) ↔ _
  rw [show 2 - A - B = C by linarith only [hsum], add_comm (A ^ 2), hxy]
  constructor
  · intro h
    have hmax : c = x ∨ c = y ∨ c = z := by
      dsimp [c]
      simp only [max_def]
      split_ifs <;> tauto
    rcases hmax with hmax | hmax | hmax
    · exact ⟨2, h2.mpr (by nlinarith only [h, hsq, congrArg (fun v : ℝ ↦ v ^ 2) hmax])⟩
    · exact ⟨1, h1.mpr (by nlinarith only [h, hsq, congrArg (fun v : ℝ ↦ v ^ 2) hmax])⟩
    · exact ⟨0, h0.mpr (by nlinarith only [h, hsq, congrArg (fun v : ℝ ↦ v ^ 2) hmax])⟩
  · rintro ⟨i, hi⟩
    have hxc : x ≤ c := le_max_left _ _
    have hyc : y ≤ c := (le_max_left y z).trans (le_max_right _ _)
    have hzc : z ≤ c := (le_max_right y z).trans (le_max_right _ _)
    fin_cases i
    · have hl := h0.mp hi
      have hpow := pow_le_pow_left₀ (realTriangleSide_nonneg 2 p) hzc 2
      nlinarith only [hl, hpow, hsq]
    · have hl := h1.mp hi
      have hpow := pow_le_pow_left₀ (realTriangleSide_nonneg 1 p) hyc 2
      nlinarith only [hl, hpow, hsq]
    · have hl := h2.mp hi
      have hpow := pow_le_pow_left₀ (realTriangleSide_nonneg 0 p) hxc 2
      nlinarith only [hl, hpow, hsq]

#print axioms continuousAt_realShapeChart
#print axioms measurable_realShapeChart
#print axioms realShapeChart_smul
#print axioms realShapeChart_mem_sortedSideChart
#print axioms realShapeChart_obtuse_iff

end

end TriangleShapes
