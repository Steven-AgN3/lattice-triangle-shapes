module

public import TriangleShapes.ShapeDistance

/-!
# Counting each unlabelled shape once

Each shape seen in the integer square has a primitive representative in the
same window. The difference between the primitive pair count and 48 times
the shape count is controlled by the number of non-scalene primitive pairs.
-/

@[expose] public section

namespace TriangleShapes

noncomputable section

def gaussianShapeOf (p : GaussianPair) (h : gaussianNoncollinear p) : GaussianShape :=
  Quotient.mk gaussianShapeSetoid ⟨p, h⟩

theorem gaussianShapeOf_eq_iff {p q : GaussianPair} (hp : gaussianNoncollinear p)
    (hq : gaussianNoncollinear q) : gaussianShapeOf p hp = gaussianShapeOf q hq ↔
      gaussianShapeSimilar p q := by
  exact Quotient.eq

def gaussianObtuseShape (s : GaussianShape) : Prop :=
  Quotient.liftOn s (fun p ↦ gaussianObtuse p.1)
    (fun _ _ h ↦ propext (gaussianShapeSimilar_obtuse h))

def gaussianRealizedShapes (r : ℝ) : Set GaussianShape :=
  {s | ∃ (p : GaussianPair) (h : gaussianNoncollinear p), gaussianFits r p ∧ gaussianShapeOf p h = s}

/-- The raw input to the unweighted comparison is the primitive pair subset
selected by a set of shapes. -/
def GaussianCountedPairs (r : ℝ) (B : Set GaussianShape) :=
  {p : {p : GaussianPair // gaussianNoncollinear p} // IsCoprime p.1.1 p.1.2 ∧
    gaussianFits r p.1 ∧ gaussianShapeOf p.1 p.2 ∈ B}

def gaussianCountedPairShape {r : ℝ} {B : Set GaussianShape} (p : GaussianCountedPairs r B) :
    GaussianShape := gaussianShapeOf p.1.1 p.1.2

def GaussianCountedShapes (r : ℝ) (B : Set GaussianShape) :=
  ↑(gaussianRealizedShapes r ∩ B)

def gaussianCountedShapeMap (r : ℝ) (B : Set GaussianShape) :
    GaussianCountedPairs r B → GaussianCountedShapes r B := fun p ↦
  ⟨gaussianCountedPairShape p, ⟨⟨p.1.1, p.1.2, p.2.2.1, rfl⟩, p.2.2.2⟩⟩

theorem gaussianCountedShapeMap_surjective (r : ℝ) (B : Set GaussianShape) :
    Function.Surjective (gaussianCountedShapeMap r B) := by
  rintro ⟨s, ⟨p, hnc, hfit, hs⟩, hB⟩
  obtain ⟨d, q, hd, hdq, hcp, hnc', hfit'⟩ := exists_gaussianPrimitiveRepresentative r p hnc hfit
  have hsimilar : gaussianShapeSimilar q p := by
    refine ⟨Equiv.refl _, false, (d : ℂ), mt GaussianInt.toComplex_eq_zero.mp hd, ?_, ?_⟩ <;>
      simp [hdq, gaussianOrient, gaussianReanchor, gaussianVertices, GaussianInt.toComplex_mul]
  have hq : gaussianShapeOf q hnc' = s := (gaussianShapeOf_eq_iff hnc' hnc).mpr hsimilar |>.trans hs
  refine ⟨⟨⟨q, hnc'⟩, hcp, hfit', hq ▸ hB⟩, Subtype.ext hq⟩

instance gaussianCountedPairs_finite (r : ℝ) (B : Set GaussianShape) :
    Finite (GaussianCountedPairs r B) := by
  let coords (p : GaussianCountedPairs r B) := gaussianPairIntCoordinates p.1.1
  let box := Finset.Icc (-⌊r⌋) ⌊r⌋
  have hcoord (p : GaussianCountedPairs r B) (i : Fin 4) :
      |(coords p i : ℝ)| ≤ r := by
    have h := (mem_spanWindow.mp p.2.2.1).1 i
    have heq : (coords p i : ℝ) = gaussianPairCoordinates p.1.1 i := by
      fin_cases i <;> rfl
    rwa [heq]
  let f : GaussianCountedPairs r B → (Fin 4 → ↑box) := fun p i ↦
    ⟨coords p i, by
      have h := abs_le.mp (hcoord p i)
      have hleft := Int.ceil_le.mpr h.1
      rw [Int.ceil_neg] at hleft
      exact Finset.mem_Icc.mpr ⟨hleft, Int.le_floor.mpr h.2⟩⟩
  apply Finite.of_injective f
  intro p q h
  exact Subtype.ext (Subtype.ext (gaussianPairIntCoordinates_injective
    (funext fun i ↦ congrArg Subtype.val (congrFun h i))))

instance gaussianCountedShapes_finite (r : ℝ) (B : Set GaussianShape) :
    Finite (GaussianCountedShapes r B) :=
  Finite.of_surjective _ (gaussianCountedShapeMap_surjective r B)

private def gaussianFibreEquiv (r : ℝ) (B : Set GaussianShape)
    (p : GaussianCountedPairs r B) :
    {q : GaussianCountedPairs r B // gaussianCountedShapeMap r B q = gaussianCountedShapeMap r B p} ≃
      gaussianPrimitiveWindowFibre r p.1.1 where
  toFun q := ⟨q.1.1.1, q.1.2.1, q.1.1.2, q.1.2.2.1,
    (gaussianShapeOf_eq_iff p.1.2 q.1.1.2).mp (congrArg Subtype.val q.2.symm)⟩
  invFun q :=
    have hshape : gaussianShapeOf p.1.1 p.1.2 = gaussianShapeOf q.1 q.2.2.1 :=
      (gaussianShapeOf_eq_iff p.1.2 q.2.2.1).mpr q.2.2.2.2
    ⟨⟨⟨q.1, q.2.2.1⟩, q.2.1, q.2.2.2.1, hshape ▸ p.2.2.2⟩, Subtype.ext hshape.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem card_compare_of_fibre {α β : Type*} [Finite α] [Finite β]
    (f : α → β) (hf : Function.Surjective f) (P : α → Prop) (m : ℕ)
    (hUpper : ∀ x : α, Nat.card {z : α // f z = f x} ≤ m)
    (hExact : ∀ x : α, P x → Nat.card {z : α // f z = f x} = m) :
    Nat.card α ≤ m * Nat.card β ∧ m * Nat.card β ≤ Nat.card α + m * Nat.card {x : α // ¬ P x} := by
  classical
  let : Fintype β := Fintype.ofFinite β
  let counts (y : β) := Nat.card {z : α // f z = y}
  have hsum : Nat.card α = ∑ y : β, counts y := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  let choose := Function.surjInv hf
  have hchoose : Function.RightInverse choose f := Function.rightInverse_surjInv hf
  let Bad := (Finset.univ : Finset β).filter (fun y ↦ ¬ P (choose y))
  have hBad : Bad.card ≤ Nat.card {x : α // ¬ P x} := by
    let e : ↑Bad → {x : α // ¬ P x} := fun y ↦
      ⟨choose y.1, (Finset.mem_filter.mp y.2).2⟩
    have hi : Function.Injective e := fun _ _ h ↦
      Subtype.ext (hchoose.injective (congrArg Subtype.val h))
    have hcard := Nat.card_le_card_of_injective e hi
    simpa only [Nat.card_eq_fintype_card (α := ↑Bad), Fintype.card_coe] using hcard
  have hsₘ : (∑ _ : β, m) = m * Nat.card β := by
    simp [Nat.card_eq_fintype_card, mul_comm]
  constructor
  · rw [hsum, ← hsₘ]
    apply Finset.sum_le_sum
    intro y _
    simpa only [counts, hchoose y] using hUpper (choose y)
  · have hle (y : β) : m ≤ counts y + if ¬P (choose y) then m else 0 := by
      by_cases hy : P (choose y)
      · have hex : counts y = m := by simpa only [counts, hchoose y] using hExact (choose y) hy
        simp [hex, hy]
      · simp [hy]
    calc
      _ = ∑ _ : β, m := hsₘ.symm
      _ ≤ ∑ y : β, (counts y + if ¬P (choose y) then m else 0) :=
        Finset.sum_le_sum fun y _ ↦ hle y
      _ = Nat.card α + m * Bad.card := by
        rw [Finset.sum_add_distrib, ← hsum, ← Finset.sum_filter]
        simp [Bad, mul_comm]
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left m hBad) _

/-- For any shape subset, 48 times its unweighted count differs from the
primitive pair count by at most 48 times the non-scalene primitive count. -/
theorem gaussianShapeCount_compare (r : ℝ) (B : Set GaussianShape) :
    Nat.card (GaussianCountedPairs r B) ≤ 48 * Nat.card (GaussianCountedShapes r B) ∧
      48 * Nat.card (GaussianCountedShapes r B) ≤ Nat.card (GaussianCountedPairs r B) +
        48 * Nat.card {p : GaussianCountedPairs r B // ¬ gaussianScalene p.1.1} := by
  apply card_compare_of_fibre (gaussianCountedShapeMap r B)
    (gaussianCountedShapeMap_surjective r B) (fun p ↦ gaussianScalene p.1.1) 48
  · intro p
    rw [Nat.card_congr (gaussianFibreEquiv r B p)]
    exact gaussianPrimitiveWindowFibre_card_le r p.1.1 p.2.1 p.1.2 p.2.2.1
  · intro p hp
    rw [Nat.card_congr (gaussianFibreEquiv r B p)]
    exact gaussianPrimitiveWindowFibre_card r p.1.1 p.2.1 p.1.2 p.2.2.1 hp

#print axioms gaussianShapeOf_eq_iff
#print axioms gaussianCountedShapeMap_surjective
#print axioms gaussianShapeCount_compare

end

end TriangleShapes
