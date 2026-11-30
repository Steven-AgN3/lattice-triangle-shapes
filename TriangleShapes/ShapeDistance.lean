module

public import TriangleShapes.ShapeOrbits

/-!
# Correspondence with side lengths

Three labelled side lengths determine the complex similarity of a triangle up to
conjugation. In the opposite direction every complex similarity rescales the
squared side lengths by the same positive constant.
-/

@[expose] public section

namespace TriangleShapes

open ComplexConjugate

private theorem gaussianOrient_normSq (c : Bool) (z : GaussianInt) :
    Complex.normSq (gaussianOrient c z : ℂ) = Complex.normSq (z : ℂ) := by
  cases c
  · rfl
  · change Complex.normSq ((star z : GaussianInt) : ℂ) = _
    rw [GaussianInt.toComplex_star, Complex.normSq_conj]

theorem gaussianSquaredDistance_reanchor (p : GaussianPair) (σ : Equiv.Perm (Fin 3))
    (i j : Fin 3) : gaussianSquaredDistance (gaussianReanchor p σ) i j =
      gaussianSquaredDistance p (σ i) (σ j) := by
  unfold gaussianSquaredDistance
  rw [gaussianVertices_reanchor, gaussianVertices_reanchor, sub_sub_sub_cancel_right]

theorem gaussianShapeSimilar_scaledDistances {p q : GaussianPair} (h : gaussianShapeSimilar p q) :
    ∃ (σ : Equiv.Perm (Fin 3)) (k : ℝ), 0 < k ∧ ∀ i j : Fin 3,
      (gaussianSquaredDistance q i j : ℝ) = k * gaussianSquaredDistance p (σ i) (σ j) := by
  obtain ⟨σ, c, s, hs, h₁, h₂⟩ := h
  refine ⟨σ, Complex.normSq s, Complex.normSq_pos.mpr hs, ?_⟩
  have hvertices (i : Fin 3) : (gaussianVertices q i : ℂ) = s *
      (gaussianOrient c (gaussianVertices p (σ i) - gaussianVertices p (σ 0)) : ℂ) := by
    fin_cases i
    · simp [gaussianVertices, gaussianOrient]
    · exact h₁
    · exact h₂
  intro i j
  unfold gaussianSquaredDistance
  rw [GaussianInt.intCast_real_norm, GaussianInt.intCast_real_norm, GaussianInt.toComplex_sub,
    hvertices i, hvertices j, ← mul_sub, ← GaussianInt.toComplex_sub, ← gaussianOrient_sub,
    sub_sub_sub_cancel_right, Complex.normSq_mul, gaussianOrient_normSq]

private theorem complex_ratio_same_or_conj (u v x y : ℂ) (hu : u ≠ 0) (k : ℝ) (hk : 0 < k)
    (h₁ : Complex.normSq x = k * Complex.normSq u)
    (h₂ : Complex.normSq y = k * Complex.normSq v)
    (h₃ : Complex.normSq (x - y) = k * Complex.normSq (u - v)) :
    (∃ s : ℂ, s ≠ 0 ∧ x = s * u ∧ y = s * v) ∨
      (∃ s : ℂ, s ≠ 0 ∧ x = s * conj u ∧ y = s * conj v) := by
  have hx : x ≠ 0 := Complex.normSq_pos.mp (h₁ ▸ mul_pos hk (Complex.normSq_pos.mpr hu))
  let a := v / u
  let b := y / x
  have hab : Complex.normSq a = Complex.normSq b := by
    simp only [a, b, Complex.normSq_div, h₁, h₂, mul_div_mul_left _ _ hk.ne']
  have hdist (z w : ℂ) (hz : z ≠ 0) : 1 - w / z = (z - w) / z := by
    field_simp
  have hab₁ : Complex.normSq (1 - a) = Complex.normSq (1 - b) := by
    simp only [a, b, hdist u v hu, hdist x y hx, Complex.normSq_div, h₁, h₃,
      mul_div_mul_left _ _ hk.ne']
  have hre : a.re = b.re := by
    simp only [Complex.normSq_apply] at hab
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im] at hab₁
    nlinarith
  have him : a.im = b.im ∨ a.im = -b.im := by
    rw [Complex.normSq_apply, Complex.normSq_apply, hre] at hab
    have h : (a.im - b.im) * (a.im + b.im) = 0 := by nlinarith
    exact (mul_eq_zero.mp h).imp (fun h ↦ by linarith) (fun h ↦ by linarith)
  rcases him with him | him
  · left
    have heq : v / u = y / x := Complex.ext hre him
    refine ⟨x / u, div_ne_zero hx hu, (div_mul_cancel₀ x hu).symm, ?_⟩
    have heq' := (div_eq_div_iff hu hx).mp heq
    rw [div_mul_eq_mul_div]
    exact (eq_div_iff hu).mpr (heq'.symm.trans (mul_comm _ _))
  · right
    have hab' : conj a = b := by
      apply Complex.ext
      · simpa only [Complex.conj_re] using hre
      · rw [Complex.conj_im]
        linarith
    have heq : conj v / conj u = y / x := by simpa only [a, b, map_div₀] using hab'
    have hu' : conj u ≠ 0 := by
      intro h
      apply hu
      calc
        u = conj (conj u) := (star_star u).symm
        _ = 0 := by rw [h, map_zero]
    refine ⟨x / conj u, div_ne_zero hx hu', (div_mul_cancel₀ x hu').symm, ?_⟩
    have heq' := (div_eq_div_iff hu' hx).mp heq
    rw [div_mul_eq_mul_div]
    exact (eq_div_iff hu').mpr (heq'.symm.trans (mul_comm _ _))

/-- The side-side-side criterion, including mirror images. -/
theorem gaussianShapeSimilar_of_scaledDistances {p q : GaussianPair} (hnc : gaussianNoncollinear p)
    (σ : Equiv.Perm (Fin 3)) (k : ℝ) (hk : 0 < k)
    (h : ∀ i j : Fin 3, (gaussianSquaredDistance q i j : ℝ) =
      k * gaussianSquaredDistance p (σ i) (σ j)) : gaussianShapeSimilar p q := by
  let p' := gaussianReanchor p σ
  have hu : (p'.1 : ℂ) ≠ 0 := mt GaussianInt.toComplex_eq_zero.mp
    (gaussianFirst_ne_zero ((gaussianNoncollinear_reanchor p σ).mpr hnc))
  have h' (i j : Fin 3) : (gaussianSquaredDistance q i j : ℝ) =
      k * gaussianSquaredDistance p' i j := by
    rw [gaussianSquaredDistance_reanchor]
    exact h i j
  have h₁ : Complex.normSq (q.1 : ℂ) = k * Complex.normSq (p'.1 : ℂ) := by
    simpa [gaussianSquaredDistance, gaussianVertices] using h' 1 0
  have h₂ : Complex.normSq (q.2 : ℂ) = k * Complex.normSq (p'.2 : ℂ) := by
    simpa [gaussianSquaredDistance, gaussianVertices] using h' 2 0
  have h₃ : Complex.normSq ((q.1 : ℂ) - (q.2 : ℂ)) =
      k * Complex.normSq ((p'.1 : ℂ) - (p'.2 : ℂ)) := by
    simpa [gaussianSquaredDistance, gaussianVertices, GaussianInt.toComplex_sub] using h' 1 2
  rcases complex_ratio_same_or_conj (p'.1 : ℂ) (p'.2 : ℂ) (q.1 : ℂ) (q.2 : ℂ) hu k hk h₁ h₂ h₃
    with ⟨s, hs, hs₁, hs₂⟩ | ⟨s, hs, hs₁, hs₂⟩
  · exact ⟨σ, false, s, hs, hs₁, hs₂⟩
  · refine ⟨σ, true, s, hs, ?_, ?_⟩
    · simpa only [gaussianOrient, ite_true, GaussianInt.toComplex_star] using hs₁
    · simpa only [gaussianOrient, ite_true, GaussianInt.toComplex_star] using hs₂

theorem gaussianShapeSimilar_iff_scaledDistances {p q : GaussianPair}
    (hnc : gaussianNoncollinear p) : gaussianShapeSimilar p q ↔
      ∃ (σ : Equiv.Perm (Fin 3)) (k : ℝ), 0 < k ∧ ∀ i j : Fin 3,
        (gaussianSquaredDistance q i j : ℝ) = k * gaussianSquaredDistance p (σ i) (σ j) :=
  ⟨gaussianShapeSimilar_scaledDistances,
    fun ⟨σ, k, hk, h⟩ ↦ gaussianShapeSimilar_of_scaledDistances hnc σ k hk h⟩

theorem gaussianShapeSimilar_refl (p : GaussianPair) : gaussianShapeSimilar p p := by
  refine ⟨Equiv.refl _, false, 1, one_ne_zero, ?_, ?_⟩ <;>
    simp [gaussianOrient, gaussianReanchor, gaussianVertices]

theorem gaussianShapeSimilar_symm {p q : GaussianPair} (h : gaussianShapeSimilar p q)
    (hnc : gaussianNoncollinear q) : gaussianShapeSimilar q p := by
  obtain ⟨σ, k, hk, hw⟩ := gaussianShapeSimilar_scaledDistances h
  apply gaussianShapeSimilar_of_scaledDistances hnc σ.symm k⁻¹ (inv_pos.mpr hk)
  intro i j
  rw [hw, Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← mul_assoc,
    inv_mul_cancel₀ hk.ne', one_mul]

theorem gaussianShapeSimilar_trans {p q r : GaussianPair} (h₁ : gaussianShapeSimilar p q)
    (h₂ : gaussianShapeSimilar q r) (hnc : gaussianNoncollinear p) : gaussianShapeSimilar p r := by
  obtain ⟨σ, k, hk, hσ⟩ := gaussianShapeSimilar_scaledDistances h₁
  obtain ⟨τ, l, hl, hτ⟩ := gaussianShapeSimilar_scaledDistances h₂
  apply gaussianShapeSimilar_of_scaledDistances hnc (τ.trans σ) (l * k) (mul_pos hl hk)
  intro i j
  rw [hτ, hσ, Equiv.trans_apply, Equiv.trans_apply, mul_assoc]

/-- Nondegenerate Gaussian triangles modulo unlabelled similarity. -/
def gaussianShapeSetoid : Setoid {p : GaussianPair // gaussianNoncollinear p} where
  r p q := gaussianShapeSimilar p.1 q.1
  iseqv := ⟨fun p ↦ gaussianShapeSimilar_refl p.1,
    fun {_p q} h ↦ gaussianShapeSimilar_symm h q.2,
    fun {p _q _r} hp hq ↦ gaussianShapeSimilar_trans hp hq p.2⟩

abbrev GaussianShape := Quotient gaussianShapeSetoid

theorem gaussianShapeSimilar_obtuse {p q : GaussianPair} (h : gaussianShapeSimilar p q) :
    gaussianObtuse p ↔ gaussianObtuse q := by
  obtain ⟨σ, k, hk, hw⟩ := gaussianShapeSimilar_scaledDistances h
  constructor
  · rintro ⟨i, j, a, hh⟩
    refine ⟨σ.symm i, σ.symm j, σ.symm a, ?_⟩
    have hh' : (gaussianSquaredDistance p i j : ℝ) + gaussianSquaredDistance p i a <
      gaussianSquaredDistance p j a := by exact_mod_cast hh
    have h' : (gaussianSquaredDistance q (σ.symm i) (σ.symm j) : ℝ) +
        gaussianSquaredDistance q (σ.symm i) (σ.symm a) <
        gaussianSquaredDistance q (σ.symm j) (σ.symm a) := by
      rw [hw, hw, hw, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        ← mul_add]
      exact mul_lt_mul_of_pos_left hh' hk
    exact_mod_cast h'
  · rintro ⟨i, j, a, hh⟩
    refine ⟨σ i, σ j, σ a, ?_⟩
    have h' : (gaussianSquaredDistance q i j : ℝ) + gaussianSquaredDistance q i a <
        gaussianSquaredDistance q j a := by exact_mod_cast hh
    rw [hw, hw, hw, ← mul_add] at h'
    exact_mod_cast (lt_of_mul_lt_mul_left h' hk.le)

#print axioms gaussianShapeSimilar_iff_scaledDistances
#print axioms gaussianShapeSetoid
#print axioms gaussianShapeSimilar_obtuse

end TriangleShapes
