module

public import TriangleShapes.GaussianLattice
public import TriangleShapes.GaussianQuotientBounds

/-!
# Geometry of anchored Gaussian triangles

The integer square gives a bound on all three edges in the coordinate maximum norm.
Reordering the vertices, conjugating, and multiplying by a Gaussian unit preserve
that bound. Removing a common Gaussian factor preserves it as well.
-/

@[expose] public section

namespace TriangleShapes

/-- The two difference vectors of an anchored triangle. -/
abbrev GaussianPair := GaussianInt × GaussianInt

def gaussianVertices (p : GaussianPair) : Fin 3 → GaussianInt := ![0, p.1, p.2]

def gaussianReanchor (p : GaussianPair) (σ : Equiv.Perm (Fin 3)) : GaussianPair :=
  (gaussianVertices p (σ 1) - gaussianVertices p (σ 0),
    gaussianVertices p (σ 2) - gaussianVertices p (σ 0))

def gaussianAreaDet (p : GaussianPair) : ℤ := p.1.re * p.2.im - p.1.im * p.2.re

def gaussianNoncollinear (p : GaussianPair) : Prop := gaussianAreaDet p ≠ 0

def gaussianFits (r : ℝ) (p : GaussianPair) : Prop := gaussianPairCoordinates p ∈ spanWindow r

/-- The edge bound for a single Gaussian difference vector. -/
def gaussianEdgeFits (r : ℝ) (z : GaussianInt) : Prop :=
  |(z.re : ℝ)| ≤ r ∧ |(z.im : ℝ)| ≤ r

theorem gaussianFits_iff_three_edges (r : ℝ) (p : GaussianPair) :
    gaussianFits r p ↔
    gaussianEdgeFits r p.1 ∧ gaussianEdgeFits r p.2 ∧ gaussianEdgeFits r (p.1 - p.2) := by
  rw [gaussianFits, mem_spanWindow]
  constructor
  · rintro ⟨h, hr, hi⟩
    exact ⟨⟨h 0, h 1⟩, ⟨h 2, h 3⟩,
      by simpa [gaussianEdgeFits, gaussianPairCoordinates] using And.intro hr hi⟩
  · rintro ⟨hu, hv, hdiff⟩
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · exact hu.1
      · exact hu.2
      · exact hv.1
      · exact hv.2
    · simpa [gaussianEdgeFits, gaussianPairCoordinates] using hdiff

theorem gaussianFits_iff_all_edges (r : ℝ) (p : GaussianPair) :
    gaussianFits r p ↔ ∀ i j : Fin 3,
      gaussianEdgeFits r (gaussianVertices p i - gaussianVertices p j) := by
  rw [gaussianFits_iff_three_edges]
  constructor
  · rintro ⟨hu, hv, hw⟩ i j
    have hr : 0 ≤ r := (abs_nonneg _).trans hu.1
    have hn {z : GaussianInt} : gaussianEdgeFits r (-z) ↔ gaussianEdgeFits r z := by
      simp [gaussianEdgeFits]
    have hz : gaussianEdgeFits r 0 := by simp [gaussianEdgeFits, hr]
    have hflip : gaussianEdgeFits r (p.2 - p.1) := by
      rw [← neg_sub p.1 p.2, hn]
      exact hw
    fin_cases i <;> fin_cases j
    · simpa [gaussianVertices] using hz
    · simpa [gaussianVertices] using hn.mpr hu
    · simpa [gaussianVertices] using hn.mpr hv
    · simpa [gaussianVertices] using hu
    · simpa [gaussianVertices] using hz
    · simpa [gaussianVertices] using hw
    · simpa [gaussianVertices] using hv
    · simpa [gaussianVertices] using hflip
    · simpa [gaussianVertices] using hz
  · intro h
    exact ⟨by simpa [gaussianVertices] using h 1 0,
      by simpa [gaussianVertices] using h 2 0,
      by simpa [gaussianVertices] using h 1 2⟩

theorem gaussianVertices_reanchor (p : GaussianPair) (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    gaussianVertices (gaussianReanchor p σ) i =
      gaussianVertices p (σ i) - gaussianVertices p (σ 0) := by
  fin_cases i <;> simp [gaussianVertices, gaussianReanchor]

theorem gaussianReanchor_symm (p : GaussianPair) (σ : Equiv.Perm (Fin 3)) :
    gaussianReanchor (gaussianReanchor p σ) σ.symm = p := by
  have h (i : Fin 3) :
      gaussianVertices (gaussianReanchor p σ) (σ.symm i) -
        gaussianVertices (gaussianReanchor p σ) (σ.symm 0) = gaussianVertices p i := by
    rw [gaussianVertices_reanchor, gaussianVertices_reanchor, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, sub_sub_sub_cancel_right]
    simp [gaussianVertices]
  exact Prod.ext (h 1) (h 2)

theorem gaussianFits_reanchor (r : ℝ) (p : GaussianPair) (σ : Equiv.Perm (Fin 3)) :
    gaussianFits r (gaussianReanchor p σ) ↔ gaussianFits r p := by
  have hforward (q : GaussianPair) (τ : Equiv.Perm (Fin 3)) (h : gaussianFits r q) :
      gaussianFits r (gaussianReanchor q τ) := by
    apply (gaussianFits_iff_all_edges r _).2
    intro i j
    rw [gaussianVertices_reanchor, gaussianVertices_reanchor, sub_sub_sub_cancel_right]
    exact (gaussianFits_iff_all_edges r q).1 h _ _
  refine ⟨fun h ↦ ?_, hforward p σ⟩
  simpa only [gaussianReanchor_symm] using hforward _ σ.symm h

/-- A Gaussian point lies in the lattice square of radius `n`. -/
def gaussianSquareVertex (n : ℤ) (z : GaussianInt) : Prop :=
  -n ≤ z.re ∧ z.re ≤ n ∧ -n ≤ z.im ∧ z.im ≤ n

private theorem integerAxisPlacement (n a b : ℤ) :
    (∃ t : ℤ, -n ≤ t ∧ t ≤ n ∧ -n ≤ t + a ∧ t + a ≤ n ∧ -n ≤ t + b ∧ t + b ≤ n) ↔
      (-(2 * n) ≤ a ∧ a ≤ 2 * n) ∧ (-(2 * n) ≤ b ∧ b ≤ 2 * n) ∧
        (-(2 * n) ≤ a - b ∧ a - b ≤ 2 * n) := by
  constructor
  · rintro ⟨t, ht₁, ht₂, ha₁, ha₂, hb₁, hb₂⟩
    omega
  · intro h
    refine ⟨-n - min 0 (min a b), ?_⟩
    simp only [Int.min_def]
    split <;> split <;> omega

/-- The window condition exactly characterizes placements in `[-n,n]²`.
The same integer translation is applied to all three vertices. -/
theorem gaussianFits_iff_latticePlacement (n : ℤ) (p : GaussianPair) :
    gaussianFits (2 * (n : ℝ)) p ↔ ∃ t : GaussianInt, gaussianSquareVertex n t ∧
      gaussianSquareVertex n (t + p.1) ∧ gaussianSquareVertex n (t + p.2) := by
  have hcast (z : ℤ) : |(z : ℝ)| ≤ 2 * n ↔ -(2 * n) ≤ z ∧ z ≤ 2 * n := by
    rw [abs_le]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  rw [gaussianFits_iff_three_edges]
  simp only [gaussianEdgeFits, hcast, Zsqrtd.re_sub, Zsqrtd.im_sub, gaussianSquareVertex,
    Zsqrtd.re_add, Zsqrtd.im_add]
  constructor
  · rintro ⟨⟨hu₁, hu₂⟩, ⟨hv₁, hv₂⟩, hw₁, hw₂⟩
    obtain ⟨x, hx₁, hx₂, hu₁', hu₂', hv₁', hv₂'⟩ :=
      (integerAxisPlacement n p.1.re p.2.re).mpr ⟨hu₁, hv₁, hw₁⟩
    obtain ⟨y, hy₁, hy₂, hu₃', hu₄', hv₃', hv₄'⟩ :=
      (integerAxisPlacement n p.1.im p.2.im).mpr ⟨hu₂, hv₂, hw₂⟩
    exact ⟨⟨x, y⟩, ⟨hx₁, hx₂, hy₁, hy₂⟩, ⟨hu₁', hu₂', hu₃', hu₄'⟩,
      ⟨hv₁', hv₂', hv₃', hv₄'⟩⟩
  · rintro ⟨t, ⟨hx₁, hx₂, hy₁, hy₂⟩, ⟨hu₁', hu₂', hu₃', hu₄'⟩, hv₁', hv₂', hv₃', hv₄'⟩
    obtain ⟨hu₁, hv₁, hw₁⟩ := (integerAxisPlacement n p.1.re p.2.re).mp
      ⟨t.re, hx₁, hx₂, hu₁', hu₂', hv₁', hv₂'⟩
    obtain ⟨hu₂, hv₂, hw₂⟩ := (integerAxisPlacement n p.1.im p.2.im).mp
      ⟨t.im, hy₁, hy₂, hu₃', hu₄', hv₃', hv₄'⟩
    exact ⟨⟨hu₁, hu₂⟩, ⟨hv₁, hv₂⟩, hw₁, hw₂⟩

theorem gaussianCoprime_reanchor (p : GaussianPair) (σ : Equiv.Perm (Fin 3)) :
    IsCoprime (gaussianReanchor p σ).1 (gaussianReanchor p σ).2 ↔ IsCoprime p.1 p.2 := by
  have hforward (q : GaussianPair) (τ : Equiv.Perm (Fin 3)) (h : IsCoprime q.1 q.2) :
      IsCoprime (gaussianReanchor q τ).1 (gaussianReanchor q τ).2 := by
    rw [← isRelPrime_iff_isCoprime] at h ⊢
    intro d hd₁ hd₂
    have hvertices (i : Fin 3) : d ∣ gaussianVertices (gaussianReanchor q τ) i := by
      fin_cases i
      · exact dvd_zero d
      · exact hd₁
      · exact hd₂
    have hd (i : Fin 3) : d ∣ gaussianVertices q i - gaussianVertices q 0 := by
      have h := dvd_sub (hvertices (τ.symm i)) (hvertices (τ.symm 0))
      rwa [gaussianVertices_reanchor, gaussianVertices_reanchor, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, sub_sub_sub_cancel_right] at h
    exact h (by simpa [gaussianVertices] using hd 1) (by simpa [gaussianVertices] using hd 2)
  refine ⟨fun h ↦ ?_, hforward p σ⟩
  simpa only [gaussianReanchor_symm] using hforward _ σ.symm h

/-- Conjugating neither or both difference vectors according to the orientation bit. -/
def gaussianOrient (c : Bool) (z : GaussianInt) : GaussianInt := if c then star z else z

theorem gaussianOrient_sub (c : Bool) (u v : GaussianInt) :
    gaussianOrient c (u - v) = gaussianOrient c u - gaussianOrient c v := by
  cases c <;> simp [gaussianOrient]

theorem gaussianCoprime_orient (c : Bool) (p : GaussianPair) :
    IsCoprime (gaussianOrient c p.1) (gaussianOrient c p.2) ↔ IsCoprime p.1 p.2 := by
  cases c
  · rfl
  · simp only [gaussianOrient, ite_true]
    have h (u v : GaussianInt) (hcp : IsCoprime u v) : IsCoprime (star u) (star v) := by
      obtain ⟨a, b, hab⟩ := hcp
      refine ⟨star a, star b, ?_⟩
      simpa only [star_add, star_mul, star_one, mul_comm] using congrArg star hab
    exact ⟨fun hcp ↦ by simpa only [star_star] using h _ _ hcp, h _ _⟩

theorem gaussianEdgeFits_orient (c : Bool) (r : ℝ) (z : GaussianInt) :
    gaussianEdgeFits r (gaussianOrient c z) ↔ gaussianEdgeFits r z := by
  cases c <;> simp [gaussianOrient, gaussianEdgeFits, star]

theorem gaussianFits_orient (c : Bool) (r : ℝ) (p : GaussianPair) :
    gaussianFits r (gaussianOrient c p.1, gaussianOrient c p.2) ↔ gaussianFits r p := by
  simp only [gaussianFits_iff_three_edges, ← gaussianOrient_sub, gaussianEdgeFits_orient]

/-- The four unit multipliers in the Gaussian integers. -/
def gaussianRotation : Fin 4 → GaussianInt := ![1, ⟨0, 1⟩, -1, ⟨0, -1⟩]

theorem gaussianRotation_isUnit (i : Fin 4) : IsUnit (gaussianRotation i) := by
  apply (Zsqrtd.norm_eq_one_iff' (d := -1) (by decide) _).mp
  fin_cases i <;> decide

theorem gaussianRotation_norm_one (i : Fin 4) : (gaussianRotation i).norm = 1 := by
  fin_cases i <;> decide

theorem gaussianRotation_injective : Function.Injective gaussianRotation := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem gaussianRotation_surj_of_isUnit (z : GaussianInt) (hz : IsUnit z) :
    ∃ i, gaussianRotation i = z := by
  have hnorm := (Zsqrtd.norm_eq_one_iff' (d := -1) (by decide) z).mpr hz
  rw [Zsqrtd.norm_def] at hnorm
  have hr : -1 ≤ z.re ∧ z.re ≤ 1 := by
    constructor <;> by_contra! h <;> nlinarith [sq_nonneg z.im]
  have hi : -1 ≤ z.im ∧ z.im ≤ 1 := by
    constructor <;> by_contra! h <;> nlinarith [sq_nonneg z.re]
  have hr' : z.re = -1 ∨ z.re = 0 ∨ z.re = 1 := by omega
  have hi' : z.im = -1 ∨ z.im = 0 ∨ z.im = 1 := by omega
  rcases hr' with hr' | hr' | hr' <;> rcases hi' with hi' | hi' | hi' <;>
    simp [hr', hi'] at hnorm
  · exact ⟨2, Zsqrtd.ext (by simpa [gaussianRotation] using hr'.symm)
      (by simpa [gaussianRotation] using hi'.symm)⟩
  · exact ⟨3, Zsqrtd.ext (by simpa [gaussianRotation] using hr'.symm)
      (by simpa [gaussianRotation] using hi'.symm)⟩
  · exact ⟨1, Zsqrtd.ext (by simpa [gaussianRotation] using hr'.symm)
      (by simpa [gaussianRotation] using hi'.symm)⟩
  · exact ⟨0, Zsqrtd.ext (by simpa [gaussianRotation] using hr'.symm)
      (by simpa [gaussianRotation] using hi'.symm)⟩

theorem gaussianEdgeFits_rotation (i : Fin 4) (r : ℝ) (z : GaussianInt) :
    gaussianEdgeFits r (gaussianRotation i * z) ↔ gaussianEdgeFits r z := by
  fin_cases i <;> simp [gaussianRotation, gaussianEdgeFits, and_comm]

theorem gaussianFits_rotation (i : Fin 4) (r : ℝ) (p : GaussianPair) :
    gaussianFits r (gaussianRotation i * p.1, gaussianRotation i * p.2) ↔ gaussianFits r p := by
  simp only [gaussianFits_iff_three_edges, ← mul_sub, gaussianEdgeFits_rotation]

theorem gaussianAreaDet_mul (d : GaussianInt) (p : GaussianPair) :
    gaussianAreaDet (d * p.1, d * p.2) = d.norm * gaussianAreaDet p := by
  simp [gaussianAreaDet, Zsqrtd.norm_def]
  ring

theorem gaussianNoncollinear_mul (d : GaussianInt) (hd : d ≠ 0) (p : GaussianPair) :
    gaussianNoncollinear (d * p.1, d * p.2) ↔ gaussianNoncollinear p := by
  have hnorm : d.norm ≠ 0 := mt GaussianInt.norm_eq_zero.mp hd
  simp [gaussianNoncollinear, gaussianAreaDet_mul, hnorm]

theorem gaussianFirst_ne_zero {p : GaussianPair} (hp : gaussianNoncollinear p) : p.1 ≠ 0 := by
  intro h
  exact hp (by simp [gaussianAreaDet, h])

theorem gaussianAreaDet_orient (c : Bool) (p : GaussianPair) :
    gaussianAreaDet (gaussianOrient c p.1, gaussianOrient c p.2) =
      if c then -gaussianAreaDet p else gaussianAreaDet p := by
  cases c
  · rfl
  · simp [gaussianAreaDet, gaussianOrient, star]
    ring

private theorem gaussianAreaDet_vertices_zero (p : GaussianPair) (h : gaussianAreaDet p = 0)
    (i j k : Fin 3) : gaussianAreaDet
      (gaussianVertices p j - gaussianVertices p i, gaussianVertices p k - gaussianVertices p i) = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [gaussianAreaDet, gaussianVertices] at * <;> nlinarith

theorem gaussianNoncollinear_reanchor (p : GaussianPair) (σ : Equiv.Perm (Fin 3)) :
    gaussianNoncollinear (gaussianReanchor p σ) ↔ gaussianNoncollinear p := by
  have hforward (q : GaussianPair) (τ : Equiv.Perm (Fin 3)) (h : gaussianAreaDet q = 0) :=
    gaussianAreaDet_vertices_zero q h (τ 0) (τ 1) (τ 2)
  constructor
  · intro h hzero
    exact h (hforward p σ hzero)
  · intro h hzero
    apply h
    have hz : gaussianAreaDet (gaussianReanchor (gaussianReanchor p σ) σ.symm) = 0 :=
      hforward _ σ.symm hzero
    simpa only [gaussianReanchor_symm] using hz

theorem gaussianEdgeFits_cancel_nonunit {d z : GaussianInt} (hd : d ≠ 0) (hu : ¬ IsUnit d)
    {r : ℝ} (h : gaussianEdgeFits r (d * z)) : gaussianEdgeFits r z := by
  have hr : 0 ≤ r := (abs_nonneg _).trans h.1
  by_cases hz : z = 0
  · simp [gaussianEdgeFits, hz, hr]
  have hd₂ : (2 : ℤ) ≤ d.norm := by
    have hpos := GaussianInt.norm_pos.mpr hd
    have hne : d.norm ≠ 1 := mt (Zsqrtd.norm_eq_one_iff' (d := -1) (by decide) d).mp hu
    omega
  have hd₂' : (2 : ℝ) ≤ ‖(d : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, ← GaussianInt.intCast_real_norm]
    exact_mod_cast hd₂
  have hroot : Real.sqrt 2 ≤ ‖(d : ℂ)‖ := by
    rw [Real.sqrt_le_iff]
    exact ⟨norm_nonneg _, hd₂'⟩
  have hbox := (gaussianQuotientPairBounds r hr d hd (z, z) hz (by
    intro i
    fin_cases i
    · exact h.1
    · exact h.2
    · exact h.1
    · exact h.2)).2
  have hend : Real.sqrt 2 * r / ‖(d : ℂ)‖ ≤ r := by
    apply (div_le_iff₀ (norm_pos_iff.mpr (mt GaussianInt.toComplex_eq_zero.mp hd))).mpr
    rw [mul_comm r]
    exact mul_le_mul_of_nonneg_right hroot hr
  exact ⟨(hbox 0).trans hend, (hbox 1).trans hend⟩

theorem gaussianFits_cancel_factor {d : GaussianInt} (hd : d ≠ 0) {p : GaussianPair} {r : ℝ}
    (h : gaussianFits r (d * p.1, d * p.2)) : gaussianFits r p := by
  by_cases hu : IsUnit d
  · obtain ⟨i, rfl⟩ := gaussianRotation_surj_of_isUnit d hu
    exact (gaussianFits_rotation i r p).mp h
  · rw [gaussianFits_iff_three_edges] at h ⊢
    rw [← mul_sub] at h
    exact ⟨gaussianEdgeFits_cancel_nonunit hd hu h.1,
      gaussianEdgeFits_cancel_nonunit hd hu h.2.1, gaussianEdgeFits_cancel_nonunit hd hu h.2.2⟩

theorem exists_gaussianPrimitiveRepresentative (r : ℝ) (p : GaussianPair)
    (hp : gaussianNoncollinear p) (hfit : gaussianFits r p) :
    ∃ (d : GaussianInt) (q : GaussianPair), d ≠ 0 ∧ p = (d * q.1, d * q.2) ∧
      IsCoprime q.1 q.2 ∧ gaussianNoncollinear q ∧ gaussianFits r q := by
  let d := EuclideanDomain.gcd p.1 p.2
  obtain ⟨u, hu⟩ := EuclideanDomain.gcd_dvd_left p.1 p.2
  obtain ⟨v, hv⟩ := EuclideanDomain.gcd_dvd_right p.1 p.2
  change p.1 = d * u at hu
  change p.2 = d * v at hv
  have hp' : p = (d * u, d * v) := Prod.ext hu hv
  have hd : d ≠ 0 := fun hd ↦ gaussianFirst_ne_zero hp (by simp [hu, hd])
  refine ⟨d, (u, v), hd, hp', ?_, (gaussianNoncollinear_mul d hd (u, v)).mp (hp' ▸ hp),
    gaussianFits_cancel_factor hd (hp' ▸ hfit)⟩
  refine ⟨EuclideanDomain.gcdA p.1 p.2, EuclideanDomain.gcdB p.1 p.2, ?_⟩
  apply mul_left_cancel₀ hd
  calc
    _ = p.1 * EuclideanDomain.gcdA p.1 p.2 + p.2 * EuclideanDomain.gcdB p.1 p.2 := by
      rw [hu, hv]
      ring
    _ = d := (EuclideanDomain.gcd_eq_gcd_ab _ _).symm
    _ = d * 1 := (mul_one _).symm

#print axioms gaussianFits_iff_all_edges
#print axioms gaussianFits_iff_latticePlacement
#print axioms gaussianCoprime_reanchor
#print axioms gaussianCoprime_orient
#print axioms gaussianRotation_surj_of_isUnit
#print axioms gaussianFits_cancel_factor
#print axioms exists_gaussianPrimitiveRepresentative

end TriangleShapes
