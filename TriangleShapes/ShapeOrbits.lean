module

public import TriangleShapes.GaussianShapeGeometry
import Mathlib.Data.Fintype.Perm

/-!
# Unlabelled Gaussian similarity classes

Euclidean similarities of an anchored triangle are complex scalar multiplication
with optional conjugation, after a vertex permutation and a change of anchor.
Primitivity forces the scalar to be one of the four Gaussian units.
-/

@[expose] public section

namespace TriangleShapes

/-- Unlabelled similarity, allowing a reversal of orientation. -/
def gaussianShapeSimilar (p q : GaussianPair) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (c : Bool) (s : ℂ), s ≠ 0 ∧
    (q.1 : ℂ) = s * (gaussianOrient c (gaussianReanchor p σ).1 : ℂ) ∧
    (q.2 : ℂ) = s * (gaussianOrient c (gaussianReanchor p σ).2 : ℂ)

def gaussianSquaredDistance (p : GaussianPair) (i j : Fin 3) : ℤ :=
  (gaussianVertices p i - gaussianVertices p j).norm

def gaussianScalene (p : GaussianPair) : Prop :=
  gaussianSquaredDistance p 0 1 ≠ gaussianSquaredDistance p 0 2 ∧
    gaussianSquaredDistance p 0 1 ≠ gaussianSquaredDistance p 1 2 ∧
    gaussianSquaredDistance p 0 2 ≠ gaussianSquaredDistance p 1 2

/-- One squared side is bigger than the sum of the other two. -/
def gaussianObtuse (p : GaussianPair) : Prop :=
  ∃ i j k : Fin 3,
    gaussianSquaredDistance p i j + gaussianSquaredDistance p i k < gaussianSquaredDistance p j k

private theorem gaussianNorm_orient (c : Bool) (z : GaussianInt) :
    (gaussianOrient c z).norm = z.norm := by
  cases c
  · rfl
  · simp [gaussianOrient, Zsqrtd.norm_def, star]

theorem gaussianSquaredDistance_comm (p : GaussianPair) (i j : Fin 3) :
    gaussianSquaredDistance p i j = gaussianSquaredDistance p j i := by
  simp [gaussianSquaredDistance, Zsqrtd.norm_def]
  ring

/-- Six choices of vertex permutation, two orientations, and four rotations. -/
abbrev GaussianOrbitIndex := Equiv.Perm (Fin 3) × Bool × Fin 4

def gaussianOrbitRepresentative (p : GaussianPair) (g : GaussianOrbitIndex) : GaussianPair :=
  (gaussianRotation g.2.2 * gaussianOrient g.2.1 (gaussianReanchor p g.1).1,
    gaussianRotation g.2.2 * gaussianOrient g.2.1 (gaussianReanchor p g.1).2)

theorem gaussianOrbitRepresentative_fits (p : GaussianPair) (g : GaussianOrbitIndex) (r : ℝ) :
    gaussianFits r (gaussianOrbitRepresentative p g) ↔ gaussianFits r p := by
  exact (gaussianFits_rotation g.2.2 r _).trans
    ((gaussianFits_orient g.2.1 r _).trans (gaussianFits_reanchor r p g.1))

theorem gaussianOrbitRepresentative_coprime (p : GaussianPair) (g : GaussianOrbitIndex) :
    IsCoprime (gaussianOrbitRepresentative p g).1 (gaussianOrbitRepresentative p g).2 ↔
      IsCoprime p.1 p.2 := by
  exact (isCoprime_mul_unit_left (gaussianRotation_isUnit g.2.2) _ _).trans
    ((gaussianCoprime_orient g.2.1 _).trans (gaussianCoprime_reanchor p g.1))

theorem gaussianOrbitRepresentative_similar (p : GaussianPair) (g : GaussianOrbitIndex) :
    gaussianShapeSimilar p (gaussianOrbitRepresentative p g) := by
  refine ⟨g.1, g.2.1, (gaussianRotation g.2.2 : ℂ), ?_, ?_, ?_⟩
  · exact mt GaussianInt.toComplex_eq_zero.mp (gaussianRotation_isUnit g.2.2).ne_zero
  · exact GaussianInt.toComplex_mul _ _
  · exact GaussianInt.toComplex_mul _ _

/-- An anchored complex multiplier between two primitive Gaussian pairs is a Gaussian unit. -/
theorem exists_gaussianRotation_of_primitive_multiplier (p q : GaussianPair)
    (hp : IsCoprime p.1 p.2) (hq : IsCoprime q.1 q.2) (s : ℂ)
    (h₁ : (q.1 : ℂ) = s * (p.1 : ℂ)) (h₂ : (q.2 : ℂ) = s * (p.2 : ℂ)) :
    ∃ i, q = (gaussianRotation i * p.1, gaussianRotation i * p.2) := by
  obtain ⟨a, b, hab⟩ := hp
  let u := a * q.1 + b * q.2
  have habℂ : (a : ℂ) * (p.1 : ℂ) + (b : ℂ) * (p.2 : ℂ) = 1 := by
    simpa only [GaussianInt.toComplex_add, GaussianInt.toComplex_mul, GaussianInt.toComplex_one]
      using congrArg (fun z : GaussianInt ↦ (z : ℂ)) hab
  have huℂ : (u : ℂ) = s := by
    simp only [u, GaussianInt.toComplex_add, GaussianInt.toComplex_mul, h₁, h₂]
    calc
      _ = s * ((a : ℂ) * (p.1 : ℂ) + (b : ℂ) * (p.2 : ℂ)) := by ring
      _ = s := by rw [habℂ, mul_one]
  have hu₁ : q.1 = u * p.1 := GaussianInt.toComplex_inj.mp (by
    rw [GaussianInt.toComplex_mul, huℂ, ← h₁])
  have hu₂ : q.2 = u * p.2 := GaussianInt.toComplex_inj.mp (by
    rw [GaussianInt.toComplex_mul, huℂ, ← h₂])
  have hunit := hq.isUnit_of_dvd' ⟨p.1, hu₁⟩ ⟨p.2, hu₂⟩
  obtain ⟨i, hi⟩ := gaussianRotation_surj_of_isUnit u hunit
  exact ⟨i, by rw [hi]; exact Prod.ext hu₁ hu₂⟩

theorem gaussianShapeSimilar_iff_orbit (p q : GaussianPair)
    (hp : IsCoprime p.1 p.2) (hq : IsCoprime q.1 q.2) :
    gaussianShapeSimilar p q ↔ ∃ g, gaussianOrbitRepresentative p g = q := by
  constructor
  · rintro ⟨σ, c, s, _, h₁, h₂⟩
    let p' : GaussianPair := (gaussianOrient c (gaussianReanchor p σ).1,
      gaussianOrient c (gaussianReanchor p σ).2)
    have hp' : IsCoprime p'.1 p'.2 :=
      (gaussianCoprime_orient c _).mpr ((gaussianCoprime_reanchor p σ).mpr hp)
    obtain ⟨i, hi⟩ := exists_gaussianRotation_of_primitive_multiplier p' q hp' hq s h₁ h₂
    exact ⟨(σ, c, i), hi.symm⟩
  · rintro ⟨g, rfl⟩
    exact gaussianOrbitRepresentative_similar p g

private theorem gaussianVertices_orbit (p : GaussianPair) (g : GaussianOrbitIndex) (i : Fin 3) :
    gaussianVertices (gaussianOrbitRepresentative p g) i =
      gaussianRotation g.2.2 * gaussianOrient g.2.1
        (gaussianVertices p (g.1 i) - gaussianVertices p (g.1 0)) := by
  fin_cases i <;> simp [gaussianVertices, gaussianOrbitRepresentative, gaussianReanchor, gaussianOrient]

theorem gaussianSquaredDistance_orbit (p : GaussianPair) (g : GaussianOrbitIndex) (i j : Fin 3) :
    gaussianSquaredDistance (gaussianOrbitRepresentative p g) i j =
      gaussianSquaredDistance p (g.1 i) (g.1 j) := by
  unfold gaussianSquaredDistance
  rw [gaussianVertices_orbit, gaussianVertices_orbit, ← mul_sub, ← gaussianOrient_sub,
    sub_sub_sub_cancel_right, Zsqrtd.norm_mul, gaussianRotation_norm_one, one_mul,
    gaussianNorm_orient]

theorem gaussianObtuse_orbit (p : GaussianPair) (g : GaussianOrbitIndex) :
    gaussianObtuse (gaussianOrbitRepresentative p g) ↔ gaussianObtuse p := by
  constructor
  · rintro ⟨i, j, k, h⟩
    exact ⟨g.1 i, g.1 j, g.1 k, by simpa only [gaussianSquaredDistance_orbit] using h⟩
  · rintro ⟨i, j, k, h⟩
    exact ⟨g.1.symm i, g.1.symm j, g.1.symm k, by
      simp only [gaussianSquaredDistance_orbit, Equiv.apply_symm_apply, h]⟩

private theorem gaussianAreaDet_orbit (p : GaussianPair) (g : GaussianOrbitIndex) :
    gaussianAreaDet (gaussianOrbitRepresentative p g) =
      if g.2.1 then -gaussianAreaDet (gaussianReanchor p g.1)
      else gaussianAreaDet (gaussianReanchor p g.1) := by
  let q : GaussianPair := (gaussianOrient g.2.1 (gaussianReanchor p g.1).1,
    gaussianOrient g.2.1 (gaussianReanchor p g.1).2)
  change gaussianAreaDet (gaussianRotation g.2.2 * q.1, gaussianRotation g.2.2 * q.2) = _
  rw [gaussianAreaDet_mul, gaussianRotation_norm_one, one_mul]
  exact gaussianAreaDet_orient g.2.1 (gaussianReanchor p g.1)

theorem gaussianNoncollinear_orbit (p : GaussianPair) (g : GaussianOrbitIndex) :
    gaussianNoncollinear (gaussianOrbitRepresentative p g) ↔ gaussianNoncollinear p := by
  unfold gaussianNoncollinear
  rw [gaussianAreaDet_orbit]
  have h := gaussianNoncollinear_reanchor p g.1
  unfold gaussianNoncollinear at h
  cases g.2.1 <;> simpa using h

private theorem finThreeCases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private theorem gaussianScalene_perm_eq_refl (p : GaussianPair) (hp : gaussianScalene p)
    (σ : Equiv.Perm (Fin 3))
    (h : ∀ i j, gaussianSquaredDistance p (σ i) (σ j) = gaussianSquaredDistance p i j) :
    σ = Equiv.refl (Fin 3) := by
  obtain ⟨hd₁, hd₂, hd₃⟩ := hp
  have hn₁ : σ 0 ≠ σ 1 := fun h ↦ (by decide : (0 : Fin 3) ≠ 1) (σ.injective h)
  have hn₂ : σ 0 ≠ σ 2 := fun h ↦ (by decide : (0 : Fin 3) ≠ 2) (σ.injective h)
  have hn₃ : σ 1 ≠ σ 2 := fun h ↦ (by decide : (1 : Fin 3) ≠ 2) (σ.injective h)
  have hw₁ := gaussianSquaredDistance_comm p 1 0
  have hw₂ := gaussianSquaredDistance_comm p 2 0
  have hw₃ := gaussianSquaredDistance_comm p 2 1
  have h₁ := h 0 1
  have h₂ := h 0 2
  have hfix : σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2 := by
    rcases finThreeCases (σ 0) with a | a | a <;>
      rcases finThreeCases (σ 1) with b | b | b <;>
      rcases finThreeCases (σ 2) with c | c | c <;>
      simp_all
  apply Equiv.ext
  intro i
  fin_cases i
  · exact hfix.1
  · exact hfix.2.1
  · exact hfix.2.2

theorem gaussianOrbitRepresentative_injective (p : GaussianPair)
    (hnc : gaussianNoncollinear p) (hs : gaussianScalene p) :
    Function.Injective (gaussianOrbitRepresentative p) := by
  rintro ⟨σ, c, i⟩ ⟨τ, e, j⟩ heq
  have hdist (a b : Fin 3) :
      gaussianSquaredDistance p (σ a) (σ b) = gaussianSquaredDistance p (τ a) (τ b) := by
    calc
      _ = gaussianSquaredDistance (gaussianOrbitRepresentative p (σ, c, i)) a b :=
        (gaussianSquaredDistance_orbit p (σ, c, i) a b).symm
      _ = gaussianSquaredDistance (gaussianOrbitRepresentative p (τ, e, j)) a b := by rw [heq]
      _ = _ := gaussianSquaredDistance_orbit p (τ, e, j) a b
  have hdτ (a b : Fin 3) :
      gaussianSquaredDistance p ((σ.symm.trans τ) a) ((σ.symm.trans τ) b) =
        gaussianSquaredDistance p a b := by
    simpa only [Equiv.trans_apply, Equiv.apply_symm_apply] using (hdist (σ.symm a) (σ.symm b)).symm
  have hστ := gaussianScalene_perm_eq_refl p hs (σ.symm.trans τ) hdτ
  have hperm : σ = τ := by
    apply Equiv.ext
    intro a
    simpa only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.refl_apply] using
      (Equiv.congr_fun hστ (σ a)).symm
  subst τ
  have harea : gaussianAreaDet (gaussianReanchor p σ) ≠ 0 :=
    (gaussianNoncollinear_reanchor p σ).mpr hnc
  have horient := congrArg gaussianAreaDet heq
  rw [gaussianAreaDet_orbit, gaussianAreaDet_orbit] at horient
  have hc : c = e := by
    cases c <;> cases e <;> first | rfl | (simp at horient; omega)
  subst e
  have hq : (gaussianReanchor p σ).1 ≠ 0 :=
    gaussianFirst_ne_zero ((gaussianNoncollinear_reanchor p σ).mpr hnc)
  have hfirst : gaussianOrient c (gaussianReanchor p σ).1 ≠ 0 := by
    cases c <;> simpa [gaussianOrient] using hq
  have hrot : gaussianRotation i = gaussianRotation j :=
    mul_right_cancel₀ hfirst (congrArg Prod.fst heq)
  rw [gaussianRotation_injective hrot]

def gaussianPrimitiveWindowFibre (r : ℝ) (p : GaussianPair) :=
  {q : GaussianPair // IsCoprime q.1 q.2 ∧ gaussianNoncollinear q ∧
    gaussianFits r q ∧ gaussianShapeSimilar p q}

private def gaussianOrbitToFibre (r : ℝ) (p : GaussianPair) (hcp : IsCoprime p.1 p.2)
    (hnc : gaussianNoncollinear p) (hf : gaussianFits r p) :
    GaussianOrbitIndex → gaussianPrimitiveWindowFibre r p := fun g ↦
  ⟨gaussianOrbitRepresentative p g, (gaussianOrbitRepresentative_coprime p g).mpr hcp,
    (gaussianNoncollinear_orbit p g).mpr hnc, (gaussianOrbitRepresentative_fits p g r).mpr hf,
    gaussianOrbitRepresentative_similar p g⟩

private theorem gaussianOrbitToFibre_surjective (r : ℝ) (p : GaussianPair) (hcp : IsCoprime p.1 p.2)
    (hnc : gaussianNoncollinear p) (hf : gaussianFits r p) :
    Function.Surjective (gaussianOrbitToFibre r p hcp hnc hf) := by
  intro q
  obtain ⟨g, hg⟩ := (gaussianShapeSimilar_iff_orbit p q.1 hcp q.2.1).mp q.2.2.2.2
  exact ⟨g, Subtype.ext hg⟩

private theorem gaussianOrbitIndex_card : Nat.card GaussianOrbitIndex = 48 := by
  norm_num [GaussianOrbitIndex, Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial]

/-- Each represented shape has at most 48 primitive anchored copies in the square. -/
theorem gaussianPrimitiveWindowFibre_card_le (r : ℝ) (p : GaussianPair) (hcp : IsCoprime p.1 p.2)
    (hnc : gaussianNoncollinear p) (hf : gaussianFits r p) :
    Nat.card (gaussianPrimitiveWindowFibre r p) ≤ 48 := by
  rw [← gaussianOrbitIndex_card]
  exact Nat.card_le_card_of_surjective _ (gaussianOrbitToFibre_surjective r p hcp hnc hf)

/-- Each scalene shape has exactly 48 primitive anchored copies in the square. -/
theorem gaussianPrimitiveWindowFibre_card (r : ℝ) (p : GaussianPair) (hcp : IsCoprime p.1 p.2)
    (hnc : gaussianNoncollinear p) (hf : gaussianFits r p) (hs : gaussianScalene p) :
    Nat.card (gaussianPrimitiveWindowFibre r p) = 48 := by
  let f := gaussianOrbitToFibre r p hcp hnc hf
  have hinj : Function.Injective f := fun _ _ h ↦
    gaussianOrbitRepresentative_injective p hnc hs (congrArg Subtype.val h)
  exact (Nat.card_congr (Equiv.ofBijective f
    ⟨hinj, gaussianOrbitToFibre_surjective r p hcp hnc hf⟩)).symm.trans gaussianOrbitIndex_card

#print axioms exists_gaussianRotation_of_primitive_multiplier
#print axioms gaussianShapeSimilar_iff_orbit
#print axioms gaussianOrbitRepresentative_injective
#print axioms gaussianPrimitiveWindowFibre_card_le
#print axioms gaussianPrimitiveWindowFibre_card

end TriangleShapes
