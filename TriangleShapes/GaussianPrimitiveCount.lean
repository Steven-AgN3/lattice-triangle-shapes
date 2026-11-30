module

public import TriangleShapes.GaussianDensity
public import TriangleShapes.GaussianLattice
public import TriangleShapes.GaussianQuotientBounds

/-!
# Primitive Gaussian pairs in a Jordan region

The count is indexed by ordered Gaussian pairs. The region is contained in the
normalized square window and excludes a zero first difference. The finite
divisor identity, the fixed-divisor Riemann sum, and the summable uniform
majorant give the asymptotic for this actual count.
-/

public section

open Filter MeasureTheory Set UniqueFactorizationMonoid
open scoped Classical Pointwise Topology

namespace TriangleShapes

noncomputable section

private abbrev GaussianPair := GaussianInt × GaussianInt
private abbrev NonzeroAssociate := {d : Associates GaussianInt // d ≠ 0}

private def scaledCoordinates (n : ℕ) (p : GaussianPair) : DifferenceCoordinates :=
  (n : ℝ)⁻¹ • gaussianPairCoordinates p

private def regionWeight (s : Set DifferenceCoordinates) (F : DifferenceCoordinates → ℝ)
    (n : ℕ) (p : GaussianPair) : ℝ :=
  s.indicator F (scaledCoordinates n p)

private def mulPair (d : GaussianInt) (p : GaussianPair) : GaussianPair :=
  (d * p.1, d * p.2)

private theorem mulPair_injective {d : GaussianInt} (hd : d ≠ 0) :
    Function.Injective (mulPair d) := by
  intro p q h
  exact Prod.ext (mul_left_cancel₀ hd (congrArg Prod.fst h))
    (mul_left_cancel₀ hd (congrArg Prod.snd h))

private theorem scaledCoordinates_injective {n : ℕ} (hn : n ≠ 0) :
    Function.Injective (scaledCoordinates n) :=
  (smul_right_injective _ (inv_ne_zero (Nat.cast_ne_zero.mpr hn : (n : ℝ) ≠ 0))).comp
    gaussianPairCoordinates_injective

private theorem cast_gaussianPairIntCoordinates (p : GaussianPair) (i : Fin 4) :
    (gaussianPairIntCoordinates p i : ℝ) = gaussianPairCoordinates p i := by
  fin_cases i <;> rfl

private theorem first_ne_zero_of_scaled_mem {s : Set DifferenceCoordinates}
    (hfirst : ∀ x ∈ s, x 0 ≠ 0 ∨ x 1 ≠ 0) {n : ℕ} {p : GaussianPair}
    (hp : scaledCoordinates n p ∈ s) : p.1 ≠ 0 := by
  intro hz
  rcases hfirst _ hp with h | h <;>
    exact h (by simp [scaledCoordinates, gaussianPairCoordinates, hz, Pi.smul_apply])

private theorem coordinate_bound_of_scaled_mem {s : Set DifferenceCoordinates}
    (hs : s ⊆ triangleWindow) {n : ℕ} (hn : n ≠ 0) {p : GaussianPair}
    (hp : scaledCoordinates n p ∈ s) (i : Fin 4) :
    |(gaussianPairIntCoordinates p i : ℝ)| ≤ n := by
  have h : (n : ℝ) • scaledCoordinates n p ∈ (n : ℝ) • triangleWindow :=
    Set.smul_mem_smul_set (hs hp)
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp only [scaledCoordinates, smul_smul, mul_inv_cancel₀ hn', one_smul,
    scaled_triangleWindow (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))] at h
  rw [cast_gaussianPairIntCoordinates]
  exact (mem_spanWindow.mp h).1 i

private theorem finite_region_pairs {s : Set DifferenceCoordinates} (hs : s ⊆ triangleWindow)
    {n : ℕ} (hn : n ≠ 0) : {p : GaussianPair | scaledCoordinates n p ∈ s}.Finite := by
  let interval := Finset.Icc (-(n : ℤ)) (n : ℤ)
  let embed (p : {p : GaussianPair | scaledCoordinates n p ∈ s}) (i : Fin 4) : ↥interval :=
    ⟨gaussianPairIntCoordinates p.1 i, by
      have hi := abs_le.mp (coordinate_bound_of_scaled_mem hs hn p.property i)
      apply Finset.mem_Icc.mpr
      exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩⟩
  have hinj : Function.Injective embed := by
    intro p q h
    apply Subtype.ext
    apply gaussianPairIntCoordinates_injective
    exact funext fun i ↦ congrArg Subtype.val (congrFun h i)
  let : Finite {p : GaussianPair | scaledCoordinates n p ∈ s} := Finite.of_injective embed hinj
  exact Set.toFinite _

/-- The sum of the weights at normalized ordered primitive Gaussian pairs in a region. -/
def gaussianPrimitiveWeightedCount (s : Set DifferenceCoordinates) (F : DifferenceCoordinates → ℝ)
    (n : ℕ) : ℝ :=
  ∑' p : GaussianInt × GaussianInt,
    if IsCoprime p.1 p.2 then regionWeight s F n p else 0

/-- The number of ordered primitive Gaussian pairs whose normalized coordinates lie in `s`. -/
def gaussianPrimitiveCount (s : Set DifferenceCoordinates) (n : ℕ) : ℝ :=
  gaussianPrimitiveWeightedCount s (fun _ ↦ 1) n

theorem gaussianPrimitiveCount_eq_natCard (s : Set DifferenceCoordinates)
    (hs : s ⊆ triangleWindow) (n : ℕ) (hn : n ≠ 0) :
    gaussianPrimitiveCount s n =
      Nat.card {p : GaussianInt × GaussianInt //
        (n : ℝ)⁻¹ • gaussianPairCoordinates p ∈ s ∧ IsCoprime p.1 p.2} := by
  let t : Set GaussianPair := {p | scaledCoordinates n p ∈ s ∧ IsCoprime p.1 p.2}
  have ht : t.Finite := (finite_region_pairs hs hn).subset fun _ h ↦ h.1
  let : Fintype t := ht.fintype
  have hsum : (∑' p : t, (1 : ℝ)) = (Nat.card t : ℝ) := by
    rw [tsum_fintype, Nat.card_eq_fintype_card]
    simp
  change gaussianPrimitiveCount s n = (Nat.card t : ℝ)
  rw [gaussianPrimitiveCount, gaussianPrimitiveWeightedCount, ← hsum,
    tsum_subtype t (fun _ ↦ (1 : ℝ))]
  apply tsum_congr
  intro p
  by_cases hmem : scaledCoordinates n p ∈ s <;> by_cases hcoprime : IsCoprime p.1 p.2 <;>
    simp [t, regionWeight, hmem, hcoprime]

private def divisorAverage (s : Set DifferenceCoordinates) (F : DifferenceCoordinates → ℝ)
    (n : ℕ) (d : GaussianInt) : ℝ :=
  (∑' q : GaussianPair, regionWeight s F n (mulPair d q)) / (n : ℝ) ^ 4

private theorem divisorAverage_tendsto (d : GaussianInt) (hd : d ≠ 0)
    (s : Set DifferenceCoordinates) (hs : s ⊆ triangleWindow) (hsm : MeasurableSet s)
    (hfrontier : volume (frontier s) = 0) (F : DifferenceCoordinates → ℝ) (hF : Continuous F) :
    Tendsto (fun n : ℕ ↦ divisorAverage s F n d) atTop
      (𝓝 (gaussianSieveWeight d * ∫ x in s, F x)) := by
  rw [gaussianSieveWeight_eq_inv_norm_sq]
  have hlim := gaussian_divisor_grid_tendsto d hd s ((spanWindow_isBounded 1).subset hs)
    hsm hfrontier F hF
  apply Tendsto.congr' _ hlim
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
  let quotientRegion : Set GaussianPair := {q | scaledCoordinates n (mulPair d q) ∈ s}
  let scaledGridRegion := s ∩ (n : ℝ)⁻¹ • gaussianScaledGrid d.re d.im
  let toGrid (q : quotientRegion) : scaledGridRegion :=
    ⟨scaledCoordinates n (mulPair d q.1), q.property, by
      apply Set.smul_mem_smul_set
      apply (gaussianPairCoordinates_mem_gaussianScaledGrid_iff d (mulPair d q.1)).mpr
      exact ⟨dvd_mul_right .., dvd_mul_right ..⟩⟩
  have htoGrid : Function.Bijective toGrid := by
    refine ⟨?_, ?_⟩
    · intro p q h
      exact Subtype.ext ((mulPair_injective hd) ((scaledCoordinates_injective hn)
          (congrArg Subtype.val h)))
    · rintro ⟨x, hx, hgrid⟩
      obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hgrid
      rw [gaussianScaledGrid] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      obtain ⟨q, rfl⟩ := exists_gaussianPairCoordinates hz
      have hq : scaledCoordinates n (mulPair d q) ∈ s := by
        simpa only [scaledCoordinates, mulPair, gaussianPairCoordinates_mul] using hx
      refine ⟨⟨q, hq⟩, Subtype.ext ?_⟩
      change (n : ℝ)⁻¹ • gaussianPairCoordinates (mulPair d q) =
        (n : ℝ)⁻¹ • gaussianPairMul d.re d.im (gaussianPairCoordinates q)
      simp only [mulPair, gaussianPairCoordinates_mul]
  let e := Equiv.ofBijective toGrid htoGrid
  apply congrArg (fun x : ℝ ↦ x / (n : ℝ) ^ 4)
  calc
    ∑' p : scaledGridRegion, F p = ∑' q : quotientRegion, F (scaledCoordinates n (mulPair d q)) :=
      (e.tsum_eq (fun p ↦ F p)).symm
    _ = ∑' q : GaussianPair, regionWeight s F n (mulPair d q) := by
      rw [tsum_subtype quotientRegion (fun q ↦ F (scaledCoordinates n (mulPair d q)))]
      apply tsum_congr
      intro q
      by_cases hq : scaledCoordinates n (mulPair d q) ∈ s <;> simp [quotientRegion, regionWeight, hq]

private theorem abs_divisorAverage_le (d : GaussianInt) (hd : d ≠ 0) {n : ℕ} (hn : n ≠ 0)
    (s : Set DifferenceCoordinates) (hs : s ⊆ triangleWindow)
    (hfirst : ∀ x ∈ s, x 0 ≠ 0 ∨ x 1 ≠ 0) (F : DifferenceCoordinates → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hF : ∀ x ∈ s, |F x| ≤ M) :
    |divisorAverage s F n d| ≤ 324 * M * gaussianSieveWeight d := by
  have hmem (q : GaussianPair) (hq : regionWeight s F n (mulPair d q) ≠ 0) :
      scaledCoordinates n (mulPair d q) ∈ s := by
    by_contra h
    simp [regionWeight, h] at hq
  apply abs_normalized_gaussian_quotient_tsum_le id Function.injective_id n hn d hd _ M hM
  · intro q
    by_cases hq : scaledCoordinates n (mulPair d q) ∈ s
    · simpa [regionWeight, hq] using hF _ hq
    · simp [regionWeight, hq, hM]
  · intro q hq hz
    have hnonzero := first_ne_zero_of_scaled_mem hfirst (hmem q hq)
    change q.1 = 0 at hz
    exact hnonzero (by simp [mulPair, hz])
  · intro q hq i
    exact coordinate_bound_of_scaled_mem hs hn (hmem q hq) i

private theorem divisorQuotientSum_eq (W : GaussianPair → ℝ) (d : GaussianInt) (hd : d ≠ 0) :
    (∑' q : GaussianPair, W (mulPair d q)) =
      ∑' p : GaussianPair, if d ∣ p.1 ∧ d ∣ p.2 then W p else 0 := by
  let G (p : GaussianPair) := if d ∣ p.1 ∧ d ∣ p.2 then W p else 0
  have hsupport : Function.support G ⊆ Set.range (mulPair d) := by
    intro p hp
    by_cases h : d ∣ p.1 ∧ d ∣ p.2
    · obtain ⟨q₁, h₁⟩ := h.1
      obtain ⟨q₂, h₂⟩ := h.2
      exact ⟨(q₁, q₂), Prod.ext h₁.symm h₂.symm⟩
    · simp [Function.mem_support, G, h] at hp
  calc
    _ = ∑' q : GaussianPair, G (mulPair d q) := by
      apply tsum_congr
      intro q
      simp [G, mulPair]
    _ = _ := (mulPair_injective hd).tsum_eq hsupport

private theorem gaussianPrimitiveWeightedCount_sieve (s : Set DifferenceCoordinates)
    (hs : s ⊆ triangleWindow) (hfirst : ∀ x ∈ s, x 0 ≠ 0 ∨ x 1 ≠ 0)
    (F : DifferenceCoordinates → ℝ) {n : ℕ} (hn : n ≠ 0) :
    gaussianPrimitiveWeightedCount s F n / (n : ℝ) ^ 4 =
      ∑' d : NonzeroAssociate, (moebius (d : Associates GaussianInt) : ℝ) *
        divisorAverage s F n (gaussianAssociateRepresentative d) := by
  let points := (finite_region_pairs hs hn).toFinset
  have hpoints (p : GaussianPair) : p ∈ points ↔ scaledCoordinates n p ∈ s := Set.Finite.mem_toFinset _
  have hzero (p : GaussianPair) (hp : p ∉ points) : regionWeight s F n p = 0 := by
    have hmem : scaledCoordinates n p ∉ s := fun h ↦ hp ((hpoints p).mpr h)
    simp [regionWeight, hmem]
  have hfirstPair (p : GaussianPair) (hp : p ∈ points) : p.1 ≠ 0 :=
    first_ne_zero_of_scaled_mem hfirst ((hpoints p).mp hp)
  let D (d : Associates GaussianInt) :=
    (moebius d : ℝ) * ∑ p ∈ points with d ∣ Associates.mk p.1 ∧ d ∣ Associates.mk p.2,
      regionWeight s F n p
  have hDzero (d : Associates GaussianInt) (hd : d ∉ gaussianDivisorSupport points) : D d = 0 := by
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    exact (hd (mem_gaussianDivisorSupport.mpr
      ⟨p, hp'.1, (mem_gaussianCommonDivisors (hfirstPair p hp'.1)).mpr hp'.2⟩)).elim
  have hDsupport : Function.support D ⊆ Set.range (Subtype.val : NonzeroAssociate → _) := by
    intro d hd
    have hdm : d ∈ gaussianDivisorSupport points := by
      by_contra h
      exact hd (hDzero d h)
    exact ⟨⟨d, gaussianDivisorSupport_ne_zero hdm⟩, rfl⟩
  have hcount : gaussianPrimitiveWeightedCount s F n = ∑' d : NonzeroAssociate, D d := by
    rw [gaussianPrimitiveWeightedCount, tsum_eq_sum (s := points) (fun p hp ↦ by simp [hzero p hp]),
      sum_gaussian_coprime_eq_sum_moebius points (regionWeight s F n)
        (fun p hp hz ↦ (hfirstPair p hp hz).elim)]
    calc
      _ = ∑' d, D d := (tsum_eq_sum hDzero).symm
      _ = _ := (Subtype.val_injective.tsum_eq hDsupport).symm
  rw [hcount, ← tsum_div_const]
  apply tsum_congr
  intro d
  let q := gaussianAssociateRepresentative d
  have hq : q ≠ 0 := gaussianAssociateRepresentative_ne_zero d.property
  have hdvd (u : GaussianInt) : (d : Associates GaussianInt) ∣ Associates.mk u ↔ q ∣ u := by
    rw [← mk_gaussianAssociateRepresentative d, Associates.mk_dvd_mk]
  have hinner : (∑ p ∈ points with (d : Associates GaussianInt) ∣ Associates.mk p.1 ∧
      (d : Associates GaussianInt) ∣ Associates.mk p.2, regionWeight s F n p) =
      ∑' x : GaussianPair, regionWeight s F n (mulPair q x) := by
    rw [divisorQuotientSum_eq _ q hq, tsum_eq_sum (s := points) (fun p hp ↦ by simp [hzero p hp]),
      Finset.sum_filter]
    exact Finset.sum_congr rfl (fun p _ ↦ by simp only [hdvd])
  simp only [D, divisorAverage, hinner, mul_div_assoc, q]

/-- Weighted primitive Gaussian points in a bounded Jordan region in the square window. -/
theorem gaussian_primitive_weighted_count_tendsto (s : Set DifferenceCoordinates)
    (hs : s ⊆ triangleWindow) (hfirst : ∀ x ∈ s, x 0 ≠ 0 ∨ x 1 ≠ 0)
    (hsm : MeasurableSet s) (hfrontier : volume (frontier s) = 0)
    (F : DifferenceCoordinates → ℝ) (hF : Continuous F) (M : ℝ)
    (hM : 0 ≤ M) (hBound : ∀ x ∈ s, |F x| ≤ M) :
    Tendsto (fun n : ℕ ↦ gaussianPrimitiveWeightedCount s F n / (n : ℝ) ^ 4) atTop
      (𝓝 (gaussianPrimitiveDensity * ∫ x in s, F x)) := by
  let representative (d : NonzeroAssociate) := gaussianAssociateRepresentative d
  let coefficient (d : NonzeroAssociate) : ℝ := moebius (d : Associates GaussianInt)
  have hcoefficient (d : NonzeroAssociate) : |coefficient d| ≤ 1 := by
    change |(moebius (d : Associates GaussianInt) : ℝ)| ≤ 1
    exact_mod_cast abs_gaussianMoebius_le_one (d : Associates GaussianInt)
  have hlimit := tendsto_gaussianSieveSum representative
    (gaussianAssociateRepresentative_injective.comp Subtype.val_injective) coefficient hcoefficient
    (fun n d ↦ divisorAverage s F n (representative d)) (∫ x in s, F x) (324 * M)
    (fun d ↦ divisorAverage_tendsto (representative d)
      (gaussianAssociateRepresentative_ne_zero d.property) s hs hsm hfrontier F hF)
    (by
      filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn d
      exact abs_divisorAverage_le (representative d)
        (gaussianAssociateRepresentative_ne_zero d.property) hn s hs hfirst F M hM hBound)
  change Tendsto _ atTop (𝓝 (gaussianPrimitiveDensity * ∫ x in s, F x)) at hlimit
  apply Tendsto.congr' _ hlimit
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
  exact (gaussianPrimitiveWeightedCount_sieve s hs hfirst F hn).symm

/-- The count of primitive pairs in a region, divided by the fourth power of the scale,
tends to the density times the four-dimensional volume of the region. -/
theorem gaussian_primitive_count_tendsto (s : Set DifferenceCoordinates)
    (hs : s ⊆ triangleWindow) (hfirst : ∀ x ∈ s, x 0 ≠ 0 ∨ x 1 ≠ 0)
    (hsm : MeasurableSet s) (hfrontier : volume (frontier s) = 0) :
    Tendsto (fun n : ℕ ↦ gaussianPrimitiveCount s n / (n : ℝ) ^ 4) atTop
      (𝓝 (gaussianPrimitiveDensity * volume.real s)) := by
  simpa only [gaussianPrimitiveCount, setIntegral_const, smul_eq_mul, mul_one] using
    gaussian_primitive_weighted_count_tendsto s hs hfirst hsm hfrontier (fun _ ↦ 1)
      continuous_const 1 zero_le_one (fun _ _ ↦ by simp)

#print axioms gaussianPrimitiveCount_eq_natCard
#print axioms gaussian_primitive_weighted_count_tendsto
#print axioms gaussian_primitive_count_tendsto

end

end TriangleShapes
