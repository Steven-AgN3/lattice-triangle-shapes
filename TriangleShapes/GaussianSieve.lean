module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.UniqueFactorizationDomain.Moebius
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The finite Gaussian Möbius sieve

Divisors are indexed modulo units. Squarefree divisors are products of subsets
of the distinct prime factors. Summing the Möbius function over those subsets
gives the coprimality indicator, which can be summed against an arbitrary weight.
-/

public section

namespace TriangleShapes

open UniqueFactorizationMonoid
open scoped Classical

section UniqueUnits

variable {M : Type*} [CommMonoidWithZero M] [UniqueFactorizationMonoid M] [Nontrivial M]
  [Subsingleton Mˣ]

private noncomputable def associateDivisors (a : M) : Finset M :=
  ((normalizedFactors a).powerset.toFinset).image Multiset.prod

omit [UniqueFactorizationMonoid M] [Nontrivial M] [Subsingleton Mˣ] in
private theorem ne_zero_of_dvd_ne_zero {a d : M} (ha : a ≠ 0) (hd : d ∣ a) : d ≠ 0 := by
  rintro rfl
  exact ha (zero_dvd_iff.mp hd)

omit [Nontrivial M] in
private theorem mem_associateDivisors {a d : M} (ha : a ≠ 0) :
    d ∈ associateDivisors a ↔ d ∣ a := by
  simp only [associateDivisors, Finset.mem_image, Multiset.mem_toFinset, Multiset.mem_powerset]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [← associated_iff_eq.mp (prod_normalizedFactors ha)]
    exact Multiset.prod_dvd_prod_of_le hs
  · intro hd
    have hd0 := ne_zero_of_dvd_ne_zero ha hd
    exact ⟨normalizedFactors d, (dvd_iff_normalizedFactors_le_normalizedFactors hd0 ha).mp hd,
      associated_iff_eq.mp (prod_normalizedFactors hd0)⟩

private theorem prod_finset_primeFactors {a : M} {s : Finset M}
    (hs : s ⊆ (normalizedFactors a).toFinset) :
    normalizedFactors s.val.prod = s.val ∧ s.val.prod ≠ 0 :=
  ⟨normalizedFactors_prod_of_prime fun p hp ↦
    prime_of_normalized_factor p (Multiset.mem_toFinset.mp (hs hp)),
    Multiset.prod_ne_zero fun h ↦
      zero_notMem_normalizedFactors a (Multiset.mem_toFinset.mp (hs h))⟩

private theorem sum_moebius_associateDivisors {a : M} (ha : a ≠ 0) :
    ∑ d ∈ associateDivisors a, moebius d = if a = 1 then 1 else 0 := by
  let primes := (normalizedFactors a).toFinset
  let squarefreeDivisors := primes.powerset.image (fun s ↦ s.val.prod)
  have hsubset : squarefreeDivisors ⊆ associateDivisors a := by
    intro d hd
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hd
    apply (mem_associateDivisors ha).mpr
    rw [← associated_iff_eq.mp (prod_normalizedFactors ha)]
    apply Multiset.prod_dvd_prod_of_le
    exact Finset.val_le_iff_val_subset.mpr fun p hp ↦
      Multiset.mem_toFinset.mp (Finset.mem_powerset.mp hs hp)
  have hnonzero : ∀ d ∈ associateDivisors a, d ∉ squarefreeDivisors → moebius d = 0 := by
    intro d hd hn
    apply moebius_of_not_squarefree
    intro hsq
    have hdiv := (mem_associateDivisors ha).mp hd
    have hd0 := ne_zero_of_dvd_ne_zero ha hdiv
    have hnodup := (squarefree_iff_nodup_normalizedFactors hd0).mp hsq
    have hval : (normalizedFactors d).toFinset.val = normalizedFactors d :=
      (Multiset.dedup_eq_self.mpr hnodup)
    have hle := (dvd_iff_normalizedFactors_le_normalizedFactors hd0 ha).mp hdiv
    apply hn
    exact Finset.mem_image.mpr ⟨(normalizedFactors d).toFinset,
      Finset.mem_powerset.mpr fun p hp ↦
        Multiset.mem_toFinset.mpr (Multiset.mem_of_le hle (Multiset.mem_toFinset.mp hp)),
      by rw [hval, associated_iff_eq.mp (prod_normalizedFactors hd0)]⟩
  have hinj : Set.InjOn (fun s : Finset M ↦ s.val.prod) ↑primes.powerset := by
    intro s hs t ht hst
    change s ∈ primes.powerset at hs
    change t ∈ primes.powerset at ht
    apply Finset.val_injective
    calc
      s.val = normalizedFactors s.val.prod :=
        (prod_finset_primeFactors (Finset.mem_powerset.mp hs)).1.symm
      _ = normalizedFactors t.val.prod := congrArg normalizedFactors hst
      _ = t.val := (prod_finset_primeFactors (Finset.mem_powerset.mp ht)).1
  calc
    ∑ d ∈ associateDivisors a, moebius d = ∑ d ∈ squarefreeDivisors, moebius d :=
      (Finset.sum_subset hsubset hnonzero).symm
    _ = ∑ s ∈ primes.powerset, moebius s.val.prod := Finset.sum_image hinj
    _ = ∑ s ∈ primes.powerset, (∏ _p ∈ s, (-1 : ℤ)) := by
      apply Finset.sum_congr rfl
      intro s hs
      have hfact := prod_finset_primeFactors (Finset.mem_powerset.mp hs)
      have hnodup : (normalizedFactors s.val.prod).Nodup := by
        rw [hfact.1]
        exact s.nodup
      have hsq := (squarefree_iff_nodup_normalizedFactors hfact.2).mpr hnodup
      rw [hsq.moebius_eq, factors_eq_normalizedFactors, hfact.1, Finset.prod_const, Finset.card_def]
    _ = ∏ _p ∈ primes, (1 + (-1 : ℤ)) := (Finset.prod_one_add primes).symm
    _ = if a = 1 then 1 else 0 := by
      have hempty : primes = ∅ ↔ a = 1 := by
        rw [Multiset.toFinset_eq_empty, normalizedFactors_eq_zero_iff ha, isUnit_iff_eq_one]
      by_cases h : a = 1
      · rw [hempty.mpr h, Finset.prod_empty, ite_eq_left h]
      · have hcard : primes.card ≠ 0 := by
          rwa [Finset.card_ne_zero, Finset.nonempty_iff_ne_empty, ne_eq, hempty]
        simp [Finset.prod_const, h, zero_pow hcard]

end UniqueUnits

/-- The finite list of common Gaussian divisors modulo the four units. -/
noncomputable def gaussianCommonDivisors (u v : GaussianInt) : Finset (Associates GaussianInt) :=
  associateDivisors (Associates.mk (EuclideanDomain.gcd u v))

private theorem gaussianGcdAssociates_ne_zero {u v : GaussianInt} (hu : u ≠ 0) :
    Associates.mk (EuclideanDomain.gcd u v) ≠ 0 :=
  Associates.mk_ne_zero.mpr (ne_zero_of_dvd_ne_zero hu (EuclideanDomain.gcd_dvd_left u v))

theorem mem_gaussianCommonDivisors {u v : GaussianInt} (hu : u ≠ 0) {d : Associates GaussianInt} :
    d ∈ gaussianCommonDivisors u v ↔ d ∣ Associates.mk u ∧ d ∣ Associates.mk v := by
  obtain ⟨d, rfl⟩ := Associates.mk_surjective d
  rw [gaussianCommonDivisors, mem_associateDivisors (gaussianGcdAssociates_ne_zero hu)]
  simp only [Associates.mk_dvd_mk]
  exact ⟨fun h ↦ ⟨dvd_trans h (EuclideanDomain.gcd_dvd_left u v),
    dvd_trans h (EuclideanDomain.gcd_dvd_right u v)⟩, fun h ↦ EuclideanDomain.dvd_gcd h.1 h.2⟩

private theorem isUnit_gaussianGcd_iff (u v : GaussianInt) :
    IsUnit (EuclideanDomain.gcd u v) ↔ IsCoprime u v := by
  rw [← isRelPrime_iff_isCoprime]
  exact ⟨fun h _ hu hv ↦ isUnit_of_dvd_unit (EuclideanDomain.dvd_gcd hu hv) h,
    fun h ↦ h (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)⟩

/-- Summing the Möbius function over common Gaussian divisors detects Bézout coprimality. -/
theorem gaussian_coprime_eq_sum_moebius (u v : GaussianInt) (hu : u ≠ 0) :
    ∑ d ∈ gaussianCommonDivisors u v, moebius d = if IsCoprime u v then 1 else 0 := by
  rw [gaussianCommonDivisors, sum_moebius_associateDivisors (gaussianGcdAssociates_ne_zero hu),
    Associates.mk_eq_one, isUnit_gaussianGcd_iff]

/-- Common-divisor support of a finite set of ordered Gaussian pairs. -/
noncomputable def gaussianDivisorSupport (points : Finset (GaussianInt × GaussianInt)) :
    Finset (Associates GaussianInt) :=
  points.biUnion fun p ↦ gaussianCommonDivisors p.1 p.2

theorem mem_gaussianDivisorSupport {points : Finset (GaussianInt × GaussianInt)}
    {d : Associates GaussianInt} : d ∈ gaussianDivisorSupport points ↔
      ∃ p ∈ points, d ∈ gaussianCommonDivisors p.1 p.2 :=
  Finset.mem_biUnion

theorem gaussianDivisorSupport_ne_zero {points : Finset (GaussianInt × GaussianInt)}
    {d : Associates GaussianInt} (hd : d ∈ gaussianDivisorSupport points) : d ≠ 0 := by
  obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hd
  rw [gaussianCommonDivisors, associateDivisors, Finset.mem_image] at hp
  obtain ⟨s, hs, rfl⟩ := hp
  have hle := Multiset.mem_powerset.mp (Multiset.mem_toFinset.mp hs)
  exact Multiset.prod_ne_zero fun hz ↦ zero_notMem_normalizedFactors _ (Multiset.mem_of_le hle hz)

theorem abs_gaussianMoebius_le_one (d : Associates GaussianInt) : |moebius d| ≤ 1 := by
  by_cases hd : Squarefree d
  · rw [hd.moebius_eq, abs_pow]
    simp
  · simp [moebius_of_not_squarefree hd]

/-- A finite weighted sum over coprime pairs written as sums for fixed common divisors. -/
theorem sum_gaussian_coprime_eq_sum_moebius {R : Type*} [Ring R]
    (points : Finset (GaussianInt × GaussianInt)) (f : GaussianInt × GaussianInt → R)
    (hf : ∀ p ∈ points, p.1 = 0 → f p = 0) :
    (∑ p ∈ points, if IsCoprime p.1 p.2 then f p else 0) =
      ∑ d ∈ gaussianDivisorSupport points, (moebius d : R) *
        ∑ p ∈ points with d ∣ Associates.mk p.1 ∧ d ∣ Associates.mk p.2, f p := by
  calc
    _ = ∑ p ∈ points, ((∑ d ∈ gaussianCommonDivisors p.1 p.2, moebius d : ℤ) : R) * f p := by
      apply Finset.sum_congr rfl
      intro p hp
      by_cases h : p.1 = 0
      · simp [hf p hp h]
      · rw [gaussian_coprime_eq_sum_moebius p.1 p.2 h]
        split <;> simp_all
    _ = ∑ p ∈ points, ∑ d ∈ gaussianDivisorSupport points,
        if d ∈ gaussianCommonDivisors p.1 p.2 then (moebius d : R) * f p else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [Int.cast_sum, Finset.sum_mul, ← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ ↦ rfl)
      ext d
      simp only [Finset.mem_filter, gaussianDivisorSupport]
      exact ⟨fun hd ↦ ⟨Finset.mem_biUnion.mpr ⟨p, hp, hd⟩, hd⟩, And.right⟩
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p hp
      by_cases h : p.1 = 0
      · simp [hf p hp h]
      · simp only [mem_gaussianCommonDivisors h]

#print axioms mem_gaussianCommonDivisors
#print axioms gaussian_coprime_eq_sum_moebius
#print axioms mem_gaussianDivisorSupport
#print axioms gaussianDivisorSupport_ne_zero
#print axioms abs_gaussianMoebius_le_one
#print axioms sum_gaussian_coprime_eq_sum_moebius

end TriangleShapes
