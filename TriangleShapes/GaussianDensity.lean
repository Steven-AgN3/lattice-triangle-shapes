module

public import TriangleShapes.GaussianSieve
public import TriangleShapes.SieveLimit
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# The Gaussian primitive-pair density

The coefficient in the weighted Gaussian lattice asymptotic is defined by its
Möbius series over nonzero associate classes. Squarefree classes reindex this
series as an Euler product, whose factors have a summable real logarithm.
-/

public section

namespace TriangleShapes

open UniqueFactorizationMonoid
open scoped Classical

/-- The Möbius series for primitive pairs of Gaussian integers. -/
@[expose]
noncomputable def gaussianPrimitiveDensity : ℝ :=
  ∑' d : {d : Associates GaussianInt // d ≠ 0},
    (moebius (d : Associates GaussianInt) : ℝ) *
      gaussianSieveWeight (gaussianAssociateRepresentative d)

/-- Gaussian prime factors, counted up to the four Gaussian units. -/
abbrev GaussianPrimeClass := {p : Associates GaussianInt // Prime p}

private abbrev NonzeroClass := {d : Associates GaussianInt // d ≠ 0}
private abbrev SquarefreeClass := {d : NonzeroClass // Squarefree (d : Associates GaussianInt)}

private noncomputable def classWeight (d : Associates GaussianInt) : ℝ :=
  gaussianSieveWeight (gaussianAssociateRepresentative d)

private theorem weight_associated {a b : GaussianInt} (h : Associated a b) :
    gaussianSieveWeight a = gaussianSieveWeight b := by
  obtain ⟨u, hu⟩ := h
  rw [← hu, gaussianSieveWeight_eq_inv_norm_sq, gaussianSieveWeight_eq_inv_norm_sq,
    Zsqrtd.norm_mul,
    (Zsqrtd.norm_eq_one_iff' (by norm_num : (-1 : ℤ) ≤ 0) (u : GaussianInt)).mpr u.isUnit,
    mul_one]

private theorem classWeight_eq_of_mk {d : Associates GaussianInt} {a : GaussianInt}
    (h : Associates.mk a = d) : classWeight d = gaussianSieveWeight a :=
  weight_associated (Associates.mk_eq_mk_iff_associated.mp
    ((mk_gaussianAssociateRepresentative d).trans h.symm))

private noncomputable def classWeightHom : Associates GaussianInt →* ℝ where
  toFun := classWeight
  map_one' := by
    rw [classWeight_eq_of_mk Associates.mk_one, gaussianSieveWeight, GaussianInt.toComplex_one]
    simp
  map_mul' a b := by
    rw [classWeight_eq_of_mk (a := gaussianAssociateRepresentative a * gaussianAssociateRepresentative b)
      (by rw [← Associates.mk_mul_mk, mk_gaussianAssociateRepresentative,
        mk_gaussianAssociateRepresentative]), classWeight, classWeight]
    simp only [gaussianSieveWeight, GaussianInt.toComplex_mul, Complex.norm_mul, mul_pow,
      mul_inv_rev, mul_comm]

private noncomputable def primeSetProduct (s : Finset GaussianPrimeClass) : Associates GaussianInt :=
  (s.val.map Subtype.val).prod

private theorem primeSetProduct_ne_zero (s : Finset GaussianPrimeClass) : primeSetProduct s ≠ 0 := by
  apply Multiset.prod_ne_zero
  intro h
  obtain ⟨p, _, hp⟩ := Multiset.mem_map.mp h
  exact p.property.ne_zero hp

private theorem normalizedFactors_primeSetProduct (s : Finset GaussianPrimeClass) :
    normalizedFactors (primeSetProduct s) = s.val.map Subtype.val := by
  apply normalizedFactors_prod_of_prime
  intro p hp
  obtain ⟨q, _, rfl⟩ := Multiset.mem_map.mp hp
  exact q.property

private theorem squarefree_primeSetProduct (s : Finset GaussianPrimeClass) :
    Squarefree (primeSetProduct s) := by
  rw [squarefree_iff_nodup_normalizedFactors (primeSetProduct_ne_zero s),
    normalizedFactors_primeSetProduct]
  exact (Multiset.nodup_map_iff_of_injective Subtype.val_injective).mpr s.nodup

private noncomputable def squarefreeOfPrimeSet (s : Finset GaussianPrimeClass) : SquarefreeClass :=
  ⟨⟨primeSetProduct s, primeSetProduct_ne_zero s⟩, squarefree_primeSetProduct s⟩

private theorem squarefreeOfPrimeSet_bijective : Function.Bijective squarefreeOfPrimeSet := by
  constructor
  · intro s t heq
    have hprod : primeSetProduct s = primeSetProduct t := congrArg (fun a : SquarefreeClass ↦ a.1.1) heq
    apply Finset.val_injective
    apply Multiset.map_injective Subtype.val_injective
    rw [← normalizedFactors_primeSetProduct, ← normalizedFactors_primeSetProduct, hprod]
  · intro a
    let t := (normalizedFactors a.1.1).toFinset
    let s := t.subtype Prime
    have hmap : s.map (Function.Embedding.subtype Prime) = t :=
      Finset.subtype_map_of_mem fun p hp ↦ prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
    have hnodup := (squarefree_iff_nodup_normalizedFactors a.1.2).mp a.2
    have hval : s.val.map Subtype.val = normalizedFactors a.1.1 := by
      change (s.map (Function.Embedding.subtype Prime)).val = normalizedFactors a.1.1
      rw [hmap]
      exact Multiset.dedup_eq_self.mpr hnodup
    refine ⟨s, Subtype.ext (Subtype.ext ?_)⟩
    change primeSetProduct s = a.1.1
    rw [primeSetProduct, hval, associated_iff_eq.mp (prod_normalizedFactors a.1.2)]

private theorem classWeight_nonneg (d : Associates GaussianInt) : 0 ≤ classWeight d := by
  unfold classWeight gaussianSieveWeight
  positivity

private theorem primeClassWeight_summable : Summable (fun p : GaussianPrimeClass ↦ classWeight p) :=
  summable_gaussianSieveWeight.comp_injective
    (gaussianAssociateRepresentative_injective.comp Subtype.val_injective)

private theorem primeClassWeight_lt_one (p : GaussianPrimeClass) : classWeight p < 1 := by
  let a := gaussianAssociateRepresentative p
  have hprime : Prime a := Associates.prime_mk.mp (by
    change Prime (Associates.mk (gaussianAssociateRepresentative p))
    rw [mk_gaussianAssociateRepresentative]
    exact p.property)
  have hpos : 0 < a.norm := GaussianInt.norm_pos.mpr hprime.ne_zero
  have hne : a.norm ≠ 1 := fun h ↦ hprime.not_isUnit
    ((Zsqrtd.norm_eq_one_iff' (by norm_num : (-1 : ℤ) ≤ 0) a).mp h)
  have htwo : (2 : ℤ) ≤ a.norm := by omega
  have htwo' : (2 : ℝ) ≤ (a.norm : ℝ) := by exact_mod_cast htwo
  change gaussianSieveWeight a < 1
  rw [gaussianSieveWeight_eq_inv_norm_sq]
  exact inv_lt_one_of_one_lt₀ (by nlinarith)

private theorem moebiusWeight_primeSetProduct (s : Finset GaussianPrimeClass) :
    (moebius (primeSetProduct s) : ℝ) * classWeight (primeSetProduct s) =
      ∏ p ∈ s, -classWeight p := by
  have hmu : moebius (primeSetProduct s) = (-1 : ℤ) ^ s.card := by
    rw [(squarefree_primeSetProduct s).moebius_eq, factors_eq_normalizedFactors,
      normalizedFactors_primeSetProduct, Multiset.card_map, Finset.card_def]
  have hweight : classWeight (primeSetProduct s) = ∏ p ∈ s, classWeight p :=
    map_prod classWeightHom (fun p : GaussianPrimeClass ↦ (p : Associates GaussianInt)) s
  rw [hmu, Int.cast_pow, Int.cast_neg, Int.cast_one, hweight, ← Finset.prod_const,
    ← Finset.prod_mul_distrib]
  simp only [neg_one_mul]

/-- The Gaussian Möbius density equals the Euler product over prime classes. -/
theorem gaussianPrimitiveDensity_eulerProduct :
    gaussianPrimitiveDensity =
      ∏' p : GaussianPrimeClass, (1 - gaussianSieveWeight (gaussianAssociateRepresentative p)) := by
  let coefficient (d : NonzeroClass) := (moebius (d : Associates GaussianInt) : ℝ) * classWeight d
  have hsupport : Function.support coefficient ⊆ {d | Squarefree (d : Associates GaussianInt)} := by
    intro d hd
    by_contra hn
    apply hd
    simp only [coefficient, moebius_of_not_squarefree hn, Int.cast_zero, zero_mul]
  have hsum : Summable (fun s : Finset GaussianPrimeClass ↦ ∏ p ∈ s, -classWeight p) := by
    apply summable_finsetProd_of_summable_norm
    exact primeClassWeight_summable.congr fun p ↦ by
      rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (classWeight_nonneg p)]
  let e := Equiv.ofBijective squarefreeOfPrimeSet squarefreeOfPrimeSet_bijective
  calc
    gaussianPrimitiveDensity = ∑' d : SquarefreeClass, coefficient d.1 :=
      (tsum_subtype_eq_of_support_subset hsupport).symm
    _ = ∑' s : Finset GaussianPrimeClass, coefficient (squarefreeOfPrimeSet s).1 :=
      (e.tsum_eq (fun d : SquarefreeClass ↦ coefficient d.1)).symm
    _ = ∑' s : Finset GaussianPrimeClass, ∏ p ∈ s, -classWeight p :=
      tsum_congr moebiusWeight_primeSetProduct
    _ = ∏' p : GaussianPrimeClass, (1 - gaussianSieveWeight (gaussianAssociateRepresentative p)) := by
      simpa only [sub_eq_add_neg, classWeight] using (tprod_one_add hsum).symm

/-- The Gaussian primitive-pair density is strictly positive. -/
theorem gaussianPrimitiveDensity_pos : 0 < gaussianPrimitiveDensity := by
  rw [gaussianPrimitiveDensity_eulerProduct]
  change 0 < (∏' p : GaussianPrimeClass, (1 - classWeight p))
  have hlog : Summable (fun p : GaussianPrimeClass ↦ Real.log (1 - classWeight p)) := by
    simpa only [sub_eq_add_neg] using
      (Real.summable_log_one_add_of_summable primeClassWeight_summable.neg)
  rw [← Real.rexp_tsum_eq_tprod (fun p ↦ sub_pos.mpr (primeClassWeight_lt_one p)) hlog]
  exact Real.exp_pos _

#print axioms gaussianPrimitiveDensity_eulerProduct
#print axioms gaussianPrimitiveDensity_pos

end TriangleShapes
