module

public import TriangleShapes.WindowCounting

/-!
# Exact count for the triangle difference window

Translating each integer coordinate by `n` gives two independent copies of a
hexagonal set in the natural-number square `[0, 2n] × [0, 2n]`.
-/

public section

namespace TriangleShapes

open Filter MeasureTheory Set
open scoped Topology Pointwise

private def hexRow (n a : ℕ) : Finset ℕ :=
  Finset.Icc (a - n) (min (2 * n) (a + n))

private def hexLattice (n : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.range (2 * n + 1)).sigma (hexRow n)

private theorem mem_hexLattice {n a b : ℕ} :
    (⟨a, b⟩ : Σ _ : ℕ, ℕ) ∈ hexLattice n ↔
      a ≤ 2 * n ∧ b ≤ 2 * n ∧ a ≤ b + n ∧ b ≤ a + n := by
  simp only [hexLattice, hexRow, Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc,
    Nat.sub_le_iff_le_add, le_min_iff]
  omega

private theorem hexRow_card_first {n a : ℕ} (ha : a ≤ n) :
    (hexRow n a).card = a + n + 1 := by
  rw [hexRow, min_eq_right (by omega), Nat.card_Icc]
  omega

private theorem hexRow_card_second {n k : ℕ} (hk : k < n) :
    (hexRow n (n + 1 + k)).card = 2 * n - k := by
  rw [hexRow, min_eq_left (by omega), Nat.card_Icc]
  omega

private theorem hexLattice_card (n : ℕ) : (hexLattice n).card = 3 * n ^ 2 + 3 * n + 1 := by
  rw [hexLattice, Finset.card_sigma, show 2 * n + 1 = (n + 1) + n by omega,
    Finset.sum_range_add, Finset.sum_range_succ]
  have hfirst : ∀ a ∈ Finset.range n, (hexRow n a).card = a + n + 1 := by
    intro a ha
    exact hexRow_card_first (Nat.le_of_lt (Finset.mem_range.mp ha))
  have hsecond : ∀ k ∈ Finset.range n, (hexRow n (n + 1 + k)).card = 2 * n - k := by
    intro k hk
    exact hexRow_card_second (Finset.mem_range.mp hk)
  rw [Finset.sum_congr rfl hfirst, Finset.sum_congr rfl hsecond, hexRow_card_first le_rfl,
    add_assoc, add_comm (n + n + 1), ← add_assoc, ← Finset.sum_add_distrib]
  have hadd : ∀ k ∈ Finset.range n, k + n + 1 + (2 * n - k) = 3 * n + 1 := by
    intro k hk
    have := Finset.mem_range.mp hk
    omega
  rw [Finset.sum_congr rfl hadd, Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul]
  ring

private theorem mem_hexLattice_iff_abs {n a b : ℕ} :
    (⟨a, b⟩ : Σ _ : ℕ, ℕ) ∈ hexLattice n ↔
      |(a : ℝ) - n| ≤ n ∧ |(b : ℝ) - n| ≤ n ∧
      |((a : ℝ) - n) - ((b : ℝ) - n)| ≤ n := by
  have hcast : ((a : ℝ) ≤ 2 * n ∧ (b : ℝ) ≤ 2 * n ∧
      (a : ℝ) ≤ b + n ∧ (b : ℝ) ≤ a + n) ↔
      a ≤ 2 * n ∧ b ≤ 2 * n ∧ a ≤ b + n ∧ b ≤ a + n := by norm_cast
  rw [mem_hexLattice, ← hcast]
  simp only [abs_le]
  have ha : 0 ≤ (a : ℝ) := Nat.cast_nonneg a
  have hb : 0 ≤ (b : ℝ) := Nat.cast_nonneg b
  constructor
  · rintro ⟨hab, hbb, habn, hban⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by constructor <;> linarith⟩
  · rintro ⟨⟨_, hab⟩, ⟨_, hbb⟩, hdiff, hdiff'⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem exists_shiftedNat {n : ℕ} {r : ℝ} (hz : ∃ z : ℤ, (z : ℝ) = r)
    (hr : |r| ≤ n) : ∃ a : ℕ, (a : ℝ) - n = r := by
  obtain ⟨z, rfl⟩ := hz
  have hnonneg : (0 : ℤ) ≤ z + (n : ℤ) := by
    have hreal : (0 : ℝ) ≤ (z : ℝ) + n := by linarith [(abs_le.mp hr).1]
    exact_mod_cast hreal
  refine ⟨(z + (n : ℤ)).toNat, ?_⟩
  have hcast : ((z + (n : ℤ)).toNat : ℤ) = z + n := Int.toNat_of_nonneg hnonneg
  have hreal : ((z + (n : ℤ)).toNat : ℝ) = (z : ℝ) + n := by exact_mod_cast hcast
  linarith

private def assemble (n : ℕ) (h v : ↥(hexLattice n)) : DifferenceCoordinates :=
  ![(h.1.1 : ℝ) - n, (v.1.1 : ℝ) - n, (h.1.2 : ℝ) - n, (v.1.2 : ℝ) - n]

private def assembleGrid (n : ℕ) (points : ↥(hexLattice n) × ↥(hexLattice n)) :
    ↑(spanWindow (n : ℝ) ∩ integerGrid) := by
  obtain ⟨h, v⟩ := points
  have hh := mem_hexLattice_iff_abs.mp h.2
  have hv := mem_hexLattice_iff_abs.mp v.2
  have hint (x : ℕ) : ∃ z : ℤ, (z : ℝ) = (x : ℝ) - n := ⟨(x : ℤ) - n, by push_cast; rfl⟩
  refine ⟨assemble n h v, mem_spanWindow.mpr ⟨?_, ?_, ?_⟩, mem_integerGrid.mpr ?_⟩
  · intro i
    fin_cases i
    · simpa [assemble] using hh.1
    · simpa [assemble] using hv.1
    · simpa [assemble] using hh.2.1
    · simpa [assemble] using hv.2.1
  · simpa [assemble] using hh.2.2
  · simpa [assemble] using hv.2.2
  · intro i
    fin_cases i
    · simpa [assemble] using hint h.1.1
    · simpa [assemble] using hint v.1.1
    · simpa [assemble] using hint h.1.2
    · simpa [assemble] using hint v.1.2

private theorem assembleGrid_injective (n : ℕ) : Function.Injective (assembleGrid n) := by
  rintro ⟨h, v⟩ ⟨h', v'⟩ heq
  have hp : assemble n h v = assemble n h' v' := congrArg Subtype.val heq
  have shiftInjective (a b : ℕ) (heq : (a : ℝ) - n = (b : ℝ) - n) : a = b := by
    have hcast : (a : ℝ) = (b : ℝ) := by linarith only [heq]
    exact_mod_cast hcast
  have hcoord (i : Fin 4) := congrFun hp i
  apply Prod.ext
  · apply Subtype.ext
    apply Sigma.ext
    · apply shiftInjective
      simpa [assemble] using hcoord 0
    · apply heq_of_eq
      apply shiftInjective
      simpa [assemble] using hcoord 2
  · apply Subtype.ext
    apply Sigma.ext
    · apply shiftInjective
      simpa [assemble] using hcoord 1
    · apply heq_of_eq
      apply shiftInjective
      simpa [assemble] using hcoord 3

private theorem assembleGrid_surjective (n : ℕ) : Function.Surjective (assembleGrid n) := by
  intro p
  have hb := mem_spanWindow.mp p.2.1
  have hz := mem_integerGrid.mp p.2.2
  obtain ⟨a, ha⟩ := exists_shiftedNat (hz 0) (hb.1 0)
  obtain ⟨b, hb'⟩ := exists_shiftedNat (hz 1) (hb.1 1)
  obtain ⟨c, hc⟩ := exists_shiftedNat (hz 2) (hb.1 2)
  obtain ⟨d, hd⟩ := exists_shiftedNat (hz 3) (hb.1 3)
  refine ⟨⟨⟨⟨a, c⟩, ?_⟩, ⟨⟨b, d⟩, ?_⟩⟩, ?_⟩
  · exact mem_hexLattice_iff_abs.mpr (by rw [ha, hc]; exact ⟨hb.1 0, hb.1 2, hb.2.1⟩)
  · exact mem_hexLattice_iff_abs.mpr (by rw [hb', hd]; exact ⟨hb.1 1, hb.1 3, hb.2.2⟩)
  · apply Subtype.ext
    funext i
    fin_cases i
    · exact ha
    · exact hb'
    · exact hc
    · exact hd

private theorem scaled_triangleWindow_nat (n : ℕ) :
    (n : ℝ) • triangleWindow = spanWindow n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero]
    ext p
    constructor
    · intro hp
      obtain ⟨q, _, rfl⟩ := Set.mem_smul_set.mp hp
      simp [mem_spanWindow]
    · intro hp
      have hp0 : p = 0 := by
        funext i
        simpa using (mem_spanWindow.mp hp).1 i
      subst p
      exact Set.mem_smul_set.mpr ⟨0, by simp [mem_spanWindow], zero_smul _ _⟩
  · exact scaled_triangleWindow (Nat.cast_pos.mpr hn)

/-- The window contains exactly the square of the two-dimensional hexagon count. -/
theorem ordinaryWindowCount_eq (n : ℕ) : ordinaryWindowCount n = (3 * n ^ 2 + 3 * n + 1) ^ 2 := by
  rw [ordinaryWindowCount, scaled_triangleWindow_nat n]
  let e := Equiv.ofBijective (assembleGrid n) ⟨assembleGrid_injective n, assembleGrid_surjective n⟩
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_coe, hexLattice_card]
  simp only [pow_two]

/-- Normalizing the exact count by the fourth power of the scale gives the limit nine. -/
theorem ordinary_window_count_tendsto_nine :
    Tendsto (fun n : ℕ ↦ (ordinaryWindowCount n : ℝ) / n ^ 4) atTop (𝓝 9) := by
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hpoly : Tendsto (fun n : ℕ ↦ (3 + 3 * (n : ℝ)⁻¹ + ((n : ℝ)⁻¹) ^ 2) ^ 2) atTop
      (𝓝 ((3 + 3 * (0 : ℝ) + 0 ^ 2) ^ 2)) :=
    ((tendsto_const_nhds.add (hinv.const_mul 3)).add (hinv.pow 2)).pow 2
  norm_num at hpoly
  apply Tendsto.congr' _ hpoly
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [ordinaryWindowCount_eq]
  push_cast
  field_simp

/-- The ordinary lattice-counting limit identifies the real Lebesgue volume of the window. -/
theorem triangleWindow_volume_real : volume.real triangleWindow = 9 :=
  tendsto_nhds_unique ordinary_window_count_tendsto ordinary_window_count_tendsto_nine

#print axioms ordinaryWindowCount_eq
#print axioms ordinary_window_count_tendsto_nine
#print axioms triangleWindow_volume_real

end TriangleShapes
