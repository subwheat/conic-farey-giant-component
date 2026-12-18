/-
Step 2e: lattice points of a fixed class modulo `M` in a sector.

`classSector α β n M a b` is the set of `(q, p) ∈ sector α β n` with `q ≡ a [MOD M]` and
`p ≡ b [ZMOD M]`. We prove `|#classSector - (β - α) n² / (2 M²)| ≤ (1 + 3(β - α)) (n + 1)`,
uniformly in the class `(a, b)`.
-/
import ConicFarey.Sector
import Mathlib.Data.Nat.Count
import Mathlib.Data.Int.CardIntervalMod

open Finset

namespace ConicFarey

/-! ### One row with a congruence condition -/

lemma filter_rowSet_modEq {x T : ℝ} {M : ℕ} (hM : 0 < M) (b : ℤ) :
    (rowSet x T).filter (fun p => p ≡ b [ZMOD M]) =
      (rowSet ((x - b) / M) (T / M)).image fun t => b + (M : ℤ) * t := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  ext p
  simp only [mem_filter, mem_image, mem_rowSet]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨t, ht⟩ := (Int.modEq_iff_dvd.1 h3.symm)
    refine ⟨t, ⟨?_, ?_⟩, by linarith⟩
    · rw [div_le_iff₀ hMR]
      have : (p : ℝ) = b + M * t := by exact_mod_cast (by linarith : p = b + M * t)
      linarith
    · have : (p : ℝ) = b + M * t := by exact_mod_cast (by linarith : p = b + M * t)
      rw [← add_div, lt_div_iff₀ hMR]
      linarith
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [div_le_iff₀ hMR] at h1; push_cast; linarith
    · rw [← add_div, lt_div_iff₀ hMR] at h2; push_cast; linarith
    · simp [Int.ModEq]

/-- **One row, one class.** `|#{p ∈ [x, x + T) : p ≡ b} - T/M| < 1`. -/
lemma abs_card_row_modEq_sub_lt {x T : ℝ} (hT : 0 ≤ T) {M : ℕ} (hM : 0 < M) (b : ℤ) :
    |(((rowSet x T).filter (fun p => p ≡ b [ZMOD M])).card : ℝ) - T / M| < 1 := by
  rw [filter_rowSet_modEq hM b, card_image_of_injective]
  · exact abs_rowCount_sub_lt (div_nonneg hT (by positivity))
  · intro t t' h
    have hM' : M ≠ 0 := hM.ne'
    simpa [hM'] using h

/-! ### The sum of `q ≤ n` in a class -/

/-- Summation by parts, with `R(m) = #{q < m : q ≡ a}`. -/
lemma sum_class_eq (M a m : ℕ) :
    (∑ q ∈ range m, if q ≡ a [MOD M] then (q : ℝ) else 0) =
      m * (Nat.count (· ≡ a [MOD M]) m : ℝ) -
        ∑ q ∈ range m, (Nat.count (· ≡ a [MOD M]) (q + 1) : ℝ) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, sum_range_succ, Nat.count_succ]
    split_ifs <;> push_cast <;> ring

lemma abs_count_sub_le (M a b : ℕ) (hM : 0 < M) :
    |(Nat.count (· ≡ a [MOD M]) b : ℝ) - b / M| ≤ 1 := by
  rw [Nat.count_modEq_card _ hM]
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : ((b / M : ℕ) : ℝ) ≤ b / M := Nat.cast_div_le
  have h2 : (b : ℝ) / M < (b / M : ℕ) + 1 := by
    rw [div_lt_iff₀ hMR]
    have := Nat.lt_mul_div_succ b hM
    have : (b : ℝ) < M * ((b / M : ℕ) + 1) := by exact_mod_cast this
    linarith
  rw [abs_le]
  split_ifs <;> push_cast <;> constructor <;> linarith

/-- `|∑_{q ≤ n, q ≡ a} q - n(n+1)/(2M)| ≤ 2(n + 1)`. -/
lemma abs_sum_class_sub_le (M a n : ℕ) (hM : 0 < M) :
    |(∑ q ∈ range (n + 1), if q ≡ a [MOD M] then (q : ℝ) else 0) -
      (n : ℝ) * (n + 1) / (2 * M)| ≤ 2 * (n + 1) := by
  rw [sum_class_eq]
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  set R : ℕ → ℝ := fun b => (Nat.count (· ≡ a [MOD M]) b : ℝ)
  have hR := fun b => abs_count_sub_le M a b hM
  -- ∑_{q < n+1} (q+1)/M = (n+1)(n+2)/(2M)
  have hgauss : ∑ q ∈ range (n + 1), ((q : ℝ) + 1) / M = ((n : ℝ) + 1) * (n + 2) / (2 * M) := by
    induction n with
    | zero => simp; ring
    | succ k ih => rw [sum_range_succ, ih]; push_cast; field_simp; ring
  have hsum : |∑ q ∈ range (n + 1), R (q + 1) - ((n : ℝ) + 1) * (n + 2) / (2 * M)| ≤ n + 1 := by
    rw [← hgauss, ← sum_sub_distrib]
    calc |∑ q ∈ range (n + 1), (R (q + 1) - ((q : ℝ) + 1) / M)|
        ≤ ∑ q ∈ range (n + 1), |R (q + 1) - ((q : ℝ) + 1) / M| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q ∈ range (n + 1), (1 : ℝ) := sum_le_sum fun q _ => by
          have := hR (q + 1); push_cast at this; exact this
      _ = n + 1 := by simp
  have hlast : |R (n + 1) - ((n : ℝ) + 1) / M| ≤ 1 := by
    have := hR (n + 1); push_cast at this; exact this
  have hn : (0 : ℝ) ≤ n := by positivity
  have key : ((n + 1 : ℕ) : ℝ) * R (n + 1) - ∑ q ∈ range (n + 1), R (q + 1) -
      (n : ℝ) * (n + 1) / (2 * M) =
      ((n : ℝ) + 1) * (R (n + 1) - ((n : ℝ) + 1) / M) -
        (∑ q ∈ range (n + 1), R (q + 1) - ((n : ℝ) + 1) * (n + 2) / (2 * M)) := by
    push_cast; field_simp; ring
  rw [key]
  calc |((n : ℝ) + 1) * (R (n + 1) - ((n : ℝ) + 1) / M) -
        (∑ q ∈ range (n + 1), R (q + 1) - ((n : ℝ) + 1) * (n + 2) / (2 * M))|
      ≤ |((n : ℝ) + 1) * (R (n + 1) - ((n : ℝ) + 1) / M)| +
        |∑ q ∈ range (n + 1), R (q + 1) - ((n : ℝ) + 1) * (n + 2) / (2 * M)| := abs_sub _ _
    _ ≤ ((n : ℝ) + 1) * 1 + (n + 1) := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
        exact add_le_add (mul_le_mul_of_nonneg_left hlast (by positivity)) hsum
    _ = 2 * (n + 1) := by ring

/-! ### The class sector -/

/-- Points of `sector α β n` in the class `(a, b)` modulo `M`. -/
noncomputable def classSector (α β : ℝ) (n M a : ℕ) (b : ℤ) : Finset (ℕ × ℤ) :=
  (sector α β n).filter fun x => x.1 ≡ a [MOD M] ∧ x.2 ≡ b [ZMOD M]

lemma card_classSector (α β : ℝ) (n M a : ℕ) (b : ℤ) :
    ((classSector α β n M a b).card : ℝ) =
      ∑ q ∈ Icc 1 n, if q ≡ a [MOD M] then
        (((rowSet (α * q) ((β - α) * q)).filter (fun p => p ≡ b [ZMOD M])).card : ℝ) else 0 := by
  rw [classSector, sector, filter_biUnion, card_biUnion]
  · push_cast
    refine sum_congr rfl fun q _ => ?_
    rw [filter_image, card_image_of_injective _ (fun a b h => by simpa using h)]
    split_ifs with h
    · simp [h]
    · simp [h]
  · intro q _ q' _ hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro x hx hx'
    simp only [mem_filter, mem_image] at hx hx'
    obtain ⟨⟨_, _, rfl⟩, _⟩ := hx
    obtain ⟨⟨_, _, h⟩, _⟩ := hx'
    exact hne (congrArg Prod.fst h).symm

lemma sum_Icc_class_eq (M a n : ℕ) :
    (∑ q ∈ Icc 1 n, if q ≡ a [MOD M] then (q : ℝ) else 0) =
      ∑ q ∈ range (n + 1), if q ≡ a [MOD M] then (q : ℝ) else 0 := by
  rw [sum_range_succ', sum_Icc_eq_sum_range']
  simp
where
  sum_Icc_eq_sum_range' : (∑ q ∈ Icc 1 n, if q ≡ a [MOD M] then (q : ℝ) else 0) =
      ∑ i ∈ range n, if i + 1 ≡ a [MOD M] then ((i + 1 : ℕ) : ℝ) else 0 := by
    induction n with
    | zero => simp
    | succ k ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

/-- **Class count in a sector**, uniform in the class. -/
theorem abs_card_classSector_sub_le {α β : ℝ} (hαβ : α ≤ β) (n : ℕ) {M : ℕ} (hM : 0 < M)
    (a : ℕ) (b : ℤ) :
    |((classSector α β n M a b).card : ℝ) - (β - α) / (2 * (M : ℝ) ^ 2) * (n : ℝ) ^ 2| ≤
      (1 + 3 * (β - α)) * (n + 1) := by
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hba : 0 ≤ β - α := by linarith
  rw [card_classSector]
  set S : ℝ := ∑ q ∈ Icc 1 n, if q ≡ a [MOD M] then (q : ℝ) else 0
  -- rows
  have hrows : |(∑ q ∈ Icc 1 n, if q ≡ a [MOD M] then
        (((rowSet (α * q) ((β - α) * q)).filter (fun p => p ≡ b [ZMOD M])).card : ℝ) else 0) -
        (β - α) / M * S| ≤ n := by
    simp only [S, mul_sum, ← sum_sub_distrib]
    calc _ ≤ ∑ q ∈ Icc 1 n, |(if q ≡ a [MOD M] then
          (((rowSet (α * q) ((β - α) * q)).filter (fun p => p ≡ b [ZMOD M])).card : ℝ) else 0) -
          (β - α) / M * (if q ≡ a [MOD M] then (q : ℝ) else 0)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q ∈ Icc 1 n, (1 : ℝ) := by
          refine sum_le_sum fun q _ => ?_
          split_ifs
          · have := abs_card_row_modEq_sub_lt (x := α * q) (by positivity : 0 ≤ (β - α) * q) hM b
            have e : (β - α) * (q : ℝ) / M = (β - α) / M * q := by ring
            rw [e] at this; exact this.le
          · simp
      _ = n := by simp
  have hS := abs_sum_class_sub_le M a n hM
  rw [← sum_Icc_class_eq] at hS
  have hc : 0 ≤ (β - α) / M := div_nonneg hba hM0.le
  have hc1 : (β - α) / M ≤ β - α := div_le_self hba hMR
  have hn : (0 : ℝ) ≤ n := by positivity
  set C := ∑ q ∈ Icc 1 n, if q ≡ a [MOD M] then
        (((rowSet (α * q) ((β - α) * q)).filter (fun p => p ≡ b [ZMOD M])).card : ℝ) else 0
  have key : C - (β - α) / (2 * (M : ℝ) ^ 2) * (n : ℝ) ^ 2 =
      (C - (β - α) / M * S) + (β - α) / M * (S - (n : ℝ) * (n + 1) / (2 * M)) +
        (β - α) / M * ((n : ℝ) / (2 * M)) := by
    field_simp; ring
  rw [key]
  have h3 : (β - α) / M * ((n : ℝ) / (2 * M)) ≤ (β - α) * (n + 1) := by
    have : (n : ℝ) / (2 * M) ≤ n + 1 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    calc (β - α) / M * ((n : ℝ) / (2 * M)) ≤ (β - α) * (n + 1) :=
          mul_le_mul hc1 this (by positivity) hba
      _ = _ := rfl
  calc |(C - (β - α) / M * S) + (β - α) / M * (S - (n : ℝ) * (n + 1) / (2 * M)) +
        (β - α) / M * ((n : ℝ) / (2 * M))|
      ≤ |C - (β - α) / M * S| + |(β - α) / M * (S - (n : ℝ) * (n + 1) / (2 * M))| +
        |(β - α) / M * ((n : ℝ) / (2 * M))| := abs_add_three _ _ _
    _ ≤ n + (β - α) * (2 * (n + 1)) + (β - α) * (n + 1) := by
        gcongr
        · rw [abs_mul, abs_of_nonneg hc]
          exact mul_le_mul hc1 hS (abs_nonneg _) hba
        · rw [abs_of_nonneg (by positivity)]; exact h3
    _ ≤ (1 + 3 * (β - α)) * (n + 1) := by nlinarith

end ConicFarey
