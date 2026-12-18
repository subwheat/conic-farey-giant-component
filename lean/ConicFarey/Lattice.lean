/-
Step 2a: elementary lattice-point counting.

`rowCount α T` is the number of integers `m` with `α ≤ m < α + T`; it differs from
`T` by at most `1`. Summing over rows gives the count of lattice points in a sheared
strip `{(m, n) : n ∈ s, α_n ≤ m < α_n + T}` (for instance the trapezium
`T ≤ m + n Q₀/Q < 2T`, `|n| ≤ N` of Step 4) with error at most the number of rows.
-/
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecialFunctions.Exponential

open Finset

namespace ConicFarey

/-- The integers of `[α, α + T)`. -/
noncomputable def rowSet (α T : ℝ) : Finset ℤ := Ico ⌈α⌉ ⌈α + T⌉

lemma mem_rowSet {α T : ℝ} {m : ℤ} : m ∈ rowSet α T ↔ α ≤ m ∧ (m : ℝ) < α + T := by
  simp [rowSet, Int.ceil_le, Int.lt_ceil]

/-- Number of integers in `[α, α + T)`. -/
noncomputable def rowCount (α T : ℝ) : ℕ := (rowSet α T).card

lemma rowCount_cast {α T : ℝ} (hT : 0 ≤ T) :
    (rowCount α T : ℝ) = ((⌈α + T⌉ - ⌈α⌉ : ℤ) : ℝ) := by
  have hle : ⌈α⌉ ≤ ⌈α + T⌉ := Int.ceil_mono (by linarith)
  rw [rowCount, rowSet, Int.card_Ico, ← Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ ⌈α + T⌉ - ⌈α⌉)]
  push_cast
  rfl

/-- **One row.** `|#{m : α ≤ m < α + T} - T| < 1`. -/
theorem abs_rowCount_sub_lt {α T : ℝ} (hT : 0 ≤ T) : |(rowCount α T : ℝ) - T| < 1 := by
  rw [rowCount_cast hT]
  push_cast
  have h1 := Int.le_ceil α
  have h2 := Int.ceil_lt_add_one α
  have h3 := Int.le_ceil (α + T)
  have h4 := Int.ceil_lt_add_one (α + T)
  rw [abs_lt]; constructor <;> linarith

/-- **Sheared strip.** For any finite set of rows `s` and shifts `α n`,
`|∑_{n ∈ s} #{m : α n ≤ m < α n + T} - #s · T| ≤ #s`. -/
theorem abs_strip_count_sub_le (s : Finset ℤ) (α : ℤ → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    |(∑ n ∈ s, (rowCount (α n) T : ℝ)) - s.card * T| ≤ s.card := by
  have : (∑ n ∈ s, (rowCount (α n) T : ℝ)) - s.card * T = ∑ n ∈ s, ((rowCount (α n) T : ℝ) - T) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  rw [this]
  calc |∑ n ∈ s, ((rowCount (α n) T : ℝ) - T)|
      ≤ ∑ n ∈ s, |(rowCount (α n) T : ℝ) - T| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ s, (1 : ℝ) := sum_le_sum fun n _ => (abs_rowCount_sub_lt hT).le
    _ = s.card := by simp

/-- The strip count as the cardinality of a finite set of lattice points. -/
theorem card_strip (s : Finset ℤ) (α : ℤ → ℝ) (T : ℝ) :
    (s.sigma fun n => rowSet (α n) T).card = ∑ n ∈ s, rowCount (α n) T := by
  rw [card_sigma]; rfl

/-- Example: the trapezium of Step 4, `T ≤ m + n β < 2T` with `|n| ≤ N`, has
`(2N + 1) T + O(2N + 1)` lattice points. -/
theorem trapezium_count (N : ℕ) (β : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    |(∑ n ∈ Icc (-(N : ℤ)) N, (rowCount (T - n * β) T : ℝ)) - (2 * N + 1) * T| ≤ 2 * N + 1 := by
  have hcard : ((Icc (-(N : ℤ)) N).card : ℝ) = 2 * N + 1 := by
    rw [Int.card_Icc]
    have : (N : ℤ) + 1 - -(N : ℤ) = 2 * N + 1 := by ring
    rw [this]
    have h0 : (0 : ℤ) ≤ 2 * N + 1 := by positivity
    rw [show ((2 * (N : ℤ) + 1).toNat : ℝ) = (((2 * (N : ℤ) + 1).toNat : ℤ) : ℝ) by norm_cast,
      Int.toNat_of_nonneg h0]
    push_cast; ring
  have := abs_strip_count_sub_le (Icc (-(N : ℤ)) N) (fun n => T - n * β) hT
  rwa [hcard] at this

end ConicFarey
