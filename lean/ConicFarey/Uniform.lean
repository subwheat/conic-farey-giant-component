/-
Step 2g: the class count with an explicit error, uniform in the sector.

For a primitive class `(a, b)` modulo `M`, `α ≤ β` and `n ≥ 1`,
`|#{primitive (q, p) of class (a, b) in sector α β n} - (β - α)/2 · (6/π²)/#classes · n²|
  ≤ (B + 2A) n (1 + log n) + B n + A n`,
with `A = (β - α)/(2M²)` and `B = 1 + 3(β - α)`. This is Lemma 2.4 of the paper for a sector
(error `O(T log T)`, the constant depending only on `β - α`), the form used for the thin
sectors of Step 4: differences of two such counts give the region `Y ≤ q < 2Y`, `p/q ∈ U`.
-/
import ConicFarey.ClassDensity
import Mathlib.NumberTheory.Harmonic.Bounds

open Finset Filter Topology

namespace ConicFarey

lemma sum_inv_le_one_add_log (n : ℕ) : ∑ d ∈ Icc 1 n, 1 / (d : ℝ) ≤ 1 + Real.log n := by
  have h := harmonic_le_one_add_log n
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  simpa [one_div] using h

/-- Explicit form of `tendsto_dilate_sum`. -/
theorem abs_dilate_sum_sub_le {w : ℕ → ℝ} (hw : ∀ d, |w d| ≤ 1) {G : ℕ → ℕ → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hG : ∀ d m, 0 < d → |G d m - A * (m : ℝ) ^ 2| ≤ B * (m + 1))
    (n : ℕ) :
    |∑ d ∈ Icc 1 n, w d * G d (n / d) - A * (n : ℝ) ^ 2 * ∑ d ∈ Icc 1 n, w d / (d : ℝ) ^ 2| ≤
      (B + 2 * A) * n * ∑ d ∈ Icc 1 n, 1 / (d : ℝ) + B * n := by
  have hdiff : ∑ d ∈ Icc 1 n, w d * G d (n / d) - A * (n : ℝ) ^ 2 * ∑ d ∈ Icc 1 n, w d / (d : ℝ) ^ 2 =
      ∑ d ∈ Icc 1 n, w d * (G d (n / d) - A * ((n : ℝ) ^ 2 / (d : ℝ) ^ 2)) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun d _ => ?_
    ring
  rw [hdiff]
  calc |∑ d ∈ Icc 1 n, w d * (G d (n / d) - A * ((n : ℝ) ^ 2 / (d : ℝ) ^ 2))|
      ≤ ∑ d ∈ Icc 1 n, |w d * (G d (n / d) - A * ((n : ℝ) ^ 2 / (d : ℝ) ^ 2))| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Icc 1 n, ((B + 2 * A) * ((n : ℝ) / d) + B) := by
        refine sum_le_sum fun d hd => ?_
        have hd0 : 0 < d := by simp at hd; omega
        rw [abs_mul]
        calc |w d| * |G d (n / d) - A * ((n : ℝ) ^ 2 / (d : ℝ) ^ 2)|
            ≤ 1 * ((B + 2 * A) * ((n : ℝ) / d) + B) :=
              mul_le_mul (hw d) (err_dilate hA hB hG hd0) (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
    _ = (B + 2 * A) * n * ∑ d ∈ Icc 1 n, 1 / (d : ℝ) + B * n := by
        rw [sum_add_distrib, sum_const, Nat.card_Icc, mul_sum]
        simp only [nsmul_eq_mul, add_tsub_cancel_right]
        congr 1
        · exact sum_congr rfl fun d _ => by ring
        · ring

/-- Tail of `∑ w(d)/d²`: `|∑' - ∑_{d ≤ n}| ≤ 1/n`. -/
lemma abs_tsum_weight_sub_le {w : ℕ → ℝ} (hw : ∀ d, |w d| ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    |(∑' d : ℕ, w d / (d : ℝ) ^ 2) - ∑ d ∈ Icc 1 n, w d / (d : ℝ) ^ 2| ≤ 1 / n := by
  have hstep : ∀ N, n ≤ N →
      |∑ d ∈ Icc 1 N, w d / (d : ℝ) ^ 2 - ∑ d ∈ Icc 1 n, w d / (d : ℝ) ^ 2| ≤ 1 / n - 1 / N := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ N hnN ih =>
      rw [sum_Icc_succ_top (by omega)]
      have hN : (1 : ℝ) ≤ N := by exact_mod_cast hn.trans hnN
      have hterm : |w (N + 1) / ((N + 1 : ℕ) : ℝ) ^ 2| ≤ 1 / N - 1 / ((N + 1 : ℕ) : ℝ) := by
        rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ 2)]
        push_cast
        calc |w (N + 1)| / ((N : ℝ) + 1) ^ 2 ≤ 1 / ((N : ℝ) + 1) ^ 2 :=
              div_le_div_of_nonneg_right (hw _) (by positivity)
          _ ≤ 1 / N - 1 / ((N : ℝ) + 1) := by
              rw [div_sub_div _ _ (by positivity) (by positivity)]
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
      calc |∑ d ∈ Icc 1 N, w d / (d : ℝ) ^ 2 + w (N + 1) / ((N + 1 : ℕ) : ℝ) ^ 2 -
            ∑ d ∈ Icc 1 n, w d / (d : ℝ) ^ 2|
          = |(∑ d ∈ Icc 1 N, w d / (d : ℝ) ^ 2 - ∑ d ∈ Icc 1 n, w d / (d : ℝ) ^ 2) +
              w (N + 1) / ((N + 1 : ℕ) : ℝ) ^ 2| := by ring_nf
        _ ≤ |∑ d ∈ Icc 1 N, w d / (d : ℝ) ^ 2 - ∑ d ∈ Icc 1 n, w d / (d : ℝ) ^ 2| +
              |w (N + 1) / ((N + 1 : ℕ) : ℝ) ^ 2| := abs_add_le _ _
        _ ≤ (1 / n - 1 / N) + (1 / N - 1 / ((N + 1 : ℕ) : ℝ)) := add_le_add ih hterm
        _ = 1 / n - 1 / ((N + 1 : ℕ) : ℝ) := by ring
  have hlim : Tendsto (fun N => |∑ d ∈ Icc 1 N, w d / (d : ℝ) ^ 2 - ∑ d ∈ Icc 1 n, w d / (d : ℝ) ^ 2|)
      atTop (𝓝 |(∑' d : ℕ, w d / (d : ℝ) ^ 2) - ∑ d ∈ Icc 1 n, w d / (d : ℝ) ^ 2|) :=
    ((tendsto_partial_weight hw).sub_const _).abs
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop n] with N hN
  have h1 := hstep N hN
  have : (0 : ℝ) ≤ 1 / N := by positivity
  linarith

/-- The class constant: `(β - α)/(2M²) · cM = (β - α)/2 · (6/π²)/#classes`. -/
lemma classConst_eq {α β : ℝ} (hαβ : α ≤ β) {M : ℕ} (hM : 0 < M) :
    (β - α) / (2 * (M : ℝ) ^ 2) * cM M =
      (β - α) / 2 * (6 / Real.pi ^ 2) / (primClasses M).card := by
  have hab : Nat.Coprime (Nat.gcd (1 % M) (0 : ℤ).natAbs) M := by
    show Nat.gcd (Nat.gcd (1 % M) 0) M = 1
    rw [Nat.gcd_zero_right, ← Nat.gcd_rec M 1, Nat.gcd_one_right]
  exact tendsto_nhds_unique (tendsto_primClassSector hαβ hM hab)
    (tendsto_primClassSector_six hαβ hM hab)

/-- **Uniform class count (Lemma 2.4 for sectors).** -/
theorem abs_card_primClassSector_sub_le {α β : ℝ} (hαβ : α ≤ β) {M a : ℕ} {b : ℤ} (hM : 0 < M)
    (hab : Nat.Coprime (Nat.gcd a b.natAbs) M) {n : ℕ} (hn : 1 ≤ n) :
    |((primClassSector α β n M a b).card : ℝ) -
        (β - α) / 2 * (6 / Real.pi ^ 2) / (primClasses M).card * (n : ℝ) ^ 2| ≤
      ((1 + 3 * (β - α)) + 2 * ((β - α) / (2 * (M : ℝ) ^ 2))) * n * (1 + Real.log n) +
        (1 + 3 * (β - α)) * n + (β - α) / (2 * (M : ℝ) ^ 2) * n := by
  have hba : 0 ≤ β - α := by linarith
  set A : ℝ := (β - α) / (2 * (M : ℝ) ^ 2)
  set B : ℝ := 1 + 3 * (β - α)
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  rw [← classConst_eq hαβ hM, card_primClassSector hM hab]
  have h1 := abs_dilate_sum_sub_le (w := wM M) (abs_wM_le M)
    (G := fun d m => ((classSector α β m M (a * invMod M d) (b * invMod M d)).card : ℝ))
    hA hB (fun d m _ => abs_card_classSector_sub_le hαβ m hM _ _) n
  have h2 := abs_tsum_weight_sub_le (abs_wM_le M) hn
  have hH := sum_inv_le_one_add_log n
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set S := ∑ d ∈ Icc 1 n, wM M d / (d : ℝ) ^ 2
  set T := ∑ d ∈ Icc 1 n,
    wM M d * ((classSector α β (n / d) M (a * invMod M d) (b * invMod M d)).card : ℝ)
  have key : T - A * cM M * (n : ℝ) ^ 2 = (T - A * (n : ℝ) ^ 2 * S) - A * (n : ℝ) ^ 2 * (cM M - S) := by
    ring
  rw [key]
  have h3 : |A * (n : ℝ) ^ 2 * (cM M - S)| ≤ A * n := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc A * (n : ℝ) ^ 2 * |cM M - S| ≤ A * (n : ℝ) ^ 2 * (1 / n) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = A * n := by field_simp
  have h4 : (B + 2 * A) * n * ∑ d ∈ Icc 1 n, 1 / (d : ℝ) ≤ (B + 2 * A) * n * (1 + Real.log n) :=
    mul_le_mul_of_nonneg_left hH (by positivity)
  calc |(T - A * (n : ℝ) ^ 2 * S) - A * (n : ℝ) ^ 2 * (cM M - S)|
      ≤ |T - A * (n : ℝ) ^ 2 * S| + |A * (n : ℝ) ^ 2 * (cM M - S)| := abs_sub _ _
    _ ≤ ((B + 2 * A) * n * ∑ d ∈ Icc 1 n, 1 / (d : ℝ) + B * n) + A * n := add_le_add h1 h3
    _ ≤ (B + 2 * A) * n * (1 + Real.log n) + B * n + A * n := by linarith

end ConicFarey
