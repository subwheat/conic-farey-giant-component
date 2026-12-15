/-
Step 2d: density of primitive vectors in a sector.

`#{(q, p) primitive : 1 ≤ q ≤ n, α q ≤ p < β q} / n² → (β - α)/2 · ∑ μ(d)/d²`.
(With `∑ μ(d)/d² = 6/π²` this is the classical density of coprime pairs.)
-/
import ConicFarey.Sector
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

open Finset Filter Topology
open scoped ArithmeticFunction.Moebius

namespace ConicFarey

/-- The constant `∑ μ(d)/d²`. -/
noncomputable def cMoeb : ℝ := ∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ 2

lemma summable_moeb : Summable fun d : ℕ => (μ d : ℝ) / (d : ℝ) ^ 2 := by
  refine Summable.of_norm_bounded (g := fun d : ℕ => 1 / (d : ℝ) ^ 2)
    (Real.summable_one_div_nat_pow.2 (by norm_num)) fun d => ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 2)]
  have : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  exact div_le_div_of_nonneg_right this (by positivity)

lemma sum_Icc_eq_sum_range (f : ℕ → ℝ) (n : ℕ) :
    ∑ d ∈ Icc 1 n, f d = ∑ i ∈ range n, f (i + 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

lemma tendsto_partial_moeb :
    Tendsto (fun n => ∑ d ∈ Icc 1 n, (μ d : ℝ) / (d : ℝ) ^ 2) atTop (𝓝 cMoeb) := by
  have h := (summable_moeb.hasSum).tendsto_sum_nat
  have h' := h.comp (tendsto_add_atTop_nat 1)
  refine h'.congr fun n => ?_
  simp only [Function.comp, sum_range_succ', Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, div_zero, add_zero]
  rw [sum_Icc_eq_sum_range]

lemma tendsto_harmonic_div :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ d ∈ Icc 1 n, 1 / (d : ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine h.cesaro.congr fun n => ?_
  rw [sum_Icc_eq_sum_range]; push_cast; rfl

/-- Pointwise error for one divisor `d`. -/
lemma err_term {α β : ℝ} (hαβ : α ≤ β) {n d : ℕ} (hd : 0 < d) :
    |((sector α β (n / d)).card : ℝ) - (β - α) / 2 * ((n : ℝ) ^ 2 / (d : ℝ) ^ 2)| ≤
      ((β - α) / 2 + 1) * ((n : ℝ) / d) := by
  set m := n / d
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hm1 : (m : ℝ) ≤ n / d := Nat.cast_div_le
  have hm2 : (n : ℝ) / d < m + 1 := by
    rw [div_lt_iff₀ hdR]
    have := Nat.lt_mul_div_succ n hd
    have : (n : ℝ) < d * (m + 1) := by exact_mod_cast this
    linarith
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hS := abs_card_sector_sub_le hαβ m
  set x : ℝ := n / d
  have hx : (n : ℝ) ^ 2 / (d : ℝ) ^ 2 = x ^ 2 := by simp only [x]; rw [div_pow]
  rw [hx]
  have hq : |(m : ℝ) * (m + 1) - x ^ 2| ≤ x := by
    rw [abs_le]; constructor <;> nlinarith
  have hba : 0 ≤ (β - α) / 2 := by linarith
  calc |((sector α β m).card : ℝ) - (β - α) / 2 * x ^ 2|
      = |(((sector α β m).card : ℝ) - (β - α) * (m * (m + 1) / 2)) +
          (β - α) / 2 * ((m : ℝ) * (m + 1) - x ^ 2)| := by ring_nf
    _ ≤ |((sector α β m).card : ℝ) - (β - α) * (m * (m + 1) / 2)| +
          |(β - α) / 2 * ((m : ℝ) * (m + 1) - x ^ 2)| := abs_add_le _ _
    _ ≤ m + (β - α) / 2 * x := by
        rw [abs_mul, abs_of_nonneg hba]
        exact add_le_add hS (mul_le_mul_of_nonneg_left hq hba)
    _ ≤ ((β - α) / 2 + 1) * x := by nlinarith

/-- **Density of primitive vectors in a sector.** -/
theorem tendsto_primitive_sector {α β : ℝ} (hαβ : α ≤ β) :
    Tendsto (fun n : ℕ =>
      (((sector α β n).filter fun x => Nat.gcd x.2.natAbs x.1 = 1).card : ℝ) / (n : ℝ) ^ 2)
      atTop (𝓝 ((β - α) / 2 * cMoeb)) := by
  set K : ℝ := (β - α) / 2 + 1
  -- main term and error
  have hmain : Tendsto (fun n => (β - α) / 2 * ∑ d ∈ Icc 1 n, (μ d : ℝ) / (d : ℝ) ^ 2) atTop
      (𝓝 ((β - α) / 2 * cMoeb)) := tendsto_partial_moeb.const_mul _
  have herr : Tendsto (fun n : ℕ => K * ((n : ℝ)⁻¹ * ∑ d ∈ Icc 1 n, 1 / (d : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_harmonic_div.const_mul K
  have hbound : ∀ n : ℕ, 1 ≤ n →
      |(((sector α β n).filter fun x => Nat.gcd x.2.natAbs x.1 = 1).card : ℝ) / (n : ℝ) ^ 2 -
        (β - α) / 2 * ∑ d ∈ Icc 1 n, (μ d : ℝ) / (d : ℝ) ^ 2| ≤
        K * ((n : ℝ)⁻¹ * ∑ d ∈ Icc 1 n, 1 / (d : ℝ)) := by
    intro n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hP := card_primitive_sector α β n
    have hP' : (((sector α β n).filter fun x => Nat.gcd x.2.natAbs x.1 = 1).card : ℝ) =
        ∑ d ∈ Icc 1 n, (μ d : ℝ) * (sector α β (n / d)).card := by
      exact_mod_cast hP
    rw [hP']
    have hdiff : (∑ d ∈ Icc 1 n, (μ d : ℝ) * (sector α β (n / d)).card) / (n : ℝ) ^ 2 -
        (β - α) / 2 * ∑ d ∈ Icc 1 n, (μ d : ℝ) / (d : ℝ) ^ 2 =
        (∑ d ∈ Icc 1 n, (μ d : ℝ) * (((sector α β (n / d)).card : ℝ) -
          (β - α) / 2 * ((n : ℝ) ^ 2 / (d : ℝ) ^ 2))) / (n : ℝ) ^ 2 := by
      simp only [div_eq_mul_inv, sum_mul, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun d hd => ?_
      have hd0 : (d : ℝ) ≠ 0 := by
        have : 0 < d := by simp at hd; omega
        exact_mod_cast this.ne'
      have hn0 : (n : ℝ) ≠ 0 := hnR.ne'
      field_simp
    rw [hdiff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)]
    rw [div_le_iff₀ (by positivity)]
    calc |∑ d ∈ Icc 1 n, (μ d : ℝ) * (((sector α β (n / d)).card : ℝ) -
          (β - α) / 2 * ((n : ℝ) ^ 2 / (d : ℝ) ^ 2))|
        ≤ ∑ d ∈ Icc 1 n, |(μ d : ℝ) * (((sector α β (n / d)).card : ℝ) -
          (β - α) / 2 * ((n : ℝ) ^ 2 / (d : ℝ) ^ 2))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Icc 1 n, K * ((n : ℝ) / d) := by
          refine sum_le_sum fun d hd => ?_
          have hd0 : 0 < d := by simp at hd; omega
          rw [abs_mul]
          have hμ : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          calc |(μ d : ℝ)| * |((sector α β (n / d)).card : ℝ) - (β - α) / 2 * ((n : ℝ) ^ 2 / (d : ℝ) ^ 2)|
              ≤ 1 * (K * ((n : ℝ) / d)) :=
                mul_le_mul hμ (err_term hαβ hd0) (abs_nonneg _) zero_le_one
            _ = K * ((n : ℝ) / d) := one_mul _
      _ = K * ((n : ℝ)⁻¹ * ∑ d ∈ Icc 1 n, 1 / (d : ℝ)) * (n : ℝ) ^ 2 := by
          rw [← mul_sum]
          have : ∑ d ∈ Icc 1 n, (n : ℝ) / d = n * ∑ d ∈ Icc 1 n, 1 / (d : ℝ) := by
            rw [mul_sum]; exact sum_congr rfl fun d _ => by ring
          rw [this]; field_simp
  -- squeeze
  have hdist : Tendsto (fun n : ℕ =>
      (((sector α β n).filter fun x => Nat.gcd x.2.natAbs x.1 = 1).card : ℝ) / (n : ℝ) ^ 2 -
        (β - α) / 2 * ∑ d ∈ Icc 1 n, (μ d : ℝ) / (d : ℝ) ^ 2) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) ?_ herr
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact hbound n hn
  simpa using hdist.add hmain

end ConicFarey
