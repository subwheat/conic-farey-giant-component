/-
Step 2, assembly: the a priori bound (eq:apriori).

With block scales `H₀ < H₁ < … < H_k` (the last one is the scale `R` of the targets), a first set of at most
`C₁H₀²` vectors and links with at most `A(H_{i+1}/H_i)²/L` choices (`card_link_le`, `A = 4(8c+1)`),
the product telescopes: the chains number at most `C₁ A^k H_k²/L^k` (`card_chains_apriori`).
Dividing by the number `≥ c₀H_k²` of targets gives `E(H_1,…,H_k) ≤ (C₁/c₀)(A/L)^k`
(`apriori_ratio_le`), that is `E ≪ L^{-k}`.
-/
import ConicFarey.Chain

open Finset

namespace ConicFarey

lemma prod_ratio_sq (H : ℕ → ℝ) (hH : ∀ i, 0 < H i) :
    ∀ n, ∏ i ∈ range n, (H (i + 1) / H i) ^ 2 = (H n / H 0) ^ 2
  | 0 => by simp [div_self (hH 0).ne']
  | n + 1 => by
    rw [prod_range_succ, prod_ratio_sq H hH n]
    have h0 := (hH 0).ne'; have hn := (hH n).ne'
    field_simp

variable {α : Type*} [DecidableEq α]

/-- **The telescoped chain count**: `#chains ≤ C₁ A^n H_n² / L^n`. -/
theorem card_chains_apriori (S₀ : Finset α) (succ : ℕ → α → Finset α) (H : ℕ → ℝ)
    (hH : ∀ i, 0 < H i) {A C₁ L : ℝ} (hA : 0 ≤ A) (hL : 0 < L)
    (hS₀ : (S₀.card : ℝ) ≤ C₁ * H 0 ^ 2)
    (hB : ∀ i x, ((succ i x).card : ℝ) ≤ A * (H (i + 1) / H i) ^ 2 / L) (n : ℕ) :
    ((chains S₀ succ n).card : ℝ) ≤ C₁ * A ^ n * H n ^ 2 / L ^ n := by
  have h := card_chains_le S₀ succ (fun i => A * (H (i + 1) / H i) ^ 2 / L)
    (fun i => by positivity) hB n
  have hp : ∏ i ∈ range n, A * (H (i + 1) / H i) ^ 2 / L = A ^ n / L ^ n * (H n / H 0) ^ 2 := by
    simp_rw [div_eq_mul_inv (A * _), mul_comm A, mul_assoc]
    rw [prod_mul_distrib, prod_ratio_sq H hH, prod_mul_distrib, prod_const, prod_const,
      card_range, inv_pow]
    ring
  rw [hp] at h
  have hP : 0 ≤ A ^ n / L ^ n * (H n / H 0) ^ 2 := by positivity
  have h0 := (hH 0).ne'
  calc ((chains S₀ succ n).card : ℝ) ≤ S₀.card * (A ^ n / L ^ n * (H n / H 0) ^ 2) := h
    _ ≤ C₁ * H 0 ^ 2 * (A ^ n / L ^ n * (H n / H 0) ^ 2) := mul_le_mul_of_nonneg_right hS₀ hP
    _ = C₁ * A ^ n * H n ^ 2 / L ^ n := by field_simp

/-- **(eq:apriori)**: divided by at least `c₀H_n²` targets, the chains give `(C₁/c₀)(A/L)^n`. -/
theorem apriori_ratio_le (S₀ : Finset α) (succ : ℕ → α → Finset α) (H : ℕ → ℝ)
    (hH : ∀ i, 0 < H i) {A C₁ L c₀ T : ℝ} (hA : 0 ≤ A) (hL : 0 < L) (hc₀ : 0 < c₀)
    (hS₀ : (S₀.card : ℝ) ≤ C₁ * H 0 ^ 2)
    (hB : ∀ i x, ((succ i x).card : ℝ) ≤ A * (H (i + 1) / H i) ^ 2 / L) (n : ℕ)
    (hT : c₀ * H n ^ 2 ≤ T) :
    ((chains S₀ succ n).card : ℝ) / T ≤ C₁ / c₀ * (A / L) ^ n := by
  have h := card_chains_apriori S₀ succ H hH hA hL hS₀ hB n
  have hHn := hH n
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT
  rw [div_le_iff₀ hT0]
  have hC : 0 ≤ C₁ := by
    have : (0 : ℝ) ≤ C₁ * H 0 ^ 2 := le_trans (by positivity) hS₀
    have h0 := hH 0
    by_contra hneg; rw [not_le] at hneg
    have : C₁ * H 0 ^ 2 < 0 := mul_neg_of_neg_of_pos hneg (by positivity)
    linarith
  calc ((chains S₀ succ n).card : ℝ) ≤ C₁ * A ^ n * H n ^ 2 / L ^ n := h
    _ = C₁ / c₀ * (A / L) ^ n * (c₀ * H n ^ 2) := by rw [div_pow]; field_simp
    _ ≤ C₁ / c₀ * (A / L) ^ n * T := mul_le_mul_of_nonneg_left hT (by positivity)

end ConicFarey
