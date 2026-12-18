import ConicFarey.PaperWindow
import ConicFarey.RelError

/-!
# Step 5, the root: the first block

The first contact `s₁ = P₁/Q₁` ranges over the primitive points of the block `[H, 2H)` with
`s₁ ∈ J^±`, a fixed interval.  This is Step 4 with the trivial basis `(Q, P) = (1, 0)`,
`(Q₀, P₀) = (0, 1)` (so `γ = 0` and the angle is the slope itself):
`∑ w(class)/q² = (6/π²)(∑w)/#classes · |J| log 2` up to the relative error
`4/J + 2J(4/X + 2(1 + 4|J|)(2 + log 2X)/(c|J|X))`, `X = H - 1/2`, which tends to `0` for
`J ≍ X^{1/3}` (`firstBlock_sum_le`).
-/

open Finset

namespace ConicFarey

lemma angleOf_one_zero (a : ℝ) : angleOf 1 0 a = a := by simp [angleOf]

/-- The first block: primitive `(q, p)` with `H ≤ q < 2H` and `a₁ ≤ p/q < a₂`. -/
theorem mem_firstBlockSet {a₁ a₂ : ℝ} {H : ℤ} (hH : 1 ≤ H) {M : ℕ} (hM : 0 < M) {y : ℤ × ℤ} :
    y ∈ blockSet 1 0 0 1 a₁ a₂ ((H - 1 / 2) / 1) (2 * ((H - 1 / 2) / 1)) M ↔
      Int.gcd y.1 y.2 = 1 ∧ (H ≤ y.1 ∧ y.1 < 2 * H) ∧
        (a₁ ≤ (y.2 : ℝ) / y.1 ∧ (y.2 : ℝ) / y.1 < a₂) := by
  have h := mem_blockSet_paper (Q := 1) (P := 0) (Q₀ := 0) (P₀ := 1) (by norm_num) one_pos le_rfl
    (a₁ := a₁) (a₂ := a₂) (by simp) (by simp) hH hM (y := y)
  simp only [angleOf_one_zero, Int.cast_one, Int.cast_zero, zero_div, sub_zero] at h
  exact h

/-- **The first block**, with an explicit relative error. -/
theorem firstBlock_sum_le {a₁ a₂ : ℝ} (ha : a₁ < a₂) {H : ℤ} (hH : 2 ≤ H) {M : ℕ} (hM : 0 < M)
    {J : ℕ} (hJ : 0 < J) (w : ℕ × ℕ → ℝ) (hw : ∀ κ, 0 ≤ w κ) :
    let c := 6 / Real.pi ^ 2 / (2 * (primClasses M).card)
    let D := a₂ - a₁
    let X := (H : ℝ) - 1 / 2
    |∑ y ∈ blockSet 1 0 0 1 a₁ a₂ ((H - 1 / 2) / 1) (2 * ((H - 1 / 2) / 1)) M,
          w (resN M y) / ((y.1 : ℤ) : ℝ) ^ 2 -
        6 / Real.pi ^ 2 * (∑ κ ∈ primClasses M, w κ) / (primClasses M).card * D * Real.log 2| ≤
      (∑ κ ∈ primClasses M, w κ) * (c * D * (4 / J + 2 * J * (4 / X +
        2 * (1 + 4 * D) * (2 + Real.log (2 * X)) / (c * D * X)))) := by
  intro c D X
  have hH' : (2 : ℝ) ≤ H := by exact_mod_cast hH
  have hX : 1 ≤ X := by simp only [X]; linarith
  have key := abs_paper_blockSum_sub_le (Q := 1) (P := 0) (Q₀ := 0) (P₀ := 1) (by norm_num)
    one_pos le_rfl (a₁ := a₁) (a₂ := a₂) (by simp) (by simp) ha.le (H := H)
    (by simp only [Int.cast_one, Int.cast_zero, mul_zero, sub_zero, div_one]; linarith)
    hM one_pos hJ w hw
  simp only [angleOf_one_zero, Int.cast_one, Int.cast_zero, zero_div, one_pow, div_one] at key ⊢
  refine key.trans (mul_le_mul_of_nonneg_left ?_ (sum_nonneg (fun κ _ => hw κ)))
  have h0 := errW_rel_le (M := M) (K := 1) (J := J) (α := a₁) (β := a₂) (γ := 0) (X := X)
    le_rfl (by simp) ha (by simp; exact hX) hM one_pos hJ
  simp only [zero_mul, add_zero, mul_zero, zero_div, Nat.cast_one, one_mul, div_one, one_pow,
    mul_one] at h0
  have e : (2 * X / 1) = 2 * X := by ring
  simp only [X, div_one] at h0 ⊢
  convert h0 using 2
  ring

end ConicFarey
