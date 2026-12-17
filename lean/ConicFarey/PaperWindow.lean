import ConicFarey.BlockSum

/-!
# Step 4 in the paper's terms

With `X₁ = (H - 1/2)/Q` and `X₂ = 2 X₁`, the window of `BlockSum` is exactly the primitive
`(q', p')` with `H ≤ q' < 2H` and `a₁ ≤ p'/q' - P/Q < a₂` (`mem_blockSet_paper`); the area
factor is `V = Q² (a₂ - a₁)` (`V_angleOf`), so (4.3) reads
`∑ w(class)/q'² = (6/π²) (∑ w)/#classes · (a₂ - a₁) log 2 + O((∑ w) errW / Q²)`
(`abs_paper_blockSum_sub_le`): the sum of the radii over the next block is proportional to the
length of the window, which is the hypothesis `hsum` of `sandwich_count`.
-/

open Finset

namespace ConicFarey

variable {Q P Q₀ P₀ : ℤ}

/-- The area factor of the window `[a₁, a₂)` is `Q² (a₂ - a₁)`. -/
lemma V_angleOf (hQ : 0 < Q) {a₁ a₂ : ℝ} (ha₁ : 0 < 1 - a₁ * Q * Q₀) (ha₂ : 0 < 1 - a₂ * Q * Q₀) :
    (angleOf Q Q₀ a₂ - angleOf Q Q₀ a₁) /
        ((1 + (Q₀ : ℝ) / Q * angleOf Q Q₀ a₁) * (1 + (Q₀ : ℝ) / Q * angleOf Q Q₀ a₂)) =
      (Q : ℝ) ^ 2 * (a₂ - a₁) := by
  have hd : angleOf Q Q₀ a₂ - angleOf Q Q₀ a₁ =
      (Q : ℝ) ^ 2 * (a₂ - a₁) / ((1 - a₁ * Q * Q₀) * (1 - a₂ * Q * Q₀)) := by
    rw [angleOf, angleOf, div_sub_div _ _ ha₂.ne' ha₁.ne', eq_div_iff (by positivity)]
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
    ring
  have hD : (1 - a₁ * Q * Q₀) * (1 - a₂ * Q * Q₀) ≠ 0 := by positivity
  rw [hd, one_add_angleOf hQ ha₁, one_add_angleOf hQ ha₂, one_div_mul_one_div,
    div_div_eq_mul_div, div_one, div_mul_cancel₀ _ hD]

lemma angleOf_mono (hQ : 0 < Q) {a₁ a₂ : ℝ} (ha₁ : 0 < 1 - a₁ * Q * Q₀)
    (ha₂ : 0 < 1 - a₂ * Q * Q₀) (h : a₁ ≤ a₂) : angleOf Q Q₀ a₁ ≤ angleOf Q Q₀ a₂ := by
  have hV := V_angleOf hQ ha₁ ha₂
  have hp1 : 0 < 1 + (Q₀ : ℝ) / Q * angleOf Q Q₀ a₁ := by rw [one_add_angleOf hQ ha₁]; positivity
  have hp2 : 0 < 1 + (Q₀ : ℝ) / Q * angleOf Q Q₀ a₂ := by rw [one_add_angleOf hQ ha₂]; positivity
  have h0 : 0 ≤ (Q : ℝ) ^ 2 * (a₂ - a₁) := mul_nonneg (sq_nonneg _) (by linarith)
  rw [← hV] at h0
  have := (div_nonneg_iff.1 h0)
  rcases this with ⟨h1, -⟩ | ⟨-, h2⟩
  · linarith
  · nlinarith [mul_pos hp1 hp2]

/-- **The window is the block `[H, 2H)` times the angle window `[a₁, a₂)`.** -/
theorem mem_blockSet_paper (h : Q * P₀ - P * Q₀ = 1) (hQ : 0 < Q) (hQ₀ : 0 ≤ Q₀) {a₁ a₂ : ℝ}
    (ha₁ : 0 < 1 - a₁ * Q * Q₀) (ha₂ : 0 < 1 - a₂ * Q * Q₀) {H : ℤ} (hH : 1 ≤ H) {M : ℕ}
    (hM : 0 < M) {y : ℤ × ℤ} :
    y ∈ blockSet Q P Q₀ P₀ (angleOf Q Q₀ a₁) (angleOf Q Q₀ a₂) ((H - 1 / 2) / Q)
        (2 * ((H - 1 / 2) / Q)) M ↔
      Int.gcd y.1 y.2 = 1 ∧ (H ≤ y.1 ∧ y.1 < 2 * H) ∧
      (a₁ ≤ (y.2 : ℝ) / y.1 - (P : ℝ) / Q ∧ (y.2 : ℝ) / y.1 - (P : ℝ) / Q < a₂) := by
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hX : 0 ≤ ((H : ℝ) - 1 / 2) / Q := div_nonneg (by linarith) hQR.le
  rw [mem_blockSet_iff h hQ hQ₀ ha₁ ha₂ hX hM]
  have e1 : (Q : ℝ) * (((H : ℝ) - 1 / 2) / Q) = H - 1 / 2 := by field_simp
  have e2 : (Q : ℝ) * (2 * (((H : ℝ) - 1 / 2) / Q)) = 2 * H - 1 := by field_simp
  rw [e1, e2]
  have key : ((H : ℝ) - 1 / 2 < y.1 ∧ (y.1 : ℝ) ≤ 2 * H - 1) ↔ (H ≤ y.1 ∧ y.1 < 2 * H) := by
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : (H : ℝ) - 1 < y.1 := by linarith
      have h2' : (y.1 : ℝ) < 2 * H := by linarith
      have : H - 1 < y.1 := by exact_mod_cast h1'
      have : y.1 < 2 * H := by exact_mod_cast h2'
      omega
    · rintro ⟨h1, h2⟩
      have h2' : y.1 ≤ 2 * H - 1 := by omega
      have : (H : ℝ) ≤ y.1 := by exact_mod_cast h1
      have h3 : (y.1 : ℝ) ≤ ((2 * H - 1 : ℤ) : ℝ) := by exact_mod_cast h2'
      push_cast at h3
      constructor <;> linarith
  rw [key]

/-- **(4.3) in the paper's terms**: the class-weighted sum of `1/q'²` over the primitive points
of the block `[H, 2H)` in the angle window `[a₁, a₂)`. -/
theorem abs_paper_blockSum_sub_le (h : Q * P₀ - P * Q₀ = 1) (hQ : 0 < Q) (hQ₀ : 0 ≤ Q₀)
    {a₁ a₂ : ℝ} (ha₁ : 0 < 1 - a₁ * Q * Q₀) (ha₂ : 0 < 1 - a₂ * Q * Q₀) (ha : a₁ ≤ a₂)
    {H : ℤ} (hX₁ : 1 / (1 - a₂ * Q * Q₀) ≤ ((H : ℝ) - 1 / 2) / Q) {M : ℕ} (hM : 0 < M)
    {K J : ℕ} (hK : 0 < K) (hJ : 0 < J) (w : ℕ × ℕ → ℝ) (hw : ∀ κ, 0 ≤ w κ) :
    |∑ y ∈ blockSet Q P Q₀ P₀ (angleOf Q Q₀ a₁) (angleOf Q Q₀ a₂) ((H - 1 / 2) / Q)
          (2 * ((H - 1 / 2) / Q)) M, w (resN M y) / ((y.1 : ℤ) : ℝ) ^ 2 -
        6 / Real.pi ^ 2 * (∑ κ ∈ primClasses M, w κ) / (primClasses M).card *
          (a₂ - a₁) * Real.log 2| ≤
      (∑ κ ∈ primClasses M, w κ) *
        errW M K J (angleOf Q Q₀ a₁) (angleOf Q Q₀ a₂) ((Q₀ : ℝ) / Q) ((H - 1 / 2) / Q)
          (2 * ((H - 1 / 2) / Q)) / (Q : ℝ) ^ 2 := by
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hα : 0 < 1 + (Q₀ : ℝ) / Q * angleOf Q Q₀ a₁ := by rw [one_add_angleOf hQ ha₁]; positivity
  have hX₁' : 1 + (Q₀ : ℝ) / Q * angleOf Q Q₀ a₂ ≤ ((H : ℝ) - 1 / 2) / Q := by
    rw [one_add_angleOf hQ ha₂]; exact hX₁
  have hX0 : 0 < ((H : ℝ) - 1 / 2) / Q := by
    have : 0 < 1 / (1 - a₂ * Q * Q₀) := by positivity
    linarith
  have key := abs_blockSum_sub_le (P := P) h hQ hQ₀ hα
    (angleOf_mono hQ ha₁ ha₂ ha) hX₁'
    (by linarith : ((H : ℝ) - 1 / 2) / Q ≤ 2 * (((H : ℝ) - 1 / 2) / Q)) hM hK hJ w hw
  rw [V_angleOf hQ ha₁ ha₂,
    show 2 * (((H : ℝ) - 1 / 2) / Q) / (((H : ℝ) - 1 / 2) / Q) = 2 by
      rw [mul_div_assoc, div_self hX0.ne', mul_one]] at key
  have hQ2 : (0 : ℝ) < (Q : ℝ) ^ 2 := by positivity
  rw [le_div_iff₀ hQ2]
  calc |∑ y ∈ blockSet Q P Q₀ P₀ (angleOf Q Q₀ a₁) (angleOf Q Q₀ a₂) ((H - 1 / 2) / Q)
          (2 * ((H - 1 / 2) / Q)) M, w (resN M y) / ((y.1 : ℤ) : ℝ) ^ 2 -
        6 / Real.pi ^ 2 * (∑ κ ∈ primClasses M, w κ) / (primClasses M).card *
          (a₂ - a₁) * Real.log 2| * (Q : ℝ) ^ 2
      = |(Q : ℝ) ^ 2 * ∑ y ∈ blockSet Q P Q₀ P₀ (angleOf Q Q₀ a₁) (angleOf Q Q₀ a₂)
            ((H - 1 / 2) / Q) (2 * ((H - 1 / 2) / Q)) M, w (resN M y) / ((y.1 : ℤ) : ℝ) ^ 2 -
          6 / Real.pi ^ 2 * (∑ κ ∈ primClasses M, w κ) / (primClasses M).card *
            ((Q : ℝ) ^ 2 * (a₂ - a₁)) * Real.log 2| := by
        rw [← abs_of_pos hQ2, ← abs_mul, abs_of_pos hQ2]; congr 1; ring
    _ ≤ _ := key

end ConicFarey
