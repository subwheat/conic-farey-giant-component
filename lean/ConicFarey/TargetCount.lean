import ConicFarey.PaperWindow

/-!
# Step 4 for the targets: one class, no weight

The targets near a contact `s = P/Q` are counted with the class `κ₀` alone and without the
weight `1/q'²`: the number of primitive points of one class in the window
`{Q X₁ < q' ≤ Q X₂, p'/q' - P/Q ∈ [a₁, a₂)}` is `c (a₂ - a₁) ((Q X₂)² - (Q X₁)²)` up to
`errT(X₁) + errT(X₂)` (`abs_card_img_paper_sub_le`), so the proportion of targets in a thin
window `U` is `|U|/|J|` up to a relative error that tends to `0`.
-/

open Finset

namespace ConicFarey

variable {Q P Q₀ P₀ : ℤ}

/-- The number of points of one class in the window, in the `(m, n)` plane. -/
theorem abs_card_img_sub_le (h : Q * P₀ - P * Q₀ = 1) {α β X₁ X₂ γ : ℝ}
    (hγ : 0 ≤ γ) (hα : 0 < 1 + γ * α) (hαβ : α ≤ β) (hX₁ : 1 + γ * β ≤ X₁) (hX₁₂ : X₁ ≤ X₂)
    {M : ℕ} (hM : 0 < M) {κ : ℕ × ℕ} (hκ : κ ∈ primClasses M) {K : ℕ} (hK : 0 < K) :
    |(((tilted α β γ X₂ M κ.1 (κ.2 : ℤ)) \ (tilted α β γ X₁ M κ.1 (κ.2 : ℤ))).card : ℝ) -
        6 / Real.pi ^ 2 / (2 * (primClasses M).card) * (X₂ ^ 2 - X₁ ^ 2) *
          ((β - α) / ((1 + γ * α) * (1 + γ * β)))| ≤
      errT M K α β γ X₁ + errT M K α β γ X₂ := by
  have hprim : Nat.Coprime (Nat.gcd κ.1 (κ.2 : ℤ).natAbs) M := by
    simp only [primClasses, mem_filter] at hκ
    simpa using hκ.2
  have hsub := tilted_mono (M := M) (a := κ.1) (b := (κ.2 : ℤ)) (α := α) (β := β) hγ hα hX₁₂
  have hcs : ((tilted α β γ X₂ M κ.1 (κ.2 : ℤ) \ tilted α β γ X₁ M κ.1 (κ.2 : ℤ)).card : ℝ) =
      (tilted α β γ X₂ M κ.1 (κ.2 : ℤ)).card - (tilted α β γ X₁ M κ.1 (κ.2 : ℤ)).card := by
    have e := card_sdiff_add_card_eq_card hsub
    have : ((tilted α β γ X₂ M κ.1 (κ.2 : ℤ) \ tilted α β γ X₁ M κ.1 (κ.2 : ℤ)).card : ℝ) +
        (tilted α β γ X₁ M κ.1 (κ.2 : ℤ)).card = (tilted α β γ X₂ M κ.1 (κ.2 : ℤ)).card := by
      exact_mod_cast e
    linarith
  rw [hcs]
  have h1 := abs_card_tilted_sub_le hγ hα hαβ hX₁ hM hprim hK
  have h2 := abs_card_tilted_sub_le hγ hα hαβ (hX₁.trans hX₁₂) hM hprim hK
  rw [abs_le] at h1 h2 ⊢
  simp only [errT] at *
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- **In the paper's terms**: one class `κ`, the window `q' ∈ (Q X₁, Q X₂]`,
`p'/q' - P/Q ∈ [a₁, a₂)`; main term `c (a₂ - a₁)((Q X₂)² - (Q X₁)²)`. -/
theorem abs_card_img_paper_sub_le (h : Q * P₀ - P * Q₀ = 1) (hQ : 0 < Q) (hQ₀ : 0 ≤ Q₀)
    {a₁ a₂ X₁ X₂ : ℝ} (ha₁ : 0 < 1 - a₁ * Q * Q₀) (ha₂ : 0 < 1 - a₂ * Q * Q₀) (ha : a₁ ≤ a₂)
    (hX₁ : 1 / (1 - a₂ * Q * Q₀) ≤ X₁) (hX₁₂ : X₁ ≤ X₂) {M : ℕ} (hM : 0 < M) {κ : ℕ × ℕ}
    (hκ : κ ∈ primClasses M) {K : ℕ} (hK : 0 < K) :
    |((img Q P Q₀ P₀ (angleOf Q Q₀ a₁) (angleOf Q Q₀ a₂) X₁ X₂ M κ).card : ℝ) -
        6 / Real.pi ^ 2 / (2 * (primClasses M).card) * (a₂ - a₁) *
          (((Q : ℝ) * X₂) ^ 2 - ((Q : ℝ) * X₁) ^ 2)| ≤
      errT M K (angleOf Q Q₀ a₁) (angleOf Q Q₀ a₂) ((Q₀ : ℝ) / Q) X₁ +
        errT M K (angleOf Q Q₀ a₁) (angleOf Q Q₀ a₂) ((Q₀ : ℝ) / Q) X₂ := by
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hγ : 0 ≤ (Q₀ : ℝ) / Q := div_nonneg (by exact_mod_cast hQ₀) hQR.le
  have hα : 0 < 1 + (Q₀ : ℝ) / Q * angleOf Q Q₀ a₁ := by rw [one_add_angleOf hQ ha₁]; positivity
  have hX₁' : 1 + (Q₀ : ℝ) / Q * angleOf Q Q₀ a₂ ≤ X₁ := by rw [one_add_angleOf hQ ha₂]; exact hX₁
  have key := abs_card_img_sub_le h hγ hα (angleOf_mono hQ ha₁ ha₂ ha) hX₁' hX₁₂ hM hκ hK
  rw [V_angleOf hQ ha₁ ha₂] at key
  have hcard : (img Q P Q₀ P₀ (angleOf Q Q₀ a₁) (angleOf Q Q₀ a₂) X₁ X₂ M κ).card =
      ((tilted (angleOf Q Q₀ a₁) (angleOf Q Q₀ a₂) ((Q₀ : ℝ) / Q) X₂ M κ.1 (κ.2 : ℤ)) \
        (tilted (angleOf Q Q₀ a₁) (angleOf Q Q₀ a₂) ((Q₀ : ℝ) / Q) X₁ M κ.1 (κ.2 : ℤ))).card := by
    rw [img, card_image_of_injective _ (fun x x' hx => emb_injective (toNew_injective h hx))]
  rw [hcard]
  convert key using 3
  ring

end ConicFarey
