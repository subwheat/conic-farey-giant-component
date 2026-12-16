/-
Step 4e: summing the weighted window over the primitive classes with weights `w`.

With `W* = (6/π²) · (∑_κ w(κ)) / #classes` (as in the paper),
`|∑_κ w(κ) ∑_{window, class κ} 1/(m+γn)² - W* · V · log(X₂/X₁)| ≤ (∑_κ w(κ)) · E`,
where `E` is the (class-independent) error of `Window.lean`. This is (4.3) in the `(m, n)`
coordinates, before the change of basis.
-/
import ConicFarey.Window

open Finset

namespace ConicFarey

/-- The window sum for the class `κ`. -/
noncomputable def windowSum (α β γ X₁ X₂ : ℝ) (M : ℕ) (κ : ℕ × ℕ) : ℝ :=
  ∑ x ∈ tilted α β γ X₂ M κ.1 (κ.2 : ℤ) \ tilted α β γ X₁ M κ.1 (κ.2 : ℤ), wt γ x

/-- The error of `abs_sum_wt_window_sub_le`. -/
noncomputable def errW (M K J : ℕ) (α β γ X₁ X₂ : ℝ) : ℝ :=
  let c := 6 / Real.pi ^ 2 / (2 * (primClasses M).card)
  let V := (β - α) / ((1 + γ * α) * (1 + γ * β))
  let ρ := (X₂ / X₁) ^ ((1 : ℝ) / J)
  let Xj : ℕ → ℝ := fun j => X₁ * ρ ^ j
  c * V * J * ((ρ ^ 2 - 1) - (1 - 1 / ρ ^ 2)) +
    ∑ j ∈ range J, (errT M K α β γ (Xj j) + errT M K α β γ (Xj (j + 1))) / Xj j ^ 2

/-- **(4.3) in the `(m, n)` plane.** -/
theorem abs_classSum_sub_le {α β γ X₁ X₂ : ℝ} (hγ : 0 ≤ γ) (hα : 0 < 1 + γ * α)
    (hαβ : α ≤ β) (hX₁ : 1 + γ * β ≤ X₁) (hX₁₂ : X₁ ≤ X₂) {M : ℕ} (hM : 0 < M)
    {K J : ℕ} (hK : 0 < K) (hJ : 0 < J) (w : ℕ × ℕ → ℝ) (hw : ∀ κ, 0 ≤ w κ) :
    |∑ κ ∈ primClasses M, w κ * windowSum α β γ X₁ X₂ M κ -
        6 / Real.pi ^ 2 * (∑ κ ∈ primClasses M, w κ) / (primClasses M).card *
          ((β - α) / ((1 + γ * α) * (1 + γ * β))) * Real.log (X₂ / X₁)| ≤
      (∑ κ ∈ primClasses M, w κ) * errW M K J α β γ X₁ X₂ := by
  have hcard : (0 : ℝ) < (primClasses M).card := by exact_mod_cast card_primClasses_pos hM
  set V := (β - α) / ((1 + γ * α) * (1 + γ * β))
  set c := 6 / Real.pi ^ 2 / (2 * (primClasses M).card) with hc
  have hmain : 6 / Real.pi ^ 2 * (∑ κ ∈ primClasses M, w κ) / (primClasses M).card * V *
      Real.log (X₂ / X₁) = ∑ κ ∈ primClasses M, w κ * (2 * (c * V) * Real.log (X₂ / X₁)) := by
    rw [← sum_mul, hc]; field_simp
  rw [hmain, ← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun κ hκ => ?_)
  have hprim : Nat.Coprime (Nat.gcd κ.1 (κ.2 : ℤ).natAbs) M := by
    simp only [primClasses, mem_filter] at hκ
    simpa using hκ.2
  have h := abs_sum_wt_window_sub_le hγ hα hαβ hX₁ hX₁₂ hM hprim hK hJ
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw κ)]
  exact mul_le_mul_of_nonneg_left h (hw κ)

end ConicFarey
