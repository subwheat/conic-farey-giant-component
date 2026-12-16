/-
Step 4h: a simple bound for the error of (4.3).

`errW ≤ c V · 4 (X₂/X₁ - 1)²/J + 2 J · errT(X₂)/X₁²`.

The first term comes from Bernoulli's inequality `ρ = (X₂/X₁)^(1/J) ≤ 1 + (X₂/X₁ - 1)/J`; the
second from the monotonicity of `errT` on `[X₁, X₂]`. With `X₂ = 2X₁` the main term of (4.3)
is `2 log 2 · c V`, so the relative error is at most `2/(J log 2) + J errT(2X₁)/(log 2 · c V X₁²)`.
-/
import ConicFarey.Angle
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open Finset

namespace ConicFarey

lemma errU_nonneg {M : ℕ} {h N : ℝ} (hh : 0 ≤ h) (hN : 1 ≤ N) : 0 ≤ errU M h N := by
  unfold errU
  have := Real.log_nonneg hN
  have : 0 ≤ h / (2 * (M : ℝ) ^ 2) := by positivity
  positivity

lemma errT_mono {M K : ℕ} {α β γ X X' : ℝ} (hγ : 0 ≤ γ) (hα : 0 < 1 + γ * α) (hαβ : α ≤ β)
    (hX : 1 + γ * α ≤ X) (hXX : X ≤ X') : errT M K α β γ X ≤ errT M K α β γ X' := by
  unfold errT
  have hc : 0 ≤ 6 / Real.pi ^ 2 / (2 * ((primClasses M).card : ℝ)) := by positivity
  have hba : 0 ≤ β - α := by linarith
  have hX0 : 0 ≤ X := by linarith
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h1 : 6 / Real.pi ^ 2 / (2 * ((primClasses M).card : ℝ)) * X ^ 2 * γ * (β - α) ^ 2 /
      (K * (1 + γ * α) ^ 3) ≤ 6 / Real.pi ^ 2 / (2 * ((primClasses M).card : ℝ)) * X' ^ 2 * γ *
      (β - α) ^ 2 / (K * (1 + γ * α) ^ 3) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : X ^ 2 ≤ X' ^ 2 := pow_le_pow_left₀ hX0 hXX 2
    have := mul_le_mul_of_nonneg_left this hc
    have := mul_le_mul_of_nonneg_right this hγ
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have h2 : 2 * (6 / Real.pi ^ 2 / (2 * ((primClasses M).card : ℝ))) * (β - α) * X / (1 + γ * α) ≤
      2 * (6 / Real.pi ^ 2 / (2 * ((primClasses M).card : ℝ))) * (β - α) * X' / (1 + γ * α) := by
    apply div_le_div_of_nonneg_right _ hα.le
    exact mul_le_mul_of_nonneg_left hXX (by positivity)
  have h3 : (K : ℝ) * errU M ((β - α) / K) (X / (1 + γ * α)) ≤
      K * errU M ((β - α) / K) (X' / (1 + γ * α)) := by
    apply mul_le_mul_of_nonneg_left _ hK
    apply errU_mono (div_nonneg hba hK)
    · rw [le_div_iff₀ hα]; linarith
    · exact div_le_div_of_nonneg_right hXX hα.le
  linarith

lemma errT_nonneg {M K : ℕ} {α β γ X : ℝ} (hγ : 0 ≤ γ) (hα : 0 < 1 + γ * α) (hαβ : α ≤ β)
    (hX : 1 + γ * α ≤ X) : 0 ≤ errT M K α β γ X := by
  unfold errT
  have hba : 0 ≤ β - α := by linarith
  have hX0 : 0 ≤ X := by linarith
  have := errU_nonneg (M := M) (div_nonneg hba (Nat.cast_nonneg K))
    (by rw [le_div_iff₀ hα]; linarith : (1 : ℝ) ≤ X / (1 + γ * α))
  positivity

/-- **Simple bound for the error of (4.3).** -/
theorem errW_le {α β γ X₁ X₂ : ℝ} (hγ : 0 ≤ γ) (hα : 0 < 1 + γ * α) (hαβ : α ≤ β)
    (hX₁ : 1 + γ * β ≤ X₁) (hX₁₂ : X₁ ≤ X₂) {M K J : ℕ} (hJ : 0 < J) :
    errW M K J α β γ X₁ X₂ ≤
      6 / Real.pi ^ 2 / (2 * (primClasses M).card) * ((β - α) / ((1 + γ * α) * (1 + γ * β))) *
          (4 * (X₂ / X₁ - 1) ^ 2 / J) +
        2 * J * errT M K α β γ X₂ / X₁ ^ 2 := by
  unfold errW
  dsimp only
  set c := 6 / Real.pi ^ 2 / (2 * ((primClasses M).card : ℝ)) with hc
  set V := (β - α) / ((1 + γ * α) * (1 + γ * β)) with hV
  set ρ := (X₂ / X₁) ^ ((1 : ℝ) / J) with hρ
  have hβ0 : 0 < 1 + γ * β := by nlinarith
  have hm : 1 + γ * α ≤ 1 + γ * β := by nlinarith
  have hX₁0 : 0 < X₁ := by linarith
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  have hr0 : 0 < X₂ / X₁ := div_pos (by linarith) hX₁0
  have hr1 : 1 ≤ X₂ / X₁ := (one_le_div hX₁0).2 hX₁₂
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hr0 _
  have hρ1 : 1 ≤ ρ := Real.one_le_rpow hr1 (by positivity)
  have hρJ : ρ ^ J = X₂ / X₁ := by
    rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le, one_div, inv_mul_cancel₀ hJR.ne',
      Real.rpow_one]
  have hc0 : 0 ≤ c := by positivity
  have hV0 : 0 ≤ V := div_nonneg (by linarith) (by positivity)
  -- Bernoulli
  have hbern : ρ - 1 ≤ (X₂ / X₁ - 1) / J := by
    have := rpow_one_add_le_one_add_mul_self (s := X₂ / X₁ - 1) (by linarith)
      (p := 1 / J) (by positivity) (by rw [div_le_one hJR]; exact_mod_cast hJ)
    simp only [add_sub_cancel] at this
    rw [hρ]; linarith [show 1 / (J : ℝ) * (X₂ / X₁ - 1) = (X₂ / X₁ - 1) / J by ring]
  have hsq : (ρ ^ 2 - 1) - (1 - 1 / ρ ^ 2) ≤ 4 * (X₂ / X₁ - 1) ^ 2 / J ^ 2 := by
    have e : (ρ ^ 2 - 1) - (1 - 1 / ρ ^ 2) = (ρ - 1 / ρ) ^ 2 := by field_simp
    have h1 : 0 ≤ ρ - 1 / ρ := by
      rw [sub_nonneg, div_le_iff₀ hρ0]; nlinarith
    have h2 : ρ - 1 / ρ ≤ 2 * ((X₂ / X₁ - 1) / J) := by
      have : ρ - 1 / ρ ≤ 2 * (ρ - 1) := by
        have hinv : 2 - ρ ≤ 1 / ρ := by rw [le_div_iff₀ hρ0]; nlinarith
        linarith
      linarith
    rw [e]
    calc (ρ - 1 / ρ) ^ 2 ≤ (2 * ((X₂ / X₁ - 1) / J)) ^ 2 := pow_le_pow_left₀ h1 h2 2
      _ = 4 * (X₂ / X₁ - 1) ^ 2 / J ^ 2 := by field_simp; ring
  have hterm1 : c * V * J * ((ρ ^ 2 - 1) - (1 - 1 / ρ ^ 2)) ≤ c * V * (4 * (X₂ / X₁ - 1) ^ 2 / J) := by
    calc c * V * J * ((ρ ^ 2 - 1) - (1 - 1 / ρ ^ 2)) ≤ c * V * J * (4 * (X₂ / X₁ - 1) ^ 2 / J ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = c * V * (4 * (X₂ / X₁ - 1) ^ 2 / J) := by field_simp
  -- the slices lie in `[X₁, X₂]`
  have hXj_ge : ∀ j : ℕ, X₁ ≤ (X₁ * ρ ^ j) := fun j => by
    exact le_mul_of_one_le_right hX₁0.le (one_le_pow₀ hρ1)
  have hXj_le : ∀ j : ℕ, j ≤ J → (X₁ * ρ ^ j) ≤ X₂ := fun j hj => by
    have : ρ ^ j ≤ ρ ^ J := pow_le_pow_right₀ hρ1 hj
    rw [hρJ] at this
    calc X₁ * ρ ^ j ≤ X₁ * (X₂ / X₁) := mul_le_mul_of_nonneg_left this hX₁0.le
      _ = X₂ := by field_simp
  have hm1 : 1 + γ * α ≤ X₁ := by linarith
  have hE0 : 0 ≤ errT M K α β γ X₂ := errT_nonneg hγ hα hαβ (by linarith)
  have hterm2 : ∑ j ∈ range J, (errT M K α β γ ((X₁ * ρ ^ j)) + errT M K α β γ ((X₁ * ρ ^ (j + 1)))) / (X₁ * ρ ^ j) ^ 2 ≤
      2 * J * errT M K α β γ X₂ / X₁ ^ 2 := by
    have hpt : ∀ j ∈ range J, (errT M K α β γ ((X₁ * ρ ^ j)) + errT M K α β γ ((X₁ * ρ ^ (j + 1)))) / (X₁ * ρ ^ j) ^ 2 ≤
        2 * errT M K α β γ X₂ / X₁ ^ 2 := by
      intro j hj
      have hjJ := mem_range.1 hj
      have e1 := errT_mono (M := M) (K := K) hγ hα hαβ (hm1.trans (hXj_ge j)) (hXj_le j hjJ.le)
      have e2 := errT_mono (M := M) (K := K) hγ hα hαβ (hm1.trans (hXj_ge (j + 1)))
        (hXj_le (j + 1) hjJ)
      have e0 := errT_nonneg (M := M) (K := K) hγ hα hαβ (hm1.trans (hXj_ge j))
      have e0' := errT_nonneg (M := M) (K := K) hγ hα hαβ (hm1.trans (hXj_ge (j + 1)))
      have hX2 : X₁ ^ 2 ≤ (X₁ * ρ ^ j) ^ 2 := pow_le_pow_left₀ hX₁0.le (hXj_ge j) 2
      calc (errT M K α β γ ((X₁ * ρ ^ j)) + errT M K α β γ ((X₁ * ρ ^ (j + 1)))) / (X₁ * ρ ^ j) ^ 2
          ≤ (errT M K α β γ ((X₁ * ρ ^ j)) + errT M K α β γ ((X₁ * ρ ^ (j + 1)))) / X₁ ^ 2 :=
            div_le_div_of_nonneg_left (by linarith) (by positivity) hX2
        _ ≤ 2 * errT M K α β γ X₂ / X₁ ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
    calc _ ≤ ∑ _j ∈ range J, 2 * errT M K α β γ X₂ / X₁ ^ 2 := sum_le_sum hpt
      _ = 2 * J * errT M K α β γ X₂ / X₁ ^ 2 := by
        rw [sum_const, card_range, nsmul_eq_mul]; ring
  linarith

end ConicFarey
