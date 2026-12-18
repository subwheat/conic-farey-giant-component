/-
Step 4j': the relative error of (4.3) is `O(L^{-1/2})` for windows of width only comparable
to `1/L`: `d₀/L ≤ β - α ≤ d₁/L` (instead of `= 1/L` in `errW_sqrt_le`), as for the windows
`U^±` of Step 5, whose width depends on the class weight and on the radius.
Constant: `C = 4 + 16Γ(1+ΓB)d₁ + 224(1+ΓB)/(c d₀)`.
-/
import ConicFarey.RelAsymp

open Finset

namespace ConicFarey

theorem errW_sqrt_le_wide {Γ B α β γ X s : ℝ} (hγ : 0 ≤ γ) (hγΓ : γ ≤ Γ) (hα : 0 ≤ α)
    (hαβ : α < β) (hβB : β ≤ B) (hX : 1 + Γ * B ≤ X) (hs : 1 ≤ s)
    {d₀ d₁ : ℝ} (hd₀ : 0 < d₀) (hDs₀ : d₀ ≤ (β - α) * s ^ 2)
    (hDs₁ : (β - α) * s ^ 2 ≤ d₁) (hD1 : β - α ≤ 1) (hXs : s ^ 8 ≤ X)
    {M J : ℕ} (hM : 0 < M) (hJs : s ≤ J) (hJ2 : (J : ℝ) ≤ 2 * s) :
    let c := 6 / Real.pi ^ 2 / (2 * (primClasses M).card)
    let V := (β - α) / ((1 + γ * α) * (1 + γ * β))
    errW M 1 J α β γ X (2 * X) ≤
      c * V * ((4 + 16 * Γ * (1 + Γ * B) * d₁ + 224 * (1 + Γ * B) / (c * d₀)) / s) := by
  intro c V
  set D := β - α with hDdef
  have hs0 : 0 < s := by linarith
  have hD : 0 < D := by simp only [D]; linarith
  have hJ : 0 < J := by
    have : (0 : ℝ) < J := by linarith
    exact_mod_cast this
  have hβ0 : 0 < β := by linarith
  have hΓ0 : 0 ≤ Γ := le_trans hγ hγΓ
  have hΓB : 0 ≤ Γ * B := mul_nonneg hΓ0 (by linarith)
  obtain ⟨hc0, -⟩ := classConst_pos_le_one hM
  have hc0' : 0 < c := hc0
  have hV : 0 ≤ c * V := by
    have : 0 ≤ V := by
      simp only [V]; apply div_nonneg (by linarith)
      have := mul_nonneg hγ hα; have := mul_nonneg hγ hβ0.le; positivity
    positivity
  have h0 := errW_rel_simple (M := M) (J := J) hγ hγΓ hα hαβ hβB hD1 hX hM hJ
  have h : errW M 1 J α β γ X (2 * X) ≤ c * V * (4 / J + 2 * J * (1 + Γ * B) *
      (4 * Γ * D + 14 * (2 + Real.log (2 * X)) / (c * D * X))) := h0
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hV)
  have hX0 : 0 < X := by have : 0 < s ^ 8 := by positivity
                         linarith
  -- (2 + log 2X) s⁴ ≤ 4X
  set t := Real.sqrt X with htdef
  have ht2 : t ^ 2 = X := Real.sq_sqrt hX0.le
  have ht : s ^ 4 ≤ t := by
    have := Real.sqrt_le_sqrt hXs
    rwa [show s ^ 8 = (s ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)] at this
  have hs4 : 1 ≤ s ^ 4 := one_le_pow₀ hs
  have ht1 : 1 ≤ t := le_trans hs4 ht
  have hlog : 2 + Real.log (2 * X) ≤ 4 * t := by
    rw [← ht2, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have l2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have lt := Real.log_le_sub_one_of_pos (show 0 < t by linarith)
    push_cast
    linarith
  have hk : (2 + Real.log (2 * X)) * s ^ 4 ≤ 4 * X := by
    have hl0 : 0 ≤ 2 + Real.log (2 * X) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * X by nlinarith); linarith
    calc (2 + Real.log (2 * X)) * s ^ 4 ≤ (4 * t) * t :=
          mul_le_mul hlog ht (by positivity) (by linarith)
      _ = 4 * X := by rw [← ht2]; ring
  have hE : 14 * (2 + Real.log (2 * X)) / (c * D * X) ≤ 56 / (c * d₀ * s ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    apply le_of_mul_le_mul_right _ (show 0 < s ^ 2 by positivity)
    calc 14 * (2 + Real.log (2 * X)) * (c * d₀ * s ^ 2) * s ^ 2 =
          14 * c * d₀ * ((2 + Real.log (2 * X)) * s ^ 4) := by ring
      _ ≤ 14 * c * d₀ * (4 * X) := mul_le_mul_of_nonneg_left hk (by positivity)
      _ ≤ 56 * (c * D * X) * s ^ 2 := by
          rw [show 56 * (c * D * X) * s ^ 2 = 56 * c * X * (D * s ^ 2) by ring]
          have : 0 ≤ 56 * c * X := by positivity
          nlinarith
  have hE0 : 0 ≤ 14 * (2 + Real.log (2 * X)) / (c * D * X) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * X by nlinarith)
    positivity
  have b1 : 4 / (J : ℝ) ≤ 4 / s := div_le_div_of_nonneg_left (by norm_num) hs0 hJs
  have b2 : 2 * J * (1 + Γ * B) * (4 * Γ * D) ≤ 16 * Γ * (1 + Γ * B) * d₁ / s := by
    rw [le_div_iff₀ hs0]
    calc 2 * J * (1 + Γ * B) * (4 * Γ * D) * s ≤ 2 * (2 * s) * (1 + Γ * B) * (4 * Γ * D) * s := by
          have : 0 ≤ (1 + Γ * B) * (4 * Γ * D) * s := by positivity
          nlinarith
      _ = 16 * Γ * (1 + Γ * B) * (D * s ^ 2) := by ring
      _ ≤ 16 * Γ * (1 + Γ * B) * d₁ := by
          apply mul_le_mul_of_nonneg_left hDs₁; positivity
  have b3 : 2 * J * (1 + Γ * B) * (14 * (2 + Real.log (2 * X)) / (c * D * X)) ≤
      224 * (1 + Γ * B) / (c * d₀ * s) := by
    calc 2 * J * (1 + Γ * B) * (14 * (2 + Real.log (2 * X)) / (c * D * X)) ≤
          2 * (2 * s) * (1 + Γ * B) * (56 / (c * d₀ * s ^ 2)) := by
          apply mul_le_mul _ hE hE0 (by positivity)
          have : (0 : ℝ) ≤ 1 + Γ * B := by linarith
          nlinarith
      _ = 224 * (1 + Γ * B) / (c * d₀ * s) := by field_simp; ring
  have e : 4 / (J : ℝ) + 2 * J * (1 + Γ * B) *
      (4 * Γ * D + 14 * (2 + Real.log (2 * X)) / (c * D * X)) =
      4 / J + 2 * J * (1 + Γ * B) * (4 * Γ * D) +
        2 * J * (1 + Γ * B) * (14 * (2 + Real.log (2 * X)) / (c * D * X)) := by ring
  have e2 : (4 + 16 * Γ * (1 + Γ * B) * d₁ + 224 * (1 + Γ * B) / (c * d₀)) / s =
      4 / s + 16 * Γ * (1 + Γ * B) * d₁ / s + 224 * (1 + Γ * B) / (c * d₀ * s) := by
    field_simp
  rw [e, e2]
  linarith

end ConicFarey
