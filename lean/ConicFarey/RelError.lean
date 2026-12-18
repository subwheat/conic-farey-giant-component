/-
Step 4i: the relative error of (4.3) with `X₂ = 2X`.

With `D = β - α > 0`, `m = 1 + γα`, `h = D/K` and `c V` the main-term constant,

`errW ≤ c V · (4/J + 2J · R)`,
`R = 4γD(1+γβ)/(K m²) + 4(1+γβ)/X + 2K(1+γβ)(1+4D/K)(2 + log(2X/m))/(c D X)`.

The main term of (4.3) is `2 log 2 · c V`, so the relative error is `(4/J + 2J R)/(2 log 2)`. In
Step 4 (`D ≍ 1/L`, `X ≍ T ≥ L⁴`, `γ < 1`) one has `R = O(1/(K L) + K L log T / T)`; with `K = 1`
and `J ≍ √L` this is `O(L^{-1/2})`.
-/
import ConicFarey.ErrorBound

open Finset

namespace ConicFarey

lemma errU_le {M : ℕ} (hM : 0 < M) {h N : ℝ} (hh : 0 ≤ h) (hN : 1 ≤ N) :
    errU M h N ≤ (1 + 4 * h) * N * (2 + Real.log N) := by
  unfold errU
  have hM1 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    nlinarith
  have hA : h / (2 * (M : ℝ) ^ 2) ≤ h / 2 := by
    apply div_le_div_of_nonneg_left hh (by norm_num); linarith
  have hA0 : 0 ≤ h / (2 * (M : ℝ) ^ 2) := by positivity
  have hl := Real.log_nonneg hN
  have hN0 : 0 ≤ N := by linarith
  have h1 : ((1 + 3 * h) + 2 * (h / (2 * (M : ℝ) ^ 2))) * N * (1 + Real.log N) ≤
      (1 + 4 * h) * N * (1 + Real.log N) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ hN0
    linarith
  have h2 : h / (2 * (M : ℝ) ^ 2) * N ≤ h * N := by
    apply mul_le_mul_of_nonneg_right _ hN0; linarith
  have : (1 + 4 * h) * N * (2 + Real.log N) =
      (1 + 4 * h) * N * (1 + Real.log N) + (1 + 3 * h) * N + h * N := by ring
  rw [this]
  linarith

/-- **Relative error of (4.3)** with `X₂ = 2X`. -/
theorem errW_rel_le {α β γ X : ℝ} (hγ : 0 ≤ γ) (hα : 0 < 1 + γ * α) (hαβ : α < β)
    (hX : 1 + γ * β ≤ X) {M K J : ℕ} (hM : 0 < M) (hK : 0 < K) (hJ : 0 < J) :
    let c := 6 / Real.pi ^ 2 / (2 * (primClasses M).card)
    let V := (β - α) / ((1 + γ * α) * (1 + γ * β))
    let D := β - α
    let m := 1 + γ * α
    errW M K J α β γ X (2 * X) ≤ c * V * (4 / J + 2 * J *
      (4 * γ * D * (1 + γ * β) / (K * m ^ 2) + 4 * (1 + γ * β) / X +
        2 * K * (1 + γ * β) * (1 + 4 * D / K) * (2 + Real.log (2 * X / m)) / (c * D * X))) := by
  intro c V D m
  have hβ0 : 0 < 1 + γ * β := by nlinarith
  have hX0 : 0 < X := by linarith
  have hD : 0 < D := by simp only [D]; linarith
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  have hc : 0 < c := by
    have : (0 : ℝ) < (primClasses M).card := by exact_mod_cast card_primClasses_pos hM
    positivity
  have hm : 0 < m := hα
  have hmX : m ≤ X := by simp only [m]; nlinarith
  have h1 := errW_le (M := M) (K := K) hγ hα hαβ.le hX (by linarith : X ≤ 2 * X) hJ
  have e2 : (2 * X / X - 1) ^ 2 = 1 := by field_simp; ring
  rw [e2] at h1
  -- errT(2X) ≤ c V R X²
  set N := 2 * X / m with hNdef
  have hN : 1 ≤ N := by rw [hNdef, le_div_iff₀ hm]; linarith
  have hU := errU_le hM (h := D / K) (div_nonneg hD.le hKR.le) hN
  have hT : errT M K α β γ (2 * X) ≤
      c * (2 * X) ^ 2 * γ * D ^ 2 / (K * m ^ 3) + 2 * c * D * (2 * X) / m +
        K * ((1 + 4 * (D / K)) * N * (2 + Real.log N)) := by
    unfold errT
    have := mul_le_mul_of_nonneg_left hU hKR.le
    simp only [c, D, m, N] at this ⊢
    linarith
  have hR : c * (2 * X) ^ 2 * γ * D ^ 2 / (K * m ^ 3) + 2 * c * D * (2 * X) / m +
        K * ((1 + 4 * (D / K)) * N * (2 + Real.log N)) =
      c * V * (4 * γ * D * (1 + γ * β) / (K * m ^ 2) + 4 * (1 + γ * β) / X +
        2 * K * (1 + γ * β) * (1 + 4 * D / K) * (2 + Real.log (2 * X / m)) / (c * D * X)) *
        X ^ 2 := by
    have hV : V = D / (m * (1 + γ * β)) := rfl
    rw [hV, hNdef]
    field_simp
    ring
  have h2 : 2 * J * errT M K α β γ (2 * X) / X ^ 2 ≤ c * V * (2 * J *
      (4 * γ * D * (1 + γ * β) / (K * m ^ 2) + 4 * (1 + γ * β) / X +
        2 * K * (1 + γ * β) * (1 + 4 * D / K) * (2 + Real.log (2 * X / m)) / (c * D * X))) := by
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left (hT.trans (le_of_eq hR)) (by positivity : (0 : ℝ) ≤ 2 * J)
    calc 2 * J * errT M K α β γ (2 * X) ≤ 2 * J * (c * V * (4 * γ * D * (1 + γ * β) / (K * m ^ 2) +
          4 * (1 + γ * β) / X + 2 * K * (1 + γ * β) * (1 + 4 * D / K) *
          (2 + Real.log (2 * X / m)) / (c * D * X)) * X ^ 2) := this
      _ = _ := by ring
  have h3 : c * V * (4 * 1 / J) = c * V * (4 / J) := by ring
  rw [h3] at h1
  calc errW M K J α β γ X (2 * X) ≤ c * V * (4 / J) + 2 * J * errT M K α β γ (2 * X) / X ^ 2 := h1
    _ ≤ c * V * (4 / J) + c * V * (2 * J *
      (4 * γ * D * (1 + γ * β) / (K * m ^ 2) + 4 * (1 + γ * β) / X +
        2 * K * (1 + γ * β) * (1 + 4 * D / K) * (2 + Real.log (2 * X / m)) / (c * D * X))) := by
        linarith
    _ = _ := by ring

end ConicFarey
