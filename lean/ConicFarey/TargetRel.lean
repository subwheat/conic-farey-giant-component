import ConicFarey.TargetCount
import ConicFarey.RelError

/-!
# Step 4 for the targets: the relative error

`errT` (the error of one class in a tilted region) relative to the main term `c X² V`:
`errT ≤ c X² V · (γ D m₂/m² + 2 m₂/X + (1 + 4D) m₂ (2 + log(X/m))/(c D X))`
(`errT_rel_le`, with `K = 1`, `D = β - α`, `m = 1 + γα`, `m₂ = 1 + γβ`).  For the targets
near a contact of a spread sequence, `D ≍ 1/L`, `X ≍ T ≥ L⁴`, so the relative error is
`O(1/L + L log T / T) → 0`: the proportion of targets in a thin window is `(1 + o(1)) |U|/|J|`.
`errT_pair_rel_le` does the same for the window `X₁ < · ≤ X₂` of the targets.
-/

open Finset

namespace ConicFarey

/-- **The relative error of one class**, `K = 1`. -/
theorem errT_rel_le {α β γ X : ℝ} (hγ : 0 ≤ γ) (hα : 0 < 1 + γ * α) (hαβ : α < β)
    (hX : 1 + γ * α ≤ X) {M : ℕ} (hM : 0 < M) :
    let c := 6 / Real.pi ^ 2 / (2 * (primClasses M).card)
    let D := β - α
    let m := 1 + γ * α
    let m₂ := 1 + γ * β
    errT M 1 α β γ X ≤ c * X ^ 2 * (D / (m * m₂)) *
      (γ * D * m₂ / m ^ 2 + 2 * m₂ / X + (1 + 4 * D) * m₂ * (2 + Real.log (X / m)) / (c * D * X)) := by
  intro c D m m₂
  have hD : 0 < D := by simp only [D]; linarith
  have hm : 0 < m := hα
  have hm₂ : 0 < m₂ := by
    have : γ * α ≤ γ * β := mul_le_mul_of_nonneg_left hαβ.le hγ
    simp only [m₂]; linarith
  have hX0 : 0 < X := by linarith
  have hc : 0 < c := by
    have : (0 : ℝ) < (primClasses M).card := by exact_mod_cast card_primClasses_pos hM
    positivity
  have hN : 1 ≤ X / m := by rw [le_div_iff₀ hm]; linarith
  have hU := errU_le hM (h := D / 1) (by simp; exact hD.le) hN
  unfold errT
  simp only [Nat.cast_one, one_mul, div_one] at hU ⊢
  have e : c * X ^ 2 * (D / (m * m₂)) *
      (γ * D * m₂ / m ^ 2 + 2 * m₂ / X + (1 + 4 * D) * m₂ * (2 + Real.log (X / m)) / (c * D * X)) =
      c * X ^ 2 * γ * D ^ 2 / m ^ 3 + 2 * c * D * X / m + (1 + 4 * D) * (X / m) *
        (2 + Real.log (X / m)) := by
    field_simp
  rw [e]
  have : c * X ^ 2 * γ * D ^ 2 / m ^ 3 = c * X ^ 2 * γ * (β - α) ^ 2 / (1 + γ * α) ^ 3 := rfl
  simp only [D, m] at hU this ⊢
  linarith

/-- The window of the targets: `errT(X₁) + errT(X₂)` relative to `c (X₂² - X₁²) V`, for
`X₂ ≥ (1 + λ) X₁` (`λ > 0`, the targets fill `b R ≤ q < b' R`). -/
theorem errT_pair_rel_le {α β γ X₁ X₂ lam : ℝ} (hγ : 0 ≤ γ) (hα : 0 < 1 + γ * α) (hαβ : α < β)
    (hX : 1 + γ * α ≤ X₁) (hlam : 0 < lam) (hX₂ : (1 + lam) * X₁ ≤ X₂) {M : ℕ} (hM : 0 < M) :
    let c := 6 / Real.pi ^ 2 / (2 * (primClasses M).card)
    let D := β - α
    let m := 1 + γ * α
    let m₂ := 1 + γ * β
    errT M 1 α β γ X₁ + errT M 1 α β γ X₂ ≤ c * (X₂ ^ 2 - X₁ ^ 2) * (D / (m * m₂)) *
      ((1 + 1 / lam) * (γ * D * m₂ / m ^ 2 + 2 * m₂ / X₁ +
        (1 + 4 * D) * m₂ * (2 + Real.log (X₂ / m)) / (c * D * X₁))) := by
  intro c D m m₂
  have hD : 0 < D := by simp only [D]; linarith
  have hm : 0 < m := hα
  have hm₂ : 0 < m₂ := by
    have : γ * α ≤ γ * β := mul_le_mul_of_nonneg_left hαβ.le hγ
    simp only [m₂]; linarith
  have hX0 : 0 < X₁ := by linarith
  have hX12 : X₁ ≤ X₂ := by nlinarith
  have hX20 : 0 < X₂ := by linarith
  have hc : 0 < c := by
    have : (0 : ℝ) < (primClasses M).card := by exact_mod_cast card_primClasses_pos hM
    positivity
  have h1 := errT_rel_le hγ hα hαβ hX hM
  have h2 := errT_rel_le hγ hα hαβ (hX.trans hX12) hM
  simp only at h1 h2
  set E := γ * D * m₂ / m ^ 2 + 2 * m₂ / X₁ +
    (1 + 4 * D) * m₂ * (2 + Real.log (X₂ / m)) / (c * D * X₁) with hE
  have hl1 : 0 ≤ Real.log (X₁ / m) := Real.log_nonneg (by rw [le_div_iff₀ hm]; linarith)
  have hlog : Real.log (X₁ / m) ≤ Real.log (X₂ / m) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hX12 hm.le)
  have hE1 : γ * D * m₂ / m ^ 2 + 2 * m₂ / X₁ +
      (1 + 4 * D) * m₂ * (2 + Real.log (X₁ / m)) / (c * D * X₁) ≤ E := by
    rw [hE]
    have : (1 + 4 * D) * m₂ * (2 + Real.log (X₁ / m)) / (c * D * X₁) ≤
        (1 + 4 * D) * m₂ * (2 + Real.log (X₂ / m)) / (c * D * X₁) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hE2 : γ * D * m₂ / m ^ 2 + 2 * m₂ / X₂ +
      (1 + 4 * D) * m₂ * (2 + Real.log (X₂ / m)) / (c * D * X₂) ≤ E := by
    rw [hE]
    have a : 2 * m₂ / X₂ ≤ 2 * m₂ / X₁ := div_le_div_of_nonneg_left (by positivity) hX0 hX12
    have b : (1 + 4 * D) * m₂ * (2 + Real.log (X₂ / m)) / (c * D * X₂) ≤
        (1 + 4 * D) * m₂ * (2 + Real.log (X₂ / m)) / (c * D * X₁) :=
      div_le_div_of_nonneg_left (by have := hl1.trans hlog; positivity) (by positivity)
        (by nlinarith [mul_pos hc hD])
    linarith
  have hE0 : 0 ≤ E := by
    rw [hE]; have := hl1.trans hlog; positivity
  have hV : 0 ≤ c * (D / (m * m₂)) := by positivity
  -- X₁² + X₂² ≤ (1 + 1/λ)(X₂² - X₁²)
  have hsq : X₁ ^ 2 + X₂ ^ 2 ≤ (1 + 1 / lam) * (X₂ ^ 2 - X₁ ^ 2) := by
    have hX2sq : (1 + lam) ^ 2 * X₁ ^ 2 ≤ X₂ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hX₂ 2; nlinarith
    rw [show (1 + 1 / lam) * (X₂ ^ 2 - X₁ ^ 2) = (X₂ ^ 2 - X₁ ^ 2) + (X₂ ^ 2 - X₁ ^ 2) / lam by
      field_simp]
    have : 2 * X₁ ^ 2 ≤ (X₂ ^ 2 - X₁ ^ 2) / lam := by
      rw [le_div_iff₀ hlam]; nlinarith [sq_nonneg X₁, sq_nonneg lam]
    linarith
  calc errT M 1 α β γ X₁ + errT M 1 α β γ X₂
      ≤ c * X₁ ^ 2 * (D / (m * m₂)) * E + c * X₂ ^ 2 * (D / (m * m₂)) * E := by
        apply add_le_add
        · exact h1.trans (mul_le_mul_of_nonneg_left hE1 (by positivity))
        · exact h2.trans (mul_le_mul_of_nonneg_left hE2 (by positivity))
    _ = c * (D / (m * m₂)) * E * (X₁ ^ 2 + X₂ ^ 2) := by ring
    _ ≤ c * (D / (m * m₂)) * E * ((1 + 1 / lam) * (X₂ ^ 2 - X₁ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by ring

end ConicFarey
