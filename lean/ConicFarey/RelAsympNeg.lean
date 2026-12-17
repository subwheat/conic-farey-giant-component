/-
Step 4j'': the uniform `O(L^{-1/2})` relative error for windows that straddle the centre
`s = P/Q` (`α < 0 < β` in the `(m, n)` plane), as the windows `U^±` of Step 5 do: the condition
`0 ≤ α` of `errW_rel_simple` is replaced by `1 + γα ≥ 1/2` (`m ≥ 1/2` costs a factor `4`
on the first term, and `log(2X/m) ≤ log 4X`).
-/
import ConicFarey.RelAsympWide

open Finset

namespace ConicFarey

theorem errW_rel_simple_neg {Γ B α β γ X : ℝ} (hγ : 0 ≤ γ) (hγΓ : γ ≤ Γ) (hm : 1 / 2 ≤ 1 + γ * α) (hβ0 : 0 ≤ β)
    (hαβ : α < β) (hβB : β ≤ B) (hD1 : β - α ≤ 1) (hX : 1 + Γ * B ≤ X)
    {M J : ℕ} (hM : 0 < M) (hJ : 0 < J) :
    let c := 6 / Real.pi ^ 2 / (2 * (primClasses M).card)
    let V := (β - α) / ((1 + γ * α) * (1 + γ * β))
    let D := β - α
    errW M 1 J α β γ X (2 * X) ≤ c * V * (4 / J + 2 * J * (1 + Γ * B) *
      (16 * Γ * D + 14 * (2 + Real.log (4 * X)) / (c * D * X))) := by
  intro c V D
  have hΓ0 : 0 ≤ Γ := le_trans hγ hγΓ
  have hγβ : γ * β ≤ Γ * B := mul_le_mul hγΓ hβB hβ0 hΓ0
  have hΓB : 0 ≤ Γ * B := le_trans (mul_nonneg hγ hβ0) hγβ
  have hγβ0 : 0 ≤ γ * β := mul_nonneg hγ hβ0
  have hγαβ : γ * α ≤ γ * β := mul_le_mul_of_nonneg_left hαβ.le hγ
  set m := 1 + γ * α with hmdef
  have hm1 : 1 / 2 ≤ m := hm
  have hX' : 1 + γ * β ≤ X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hmX : m ≤ X := by linarith
  have hD : 0 < D := by simp only [D]; linarith
  obtain ⟨hc0, hc1⟩ := classConst_pos_le_one hM
  have hc0' : 0 < c := hc0
  have hcD : c * D ≤ 1 := by
    have : c * D ≤ 1 * 1 := mul_le_mul hc1 hD1 hD.le zero_le_one
    linarith
  have hV : 0 ≤ c * V := by
    have : 0 ≤ V := by
      simp only [V]; apply div_nonneg (by linarith); apply mul_nonneg <;> linarith
    positivity
  have h0 := errW_rel_le (M := M) (K := 1) (J := J) hγ (by linarith) hαβ hX' hM one_pos hJ
  simp only [Nat.cast_one] at h0
  have h : errW M 1 J α β γ X (2 * X) ≤ c * V * (4 / J + 2 * J *
      (4 * γ * D * (1 + γ * β) / (1 * m ^ 2) + 4 * (1 + γ * β) / X +
        2 * 1 * (1 + γ * β) * (1 + 4 * D / 1) * (2 + Real.log (2 * X / m)) / (c * D * X))) := h0
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hV)
  apply add_le_add_right
  rw [mul_assoc (2 * (J : ℝ)) (1 + Γ * B)]
  have hJ0 : (0 : ℝ) ≤ 2 * J := by positivity
  apply mul_le_mul_of_nonneg_left _ hJ0
  have hcDX : 0 < c * D * X := by positivity
  have hlog2 : 0 ≤ Real.log (4 * X) := Real.log_nonneg (by linarith)
  have hlogm0 : 0 ≤ Real.log (2 * X / m) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hlogm : Real.log (2 * X / m) ≤ Real.log (4 * X) := by
    apply Real.log_le_log (div_pos (by linarith) (by linarith))
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have t1 : 4 * γ * D * (1 + γ * β) / (1 * m ^ 2) ≤ (1 + Γ * B) * (16 * Γ * D) := by
    have hm2 : 1 / 4 ≤ 1 * m ^ 2 := by
      have : (1 / 2 : ℝ) ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (by norm_num) hm1 2
      linarith
    have hnum : 0 ≤ 4 * γ * D * (1 + γ * β) := by positivity
    have e : γ * (1 + γ * β) ≤ Γ * (1 + Γ * B) := mul_le_mul hγΓ (by linarith) (by linarith) hΓ0
    have e2 : 16 * D * (γ * (1 + γ * β)) ≤ 16 * D * (Γ * (1 + Γ * B)) :=
      mul_le_mul_of_nonneg_left e (by positivity)
    calc 4 * γ * D * (1 + γ * β) / (1 * m ^ 2) ≤ 4 * γ * D * (1 + γ * β) / (1 / 4) :=
          div_le_div_of_nonneg_left hnum (by norm_num) hm2
      _ = 16 * D * (γ * (1 + γ * β)) := by ring
      _ ≤ 16 * D * (Γ * (1 + Γ * B)) := e2
      _ = (1 + Γ * B) * (16 * Γ * D) := by ring
  have t2 : 4 * (1 + γ * β) / X ≤ 4 * (1 + Γ * B) * (2 + Real.log (4 * X)) / (c * D * X) := by
    rw [div_le_div_iff₀ hX0 hcDX]
    have a1 : 4 * (1 + γ * β) * (c * D * X) ≤ 4 * (1 + Γ * B) * (1 * X) := by
      have := mul_le_mul_of_nonneg_left hcD (by positivity : (0 : ℝ) ≤ 4 * (1 + γ * β) * X)
      nlinarith
    have a2 : 4 * (1 + Γ * B) * (1 * X) ≤ 4 * (1 + Γ * B) * (2 + Real.log (4 * X)) * X := by
      have : (0 : ℝ) ≤ 4 * (1 + Γ * B) * X := by positivity
      nlinarith
    linarith
  have t3 : 2 * 1 * (1 + γ * β) * (1 + 4 * D / 1) * (2 + Real.log (2 * X / m)) / (c * D * X) ≤
      10 * (1 + Γ * B) * (2 + Real.log (4 * X)) / (c * D * X) := by
    apply div_le_div_of_nonneg_right _ hcDX.le
    have n1 : 1 + 4 * D / 1 ≤ 5 := by linarith
    have p1 : 2 * 1 * (1 + γ * β) ≤ 2 * 1 * (1 + Γ * B) := by linarith
    calc 2 * 1 * (1 + γ * β) * (1 + 4 * D / 1) * (2 + Real.log (2 * X / m))
        ≤ 2 * 1 * (1 + Γ * B) * 5 * (2 + Real.log (4 * X)) := by
          apply mul_le_mul _ (by linarith) (by linarith) (by positivity)
          exact mul_le_mul p1 n1 (by positivity) (by positivity)
      _ = 10 * (1 + Γ * B) * (2 + Real.log (4 * X)) := by ring
  have e : (1 + Γ * B) * (16 * Γ * D + 14 * (2 + Real.log (4 * X)) / (c * D * X)) =
      (1 + Γ * B) * (16 * Γ * D) + 4 * (1 + Γ * B) * (2 + Real.log (4 * X)) / (c * D * X) +
        10 * (1 + Γ * B) * (2 + Real.log (4 * X)) / (c * D * X) := by ring
  rw [e]
  linarith

theorem errW_sqrt_le_neg {Γ B α β γ X s : ℝ} (hγ : 0 ≤ γ) (hγΓ : γ ≤ Γ) (hm : 1 / 2 ≤ 1 + γ * α) (hβ0' : 0 ≤ β)
    (hαβ : α < β) (hβB : β ≤ B) (hX : 1 + Γ * B ≤ X) (hs : 1 ≤ s)
    {d₀ d₁ : ℝ} (hd₀ : 0 < d₀) (hDs₀ : d₀ ≤ (β - α) * s ^ 2)
    (hDs₁ : (β - α) * s ^ 2 ≤ d₁) (hD1 : β - α ≤ 1) (hXs : s ^ 8 ≤ X)
    {M J : ℕ} (hM : 0 < M) (hJs : s ≤ J) (hJ2 : (J : ℝ) ≤ 2 * s) :
    let c := 6 / Real.pi ^ 2 / (2 * (primClasses M).card)
    let V := (β - α) / ((1 + γ * α) * (1 + γ * β))
    errW M 1 J α β γ X (2 * X) ≤
      c * V * ((4 + 64 * Γ * (1 + Γ * B) * d₁ + 224 * (1 + Γ * B) / (c * d₀)) / s) := by
  intro c V
  set D := β - α with hDdef
  have hs0 : 0 < s := by linarith
  have hD : 0 < D := by simp only [D]; linarith
  have hJ : 0 < J := by
    have : (0 : ℝ) < J := by linarith
    exact_mod_cast this
  have hΓ0 : 0 ≤ Γ := le_trans hγ hγΓ
  have hΓB : 0 ≤ Γ * B := mul_nonneg hΓ0 (by linarith)
  obtain ⟨hc0, -⟩ := classConst_pos_le_one hM
  have hc0' : 0 < c := hc0
  have hV : 0 ≤ c * V := by
    have : 0 ≤ V := by
      simp only [V]; apply div_nonneg (by linarith)
      have := mul_nonneg hγ hβ0'; apply mul_nonneg <;> linarith
    positivity
  have h0 := errW_rel_simple_neg (M := M) (J := J) hγ hγΓ hm hβ0' hαβ hβB hD1 hX hM hJ
  have h : errW M 1 J α β γ X (2 * X) ≤ c * V * (4 / J + 2 * J * (1 + Γ * B) *
      (16 * Γ * D + 14 * (2 + Real.log (4 * X)) / (c * D * X))) := h0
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
  have hlog : 2 + Real.log (4 * X) ≤ 4 * t := by
    rw [← ht2, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have l2 : Real.log 4 ≤ 2 := by
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have lt := Real.log_le_sub_one_of_pos (show 0 < t by linarith)
    push_cast
    linarith
  have hk : (2 + Real.log (4 * X)) * s ^ 4 ≤ 4 * X := by
    have hl0 : 0 ≤ 2 + Real.log (4 * X) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 4 * X by nlinarith); linarith
    calc (2 + Real.log (4 * X)) * s ^ 4 ≤ (4 * t) * t :=
          mul_le_mul hlog ht (by positivity) (by linarith)
      _ = 4 * X := by rw [← ht2]; ring
  have hE : 14 * (2 + Real.log (4 * X)) / (c * D * X) ≤ 56 / (c * d₀ * s ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    apply le_of_mul_le_mul_right _ (show 0 < s ^ 2 by positivity)
    calc 14 * (2 + Real.log (4 * X)) * (c * d₀ * s ^ 2) * s ^ 2 =
          14 * c * d₀ * ((2 + Real.log (4 * X)) * s ^ 4) := by ring
      _ ≤ 14 * c * d₀ * (4 * X) := mul_le_mul_of_nonneg_left hk (by positivity)
      _ ≤ 56 * (c * D * X) * s ^ 2 := by
          rw [show 56 * (c * D * X) * s ^ 2 = 56 * c * X * (D * s ^ 2) by ring]
          have : 0 ≤ 56 * c * X := by positivity
          nlinarith
  have hE0 : 0 ≤ 14 * (2 + Real.log (4 * X)) / (c * D * X) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 * X by nlinarith)
    positivity
  have b1 : 4 / (J : ℝ) ≤ 4 / s := div_le_div_of_nonneg_left (by norm_num) hs0 hJs
  have b2 : 2 * J * (1 + Γ * B) * (16 * Γ * D) ≤ 64 * Γ * (1 + Γ * B) * d₁ / s := by
    rw [le_div_iff₀ hs0]
    calc 2 * J * (1 + Γ * B) * (16 * Γ * D) * s ≤ 2 * (2 * s) * (1 + Γ * B) * (16 * Γ * D) * s := by
          have : 0 ≤ (1 + Γ * B) * (16 * Γ * D) * s := by positivity
          nlinarith
      _ = 64 * Γ * (1 + Γ * B) * (D * s ^ 2) := by ring
      _ ≤ 64 * Γ * (1 + Γ * B) * d₁ := by
          apply mul_le_mul_of_nonneg_left hDs₁; positivity
  have b3 : 2 * J * (1 + Γ * B) * (14 * (2 + Real.log (4 * X)) / (c * D * X)) ≤
      224 * (1 + Γ * B) / (c * d₀ * s) := by
    calc 2 * J * (1 + Γ * B) * (14 * (2 + Real.log (4 * X)) / (c * D * X)) ≤
          2 * (2 * s) * (1 + Γ * B) * (56 / (c * d₀ * s ^ 2)) := by
          apply mul_le_mul _ hE hE0 (by positivity)
          have : (0 : ℝ) ≤ 1 + Γ * B := by linarith
          nlinarith
      _ = 224 * (1 + Γ * B) / (c * d₀ * s) := by field_simp; ring
  have e : 4 / (J : ℝ) + 2 * J * (1 + Γ * B) *
      (16 * Γ * D + 14 * (2 + Real.log (4 * X)) / (c * D * X)) =
      4 / J + 2 * J * (1 + Γ * B) * (16 * Γ * D) +
        2 * J * (1 + Γ * B) * (14 * (2 + Real.log (4 * X)) / (c * D * X)) := by ring
  have e2 : (4 + 64 * Γ * (1 + Γ * B) * d₁ + 224 * (1 + Γ * B) / (c * d₀)) / s =
      4 / s + 64 * Γ * (1 + Γ * B) * d₁ / s + 224 * (1 + Γ * B) / (c * d₀ * s) := by
    field_simp
  rw [e, e2]
  linarith

end ConicFarey
