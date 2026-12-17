import ConicFarey.CandBlock
import ConicFarey.Hunif

/-!
# Final glue 3b-ii: normalisation by the density of targets

Weights `wgt x = ν · 2 rad x` with `ν = #S/|J|` (targets per unit of slope).  Then
* the root has `wgt r = ν |J| = #S`, so the normalisation of `hunif_of_sandwich` is exact:
  `ρ^k wgt r / #S = ρ^k` (`norm_exact`, `e' = 0`);
* the base of Step 5 (`hbaseP/M`: targets in the last window `≈ (1 ± ε) wgt x`) is a ratio of
  two counts of Step 4 with the same main constant `A` (the window `2R` against `J`):
  `ratio_bounds` turns `|N_U - A·2R| ≤ e A 2R` and `|#S - A|J|| ≤ e A |J|` into
  `(1 - 2e/(1+e))·ν 2R ≤ N_U ≤ (1 + 2e/(1-e))·ν 2R`.
-/

namespace ConicFarey

/-- The normalisation is exact with `ν = #S/|J|`. -/
lemma norm_exact {ρ S J : ℝ} (hJ : 0 < J) (hS : 0 < S) (k : ℕ) :
    |ρ ^ k * (S / J * J) / S - ρ ^ k| ≤ 0 * ρ ^ k := by
  rw [div_mul_cancel₀ _ hJ.ne', mul_div_assoc, div_self hS.ne', mul_one, sub_self, abs_zero,
    zero_mul]

/-- **The base of Step 5 as a ratio of two counts.** -/
theorem ratio_bounds {NU S A R J e : ℝ} (hA : 0 < A) (hR : 0 ≤ R) (hJ : 0 < J) (he : 0 ≤ e)
    (he1 : e < 1) (hU : |NU - A * (2 * R)| ≤ e * (A * (2 * R)))
    (hS : |S - A * J| ≤ e * (A * J)) :
    NU ≤ (1 + 2 * e / (1 - e)) * (S / J * (2 * R)) ∧
      (1 - 2 * e / (1 + e)) * (S / J * (2 * R)) ≤ NU := by
  rw [abs_le] at hU hS
  have h1e : 0 < 1 - e := by linarith
  have hSlo : (1 - e) * (A * J) ≤ S := by linarith [hS.1]
  have hShi : S ≤ (1 + e) * (A * J) := by linarith [hS.2]
  have hAJ : 0 < A * J := by positivity
  have hSJ : (1 - e) * A ≤ S / J := by rw [le_div_iff₀ hJ]; nlinarith
  have hSJ' : S / J ≤ (1 + e) * A := by rw [div_le_iff₀ hJ]; nlinarith
  have hA2R : 0 ≤ A * (2 * R) := by positivity
  constructor
  · -- NU ≤ (1+e) A 2R ≤ (1+e)/(1-e) · (S/J) 2R
    have : (1 + e) * (A * (2 * R)) ≤ (1 + 2 * e / (1 - e)) * (S / J * (2 * R)) := by
      have e1 : 1 + 2 * e / (1 - e) = (1 + e) / (1 - e) := by field_simp; ring
      rw [e1]
      have hk : (1 + e) * A ≤ (1 + e) / (1 - e) * (S / J) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ h1e]
        nlinarith
      have := mul_le_mul_of_nonneg_right hk (by positivity : (0 : ℝ) ≤ 2 * R)
      nlinarith
    linarith [hU.2]
  · have : (1 - 2 * e / (1 + e)) * (S / J * (2 * R)) ≤ (1 - e) * (A * (2 * R)) := by
      have e1 : 1 - 2 * e / (1 + e) = (1 - e) / (1 + e) := by field_simp; ring
      rw [e1]
      have hk : (1 - e) / (1 + e) * (S / J) ≤ (1 - e) * A := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith
      have := mul_le_mul_of_nonneg_right hk (by positivity : (0 : ℝ) ≤ 2 * R)
      nlinarith
    linarith [hU.1]

end ConicFarey
