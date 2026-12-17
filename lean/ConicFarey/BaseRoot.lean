import ConicFarey.LevelSum

/-!
# Brick 4b-ii-b: the base and the root of the true sandwich

* `base_counts`: if the targets in the window of `x` (half-width `rad x`) and all targets
  (interval `J`) are counted by Step 4 with the same main constant `A` and relative error `e`,
  then with `ν = #S/|J|` the base of `theta_sandwich` holds with any `ε ≥ 2e/(1-e)`:
  `(1 - ε)·2ν rad x ≤ #{t : θ_t in the window} ≤ (1 + ε)·2ν rad x`.
* `root_norm`: the root window is `J` itself (`rad r = |J|/2`), so `ρ^k wgt r/#S = ρ^k`.
-/

open Finset

namespace ConicFarey

/-- **The base of the sandwich from two counts of Step 4.** -/
theorem base_counts {NU S A r J e ε : ℝ} (hA : 0 < A) (hr : 0 ≤ r) (hJ : 0 < J) (he : 0 ≤ e)
    (he1 : e < 1) (hS : 0 ≤ S) (hε : 2 * e / (1 - e) ≤ ε)
    (hU : |NU - A * (2 * r)| ≤ e * (A * (2 * r))) (hSc : |S - A * J| ≤ e * (A * J)) :
    NU ≤ (1 + ε) * (2 * (S / J) * r) ∧ (1 - ε) * (2 * (S / J) * r) ≤ NU := by
  have hb := base_of_ratio (W := S / J * (2 * r)) (by positivity) he he1
    (ratio_bounds hA hr hJ he he1 hU hSc)
  have hW : 0 ≤ S / J * (2 * r) := by positivity
  have e1 : 2 * (S / J) * r = S / J * (2 * r) := by ring
  rw [e1]
  constructor
  · exact hb.1.trans (mul_le_mul_of_nonneg_right (by linarith) hW)
  · exact le_trans (mul_le_mul_of_nonneg_right (by linarith) hW) hb.2

/-- **The root normalisation**: the root window is `J`. -/
theorem root_norm {ρ S J radr : ℝ} (hJ : 0 < J) (hS : 0 < S) (hrad : radr = J / 2) (k : ℕ) :
    ρ ^ k * (2 * (S / J) * radr) / S = ρ ^ k := by
  rw [hrad]
  field_simp

/-- The total error of the true sandwich tends to `0`: level error `(1+η)²(1+κ) - 1` and base
error `2e/(1-e)`. -/
lemma tendsto_total_err {ι : Type*} {F : Filter ι} {η κ e : ι → ℝ}
    (hη : Filter.Tendsto η F (nhds 0)) (hκ : Filter.Tendsto κ F (nhds 0))
    (he : Filter.Tendsto e F (nhds 0)) :
    Filter.Tendsto (fun n => max ((1 + η n) ^ 2 * (1 + κ n) - 1) (2 * e n / (1 - e n))) F
      (nhds 0) :=
  tendsto_max_err (tendsto_level_err hη hκ) (tendsto_ratio_err he)

end ConicFarey
