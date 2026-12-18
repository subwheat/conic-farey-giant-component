import ConicFarey.RadiusSum
import ConicFarey.ThetaWindows

/-!
# Final glue 3a: radii along spread blocks, and `hsum` in the shape of `sandwich_count`

* `rad_ratio_le`: radii `c w/Q²` with `w₀ ≤ w ≤ w₁`; if the next block is `G` times higher
  (`H_y ≥ G H_x`, `q_x < 2H_x`) and `4 (w₁/w₀) / G² ≤ η`, then `rad y ≤ η rad x`: the radii drop
  by `η` along a spread sequence (`G = L⁴` gives `η ≍ L^{-8}`).
* `hsum_of_rel`: the two-sided bounds of `closedBlock_rel` (windows `(1 ± η) rad x`) become
  `∑ wgt ≤ (1 + ε) ρ wgt x` and `(1 - ε) ρ wgt x ≤ ∑ wgt` with `wgt = 2 rad`, `ρ = 2 c m`
  (`= 2 a W log 2 / L`), and `ε = (1 + η)²(1 + κ) - 1 → 0`.
-/

open Finset

namespace ConicFarey

/-- **Radii drop along spread blocks.** -/
theorem rad_ratio_le {c w₀ w₁ wx wy qx qy Hx Hy G η : ℝ} (hc : 0 ≤ c) (hw₀ : 0 < w₀)
    (hwx : w₀ ≤ wx) (hwy0 : 0 ≤ wy) (hwy : wy ≤ w₁) (hHx : 0 < Hx) (hqx : 0 < qx)
    (hqx2 : qx < 2 * Hx) (hG : 0 < G) (hHy : G * Hx ≤ Hy) (hqy : Hy ≤ qy)
    (hη : 4 * (w₁ / w₀) / G ^ 2 ≤ η) :
    c * wy / qy ^ 2 ≤ η * (c * wx / qx ^ 2) := by
  have hGH : 0 < G * Hx := by positivity
  have hqy0 : 0 < qy := by linarith
  have hw₁ : 0 ≤ w₁ := le_trans hwy0 hwy
  have hη0 : 0 ≤ η := le_trans (by positivity) hη
  have h1 : c * wy / qy ^ 2 ≤ c * w₁ / (G * Hx) ^ 2 :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hwy hc) (by positivity)
      (pow_le_pow_left₀ hGH.le (hHy.trans hqy) 2)
  have h2 : c * w₁ / (G * Hx) ^ 2 = 4 * (w₁ / w₀) / G ^ 2 * (c * w₀ / (4 * Hx ^ 2)) := by
    field_simp
  have h3 : c * w₀ / (4 * Hx ^ 2) ≤ c * wx / qx ^ 2 := by
    have hq2 : qx ^ 2 ≤ 4 * Hx ^ 2 := by nlinarith
    exact div_le_div₀ (mul_nonneg hc (by linarith)) (mul_le_mul_of_nonneg_left hwx hc) (by positivity) hq2
  calc c * wy / qy ^ 2 ≤ c * w₁ / (G * Hx) ^ 2 := h1
    _ = 4 * (w₁ / w₀) / G ^ 2 * (c * w₀ / (4 * Hx ^ 2)) := h2
    _ ≤ η * (c * w₀ / (4 * Hx ^ 2)) := mul_le_mul_of_nonneg_right hη (by positivity)
    _ ≤ η * (c * wx / qx ^ 2) := mul_le_mul_of_nonneg_left h3 hη0

/-- **`hsum` in the shape of `sandwich_count`**: `S⁺`, `S⁻` are the class-weighted sums over the
windows of radius `(1 + η) r` (with `R' = (1 + η)² r`) and `(1 - η) r`; `wgt = 2 c' ·` sum. -/
theorem hsum_of_rel {SP SM m r c' η κ : ℝ} (hm : 0 ≤ m) (hr : 0 ≤ r) (hc' : 0 ≤ c')
    (hη : 0 ≤ η) (hκ : 0 ≤ κ)
    (hP : SP ≤ (1 + η / 2) * (1 + κ) * (m * (2 * ((1 + η) * r))))
    (hM : (1 - κ) * (m * (2 * ((1 - η) * r))) ≤ SM) :
    2 * c' * SP ≤ (1 + ((1 + η) ^ 2 * (1 + κ) - 1)) * (2 * c' * m) * (2 * r) ∧
      (1 - ((1 + η) ^ 2 * (1 + κ) - 1)) * (2 * c' * m) * (2 * r) ≤ 2 * c' * SM := by
  have hmr : 0 ≤ m * r := mul_nonneg hm hr
  constructor
  · have hb : (1 + η / 2) * (1 + κ) * (1 + η) ≤ (1 + η) ^ 2 * (1 + κ) := by
      have : 0 ≤ (1 + κ) * (1 + η) * (η / 2) := by positivity
      nlinarith
    have : SP ≤ (1 + η) ^ 2 * (1 + κ) * (2 * (m * r)) := by
      calc SP ≤ (1 + η / 2) * (1 + κ) * (m * (2 * ((1 + η) * r))) := hP
        _ = (1 + η / 2) * (1 + κ) * (1 + η) * (2 * (m * r)) := by ring
        _ ≤ (1 + η) ^ 2 * (1 + κ) * (2 * (m * r)) :=
            mul_le_mul_of_nonneg_right hb (by positivity)
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * c')
    nlinarith
  · have hb : 1 - ((1 + η) ^ 2 * (1 + κ) - 1) ≤ (1 - κ) * (1 - η) := by
      nlinarith [mul_nonneg hκ hη, sq_nonneg η, mul_nonneg hκ (sq_nonneg η)]
    have : (1 - ((1 + η) ^ 2 * (1 + κ) - 1)) * (2 * (m * r)) ≤ SM := by
      calc (1 - ((1 + η) ^ 2 * (1 + κ) - 1)) * (2 * (m * r))
          ≤ (1 - κ) * (1 - η) * (2 * (m * r)) := mul_le_mul_of_nonneg_right hb (by positivity)
        _ = (1 - κ) * (m * (2 * ((1 - η) * r))) := by ring
        _ ≤ SM := hM
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * c')
    nlinarith

/-- The total relative error of a level tends to `0`. -/
lemma tendsto_level_err {ι : Type*} {F : Filter ι} {η κ : ι → ℝ}
    (hη : Filter.Tendsto η F (nhds 0)) (hκ : Filter.Tendsto κ F (nhds 0)) :
    Filter.Tendsto (fun n => (1 + η n) ^ 2 * (1 + κ n) - 1) F (nhds 0) := by
  have : Filter.Tendsto (fun n => (1 + η n) ^ 2 * (1 + κ n) - 1) F
      (nhds ((1 + 0) ^ 2 * (1 + 0) - 1)) :=
    ((((tendsto_const_nhds.add hη).pow 2).mul (tendsto_const_nhds.add hκ))).sub tendsto_const_nhds
  simpa using this

end ConicFarey
