import ConicFarey.RootLevel
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Brick 4d-iii-c: the root error tends to `0`

`rootErr M J H D` (the relative error of the sums at the root, `RootLevel.lean`) is at most
`(4/J + A · J (1 + log H)/H)/(2 log 2)` for `H ≥ 1` and `D ≥ D₀ > 0`, with `A` depending only on
`M` and `D₀` (`rootErr_le`).  Hence `rootErr → 0` as soon as `J → ∞` and `J log H/H → 0`
(`tendsto_rootErr`), for instance with `J = ⌊√H⌋` (`tendsto_rootErr_sqrt`).  The width `D` may
move with the index, as long as it stays `≥ D₀` (the two widths `(1 + η)(2 + η) r₀` and
`2(1 - η) r₀` of `root_level_sums` are `≥ r₀` for `η ≤ 1/2`).
-/

open Filter Topology

namespace ConicFarey

/-- The constant of `rootErr_le`. -/
noncomputable def rootErrConst (M : ℕ) (D₀ : ℝ) : ℝ :=
  2 * (8 + 12 * (1 / D₀ + 4) / (6 / Real.pi ^ 2 / (2 * (primClasses M).card)))

/-- **An explicit bound for the root error.** -/
lemma rootErr_le {M : ℕ} (hM : 0 < M) {J : ℕ} (hJ : 0 < J) {H : ℤ} (hH : 1 ≤ H) {D₀ D : ℝ}
    (hD₀ : 0 < D₀) (hD : D₀ ≤ D) :
    0 ≤ rootErr M J H D ∧
      rootErr M J H D ≤ (4 / J + rootErrConst M D₀ * (J * (1 + Real.log H) / H)) /
        (2 * Real.log 2) := by
  have hcard : (0 : ℝ) < (primClasses M).card := by exact_mod_cast card_primClasses_pos hM
  set c : ℝ := 6 / Real.pi ^ 2 / (2 * (primClasses M).card) with hc_def
  have hc : 0 < c := by have := Real.pi_pos; positivity
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  set h : ℝ := (H : ℝ) - 1 / 2 with hh_def
  have hh : 1 / 2 ≤ h := by rw [hh_def]; linarith
  have hhpos : 0 < h := by linarith
  have hDpos : 0 < D := hD₀.trans_le hD
  have hJr : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  set ℓ : ℝ := Real.log H with hℓ_def
  have hℓ : 0 ≤ ℓ := Real.log_nonneg hHr
  set Lg : ℝ := Real.log (2 * h) with hLg_def
  have hLg0 : 0 ≤ Lg := Real.log_nonneg (by linarith)
  have hLg : Lg ≤ 1 + ℓ := by
    have h2 : Real.log (2 * h) ≤ Real.log (2 * H) := Real.log_le_log (by linarith) (by linarith)
    have h3 : Real.log (2 * (H : ℝ)) = Real.log 2 + ℓ := Real.log_mul (by norm_num) (by linarith)
    have h4 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    rw [hLg_def]; linarith
  set B : ℝ := (1 + ℓ) / H with hB_def
  have hB0 : 0 ≤ B := by positivity
  -- the three terms
  have t1 : 4 / h ≤ 8 * B := by
    rw [hB_def, div_le_iff₀ hhpos]
    have : 8 * ((1 + ℓ) / (H : ℝ)) * h = 8 * (1 + ℓ) * (h / H) := by ring
    rw [this]
    have hhH : 1 / 2 ≤ h / H := by rw [le_div_iff₀ (by linarith)]; linarith
    have : (8 : ℝ) ≤ 8 * (1 + ℓ) := by linarith
    nlinarith
  have t3 : 2 * (1 + 4 * D) * (2 + Lg) / (c * D * h) ≤ 12 * (1 / D₀ + 4) / c * B := by
    have e : 2 * (1 + 4 * D) * (2 + Lg) / (c * D * h) =
        2 * (2 + Lg) * ((1 / D + 4) / c) * (1 / h) := by
      field_simp
    have e' : 12 * (1 / D₀ + 4) / c * B = 6 * (1 + ℓ) * ((1 / D₀ + 4) / c) * (2 / H) := by
      rw [hB_def]; ring
    rw [e, e']
    have f1 : 2 * (2 + Lg) ≤ 6 * (1 + ℓ) := by linarith
    have f2 : (1 / D + 4) / c ≤ (1 / D₀ + 4) / c := by
      gcongr
    have f3 : 1 / h ≤ 2 / H := by
      rw [div_le_div_iff₀ hhpos (by linarith)]; rw [hh_def]; linarith
    have g1 : 0 ≤ (1 / D + 4) / c := by positivity
    have g2 : 0 ≤ 1 / h := by positivity
    calc 2 * (2 + Lg) * ((1 / D + 4) / c) * (1 / h)
        ≤ 6 * (1 + ℓ) * ((1 / D₀ + 4) / c) * (1 / h) := by gcongr
      _ ≤ 6 * (1 + ℓ) * ((1 / D₀ + 4) / c) * (2 / H) := by gcongr
  have hl2 : 0 < 2 * Real.log 2 := by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); linarith
  have hT : 0 ≤ 2 * (1 + 4 * D) * (2 + Lg) / (c * D * h) := by positivity
  constructor
  · simp only [rootErr]
    rw [← hc_def, ← hh_def, ← hLg_def]
    positivity
  · simp only [rootErr]
    rw [← hc_def, ← hh_def, ← hLg_def]
    apply div_le_div_of_nonneg_right _ hl2.le
    have : 2 * (J : ℝ) * (4 / h + 2 * (1 + 4 * D) * (2 + Lg) / (c * D * h)) ≤
        rootErrConst M D₀ * (J * B) := by
      have hsum : 4 / h + 2 * (1 + 4 * D) * (2 + Lg) / (c * D * h) ≤
          (8 + 12 * (1 / D₀ + 4) / c) * B := by
        have : (8 + 12 * (1 / D₀ + 4) / c) * B = 8 * B + 12 * (1 / D₀ + 4) / c * B := by ring
        rw [this]; linarith
      have : rootErrConst M D₀ * (J * B) = 2 * J * ((8 + 12 * (1 / D₀ + 4) / c) * B) := by
        rw [rootErrConst, ← hc_def]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    have hJB : (J : ℝ) * (1 + ℓ) / H = J * B := by rw [hB_def]; ring
    rw [hJB]
    linarith

/-- **`rootErr → 0`** when `J → ∞` and `J log H/H → 0`, uniformly in `D ≥ D₀`. -/
theorem tendsto_rootErr {ι : Type*} {F : Filter ι} {M : ℕ} (hM : 0 < M) {J : ι → ℕ}
    {H : ι → ℤ} {D : ι → ℝ} {D₀ : ℝ} (hD₀ : 0 < D₀) (hD : ∀ᶠ i in F, D₀ ≤ D i)
    (hH : ∀ᶠ i in F, 1 ≤ H i) (hJ : Tendsto (fun i => (J i : ℝ)) F atTop)
    (hJH : Tendsto (fun i => (J i : ℝ) * (1 + Real.log (H i)) / H i) F (𝓝 0)) :
    Tendsto (fun i => rootErr M (J i) (H i) (D i)) F (𝓝 0) := by
  have hJ1 : ∀ᶠ i in F, (1 : ℝ) ≤ J i := hJ.eventually_ge_atTop 1
  have hlim : Tendsto (fun i => (4 * (J i : ℝ)⁻¹ + rootErrConst M D₀ *
      ((J i : ℝ) * (1 + Real.log (H i)) / H i)) / (2 * Real.log 2)) F (𝓝 0) := by
    have := (((tendsto_const_nhds (x := (4 : ℝ))).mul hJ.inv_tendsto_atTop).add
      ((tendsto_const_nhds (x := rootErrConst M D₀)).mul hJH)).div_const (2 * Real.log 2)
    simpa using this
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hD, hH, hJ1] with i hDi hHi hJi
    exact (rootErr_le hM (by exact_mod_cast hJi) hHi hD₀ hDi).1
  · filter_upwards [hD, hH, hJ1] with i hDi hHi hJi
    have := (rootErr_le hM (J := J i) (by exact_mod_cast hJi) hHi hD₀ hDi).2
    simpa [div_eq_mul_inv] using this

/-- `(1 + log x)/√x → 0`. -/
lemma tendsto_one_add_log_div_sqrt :
    Tendsto (fun x : ℝ => (1 + Real.log x) / √x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => (√x)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have h2 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have h2' : Tendsto (fun x : ℝ => Real.log x / √x) atTop (𝓝 0) := by
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Real.sqrt_eq_rpow]
  have := h1.add h2'
  simp only [add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [add_div, one_div]

/-- **A concrete choice: `J = ⌊√H⌋`.** -/
theorem tendsto_rootErr_sqrt {M : ℕ} (hM : 0 < M) {D : ℕ → ℝ} {D₀ : ℝ} (hD₀ : 0 < D₀)
    (hD : ∀ᶠ n in atTop, D₀ ≤ D n) :
    Tendsto (fun n : ℕ => rootErr M (Nat.sqrt n) (n : ℤ) (D n)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_rootErr hM hD₀ hD ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact_mod_cast hn
  · have : Tendsto (fun n : ℕ => √(n : ℝ) - 1) atTop atTop :=
      tendsto_atTop_add_const_right _ (-1) hsq
    refine tendsto_atTop_mono (fun n => ?_) this
    have := Real.real_sqrt_le_nat_sqrt_succ (a := n)
    linarith
  · have hlim : Tendsto (fun n : ℕ => (1 + Real.log n) / √(n : ℝ)) atTop (𝓝 0) :=
      tendsto_one_add_log_div_sqrt.comp tendsto_natCast_atTop_atTop
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have := Real.log_nonneg hn'
      simp only [Int.cast_natCast]
      positivity
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hl := Real.log_nonneg hn'
      simp only [Int.cast_natCast]
      have hs0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
      have hss : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (by linarith)
      have hle : ((Nat.sqrt n : ℕ) : ℝ) ≤ √(n : ℝ) := Real.nat_sqrt_le_real_sqrt
      rw [div_le_div_iff₀ (by linarith) hs0]
      calc (Nat.sqrt n : ℝ) * (1 + Real.log n) * √(n : ℝ)
          ≤ √(n : ℝ) * (1 + Real.log n) * √(n : ℝ) := by gcongr
        _ = (1 + Real.log n) * n := by linear_combination (1 + Real.log n) * hss

end ConicFarey
