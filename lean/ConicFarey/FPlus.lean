import ConicFarey.DegreeLaw

/-!
# Brick Q19: the analytic identities of §5 (positive traces)

For `σ = +` the substitution `x = (1 - sin φ/√2)/2` (so `τ = 1 - 2x = sin φ/√2` and `B(x) = cos φ`)
makes the limit density uniform in the angle `φ ∈ (0, π/2)`: `f₊(x) dx = (2/π) dφ`.

* `Bfun_xPhi`: `B(x(φ)) = |cos φ|`;
* `integral_comp_xPhi`: the substitution, for any integrand;
* `Fplus_eq`: `F₊(z) = 1 - (2/π) ∫₀^{π/2} E₂(8√2 z/(π cos φ)) dφ`;
* `Fplus_eq_HS`: `F₊(ν_S λ) = H_S(λ) := 1 - (2/π) ∫₀^{π/2} E₂(β_S λ/cos φ) dφ`, `β_S = 8√2 ν_S/π`;
* `integral_sin_two_mul`: `∫₀^{π/2} g(sin 2φ) dφ = ∫₀^{π/2} g(cos φ) dφ` (`sin 2φ` has the law of
  `cos φ` when `φ` is uniform);
* `HD_eq`: the limit of the `D`-graph written in the `sin 2φ` form equals `H_S(μ/√2)`, the analytic
  step of Corollary 5.1;
* `D_eq`: `|d²c'² - d'²c²|/(cc') = 2K(d/c + d'/c')` when `|dc' - d'c| = 2K`;
* `frontier_integral`: `(2/π)[∫₀^{π/6} P + ∫_{π/6}^{π/2} P(|2φ - π/2|)] = (r + 3B)/2`, the integral of
  Corollary 5.2, with `r = (2/π)∫₀^{π/2} P` and `B = (2/π)∫₀^{π/6} P`;
* `frontier_lt`: `B < r/3` for `A > 0` (`P` is strictly increasing), hence `r - (r + 3B)/2 > 0`.
-/

open Set Filter Topology Real MeasureTheory

namespace ConicFarey

/-! ### The angle `φ` -/

/-- `x(φ) = (1 - sin φ/√2)/2`, i.e. `τ = sin φ/√2`. -/
noncomputable def xPhi (φ : ℝ) : ℝ := (1 - sin φ / √2) / 2

lemma xPhi_zero : xPhi 0 = 1 / 2 := by simp [xPhi]

lemma xPhi_pi_div_two : xPhi (π / 2) = xi := by simp [xPhi, xi]

lemma Bfun_xPhi (φ : ℝ) : Bfun (xPhi φ) = |cos φ| := by
  unfold Bfun xPhi
  have hs : (√2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
  have hs0 : (√2 : ℝ) ≠ 0 := by positivity
  have e : 1 - 2 * (1 - 2 * ((1 - sin φ / √2) / 2)) ^ 2 = cos φ ^ 2 := by
    have h1 : 1 - 2 * ((1 - sin φ / √2) / 2) = sin φ / √2 := by ring
    rw [h1, div_pow, hs]
    have := sin_sq_add_cos_sq φ
    field_simp
    linarith
  rw [e, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq_eq_abs]

lemma hasDerivAt_xPhi (φ : ℝ) : HasDerivAt xPhi (-(cos φ / (2 * √2))) φ := by
  have h := (((hasDerivAt_sin φ).div_const √2).const_sub 1).div_const 2
  have e : xPhi = fun x => (1 - sin x / √2) / 2 := rfl
  rw [e]
  convert h using 1
  ring

lemma continuous_xPhi : Continuous xPhi := by
  unfold xPhi; fun_prop

/-- **The substitution `x = x(φ)`** on `[0, π/2]`, for any integrand. -/
theorem integral_comp_xPhi (g : ℝ → ℝ) :
    ∫ φ in (0 : ℝ)..π / 2, g (xPhi φ) * (cos φ / (2 * √2)) = ∫ x in xi..1 / 2, g x := by
  have hpi := Real.pi_pos
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos (a := 0) (b := π / 2)
    (g := g) (f := xPhi) (f' := fun φ => -(cos φ / (2 * √2))) continuous_xPhi.continuousOn
    (fun φ _ => hasDerivAt_xPhi φ) (fun φ hφ => by
      rw [min_eq_left (by positivity), max_eq_right (by positivity)] at hφ
      have : 0 ≤ cos φ := cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1], hφ.2.le⟩
      have : 0 ≤ cos φ / (2 * √2) := by positivity
      linarith)
  rw [xPhi_zero, xPhi_pi_div_two] at h
  rw [intervalIntegral.integral_symm (1 / 2) xi, ← h, ← intervalIntegral.integral_neg]
  congr 1; ext φ; simp only [Function.comp]; ring

/-- A measurable function with values in `[0, 1]` is integrable on every interval. -/
lemma intervalIntegrable_of_unit {f : ℝ → ℝ} (hm : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    (h1 : ∀ x, f x ≤ 1) (a b : ℝ) : IntervalIntegrable f volume a b := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hm.aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by
    show ‖f x‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact h1 x

lemma measurable_E2c_div (a : ℝ) {h : ℝ → ℝ} (hh : Measurable h) :
    Measurable fun φ => E2c (a / h φ) :=
  continuous_E2c.measurable.comp (measurable_const.div hh)

/-- **`F₊` in the angle `φ`**: `F₊(z) = 1 - (2/π) ∫₀^{π/2} E₂(8√2 z/(π cos φ)) dφ`. -/
theorem Fplus_eq {z : ℝ} (hz : 0 ≤ z) :
    Fsigma 1 z = 1 - 2 / π * ∫ φ in (0 : ℝ)..π / 2, E2 (8 * √2 * z / (π * cos φ)) := by
  have hpi := Real.pi_pos
  have hs2 : (0 : ℝ) < √2 := by positivity
  have hle : (0 : ℝ) ≤ π / 2 := by positivity
  unfold Fsigma
  simp only [ilo, ihi, ↓reduceIte]
  rw [← integral_comp_xPhi (fun x => fsigma 1 x * (1 - E2 (2 * z * fsigma 1 x)))]
  have hcos : ∀ φ ∈ Ioo (0 : ℝ) (π / 2), 0 < cos φ := fun φ hφ =>
    cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], hφ.2⟩
  have key : ∀ φ ∈ Ioo (0 : ℝ) (π / 2),
      fsigma 1 (xPhi φ) * (1 - E2 (2 * z * fsigma 1 (xPhi φ))) * (cos φ / (2 * √2)) =
        2 / π * (1 - E2c (8 * √2 * z / (π * cos φ))) := by
    intro φ hφ
    have hc := hcos φ hφ
    have hf : fsigma 1 (xPhi φ) = 4 * √2 / (π * cos φ) := by
      unfold fsigma; rw [Bfun_xPhi, abs_of_pos hc, Jsigma_one]; field_simp
    rw [hf]
    have h0 : 0 ≤ 2 * z * (4 * √2 / (π * cos φ)) := by positivity
    rw [E2_eq_E2c h0, show 2 * z * (4 * √2 / (π * cos φ)) = 8 * √2 * z / (π * cos φ) by ring]
    field_simp
    ring
  rw [intervalIntegral.integral_congr_Ioo_of_le hle key]
  have key2 : ∀ φ ∈ Ioo (0 : ℝ) (π / 2),
      E2 (8 * √2 * z / (π * cos φ)) = E2c (8 * √2 * z / (π * cos φ)) := fun φ hφ => by
    have hc := hcos φ hφ
    exact E2_eq_E2c (by positivity)
  rw [intervalIntegral.integral_congr_Ioo_of_le hle key2]
  have hint : IntervalIntegrable (fun φ => E2c (8 * √2 * z / (π * cos φ))) volume 0 (π / 2) :=
    intervalIntegrable_of_unit
      (measurable_E2c_div _ (measurable_const.mul continuous_cos.measurable))
      (fun _ => E2c_nonneg _) (fun _ => E2c_le_one _) _ _
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const hint, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul, mul_one]
  field_simp

/-! ### `β_S` and `H_S` -/

/-- `β_S = 8√2 ν_S/π` (for `σ = +`). -/
noncomputable def betaS (c₀ d₀ : ℤ) : ℝ := 8 * √2 * nuS 1 c₀ d₀ / π

/-- `H_S(λ) = 1 - (2/π) ∫₀^{π/2} E₂(β_S λ/cos φ) dφ`. -/
noncomputable def HS (c₀ d₀ : ℤ) (lam : ℝ) : ℝ :=
  1 - 2 / π * ∫ φ in (0 : ℝ)..π / 2, E2 (betaS c₀ d₀ * lam / cos φ)

/-- **`F₊(ν_S λ) = H_S(λ)`** (§5 of the paper). -/
theorem Fplus_eq_HS (c₀ d₀ : ℤ) {lam : ℝ} (h : 0 ≤ nuS 1 c₀ d₀ * lam) :
    Fsigma 1 (nuS 1 c₀ d₀ * lam) = HS c₀ d₀ lam := by
  rw [Fplus_eq h]
  unfold HS betaS
  have e : ∀ φ : ℝ, 8 * √2 * (nuS 1 c₀ d₀ * lam) / (π * cos φ) =
      8 * √2 * nuS 1 c₀ d₀ / π * lam / cos φ := fun φ => by ring
  simp only [e]

/-- `P(ϑ) = 1 - E₂(A/cos ϑ)` (clamped `E₂`; equal to `1 - E₂` when `A ≥ 0`, `|ϑ| < π/2`). -/
noncomputable def Pfront (A ϑ : ℝ) : ℝ := 1 - E2c (A / cos ϑ)

lemma measurable_Pfront (A : ℝ) : Measurable (Pfront A) :=
  measurable_const.sub (measurable_E2c_div _ continuous_cos.measurable)

lemma Pfront_nonneg (A ϑ : ℝ) : 0 ≤ Pfront A ϑ := by
  unfold Pfront; linarith [E2c_le_one (A / cos ϑ)]

lemma Pfront_le_one (A ϑ : ℝ) : Pfront A ϑ ≤ 1 := by
  unfold Pfront; linarith [E2c_nonneg (A / cos ϑ)]

lemma intervalIntegrable_Pfront (A a b : ℝ) : IntervalIntegrable (Pfront A) volume a b :=
  intervalIntegrable_of_unit (measurable_Pfront A) (Pfront_nonneg A) (Pfront_le_one A) a b

/-- `H_S(λ) = (2/π) ∫₀^{π/2} P` with `A = β_S λ`: the quantity `r` of Corollary 5.2. -/
theorem HS_eq_integral_Pfront (c₀ d₀ : ℤ) {lam : ℝ} (h : 0 ≤ betaS c₀ d₀ * lam) :
    HS c₀ d₀ lam = 2 / π * ∫ ϑ in (0 : ℝ)..π / 2, Pfront (betaS c₀ d₀ * lam) ϑ := by
  have hpi := Real.pi_pos
  have hle : (0 : ℝ) ≤ π / 2 := by positivity
  unfold HS Pfront
  have key : ∀ φ ∈ Ioo (0 : ℝ) (π / 2),
      E2 (betaS c₀ d₀ * lam / cos φ) = E2c (betaS c₀ d₀ * lam / cos φ) := fun φ hφ => by
    have hc : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], hφ.2⟩
    exact E2_eq_E2c (by positivity)
  rw [intervalIntegral.integral_congr_Ioo_of_le hle key,
    intervalIntegral.integral_sub intervalIntegrable_const
      (intervalIntegrable_of_unit (measurable_E2c_div _ continuous_cos.measurable)
        (fun _ => E2c_nonneg _) (fun _ => E2c_le_one _) _ _),
    intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul, mul_one]
  field_simp

/-! ### `sin 2φ` has the law of `cos φ` -/

/-- **`∫₀^{π/2} g(sin 2φ) dφ = ∫₀^{π/2} g(cos φ) dφ`.** -/
theorem integral_sin_two_mul {g : ℝ → ℝ}
    (hg : IntervalIntegrable (fun φ => g (cos φ)) volume 0 (π / 2)) :
    ∫ φ in (0 : ℝ)..π / 2, g (sin (2 * φ)) = ∫ φ in (0 : ℝ)..π / 2, g (cos φ) := by
  -- `g ∘ sin` on `[0, π/2]` and `[π/2, π]`
  have hs1 : IntervalIntegrable (fun φ => g (sin φ)) volume 0 (π / 2) := by
    have h := hg.comp_sub_left (π / 2)
    have e : (fun x => g (cos (π / 2 - x))) = fun x => g (sin x) := by
      funext x; rw [cos_pi_div_two_sub]
    rw [e, sub_self, sub_zero] at h
    exact h.symm
  have hs2 : IntervalIntegrable (fun φ => g (sin φ)) volume (π / 2) π := by
    have h := hs1.comp_sub_left π
    have e : (fun x => g (sin (π - x))) = fun x => g (sin x) := by
      funext x; rw [sin_pi_sub]
    rw [e, sub_zero, show π - π / 2 = π / 2 by ring] at h
    exact h.symm
  -- `∫₀^{π/2} g(sin) = ∫₀^{π/2} g(cos)`
  have hsc : ∫ φ in (0 : ℝ)..π / 2, g (sin φ) = ∫ φ in (0 : ℝ)..π / 2, g (cos φ) := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := π / 2)
      (fun x => g (sin x)) (π / 2)
    simp only [sin_pi_div_two_sub, sub_self, sub_zero] at h
    exact h.symm
  -- `∫_{π/2}^{π} g(sin) = ∫₀^{π/2} g(sin)`
  have hsym : ∫ φ in (π / 2)..π, g (sin φ) = ∫ φ in (0 : ℝ)..π / 2, g (sin φ) := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := π / 2)
      (fun x => g (sin x)) π
    simp only [sin_pi_sub, sub_zero, show π - π / 2 = π / 2 by ring] at h
    exact h.symm
  have h2 : ∫ φ in (0 : ℝ)..π / 2, g (sin (2 * φ)) = 2⁻¹ * ∫ ψ in (0 : ℝ)..π, g (sin ψ) := by
    rw [intervalIntegral.integral_comp_mul_left (fun ψ => g (sin ψ)) two_ne_zero, smul_eq_mul,
      mul_zero, show (2 : ℝ) * (π / 2) = π by ring]
  rw [h2, ← intervalIntegral.integral_add_adjacent_intervals hs1 hs2, hsym, hsc]
  ring

/-- The limit of the `D`-graph in the `sin 2φ` form: Poisson parameter `β_S μ/(√2 y sin 2φ)`. -/
noncomputable def HD (c₀ d₀ : ℤ) (μ : ℝ) : ℝ :=
  1 - 2 / π * ∫ φ in (0 : ℝ)..π / 2, E2 (betaS c₀ d₀ * μ / (√2 * sin (2 * φ)))

/-- **The factor `√2`** (analytic step of Corollary 5.1): `H_D(μ) = H_S(μ/√2)`. -/
theorem HD_eq (c₀ d₀ : ℤ) {μ : ℝ} (h : 0 ≤ betaS c₀ d₀ * μ) :
    HD c₀ d₀ μ = HS c₀ d₀ (μ / √2) := by
  have hpi := Real.pi_pos
  have hs2 : (0 : ℝ) < √2 := by positivity
  have hle : (0 : ℝ) ≤ π / 2 := by positivity
  set a := betaS c₀ d₀ * μ / √2 with ha
  have ha0 : 0 ≤ a := by positivity
  let g : ℝ → ℝ := fun t => E2c (a / t)
  have hg : IntervalIntegrable (fun φ => g (cos φ)) volume 0 (π / 2) :=
    intervalIntegrable_of_unit (measurable_E2c_div _ continuous_cos.measurable)
      (fun _ => E2c_nonneg _) (fun _ => E2c_le_one _) _ _
  have k1 : ∀ φ ∈ Ioo (0 : ℝ) (π / 2),
      E2 (betaS c₀ d₀ * μ / (√2 * sin (2 * φ))) = g (sin (2 * φ)) := fun φ hφ => by
    have hs : 0 < sin (2 * φ) := sin_pos_of_pos_of_lt_pi (by linarith [hφ.1]) (by linarith [hφ.2])
    show _ = E2c (a / sin (2 * φ))
    rw [ha, div_div]
    exact E2_eq_E2c (by positivity)
  have k2 : ∀ φ ∈ Ioo (0 : ℝ) (π / 2),
      E2 (betaS c₀ d₀ * (μ / √2) / cos φ) = g (cos φ) := fun φ hφ => by
    have hc : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], hφ.2⟩
    show _ = E2c (a / cos φ)
    rw [ha, ← mul_div_assoc]
    exact E2_eq_E2c (by positivity)
  unfold HD HS
  rw [intervalIntegral.integral_congr_Ioo_of_le hle k1,
    intervalIntegral.integral_congr_Ioo_of_le hle k2, integral_sin_two_mul hg]

/-! ### The distance `D` -/

/-- **`D = 2K₁(τ + τ')`**: if `|dc' - d'c| = 2K` then `|d²c'² - d'²c²|/(cc') = 2K(d/c + d'/c')`. -/
theorem D_eq {c c' d d' K : ℝ} (hc : 0 < c) (hc' : 0 < c') (hd : 0 ≤ d) (hd' : 0 ≤ d')
    (hK : |d * c' - d' * c| = 2 * K) :
    |d ^ 2 * c' ^ 2 - d' ^ 2 * c ^ 2| / (c * c') = 2 * K * (d / c + d' / c') := by
  have e : d ^ 2 * c' ^ 2 - d' ^ 2 * c ^ 2 = (d * c' - d' * c) * (d * c' + d' * c) := by ring
  have hp : 0 ≤ d * c' + d' * c := by positivity
  rw [e, abs_mul, hK, abs_of_nonneg hp]
  field_simp

/-! ### The `30°` frontier (Corollary 5.2) -/

/-- The two activity tests at fixed `φ`: `A/(2 sin φ cos φ) = A/cos(2φ - π/2)`. -/
lemma two_sin_mul_cos (φ : ℝ) : 2 * sin φ * cos φ = cos (2 * φ - π / 2) := by
  rw [cos_sub_pi_div_two, sin_two_mul]

/-- The `K₁`-test is the stricter one iff `2 sin φ ≤ 1` iff `φ ≤ π/6` (on `[0, π/2]`). -/
lemma two_sin_le_one_iff {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ π / 2) :
    2 * sin φ ≤ 1 ↔ φ ≤ π / 6 := by
  have hpi := Real.pi_pos
  have h6 := sin_pi_div_six
  constructor
  · intro h
    by_contra hlt
    replace hlt := not_le.1 hlt
    have := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) h1 hlt
    linarith
  · intro h
    have := sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h
    linarith

lemma Pfront_abs (A ϑ : ℝ) : Pfront A |ϑ| = Pfront A ϑ := by
  unfold Pfront; rw [Real.cos_abs]

lemma Pfront_neg (A ϑ : ℝ) : Pfront A (-ϑ) = Pfront A ϑ := by
  unfold Pfront; rw [cos_neg]

/-- **The integral of Corollary 5.2**:
`(2/π)[∫₀^{π/6} P + ∫_{π/6}^{π/2} P(|2φ - π/2|)] = (r + 3B)/2`. -/
theorem frontier_integral (A : ℝ) :
    2 / π * ((∫ ϑ in (0 : ℝ)..π / 6, Pfront A ϑ) +
        ∫ φ in (π / 6)..π / 2, Pfront A |2 * φ - π / 2|) =
      (2 / π * (∫ ϑ in (0 : ℝ)..π / 2, Pfront A ϑ) +
        3 * (2 / π * ∫ ϑ in (0 : ℝ)..π / 6, Pfront A ϑ)) / 2 := by
  have hsub : ∫ φ in (π / 6)..π / 2, Pfront A |2 * φ - π / 2| =
      2⁻¹ * ∫ ϑ in (-(π / 6))..π / 2, Pfront A ϑ := by
    simp only [Pfront_abs]
    rw [intervalIntegral.integral_comp_mul_sub (Pfront A) two_ne_zero, smul_eq_mul,
      show 2 * (π / 6) - π / 2 = -(π / 6) by ring, show 2 * (π / 2) - π / 2 = π / 2 by ring]
  have hneg : ∫ ϑ in (-(π / 6))..0, Pfront A ϑ = ∫ ϑ in (0 : ℝ)..π / 6, Pfront A ϑ := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := π / 6) (Pfront A)
    simp only [Pfront_neg, neg_zero] at h
    exact h.symm
  rw [hsub, ← intervalIntegral.integral_add_adjacent_intervals (a := -(π / 6)) (b := 0) (c := π / 2)
    (intervalIntegrable_Pfront A _ _) (intervalIntegrable_Pfront A _ _), hneg]
  ring

/-- `P` is strictly increasing on `[0, π/2)` when `A > 0`. -/
lemma Pfront_lt {A a b : ℝ} (hA : 0 < A) (ha : 0 ≤ a) (hab : a < b) (hb : b < π / 2) :
    Pfront A a < Pfront A b := by
  have hcb : 0 < cos b := cos_pos_of_mem_Ioo ⟨by linarith, hb⟩
  have hcab : cos b < cos a := cos_lt_cos_of_nonneg_of_le_pi_div_two ha hb.le hab
  have hca : 0 < cos a := hcb.trans hcab
  have h1 : A / cos a < A / cos b := div_lt_div_of_pos_left hA hcb hcab
  have := E2c_lt (div_pos hA hca).le h1
  unfold Pfront; linarith

lemma Pfront_le {A a b : ℝ} (hA : 0 < A) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < π / 2) :
    Pfront A a ≤ Pfront A b := by
  rcases hab.lt_or_eq with h | h
  · exact (Pfront_lt hA ha h hb).le
  · rw [h]

lemma continuousOn_Pfront (A : ℝ) {a b : ℝ} (ha : -(π / 2) < a) (hb : b < π / 2) :
    ContinuousOn (Pfront A) (Icc a b) := by
  unfold Pfront
  refine continuousOn_const.sub (continuous_E2c.comp_continuousOn
    (continuousOn_const.div continuous_cos.continuousOn fun x hx => ?_))
  exact (cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩).ne'

/-- **`B < r/3`** (Corollary 5.2): `3 ∫₀^{π/6} P < ∫₀^{π/2} P` when `A > 0`. -/
theorem frontier_lt {A : ℝ} (hA : 0 < A) :
    3 * ∫ ϑ in (0 : ℝ)..π / 6, Pfront A ϑ < ∫ ϑ in (0 : ℝ)..π / 2, Pfront A ϑ := by
  have hpi := Real.pi_pos
  set p := Pfront A (π / 6) with hp
  have hI := intervalIntegrable_Pfront A
  -- `∫₀^{π/6} P ≤ (π/6) p`
  have h1 : ∫ ϑ in (0 : ℝ)..π / 6, Pfront A ϑ ≤ ∫ ϑ in (0 : ℝ)..π / 6, p :=
    intervalIntegral.integral_mono_on (by positivity) (hI _ _) intervalIntegrable_const
      fun x hx => Pfront_le hA hx.1 hx.2 (by linarith)
  -- `∫_{π/6}^{π/3} P > (π/6) p`
  have h2 : ∫ ϑ in (π / 6)..π / 3, p < ∫ ϑ in (π / 6)..π / 3, Pfront A ϑ :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by linarith)
      continuousOn_const (continuousOn_Pfront A (by linarith) (by linarith))
      (fun x hx => Pfront_le hA (by positivity) hx.1.le (by linarith [hx.2]))
      ⟨π / 3, ⟨by linarith, le_rfl⟩, Pfront_lt hA (by positivity) (by linarith) (by linarith)⟩
  -- `∫_{π/3}^{π/2} P ≥ (π/6) p`
  have h3 : ∫ ϑ in (π / 3)..π / 2, p ≤ ∫ ϑ in (π / 3)..π / 2, Pfront A ϑ :=
    intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) intervalIntegrable_const (hI _ _)
      fun x hx => Pfront_le hA (by positivity) (by linarith [hx.1]) hx.2
  have hsplit : ∫ ϑ in (0 : ℝ)..π / 2, Pfront A ϑ = (∫ ϑ in (0 : ℝ)..π / 6, Pfront A ϑ) +
      (∫ ϑ in (π / 6)..π / 3, Pfront A ϑ) + ∫ ϑ in (π / 3)..π / 2, Pfront A ϑ := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hI _ _) (hI _ _),
      intervalIntegral.integral_add_adjacent_intervals (hI _ _) (hI _ _)]
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h1 h2 h3
  rw [hsplit]
  nlinarith

/-- **The two components differ** (Corollary 5.2): with `r = (2/π)∫₀^{π/2} P`,
`B = (2/π)∫₀^{π/6} P` and `I = (r + 3B)/2`, one has `2(r - I) > 0`. -/
theorem frontier_symmDiff_pos {A : ℝ} (hA : 0 < A) :
    0 < 2 * (2 / π * (∫ ϑ in (0 : ℝ)..π / 2, Pfront A ϑ) -
      (2 / π * (∫ ϑ in (0 : ℝ)..π / 2, Pfront A ϑ) +
        3 * (2 / π * ∫ ϑ in (0 : ℝ)..π / 6, Pfront A ϑ)) / 2) := by
  have hpi := Real.pi_pos
  have h := frontier_lt hA
  have h2 : 0 < 2 / π := by positivity
  have := mul_lt_mul_of_pos_left h h2
  nlinarith

end ConicFarey
