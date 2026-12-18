import ConicFarey.JointLaw
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Brick Q11: the limit function `F_σ` of Theorem 1.3

`E₂(t) = ∫₀¹ e^{-t/y} dy` and `F_σ(z) = ∫_{I_σ} f_σ(x) (1 - E₂(2 z f_σ(x))) dx`.  The paper states
(after Theorem 1.2): *`F_σ` is continuous and strictly increasing from `0` to `1` on `[0, ∞)`*.

* `integral_fsigma`: `∫_{I_σ} f_σ = 1` (`f_σ` is a probability density);
* `Fsigma_zero`: `F_σ(0) = 0`;
* `continuousOn_Fsigma`: `F_σ` is continuous on `[0, ∞)`;
* `Fsigma_strictMonoOn`: `F_σ` is strictly increasing on `[0, ∞)`;
* `tendsto_Fsigma`: `F_σ(z) → 1` as `z → ∞`.

Continuity and the limit are dominated convergence (bound `f_σ`, integrable through the monotone
antiderivatives of `XCoord.lean`); inside the proofs `E₂` is replaced by its clamp
`E₂(max t 0)`, which is continuous on `ℝ` and equal to `E₂` for `t ≥ 0`.
-/

open Set Filter Topology Real MeasureTheory

namespace ConicFarey

/-- `E₂(t) = ∫₀¹ e^{-t/y} dy`. -/
noncomputable def E2 (t : ℝ) : ℝ := ∫ y in (0 : ℝ)..1, exp (-t / y)

/-- Left end of `I_σ`. -/
noncomputable def ilo (σ : ℤ) : ℝ := if σ = 1 then xi else 0

/-- Right end of `I_σ`. -/
noncomputable def ihi (σ : ℤ) : ℝ := if σ = 1 then 1 / 2 else xi

/-- `F_σ(z) = ∫_{I_σ} f_σ(x) (1 - E₂(2 z f_σ(x))) dx`. -/
noncomputable def Fsigma (σ : ℤ) (z : ℝ) : ℝ :=
  ∫ x in ilo σ..ihi σ, fsigma σ x * (1 - E2 (2 * z * fsigma σ x))

lemma Ibar_eq (σ : ℤ) : Ibar σ = Icc (ilo σ) (ihi σ) := by
  unfold Ibar ilo ihi; split_ifs <;> rfl

lemma xi_pos : 0 < xi := by
  unfold xi
  have h : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have : 1 / √2 < 1 := by rw [div_lt_one (by linarith)]; exact h
  linarith

lemma xi_lt_half : xi < 1 / 2 := by
  unfold xi
  have : (0 : ℝ) < 1 / √2 := by positivity
  linarith

lemma ilo_lt_ihi {σ : ℤ} : ilo σ < ihi σ := by
  unfold ilo ihi
  split_ifs
  · exact xi_lt_half
  · exact xi_pos

/-! ### `E₂` -/

/-- The clamp `E₂(max t 0)`. -/
noncomputable def E2c (t : ℝ) : ℝ := ∫ y in (0 : ℝ)..1, exp (-max t 0 / y)

lemma E2_eq_E2c {t : ℝ} (ht : 0 ≤ t) : E2 t = E2c t := by
  simp only [E2, E2c, max_eq_left ht]

lemma exp_neg_div_le_one {t y : ℝ} (ht : 0 ≤ t) (hy : 0 ≤ y) : exp (-t / y) ≤ 1 :=
  Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ht) hy)

lemma measurable_exp_neg_div (t : ℝ) : Measurable fun y : ℝ => exp (-t / y) :=
  (measurable_const.div measurable_id).exp

lemma intervalIntegrable_exp_neg_div {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun y => exp (-t / y)) volume 0 1 := by
  refine IntervalIntegrable.mono_fun' (g := fun _ => (1 : ℝ)) intervalIntegrable_const
    (measurable_exp_neg_div t).aestronglyMeasurable ?_
  rw [EventuallyLE, uIoc_of_le zero_le_one, ae_restrict_iff' measurableSet_Ioc]
  refine Eventually.of_forall fun y hy => ?_
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact exp_neg_div_le_one ht hy.1.le

lemma E2c_nonneg (t : ℝ) : 0 ≤ E2c t :=
  intervalIntegral.integral_nonneg zero_le_one (fun _ _ => (exp_pos _).le)

lemma E2c_le_one (t : ℝ) : E2c t ≤ 1 := by
  have h := intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_exp_neg_div (le_max_right t 0)) (intervalIntegrable_const (c := (1 : ℝ)))
    (fun y hy => exp_neg_div_le_one (le_max_right t 0) hy.1)
  unfold E2c
  simpa using h

lemma E2_zero : E2 0 = 1 := by simp [E2]

lemma continuous_E2c : Continuous E2c := by
  unfold E2c
  apply intervalIntegral.continuous_of_dominated_interval (bound := fun _ => (1 : ℝ))
  · intro t; exact (measurable_exp_neg_div _).aestronglyMeasurable
  · intro t
    refine Eventually.of_forall fun y hy => ?_
    rw [uIoc_of_le zero_le_one] at hy
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_neg_div_le_one (le_max_right t 0) hy.1.le
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun y _ =>
      Real.continuous_exp.comp (((continuous_id.max continuous_const).neg).div_const y)

lemma E2c_lt {t t' : ℝ} (ht : 0 ≤ t) (htt : t < t') : E2c t' < E2c t := by
  unfold E2c
  rw [max_eq_left ht, max_eq_left (ht.trans htt.le)]
  have h1 := intervalIntegrable_exp_neg_div ht
  have h2 := intervalIntegrable_exp_neg_div (ht.trans htt.le)
  have hpos : ∀ y ∈ Ioo (0 : ℝ) 1, 0 < (fun y => exp (-t / y) - exp (-t' / y)) y := by
    intro y hy
    simp only [sub_pos]
    exact exp_lt_exp.2 ((div_lt_div_iff_of_pos_right hy.1).2 (neg_lt_neg htt))
  have := intervalIntegral.intervalIntegral_pos_of_pos_on (h1.sub h2) hpos zero_lt_one
  rw [intervalIntegral.integral_sub h1 h2] at this
  linarith

lemma tendsto_E2c : Tendsto E2c atTop (𝓝 0) := by
  have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (a := 0) (b := 1) (F := fun t y => exp (-max t 0 / y)) (f := fun _ => (0 : ℝ)) (l := atTop)
    (fun _ => (1 : ℝ))
    (Eventually.of_forall fun t => (measurable_exp_neg_div _).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall fun y hy => by
      rw [uIoc_of_le zero_le_one] at hy
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact exp_neg_div_le_one (le_max_right t 0) hy.1.le)
    intervalIntegrable_const
    (Eventually.of_forall fun y hy => by
      rw [uIoc_of_le zero_le_one] at hy
      have h1 : Tendsto (fun t : ℝ => max t 0 / y) atTop atTop :=
        (tendsto_atTop_mono (fun t => le_max_left t 0) tendsto_id).atTop_div_const hy.1
      have h2 : Tendsto (fun t : ℝ => -max t 0 / y) atTop atBot := by
        simp_rw [neg_div]; exact tendsto_neg_atTop_atBot.comp h1
      exact Real.tendsto_exp_atBot.comp h2)
  show Tendsto (fun t => ∫ y in (0 : ℝ)..1, exp (-max t 0 / y)) atTop (𝓝 0)
  simpa using h

/-! ### `B` and `f_σ` -/

lemma continuous_Bfun : Continuous Bfun := by
  unfold Bfun; fun_prop

lemma Bfun_pos {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {x : ℝ} (hx : x ∈ Ioo (ilo σ) (ihi σ)) :
    0 < Bfun x := by
  unfold Bfun
  apply Real.sqrt_pos.2
  apply abs_pos.2
  have e := one_sub_two_xi
  have hs := inv_sqrt_two_sq
  have k0 : (0 : ℝ) < 1 / √2 := by positivity
  rcases hσ with rfl | rfl
  · simp only [ilo, ihi, ↓reduceIte] at hx
    have k1 : 0 < 1 - 2 * x := by linarith [hx.2]
    have k2 : 1 - 2 * x < 1 / √2 := by linarith [hx.1]
    nlinarith [mul_pos (sub_pos.2 k2) (add_pos k0 k1)]
  · simp only [ilo, ihi, show ((-1 : ℤ) = 1) = False by norm_num, ↓reduceIte] at hx
    have k2 : 1 / √2 < 1 - 2 * x := by linarith [hx.2]
    nlinarith [mul_pos (sub_pos.2 k2) (add_pos k0 k0)]

lemma fsigma_nonneg {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (x : ℝ) : 0 ≤ fsigma σ x := by
  have := Jsigma_pos hσ
  unfold fsigma Bfun
  positivity

lemma fsigma_pos {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {x : ℝ} (hx : x ∈ Ioo (ilo σ) (ihi σ)) :
    0 < fsigma σ x := by
  have := Jsigma_pos hσ
  have := Bfun_pos hσ hx
  unfold fsigma
  positivity

lemma measurable_fsigma (σ : ℤ) : Measurable (fsigma σ) :=
  measurable_const.div (measurable_const.mul continuous_Bfun.measurable)

lemma fsigma_eq (σ : ℤ) : fsigma σ = fun x => (Jsigma σ)⁻¹ * (1 / Bfun x) := by
  ext x; unfold fsigma; rw [one_div, mul_inv, one_div]

lemma intervalIntegrable_fsigma {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    IntervalIntegrable (fsigma σ) volume (ilo σ) (ihi σ) := by
  rw [fsigma_eq]
  apply IntervalIntegrable.const_mul
  rcases hσ with rfl | rfl
  · simp only [ilo, ihi, ↓reduceIte]
    exact intervalIntegrable_inv_Bfun_pos xi_lt_half.le le_rfl le_rfl
  · simp only [ilo, ihi, show ((-1 : ℤ) = 1) = False by norm_num, ↓reduceIte]
    exact intervalIntegrable_inv_Bfun_neg xi_pos.le le_rfl

lemma arcosh_sqrt_two : arcosh √2 = Real.log (1 + √2) := by
  unfold arcosh
  rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num
  ring_nf

/-- **`f_σ` is a probability density on `I_σ`**: `∫_{I_σ} f_σ = 1`. -/
theorem integral_fsigma {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    ∫ x in ilo σ..ihi σ, fsigma σ x = 1 := by
  have hJ := Jsigma_pos hσ
  have hs2 : (0 : ℝ) < √2 := by positivity
  rw [fsigma_eq, intervalIntegral.integral_const_mul]
  rcases hσ with rfl | rfl
  · simp only [ilo, ihi, ↓reduceIte]
    rw [integral_Bfun_pos xi_lt_half.le le_rfl le_rfl]
    simp only [Hpos, one_sub_two_xi, sqrt_two_mul_inv, arcsin_one]
    norm_num
    rw [Jsigma_one]
    field_simp
    ring
  · simp only [ilo, ihi, show ((-1 : ℤ) = 1) = False by norm_num, ↓reduceIte]
    rw [integral_Bfun_neg xi_pos.le le_rfl]
    simp only [Hneg, one_sub_two_xi, sqrt_two_mul_inv, arcosh_zero]
    norm_num
    rw [arcosh_sqrt_two, Jsigma_neg_one]
    have hl : 0 < Real.log (1 + √2) := Real.log_pos (by linarith)
    field_simp

/-! ### `F_σ` -/

/-- `F_σ` with the clamped `E₂`; it agrees with `F_σ` on `[0, ∞)`. -/
noncomputable def Gsigma (σ : ℤ) (z : ℝ) : ℝ :=
  ∫ x in ilo σ..ihi σ, fsigma σ x * (1 - E2c (2 * z * fsigma σ x))

lemma Fsigma_eq_G {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {z : ℝ} (hz : 0 ≤ z) :
    Fsigma σ z = Gsigma σ z := by
  unfold Fsigma Gsigma
  refine intervalIntegral.integral_congr (fun x _ => ?_)
  have h0 : 0 ≤ 2 * z * fsigma σ x := by have := fsigma_nonneg hσ x; positivity
  simp only [E2_eq_E2c h0]

lemma measurable_Gint (σ : ℤ) (z : ℝ) :
    Measurable fun x => fsigma σ x * (1 - E2c (2 * z * fsigma σ x)) := by
  have h1 : Measurable fun x => 2 * z * fsigma σ x := (measurable_fsigma σ).const_mul (2 * z)
  have h2 : Measurable fun x => E2c (2 * z * fsigma σ x) := continuous_E2c.measurable.comp h1
  have h3 : Measurable fun x => 1 - E2c (2 * z * fsigma σ x) := measurable_const.sub h2
  exact (measurable_fsigma σ).mul h3

lemma norm_Gint_le {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (z x : ℝ) :
    ‖fsigma σ x * (1 - E2c (2 * z * fsigma σ x))‖ ≤ fsigma σ x := by
  have h0 := fsigma_nonneg hσ x
  have h1 := E2c_nonneg (2 * z * fsigma σ x)
  have h2 := E2c_le_one (2 * z * fsigma σ x)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (by linarith))]
  nlinarith

lemma intervalIntegrable_Gint {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (z : ℝ) :
    IntervalIntegrable (fun x => fsigma σ x * (1 - E2c (2 * z * fsigma σ x))) volume
      (ilo σ) (ihi σ) :=
  IntervalIntegrable.mono_fun' (intervalIntegrable_fsigma hσ)
    (measurable_Gint σ z).aestronglyMeasurable
    (Eventually.of_forall fun x => norm_Gint_le hσ z x)

lemma continuous_Gsigma {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) : Continuous (Gsigma σ) := by
  unfold Gsigma
  apply intervalIntegral.continuous_of_dominated_interval (bound := fsigma σ)
  · intro z; exact (measurable_Gint σ z).aestronglyMeasurable
  · intro z; exact Eventually.of_forall fun x _ => norm_Gint_le hσ z x
  · exact intervalIntegrable_fsigma hσ
  · exact Eventually.of_forall fun x _ => continuous_const.mul (continuous_const.sub
      (continuous_E2c.comp ((continuous_const.mul continuous_id).mul continuous_const)))

/-- `F_σ(0) = 0`. -/
theorem Fsigma_zero (σ : ℤ) : Fsigma σ 0 = 0 := by
  simp [Fsigma, E2_zero]

/-- `F_σ` is continuous on `[0, ∞)`. -/
theorem continuousOn_Fsigma {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) : ContinuousOn (Fsigma σ) (Ici 0) :=
  (continuous_Gsigma hσ).continuousOn.congr fun _ hz => Fsigma_eq_G hσ hz

/-- `F_σ` is strictly increasing on `[0, ∞)`. -/
theorem Fsigma_strictMonoOn {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) : StrictMonoOn (Fsigma σ) (Ici 0) := by
  intro z hz z' hz' hzz
  rw [Fsigma_eq_G hσ hz, Fsigma_eq_G hσ hz']
  unfold Gsigma
  have h1 := intervalIntegrable_Gint hσ z
  have h2 := intervalIntegrable_Gint hσ z'
  have hpos : ∀ x ∈ Ioo (ilo σ) (ihi σ),
      0 < (fun x => fsigma σ x * (1 - E2c (2 * z' * fsigma σ x)) -
        fsigma σ x * (1 - E2c (2 * z * fsigma σ x))) x := by
    intro x hx
    have hf := fsigma_pos hσ hx
    have hz0 : (0 : ℝ) ≤ 2 * z * fsigma σ x := by
      have : (0 : ℝ) ≤ z := hz
      positivity
    have hlt : 2 * z * fsigma σ x < 2 * z' * fsigma σ x := by
      have : 2 * z < 2 * z' := by linarith
      exact mul_lt_mul_of_pos_right this hf
    have := E2c_lt hz0 hlt
    simp only
    nlinarith
  have := intervalIntegral.intervalIntegral_pos_of_pos_on (h2.sub h1) hpos ilo_lt_ihi
  rw [intervalIntegral.integral_sub h2 h1] at this
  linarith

/-- `F_σ(z) → 1` as `z → ∞`. -/
theorem tendsto_Fsigma {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) : Tendsto (Fsigma σ) atTop (𝓝 1) := by
  have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (a := ilo σ) (b := ihi σ) (F := fun z x => fsigma σ x * (1 - E2c (2 * z * fsigma σ x)))
    (f := fsigma σ) (l := atTop) (fsigma σ)
    (Eventually.of_forall fun z => (measurable_Gint σ z).aestronglyMeasurable)
    (Eventually.of_forall fun z => Eventually.of_forall fun x _ => norm_Gint_le hσ z x)
    (intervalIntegrable_fsigma hσ)
    (Eventually.of_forall fun x _ => by
      rcases eq_or_lt_of_le (fsigma_nonneg hσ x) with h0 | h0
      · simp only [← h0, zero_mul]
        exact tendsto_const_nhds
      · have h1 : Tendsto (fun z : ℝ => 2 * z * fsigma σ x) atTop atTop :=
          (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_mul_const h0
        have h2 := (tendsto_E2c.comp h1).const_sub 1
        have h3 := h2.const_mul (fsigma σ x)
        simpa using h3)
  rw [integral_fsigma hσ] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with z hz
  rw [Fsigma_eq_G hσ hz]
  rfl

end ConicFarey
