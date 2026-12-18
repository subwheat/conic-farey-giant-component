import ConicFarey.TrueSandwich

/-!
# Brick 4d-iv-b: the parameters and their limits

The scale is `L = n²`.  The other parameters are explicit functions of `n`:
* `J = sc = n` slices (so `levelErr = O(1/n)` once the radius is `a/L`),
* the gap `g = 8(⌊log₂ n⌋ + 1) + 2` (`2^g = 4 P⁸` with `n < P = 2^{⌊log₂ n⌋+1}`), so that
  `2 max(2, n⁸) + 1 ≤ 2^g` and `g/L → 0`,
* `N = ⌊λ n²⌋₊` blocks (`N/L → λ`),
* the targets between `n₁ = 2^N n⁶` and `n₂ = 2 n₁`,
* `η = (4 w₁/w₀ + a w₁/r₀)/2^g`.
This file proves the inequalities they satisfy and that the level, root and base errors tend
to `0`.
-/

open Filter Topology Finset

namespace ConicFarey

/-- The gap between two blocks of a spread set. -/
def gOf (n : ℕ) : ℕ := 8 * (Nat.log 2 n + 1) + 2

/-- The number of blocks. -/
noncomputable def NOf (lam : ℝ) (n : ℕ) : ℕ := ⌊lam * (n : ℝ) ^ 2⌋₊

/-- The smallest denominator of the targets. -/
def n₁Of (N n : ℕ) : ℕ := 2 ^ N * n ^ 6

lemma two_pow_gOf (n : ℕ) :
    (2 : ℝ) ^ gOf n = 4 * ((2 : ℝ) ^ (Nat.log 2 n + 1)) ^ 8 := by
  rw [gOf, pow_add, mul_comm 8, pow_mul]
  norm_num
  ring

lemma succ_le_P (n : ℕ) : (n : ℝ) + 1 ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := by
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  have : n + 1 ≤ 2 ^ (Nat.log 2 n + 1) := h
  exact_mod_cast this

lemma gs_le (n : ℕ) (hn : 1 ≤ n) :
    2 * max 2 ((n : ℝ) ^ 8) + 1 ≤ (2 : ℝ) ^ gOf n := by
  rw [two_pow_gOf]
  set P := (2 : ℝ) ^ (Nat.log 2 n + 1)
  have hP := succ_le_P n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0 : ℝ) ≤ n := by positivity
  have h1 : (n : ℝ) ^ 8 ≤ P ^ 8 := pow_le_pow_left₀ h0 (by linarith) 8
  have h2 : (2 : ℝ) ^ 8 ≤ P ^ 8 := pow_le_pow_left₀ (by norm_num) (by linarith) 8
  have h3 : max 2 ((n : ℝ) ^ 8) ≤ (n : ℝ) ^ 8 + 2 :=
    max_le (by have := pow_nonneg h0 8; linarith) (by linarith)
  norm_num at h2
  linarith

lemma succ_le_two_pow_gOf (n : ℕ) : (n : ℝ) + 1 ≤ (2 : ℝ) ^ gOf n := by
  rw [two_pow_gOf]
  have hP := succ_le_P n
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := one_le_pow₀ (by norm_num)
  have h2 : (2 : ℝ) ^ (Nat.log 2 n + 1) ≤ ((2 : ℝ) ^ (Nat.log 2 n + 1)) ^ 8 :=
    le_self_pow₀ h1 (by norm_num)
  linarith

lemma tendsto_two_pow_gOf : Tendsto (fun n => (2 : ℝ) ^ gOf n) atTop atTop :=
  tendsto_atTop_mono (fun n => (le_add_of_nonneg_right zero_le_one).trans
    (succ_le_two_pow_gOf n)) tendsto_natCast_atTop_atTop

lemma tendsto_gOf_div : Tendsto (fun n => (gOf n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => 18 * (1 / (n : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 18
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : (Nat.log 2 n : ℝ) ≤ n := by exact_mod_cast Nat.log_le_self 2 n
  have hg : (gOf n : ℝ) ≤ 18 * n := by
    simp only [gOf]; push_cast; linarith
  rw [div_le_iff₀ (by positivity)]
  have : 18 * (1 / (n : ℝ)) * (n : ℝ) ^ 2 = 18 * n := by field_simp
  linarith

lemma tendsto_NOf_div {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (fun n => (NOf lam n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 lam) := by
  have hlow : Tendsto (fun n : ℕ => lam - 1 / (n : ℝ) ^ 2) atTop (𝓝 lam) := by
    have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
    have := (tendsto_const_nhds (x := lam)).sub h
    simpa [div_pow] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      positivity
    have := Nat.lt_floor_add_one (lam * (n : ℝ) ^ 2)
    have e : lam - 1 / (n : ℝ) ^ 2 = (lam * (n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2 := by field_simp
    rw [e, NOf]
    exact div_le_div_of_nonneg_right (by linarith) hn2.le
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      positivity
    rw [div_le_iff₀ hn2, NOf]
    exact Nat.floor_le (by positivity)

/-- `(1 + log H)/H` decreases for `H ≥ 1`. -/
lemma one_add_log_div_anti {H₀ H : ℝ} (h1 : 1 ≤ H₀) (h : H₀ ≤ H) :
    (1 + Real.log H) / H ≤ (1 + Real.log H₀) / H₀ := by
  have hH₀ : 0 < H₀ := by linarith
  have hH : 0 < H := by linarith
  rw [div_le_div_iff₀ hH hH₀]
  have hl0 : 0 ≤ Real.log H₀ := Real.log_nonneg h1
  have hq : Real.log (H / H₀) ≤ H / H₀ - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hH.ne' hH₀.ne'] at hq
  have e : H₀ * (H / H₀ - 1) = H - H₀ := by field_simp
  have h2 := mul_le_mul_of_nonneg_left hq hH₀.le
  have h3 := mul_le_mul_of_nonneg_right h hl0
  rw [e] at h2
  linarith

/-- The tail of the root error: `n(1 + log 2^g)/2^g ≤ 3/(n + 1)`. -/
lemma root_tail (n : ℕ) :
    (n : ℝ) * (1 + Real.log ((2 : ℝ) ^ gOf n)) / (2 : ℝ) ^ gOf n ≤ 3 / ((n : ℝ) + 1) := by
  have hP := succ_le_P n
  set P := (2 : ℝ) ^ (Nat.log 2 n + 1) with hPdef
  have hP1 : (1 : ℝ) ≤ P := by have : (0 : ℝ) ≤ n := by positivity
                               linarith
  have hlP : ((Nat.log 2 n : ℝ) + 1) ≤ P := by
    have : Nat.log 2 n + 1 < 2 ^ (Nat.log 2 n + 1) := Nat.lt_two_pow_self
    have : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ ((2 ^ (Nat.log 2 n + 1) : ℕ) : ℝ) := by
      exact_mod_cast this.le
    push_cast at this
    exact this
  have hlog : Real.log ((2 : ℝ) ^ gOf n) ≤ gOf n := by
    rw [Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have hg0 : (0 : ℝ) ≤ gOf n := by positivity
    nlinarith
  have hg : (gOf n : ℝ) ≤ 8 * P + 2 := by
    simp only [gOf]; push_cast; linarith
  have hpow := two_pow_gOf n
  rw [← hPdef] at hpow
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h3P : (3 : ℝ) * 2 ^ gOf n = 12 * P ^ 8 := by rw [hpow]; ring
  have h0 : (0 : ℝ) ≤ n := by positivity
  have hlog0 : 0 ≤ Real.log ((2 : ℝ) ^ gOf n) := Real.log_nonneg (one_le_pow₀ (by norm_num))
  -- `n (1 + log 2^g)(n + 1) ≤ P · 11 P · P ≤ 12 P⁸`
  have e1 : (n : ℝ) * (1 + Real.log ((2 : ℝ) ^ gOf n)) ≤ P * (11 * P) := by
    apply mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have e2 : (n : ℝ) * (1 + Real.log ((2 : ℝ) ^ gOf n)) * ((n : ℝ) + 1) ≤ P * (11 * P) * P :=
    mul_le_mul e1 hP (by linarith) (by positivity)
  have e3 : P ^ 3 ≤ P ^ 8 := pow_le_pow_right₀ hP1 (by norm_num)
  have e4 : 0 ≤ P ^ 8 := by positivity
  have e5 : P * (11 * P) * P = 11 * P ^ 3 := by ring
  linarith

/-- The bound for the root error. -/
noncomputable def eROf (M : ℕ) (r₀ : ℝ) (n : ℕ) : ℝ :=
  (4 / n + rootErrConst M r₀ * (3 / ((n : ℝ) + 1))) / (2 * Real.log 2)

lemma rootErrConst_nonneg (M : ℕ) {D₀ : ℝ} (hD₀ : 0 < D₀) : 0 ≤ rootErrConst M D₀ := by
  rw [rootErrConst]; positivity

/-- The root error at every block `≥ g`, for both widths. -/
lemma rootErr_tail {M : ℕ} (hM : 0 < M) {n : ℕ} (hn : 1 ≤ n) {r₀ η : ℝ} (hr₀ : 0 < r₀)
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2) (b : ℕ) (hb : gOf n ≤ b) :
    rootErr M n (2 ^ b) ((1 + η) * (2 + η) * r₀) ≤ eROf M r₀ n ∧
      rootErr M n (2 ^ b) (2 * (1 - η) * r₀) ≤ eROf M r₀ n := by
  have hH : (1 : ℤ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
  have key : ∀ D, r₀ ≤ D → rootErr M n (2 ^ b) D ≤ eROf M r₀ n := by
    intro D hD
    have h := (rootErr_le hM hn hH hr₀ hD).2
    refine h.trans ?_
    rw [eROf]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine add_le_add le_rfl ?_
    apply mul_le_mul_of_nonneg_left _ (rootErrConst_nonneg M hr₀)
    have hb' : (2 : ℝ) ^ gOf n ≤ ((2 ^ b : ℤ) : ℝ) := by
      push_cast; exact pow_le_pow_right₀ (by norm_num) hb
    have h1 : (1 : ℝ) ≤ 2 ^ gOf n := one_le_pow₀ (by norm_num)
    have ha := one_add_log_div_anti h1 hb'
    have hn0 : (0 : ℝ) ≤ n := by positivity
    calc (n : ℝ) * (1 + Real.log ((2 ^ b : ℤ) : ℝ)) / ((2 ^ b : ℤ) : ℝ)
        = n * ((1 + Real.log ((2 ^ b : ℤ) : ℝ)) / ((2 ^ b : ℤ) : ℝ)) := by ring
      _ ≤ n * ((1 + Real.log (2 ^ gOf n)) / 2 ^ gOf n) := mul_le_mul_of_nonneg_left ha hn0
      _ = n * (1 + Real.log (2 ^ gOf n)) / 2 ^ gOf n := by ring
      _ ≤ 3 / ((n : ℝ) + 1) := root_tail n
  constructor
  · apply key
    have h := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (1 + η) * (2 + η) by nlinarith) hr₀.le
    linarith
  · apply key
    have h := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 * (1 - η) by linarith) hr₀.le
    linarith

lemma tendsto_eROf (M : ℕ) (r₀ : ℝ) : Tendsto (eROf M r₀) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => 4 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 4
  have h2 : Tendsto (fun n : ℕ => 3 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 3
  have := (h1.add (h2.const_mul (rootErrConst M r₀))).div_const (2 * Real.log 2)
  simp only [mul_zero, add_zero, zero_div] at this
  exact this

/-- **The level error tends to `0`** with the radius `a/n²` and `n` slices. -/
lemma tendsto_levelErr {M : ℕ} (hM : 0 < M) {a w₀ w₁ : ℝ} (ha : 0 < a) (hw₀ : 0 < w₀)
    {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => levelErr M (a / (n : ℝ) ^ 2) w₀ w₁ (η n) n) atTop (𝓝 0) := by
  have hcard : (0 : ℝ) < (primClasses M).card := by exact_mod_cast card_primClasses_pos hM
  have hc : (0 : ℝ) < 6 / Real.pi ^ 2 / (2 * (primClasses M).card) := by
    have := Real.pi_pos; positivity
  have hF : Tendsto (fun n => 4 + 128 * (4 / 3 * (2 * (1 + η n) ^ 2 * (a * w₁))) +
      448 / (6 / Real.pi ^ 2 / (2 * (primClasses M).card) * (4 / 5 * (2 * (1 - η n) *
        (a * w₀))))) atTop (𝓝 (4 + 128 * (4 / 3 * (2 * (1 + 0) ^ 2 * (a * w₁))) +
      448 / (6 / Real.pi ^ 2 / (2 * (primClasses M).card) * (4 / 5 * (2 * (1 - 0) *
        (a * w₀)))))) := by
    refine (tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul ((tendsto_const_nhds.add hη).pow 2)).mul tendsto_const_nhds)))).add
      (tendsto_const_nhds.div (tendsto_const_nhds.mul (tendsto_const_nhds.mul
        ((tendsto_const_nhds.mul (tendsto_const_nhds.sub hη)).mul tendsto_const_nhds))) ?_)
    have := mul_pos ha hw₀
    positivity
  have hinv : Tendsto (fun n : ℕ => (2 * Real.log 2 * (n : ℝ))⁻¹) atTop (𝓝 0) := by
    have hl : 0 < 2 * Real.log 2 := by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); linarith
    exact (tendsto_natCast_atTop_atTop.const_mul_atTop hl).inv_tendsto_atTop
  have := hF.mul hinv
  rw [mul_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have e1 : 2 * (1 + η n) ^ 2 * (a / (n : ℝ) ^ 2 * w₁) * (n : ℝ) ^ 2 =
      2 * (1 + η n) ^ 2 * (a * w₁) := by field_simp
  have e0 : 2 * (1 - η n) * (a / (n : ℝ) ^ 2 * w₀) * (n : ℝ) ^ 2 =
      2 * (1 - η n) * (a * w₀) := by field_simp
  rw [levelErr, e1, e0]
  ring

lemma n₁Of_cast (N n : ℕ) : ((n₁Of N n : ℕ) : ℝ) = 2 ^ N * (n : ℝ) ^ 6 := by
  simp [n₁Of]

/-- `log(k n₁) ≤ (9 + λ) n²` for `1 ≤ k ≤ 4`. -/
lemma log_targets_le {lam : ℝ} (hlam : 0 ≤ lam) {n : ℕ} (hn : 1 ≤ n) {k : ℝ} (hk : 1 ≤ k)
    (hk4 : k ≤ 4) :
    Real.log (k * ((n₁Of (NOf lam n) n : ℕ) : ℝ)) ≤ (9 + lam) * (n : ℝ) ^ 2 := by
  rw [n₁Of_cast]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk0 : 0 < k := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  rw [Real.log_mul hk0.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  have h1 : Real.log k ≤ k - 1 := Real.log_le_sub_one_of_pos hk0
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have h3 : Real.log n ≤ n - 1 := Real.log_le_sub_one_of_pos hn0
  have hN : (NOf lam n : ℝ) ≤ lam * (n : ℝ) ^ 2 := Nat.floor_le (by positivity)
  have hN0 : (0 : ℝ) ≤ NOf lam n := by positivity
  have h4 : (NOf lam n : ℝ) * Real.log 2 ≤ NOf lam n := mul_le_of_le_one_right hN0 h2
  have h5 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  push_cast
  linarith

/-- **The relative error of the targets of a small window tends to `0`.** -/
lemma tendsto_targetErr {M : ℕ} (hM : 0 < M) {a w₀ w₁ lam : ℝ} (ha : 0 < a) (hw₀ : 0 < w₀)
    (hlam : 0 ≤ lam) :
    Tendsto (fun n : ℕ => targetErr M 1 (2 * (a / (n : ℝ) ^ 2 * w₀))
      (3 * (a / (n : ℝ) ^ 2 * w₁)) (((n₁Of (NOf lam n) n : ℕ) : ℝ) / (2 : ℝ) ^ NOf lam n)
      ((2 * n₁Of (NOf lam n) n : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hcard : (0 : ℝ) < (primClasses M).card := by exact_mod_cast card_primClasses_pos hM
  have hc : (0 : ℝ) < 6 / Real.pi ^ 2 / (2 * (primClasses M).card) := by
    have := Real.pi_pos; positivity
  have hp : ∀ j : ℕ, j ≠ 0 → Tendsto (fun n : ℕ => (n : ℝ) ^ j) atTop atTop :=
    fun j hj => (tendsto_pow_atTop hj).comp tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => (2 + Real.log (2 * ((2 * n₁Of (NOf lam n) n : ℕ) : ℝ))) /
      (n : ℝ) ^ 4) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ => (11 + lam) / (n : ℝ) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hp 2 (by norm_num))
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h1 : (1 : ℝ) ≤ ((n₁Of (NOf lam n) n : ℕ) : ℝ) := by
        rw [n₁Of_cast]
        have := one_le_pow₀ (M₀ := ℝ) (n := NOf lam n) (by norm_num : (1 : ℝ) ≤ 2)
        have := one_le_pow₀ (n := 6) hn1
        nlinarith
      have : 0 ≤ Real.log (2 * ((2 * n₁Of (NOf lam n) n : ℕ) : ℝ)) :=
        Real.log_nonneg (by push_cast; linarith)
      positivity
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have e : (2 : ℝ) * ((2 * n₁Of (NOf lam n) n : ℕ) : ℝ) =
          4 * ((n₁Of (NOf lam n) n : ℕ) : ℝ) := by push_cast; ring
      rw [e]
      have hl := log_targets_le hlam hn (by norm_num : (1 : ℝ) ≤ 4) le_rfl
      have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : 2 + Real.log (4 * ((n₁Of (NOf lam n) n : ℕ) : ℝ)) ≤ (11 + lam) * (n : ℝ) ^ 2 := by
        nlinarith
      have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (n : ℝ))
      have e4 : (n : ℝ) ^ 4 = (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := by ring
      rw [e4]
      linarith
  have h1 : Tendsto (fun n : ℕ => 1 / (n : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hp 2 (by norm_num))
  have h6 : Tendsto (fun n : ℕ => 1 / (n : ℝ) ^ 6) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hp 6 (by norm_num))
  have hG := (((h1.const_mul (9 * (a * w₁))).add (h6.const_mul 3)).add
    (hlog.const_mul (2 / (6 / Real.pi ^ 2 / (2 * (primClasses M).card) * a * w₀)))).const_mul 2
  simp only [mul_zero, add_zero] at hG
  refine hG.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hY : ((n₁Of (NOf lam n) n : ℕ) : ℝ) / (2 : ℝ) ^ NOf lam n = (n : ℝ) ^ 6 := by
    rw [n₁Of_cast]; field_simp
  rw [targetErr, hY]
  field_simp
  ring

/-- **The relative error of the root count tends to `0`.** -/
lemma tendsto_rootTargetErr (M : ℕ) (D : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (fun n : ℕ => rootTargetErr M 1 D ((n₁Of (NOf lam n) n : ℕ) : ℝ)
      ((2 * n₁Of (NOf lam n) n : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hp : ∀ j : ℕ, j ≠ 0 → Tendsto (fun n : ℕ => (n : ℝ) ^ j) atTop atTop :=
    fun j hj => (tendsto_pow_atTop hj).comp tendsto_natCast_atTop_atTop
  have hn1le : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ 6 ≤ ((n₁Of (NOf lam n) n : ℕ) : ℝ) := by
    intro n hn
    rw [n₁Of_cast]
    have := one_le_pow₀ (M₀ := ℝ) (n := NOf lam n) (by norm_num : (1 : ℝ) ≤ 2)
    have h6 : (0 : ℝ) ≤ (n : ℝ) ^ 6 := by positivity
    nlinarith
  have hA : Tendsto (fun n : ℕ => 2 / ((n₁Of (NOf lam n) n : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ => 2 / (n : ℝ) ^ 6) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hp 6 (by norm_num))
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hlim
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (hn1le n hn)
  have hB : Tendsto (fun n : ℕ => (2 + Real.log ((2 * n₁Of (NOf lam n) n : ℕ) : ℝ)) /
      ((n₁Of (NOf lam n) n : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ => (11 + lam) / (n : ℝ) ^ 4) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hp 4 (by norm_num))
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h6 := hn1le n hn
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 6 := one_le_pow₀ hn1
      have : 0 ≤ Real.log ((2 * n₁Of (NOf lam n) n : ℕ) : ℝ) :=
        Real.log_nonneg (by push_cast; linarith)
      have : (0 : ℝ) < ((n₁Of (NOf lam n) n : ℕ) : ℝ) := by linarith
      positivity
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h6 := hn1le n hn
      have e : ((2 * n₁Of (NOf lam n) n : ℕ) : ℝ) = 2 * ((n₁Of (NOf lam n) n : ℕ) : ℝ) := by
        push_cast; ring
      rw [e]
      have hl := log_targets_le hlam hn (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
      have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
      have h2 : 2 + Real.log (2 * ((n₁Of (NOf lam n) n : ℕ) : ℝ)) ≤ (11 + lam) * (n : ℝ) ^ 2 := by
        nlinarith
      have hpos : (0 : ℝ) < (n : ℝ) ^ 6 := by positivity
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 4)
      have h4 : (11 + lam) * (n : ℝ) ^ 6 ≤ (11 + lam) * ((n₁Of (NOf lam n) n : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left h6 (by linarith)
      have e6 : (11 + lam) * (n : ℝ) ^ 2 * (n : ℝ) ^ 4 = (11 + lam) * (n : ℝ) ^ 6 := by ring
      linarith
  have hG := (hA.add (hB.const_mul ((1 + 4 * D) /
    (6 / Real.pi ^ 2 / (2 * (primClasses M).card) * D)))).const_mul 2
  simp only [mul_zero, add_zero] at hG
  refine hG.congr' (Eventually.of_forall fun n => ?_)
  simp only [rootTargetErr]
  ring

/-- **Enough targets**: `#S ≥ c(β - α)/6 · (n₂ + 1)²` once the root error is `≤ 1/2`. -/
lemma sample_card_ge {α β : ℝ} (hαβ : α < β) {M : ℕ} (hM : 0 < M) {a₀ b₀ : ℕ}
    (hab : (a₀, b₀) ∈ primClasses M) {n₁ : ℕ} (hn₁ : 1 ≤ n₁)
    (hrt : rootTargetErr M 1 (β - α) n₁ ((2 * n₁ : ℕ) : ℝ) ≤ 1 / 2) :
    6 / Real.pi ^ 2 / (2 * (primClasses M).card) * (β - α) / 6 *
        (((2 * n₁ : ℕ) : ℝ) + 1) ^ 2 ≤ (sample α β M a₀ (b₀ : ℤ) n₁ (2 * n₁)).card := by
  have hcard : (0 : ℝ) < (primClasses M).card := by exact_mod_cast card_primClasses_pos hM
  set c := 6 / Real.pi ^ 2 / (2 * ((primClasses M).card : ℝ)) with hcdef
  have hc : 0 < c := by have := Real.pi_pos; positivity
  have hn1 : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn₁
  have h := sample_root_rel hαβ hM hab (n₁ := n₁) (n₂ := 2 * n₁) (lam := 1) hn1 one_pos
    (by push_cast; linarith)
  rw [← hcdef] at h
  have e2 : (((2 * n₁ : ℕ) : ℝ)) = 2 * (n₁ : ℝ) := by push_cast; ring
  rw [e2] at h hrt ⊢
  have hX : 0 ≤ c * (β - α) * ((2 * (n₁ : ℝ)) ^ 2 - (n₁ : ℝ) ^ 2) := by
    have : 0 < β - α := by linarith
    have : (n₁ : ℝ) ^ 2 ≤ (2 * (n₁ : ℝ)) ^ 2 := by nlinarith
    positivity
  have h1 := (abs_le.1 h).1
  have h2 := mul_le_mul_of_nonneg_left hrt hX
  have e3 : c * (β - α) * ((2 * (n₁ : ℝ)) ^ 2 - (n₁ : ℝ) ^ 2) = 3 * (c * (β - α)) * (n₁ : ℝ) ^ 2 := by
    ring
  have h4 : (2 * (n₁ : ℝ) + 1) ^ 2 ≤ 9 * (n₁ : ℝ) ^ 2 := by nlinarith
  have hcb : 0 ≤ c * (β - α) := by have : 0 < β - α := by linarith
                                   positivity
  have h5 := mul_le_mul_of_nonneg_left h4 hcb
  rw [e3] at h1 h2
  nlinarith

end ConicFarey
