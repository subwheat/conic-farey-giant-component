import ConicFarey.AllContacts

/-!
# Brick P2: the parameters of the paper and their limits

The paper's scale: `R → ∞` (a real number), `L = 2 log R`, targets `bR ≤ q < b'R`.  In terms of
`sample` (`n₁ < q ≤ n₂`): `n₁ = lowOf b R = ⌈bR⌉₊ - 1` and `n₂ = lowOf b' R`
(`lowOf_lt_iff`, `le_lowOf_iff`).  The other parameters are explicit functions of `R`:
* `sc = √L` and `J = ⌈√L⌉₊` slices (the radius `a/L` is `a/sc²`, so `levelErr = O(1/√L)`),
* the gap `g = gOf J` (`2 max(2, sc⁸) + 1 ≤ 2^g`),
* `Nw = ⌊log₂ n₁⌋ - 6(⌊log₂ J⌋ + 1)` blocks for the windows (so `n₁/2^Nw ≥ J⁶ ≥ L³`),
* `Na = ⌊log₂(n₁ + 1)⌋` blocks in all (every contact has `Q < 2^Na ≤ n₁ + 1`),
* the gap `ga = g + (Na - Nw)` for the spread sets of `range Na` (they lie in `range Nw`).
This file proves `Na/L → 1/(2 log 2)`, `ga/L → 0`, that the level, target and root errors tend
to `0`, the inequalities that hold for `R` large, and `#targets ≥ c₀ (n₂ + 1)²`.
-/

open Filter Topology Finset

namespace ConicFarey

/-- `L = 2 log R`. -/
noncomputable def LOf (R : ℝ) : ℝ := 2 * Real.log R

/-- `⌈bR⌉₊ - 1`: `n₁ < q ↔ bR ≤ q` and `q ≤ n₂ ↔ q < b'R`. -/
noncomputable def lowOf (b R : ℝ) : ℕ := ⌈b * R⌉₊ - 1

/-- The number of slices `J = ⌈√L⌉₊`. -/
noncomputable def JOf (R : ℝ) : ℕ := ⌈Real.sqrt (LOf R)⌉₊

/-- The number of blocks of the windows. -/
noncomputable def NwOf (b R : ℝ) : ℕ := Nat.log 2 (lowOf b R) - 6 * (Nat.log 2 (JOf R) + 1)

/-- The number of all blocks. -/
noncomputable def NaOf (b R : ℝ) : ℕ := Nat.log 2 (lowOf b R + 1)

/-- The gap of the spread sets of `range Na`. -/
noncomputable def gaOf (b R : ℝ) : ℕ := gOf (JOf R) + (NaOf b R - NwOf b R)

lemma lowOf_lt_iff {b R : ℝ} (h : 0 < b * R) (q : ℕ) : lowOf b R < q ↔ b * R ≤ q := by
  have h1 := Nat.ceil_pos.2 h
  rw [lowOf, ← Nat.ceil_le]
  omega

lemma le_lowOf_iff {b R : ℝ} (h : 0 < b * R) (q : ℕ) : q ≤ lowOf b R ↔ (q : ℝ) < b * R := by
  have h1 := Nat.ceil_pos.2 h
  rw [lowOf, ← Nat.lt_ceil]
  omega

lemma lowOf_add_one {b R : ℝ} (h : 0 < b * R) : lowOf b R + 1 = ⌈b * R⌉₊ := by
  have h1 := Nat.ceil_pos.2 h
  rw [lowOf]
  omega

lemma lowOf_bounds {b R : ℝ} (h : 0 < b * R) :
    b * R - 1 ≤ (lowOf b R : ℝ) ∧ (lowOf b R : ℝ) ≤ b * R := by
  have e : ((lowOf b R : ℕ) : ℝ) + 1 = ⌈b * R⌉₊ := by exact_mod_cast lowOf_add_one h
  have h1 := Nat.le_ceil (b * R)
  have h2 := Nat.ceil_lt_add_one h.le
  constructor <;> linarith

/-- `2^{⌊log₂ m⌋} ≤ m < 2^{⌊log₂ m⌋ + 1}`, after `log`. -/
lemma natLog_bounds {m : ℕ} (hm : 1 ≤ m) :
    (Nat.log 2 m : ℝ) * Real.log 2 ≤ Real.log m ∧
      Real.log m < ((Nat.log 2 m : ℝ) + 1) * Real.log 2 := by
  have h1 : ((2 ^ Nat.log 2 m : ℕ) : ℝ) ≤ m := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have h2 : (m : ℝ) < ((2 ^ (Nat.log 2 m + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m
  push_cast at h1 h2
  constructor
  · rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h1
  · have := Real.log_lt_log (by exact_mod_cast hm) h2
    rw [Real.log_pow] at this
    push_cast at this
    exact this

lemma log_succ_le (m : ℕ) : Nat.log 2 (m + 1) ≤ Nat.log 2 m + 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · calc Nat.log 2 (m + 1) ≤ Nat.log 2 (m * 2) := Nat.log_mono_right (by omega)
      _ = Nat.log 2 m + 1 := Nat.log_mul_base (by norm_num) (by omega)

lemma NaOf_sub_NwOf_le (b R : ℝ) : NaOf b R - NwOf b R ≤ 6 * JOf R + 7 := by
  have h1 := log_succ_le (lowOf b R)
  have h2 := Nat.log_le_self 2 (JOf R)
  unfold NaOf NwOf
  omega

lemma NwOf_le_NaOf (b R : ℝ) : NwOf b R ≤ NaOf b R := by
  have h := Nat.log_mono_right (b := 2) (Nat.le_add_right (lowOf b R) 1)
  unfold NaOf NwOf
  omega

lemma gaOf_le (b R : ℝ) : gaOf b R ≤ 14 * JOf R + 17 := by
  have h1 := NaOf_sub_NwOf_le b R
  have h2 := Nat.log_le_self 2 (JOf R)
  unfold gaOf gOf
  omega

lemma tendsto_LOf : Tendsto LOf atTop atTop :=
  Real.tendsto_log_atTop.const_mul_atTop two_pos

lemma tendsto_sqrt_LOf : Tendsto (fun R => Real.sqrt (LOf R)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_LOf

lemma tendsto_JOf : Tendsto JOf atTop atTop :=
  tendsto_nat_ceil_atTop.comp tendsto_sqrt_LOf

lemma JOf_bounds {R : ℝ} (h : 1 ≤ LOf R) :
    1 ≤ Real.sqrt (LOf R) ∧ Real.sqrt (LOf R) ≤ JOf R ∧ (JOf R : ℝ) ≤ 2 * Real.sqrt (LOf R) ∧
      1 ≤ JOf R := by
  have hs : 1 ≤ Real.sqrt (LOf R) := Real.one_le_sqrt.2 h
  have h1 := Nat.le_ceil (Real.sqrt (LOf R))
  have h2 := Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.sqrt (LOf R))
  refine ⟨hs, h1, by rw [JOf]; linarith, ?_⟩
  have : (1 : ℝ) ≤ JOf R := hs.trans h1
  exact_mod_cast this

/-- `log ⌈bR⌉₊ / L → 1/2`. -/
lemma tendsto_log_ceil_div {b : ℝ} (hb : 0 < b) :
    Tendsto (fun R => Real.log (⌈b * R⌉₊ : ℝ) / LOf R) atTop (𝓝 (1 / 2)) := by
  have hlo : Tendsto (fun R => 1 / 2 + Real.log b / LOf R) atTop (𝓝 (1 / 2)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_LOf)
  have hhi : Tendsto (fun R => 1 / 2 + Real.log (2 * b) / LOf R) atTop (𝓝 (1 / 2)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_LOf)
  have hev : ∀ᶠ R in atTop, 1 < R ∧ 1 / b ≤ R :=
    (eventually_gt_atTop 1).and (eventually_ge_atTop (1 / b))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hev] with R ⟨hR1, hRb⟩
    have hL : 0 < LOf R := by rw [LOf]; have := Real.log_pos hR1; linarith
    have hbR : 1 ≤ b * R := by rwa [div_le_iff₀ hb, mul_comm] at hRb
    have hlR : Real.log R ≠ 0 := (Real.log_pos hR1).ne'
    have e : 1 / 2 + Real.log b / LOf R = (Real.log b + Real.log R) / LOf R := by
      rw [LOf]; field_simp; ring
    rw [e]
    apply div_le_div_of_nonneg_right _ hL.le
    rw [← Real.log_mul hb.ne' (by linarith)]
    exact Real.log_le_log (by linarith) (Nat.le_ceil _)
  · filter_upwards [hev] with R ⟨hR1, hRb⟩
    have hL : 0 < LOf R := by rw [LOf]; have := Real.log_pos hR1; linarith
    have hbR : 1 ≤ b * R := by rwa [div_le_iff₀ hb, mul_comm] at hRb
    have hlR : Real.log R ≠ 0 := (Real.log_pos hR1).ne'
    have e : 1 / 2 + Real.log (2 * b) / LOf R = (Real.log (2 * b) + Real.log R) / LOf R := by
      rw [LOf]; field_simp; ring
    rw [e]
    apply div_le_div_of_nonneg_right _ hL.le
    rw [← Real.log_mul (by positivity) (by linarith)]
    have h2 := Nat.ceil_lt_add_one (by linarith : 0 ≤ b * R)
    have h3 : (0 : ℝ) < ⌈b * R⌉₊ := by exact_mod_cast Nat.ceil_pos.2 (by linarith)
    exact Real.log_le_log h3 (by linarith)

/-- **`Na/L → 1/(2 log 2)`.** -/
lemma tendsto_NaOf_div {b : ℝ} (hb : 0 < b) :
    Tendsto (fun R => (NaOf b R : ℝ) / LOf R) atTop (𝓝 (1 / (2 * Real.log 2))) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA := tendsto_log_ceil_div hb
  have hhi : Tendsto (fun R => Real.log (⌈b * R⌉₊ : ℝ) / LOf R / Real.log 2) atTop
      (𝓝 (1 / (2 * Real.log 2))) := by
    have := hA.div_const (Real.log 2)
    rw [div_div] at this
    exact this
  have hlo : Tendsto (fun R => Real.log (⌈b * R⌉₊ : ℝ) / LOf R / Real.log 2 - 1 / LOf R) atTop
      (𝓝 (1 / (2 * Real.log 2))) := by
    have h0 : Tendsto (fun R => (1 : ℝ) / LOf R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_LOf
    have := hhi.sub h0
    rw [sub_zero] at this
    exact this
  have hev : ∀ᶠ R in atTop, 1 < R ∧ 0 < b * R :=
    (eventually_gt_atTop 1).and (eventually_gt_atTop 0 |>.mono fun R hR => by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hev] with R ⟨hR1, hbR⟩
    have hL : 0 < LOf R := by rw [LOf]; have := Real.log_pos hR1; linarith
    have hm : 1 ≤ ⌈b * R⌉₊ := Nat.ceil_pos.2 hbR
    obtain ⟨-, h2⟩ := natLog_bounds hm
    have e : (NaOf b R : ℝ) = Nat.log 2 ⌈b * R⌉₊ := by rw [NaOf, lowOf_add_one hbR]
    have key : Real.log (⌈b * R⌉₊ : ℝ) / Real.log 2 - 1 ≤ (Nat.log 2 ⌈b * R⌉₊ : ℝ) := by
      rw [div_sub_one hl2.ne', div_le_iff₀ hl2]; linarith
    have e2 : Real.log (⌈b * R⌉₊ : ℝ) / LOf R / Real.log 2 - 1 / LOf R =
        (Real.log (⌈b * R⌉₊ : ℝ) / Real.log 2 - 1) / LOf R := by
      have := hL.ne'; have := hl2.ne'; field_simp
    rw [e, e2]
    exact div_le_div_of_nonneg_right key hL.le
  · filter_upwards [hev] with R ⟨hR1, hbR⟩
    have hL : 0 < LOf R := by rw [LOf]; have := Real.log_pos hR1; linarith
    have hm : 1 ≤ ⌈b * R⌉₊ := Nat.ceil_pos.2 hbR
    obtain ⟨h1, -⟩ := natLog_bounds hm
    have e : (NaOf b R : ℝ) = Nat.log 2 ⌈b * R⌉₊ := by rw [NaOf, lowOf_add_one hbR]
    have key : (Nat.log 2 ⌈b * R⌉₊ : ℝ) ≤ Real.log (⌈b * R⌉₊ : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hl2]; exact h1
    rw [e, div_right_comm]
    exact div_le_div_of_nonneg_right key hL.le

/-- **`ga/L → 0`.** -/
lemma tendsto_gaOf_div (b : ℝ) : Tendsto (fun R => (gaOf b R : ℝ) / LOf R) atTop (𝓝 0) := by
  have hlim : Tendsto (fun R => 45 / Real.sqrt (LOf R)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_sqrt_LOf
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [tendsto_LOf.eventually_ge_atTop 1] with R hR
    have : 0 < LOf R := by linarith
    positivity
  · filter_upwards [tendsto_LOf.eventually_ge_atTop 1] with R hR
    obtain ⟨hs, -, hJ2, -⟩ := JOf_bounds hR
    have hL : 0 < LOf R := by linarith
    have hg : (gaOf b R : ℝ) ≤ 14 * JOf R + 17 := by exact_mod_cast gaOf_le b R
    have hss : Real.sqrt (LOf R) * Real.sqrt (LOf R) = LOf R := Real.mul_self_sqrt hL.le
    rw [div_le_div_iff₀ hL (by linarith)]
    have h1 : (gaOf b R : ℝ) ≤ 45 * Real.sqrt (LOf R) := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ Real.sqrt (LOf R))
    nlinarith

/-- `J/L → 0`. -/
lemma tendsto_JOf_div : Tendsto (fun R => (JOf R : ℝ) / LOf R) atTop (𝓝 0) := by
  have hlim : Tendsto (fun R => 2 / Real.sqrt (LOf R)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_sqrt_LOf
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [tendsto_LOf.eventually_ge_atTop 1] with R hR
    have : 0 < LOf R := by linarith
    positivity
  · filter_upwards [tendsto_LOf.eventually_ge_atTop 1] with R hR
    obtain ⟨hs, -, hJ2, -⟩ := JOf_bounds hR
    have hL : 0 < LOf R := by linarith
    have hss : Real.sqrt (LOf R) * Real.sqrt (LOf R) = LOf R := Real.mul_self_sqrt hL.le
    rw [div_le_div_iff₀ hL (by linarith)]
    have h2 := mul_le_mul_of_nonneg_right hJ2 (by linarith : 0 ≤ Real.sqrt (LOf R))
    nlinarith

/-- For `R` large, `6J + 7 ≤ Na`. -/
lemma ev_NaOf_ge {b : ℝ} (hb : 0 < b) : ∀ᶠ R in atTop, 6 * JOf R + 7 ≤ NaOf b R := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := (tendsto_NaOf_div hb).sub (((tendsto_JOf_div.const_mul 6).add
    ((tendsto_const_nhds (x := (7 : ℝ))).div_atTop tendsto_LOf)))
  simp only [mul_zero, add_zero, sub_zero] at h
  have hpos : (0 : ℝ) < 1 / (2 * Real.log 2) := by positivity
  filter_upwards [h.eventually (lt_mem_nhds hpos), tendsto_LOf.eventually_gt_atTop 0]
    with R h1 hL
  have e : (NaOf b R : ℝ) / LOf R - (6 * ((JOf R : ℝ) / LOf R) + 7 / LOf R) =
      ((NaOf b R : ℝ) - (6 * JOf R + 7)) / LOf R := by field_simp
  rw [e] at h1
  have h2 := (div_pos_iff_of_pos_right hL).1 h1
  have : (6 * JOf R + 7 : ℝ) ≤ NaOf b R := by linarith
  exact_mod_cast this

/-- For `R` large, `J⁶ ≤ n₁/2^Nw`. -/
lemma ev_Y {b : ℝ} (hb : 0 < b) :
    ∀ᶠ R in atTop, (JOf R : ℝ) ^ 6 ≤ (lowOf b R : ℝ) / 2 ^ NwOf b R := by
  filter_upwards [ev_NaOf_ge hb] with R hR
  have h1 := log_succ_le (lowOf b R)
  have h2 := Nat.log_le_self 2 (JOf R)
  have hNa : NaOf b R = Nat.log 2 (lowOf b R + 1) := rfl
  have hℓ : 6 * (Nat.log 2 (JOf R) + 1) ≤ Nat.log 2 (lowOf b R) := by omega
  have hm : lowOf b R ≠ 0 := by
    intro h; rw [h, Nat.log_zero_right] at hℓ; omega
  have e1 : 2 ^ NwOf b R * 2 ^ (6 * (Nat.log 2 (JOf R) + 1)) = 2 ^ Nat.log 2 (lowOf b R) := by
    rw [← pow_add]; congr 1; unfold NwOf; omega
  have e2 : 2 ^ Nat.log 2 (lowOf b R) ≤ lowOf b R := Nat.pow_log_le_self 2 hm
  have e3 : JOf R ^ 6 ≤ 2 ^ (6 * (Nat.log 2 (JOf R) + 1)) := by
    rw [pow_mul']
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by norm_num) _).le 6
  have key : 2 ^ NwOf b R * JOf R ^ 6 ≤ lowOf b R :=
    (Nat.mul_le_mul_left _ e3).trans (e1 ▸ e2)
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact_mod_cast key

/-- For `R` large, `L³ ≤ J⁶ ≤ n₁/2^Nw`. -/
lemma ev_Y_L {b : ℝ} (hb : 0 < b) :
    ∀ᶠ R in atTop, LOf R ^ 3 ≤ (lowOf b R : ℝ) / 2 ^ NwOf b R := by
  filter_upwards [ev_Y hb, tendsto_LOf.eventually_ge_atTop 1] with R hY hR
  obtain ⟨-, hJ, -, -⟩ := JOf_bounds hR
  have hL : 0 ≤ LOf R := by linarith
  have hJ2 : LOf R ≤ (JOf R : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hJ 2
    rwa [Real.sq_sqrt hL] at this
  have : LOf R ^ 3 ≤ ((JOf R : ℝ) ^ 2) ^ 3 := pow_le_pow_left₀ hL hJ2 3
  rw [← pow_mul] at this
  exact this.trans hY

/-- For `R` large, `(1 + λ) n₁ ≤ n₂` with `λ = (b' - b)/(2b)`. -/
lemma ev_ratio {b b' : ℝ} (hb : 0 < b) (hbb : b < b') :
    ∀ᶠ R in atTop, (1 + (b' - b) / (2 * b)) * (lowOf b R : ℝ) ≤ lowOf b' R := by
  filter_upwards [eventually_ge_atTop (2 / (b' - b)), eventually_gt_atTop 0] with R hR hR0
  have hbR : 0 < b * R := by positivity
  have hb'R : 0 < b' * R := mul_pos (by linarith) hR0
  obtain ⟨-, h1⟩ := lowOf_bounds hbR
  obtain ⟨h2, -⟩ := lowOf_bounds hb'R
  have hlr : 0 ≤ 1 + (b' - b) / (2 * b) := by
    have : 0 ≤ (b' - b) / (2 * b) := div_nonneg (by linarith) (by positivity)
    linarith
  have h3 := mul_le_mul_of_nonneg_left h1 hlr
  have e : (1 + (b' - b) / (2 * b)) * (b * R) = (b + b') / 2 * R := by field_simp; ring
  have h4 : 2 ≤ (b' - b) * R := by rwa [div_le_iff₀ (by linarith), mul_comm] at hR
  linarith

/-- For `R` large, `(a/L) w̄ n₂ < 2^Na`: every contact lies in a block `< Na`. -/
lemma ev_height {b b' a w₁ : ℝ} (hb : 0 < b) (hbb : b < b') (ha : 0 ≤ a) (hw₁ : 0 ≤ w₁) :
    ∀ᶠ R in atTop, a / LOf R * w₁ * (lowOf b' R : ℝ) < 2 ^ NaOf b R := by
  have hlim : Tendsto (fun R => a * w₁ * b' / LOf R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_LOf
  filter_upwards [hlim.eventually (gt_mem_nhds (show (0 : ℝ) < b / 2 by positivity)),
    eventually_gt_atTop 0, tendsto_LOf.eventually_gt_atTop 0] with R h1 hR0 hL
  have hbR : 0 < b * R := by positivity
  have hb'R : 0 < b' * R := mul_pos (by linarith) hR0
  obtain ⟨-, h2⟩ := lowOf_bounds hb'R
  have h3 : ((lowOf b R + 1 : ℕ) : ℝ) < 2 * 2 ^ NaOf b R := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (lowOf b R + 1)
    rw [pow_succ] at this
    exact_mod_cast (by unfold NaOf; omega : lowOf b R + 1 < 2 * 2 ^ NaOf b R)
  rw [lowOf_add_one hbR] at h3
  have h4 := Nat.le_ceil (b * R)
  have h5 : a / LOf R * w₁ * (lowOf b' R : ℝ) ≤ a / LOf R * w₁ * (b' * R) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have e : a / LOf R * w₁ * (b' * R) = a * w₁ * b' / LOf R * R := by field_simp
  have h6 := mul_lt_mul_of_pos_right h1 hR0
  linarith

/-- **The level error tends to `0`** with the radius `a/sc²` and `sc → ∞` slices. -/
lemma tendsto_levelErr_sc {M : ℕ} (hM : 0 < M) {a w₀ w₁ : ℝ} (ha : 0 < a) (hw₀ : 0 < w₀)
    {ι : Type*} {F : Filter ι} {η sc : ι → ℝ} (hη : Tendsto η F (𝓝 0))
    (hsc : Tendsto sc F atTop) :
    Tendsto (fun i => levelErr M (a / sc i ^ 2) w₀ w₁ (η i) (sc i)) F (𝓝 0) := by
  have hcard : (0 : ℝ) < (primClasses M).card := by exact_mod_cast card_primClasses_pos hM
  have hF : Tendsto (fun i => 4 + 128 * (4 / 3 * (2 * (1 + η i) ^ 2 * (a * w₁))) +
      448 / (6 / Real.pi ^ 2 / (2 * (primClasses M).card) * (4 / 5 * (2 * (1 - η i) *
        (a * w₀))))) F (𝓝 (4 + 128 * (4 / 3 * (2 * (1 + 0) ^ 2 * (a * w₁))) +
      448 / (6 / Real.pi ^ 2 / (2 * (primClasses M).card) * (4 / 5 * (2 * (1 - 0) *
        (a * w₀)))))) := by
    refine (tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul ((tendsto_const_nhds.add hη).pow 2)).mul tendsto_const_nhds)))).add
      (tendsto_const_nhds.div (tendsto_const_nhds.mul (tendsto_const_nhds.mul
        ((tendsto_const_nhds.mul (tendsto_const_nhds.sub hη)).mul tendsto_const_nhds))) ?_)
    have := mul_pos ha hw₀
    have := Real.pi_pos
    positivity
  have hinv : Tendsto (fun i => (2 * Real.log 2 * sc i)⁻¹) F (𝓝 0) := by
    have hl : 0 < 2 * Real.log 2 := by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); linarith
    exact (hsc.const_mul_atTop hl).inv_tendsto_atTop
  have := hF.mul hinv
  rw [mul_zero] at this
  refine this.congr' ?_
  filter_upwards [hsc.eventually_ge_atTop 1] with i hi
  have hn0 : sc i ≠ 0 := by linarith
  have e1 : 2 * (1 + η i) ^ 2 * (a / sc i ^ 2 * w₁) * sc i ^ 2 =
      2 * (1 + η i) ^ 2 * (a * w₁) := by field_simp
  have e0 : 2 * (1 - η i) * (a / sc i ^ 2 * w₀) * sc i ^ 2 =
      2 * (1 - η i) * (a * w₀) := by field_simp
  rw [levelErr, e1, e0]
  ring

/-- **The relative error of the targets of a small window tends to `0`.** -/
lemma tendsto_targetErr_paper {M : ℕ} (hM : 0 < M) {a w₀ w₁ lam b b' : ℝ} (ha : 0 < a)
    (hw₀ : 0 < w₀) (hb : 0 < b) (hbb : b < b') :
    Tendsto (fun R => targetErr M lam (2 * (a / LOf R * w₀)) (3 * (a / LOf R * w₁))
      ((lowOf b R : ℝ) / 2 ^ NwOf b R) (lowOf b' R)) atTop (𝓝 0) := by
  have hcard : (0 : ℝ) < (primClasses M).card := by exact_mod_cast card_primClasses_pos hM
  set c : ℝ := 6 / Real.pi ^ 2 / (2 * (primClasses M).card) with hc
  have hc0 : 0 < c := by have := Real.pi_pos; positivity
  have hb' : 0 < b' := by linarith
  set A : ℝ := |2 + Real.log (2 * b')| with hA
  have hA0 : 0 ≤ A := abs_nonneg _
  have hinvL : Tendsto (fun R => 1 / LOf R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_LOf
  have h1 : Tendsto (fun R => 3 * (3 * (a / LOf R * w₁))) atTop (𝓝 0) := by
    have := ((tendsto_const_nhds (x := a)).div_atTop tendsto_LOf).mul_const w₁
    simpa using (this.const_mul 3).const_mul 3
  have h2 : Tendsto (fun R => 3 / ((lowOf b R : ℝ) / 2 ^ NwOf b R)) atTop (𝓝 0) := by
    have hl3 := hinvL.const_mul 3
    rw [mul_zero] at hl3
    refine squeeze_zero' ?_ ?_ hl3
    · filter_upwards [ev_Y_L hb, tendsto_LOf.eventually_ge_atTop 1] with R hY hR
      have : 0 < (lowOf b R : ℝ) / 2 ^ NwOf b R := lt_of_lt_of_le (by positivity) hY
      positivity
    · filter_upwards [ev_Y_L hb, tendsto_LOf.eventually_ge_atTop 1] with R hY hR
      have hL3 : LOf R ≤ LOf R ^ 3 := le_self_pow₀ hR (by norm_num)
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (hL3.trans hY)
  have h3 : Tendsto (fun R => 4 * (2 + Real.log (2 * (lowOf b' R : ℝ))) /
      (c * (2 * (a / LOf R * w₀)) * ((lowOf b R : ℝ) / 2 ^ NwOf b R))) atTop (𝓝 0) := by
    have hl3 := hinvL.const_mul ((2 * A + 1) / (c * a * w₀))
    rw [mul_zero] at hl3
    refine squeeze_zero' ?_ ?_ hl3
    · filter_upwards [ev_Y_L hb, tendsto_LOf.eventually_ge_atTop 1, eventually_gt_atTop 0,
        eventually_ge_atTop (2 / b')] with R hY hR hR0 hR2
      have hb'R : 2 ≤ b' * R := by rwa [div_le_iff₀ hb', mul_comm] at hR2
      obtain ⟨h4, -⟩ := lowOf_bounds (by linarith : 0 < b' * R)
      have : 0 ≤ Real.log (2 * (lowOf b' R : ℝ)) := Real.log_nonneg (by linarith)
      have : 0 < (lowOf b R : ℝ) / 2 ^ NwOf b R := lt_of_lt_of_le (by positivity) hY
      have : 0 < LOf R := by linarith
      positivity
    · filter_upwards [ev_Y_L hb, tendsto_LOf.eventually_ge_atTop 1, eventually_gt_atTop 0,
        eventually_ge_atTop (2 / b')] with R hY hR hR0 hR2
      have hb'R : 2 ≤ b' * R := by rwa [div_le_iff₀ hb', mul_comm] at hR2
      obtain ⟨h4, h5⟩ := lowOf_bounds (by linarith : 0 < b' * R)
      have hL : 0 < LOf R := by linarith
      have hlog0 : 0 ≤ Real.log (2 * (lowOf b' R : ℝ)) := Real.log_nonneg (by linarith)
      have hlog : Real.log (2 * (lowOf b' R : ℝ)) ≤ Real.log (2 * b') + LOf R / 2 := by
        have : Real.log (2 * (lowOf b' R : ℝ)) ≤ Real.log (2 * b' * R) :=
          Real.log_le_log (by linarith) (by linarith)
        rw [Real.log_mul (by positivity) hR0.ne'] at this
        rw [LOf]; linarith
      have hnum : 4 * (2 + Real.log (2 * (lowOf b' R : ℝ))) ≤ 4 * (A + LOf R / 2) := by
        have := le_abs_self (2 + Real.log (2 * b'))
        linarith
      have hv : 0 < c * (2 * (a / LOf R * w₀)) := by positivity
      have hden : c * (2 * (a / LOf R * w₀)) * LOf R ^ 3 ≤
          c * (2 * (a / LOf R * w₀)) * ((lowOf b R : ℝ) / 2 ^ NwOf b R) :=
        mul_le_mul_of_nonneg_left hY hv.le
      have hs1 : 4 * (2 + Real.log (2 * (lowOf b' R : ℝ))) /
          (c * (2 * (a / LOf R * w₀)) * ((lowOf b R : ℝ) / 2 ^ NwOf b R)) ≤
          4 * (2 + Real.log (2 * (lowOf b' R : ℝ))) / (c * (2 * (a / LOf R * w₀)) * LOf R ^ 3) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      have hs2 := div_le_div_of_nonneg_right hnum (by positivity : 0 ≤
        c * (2 * (a / LOf R * w₀)) * LOf R ^ 3)
      refine hs1.trans (hs2.trans ?_)
      have e : c * (2 * (a / LOf R * w₀)) * LOf R ^ 3 = c * a * w₀ * (2 * LOf R ^ 2) := by
        field_simp
      rw [e, mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hP : 0 < c * a * w₀ := by positivity
      have : 0 ≤ c * a * w₀ * LOf R * (4 * A) * (LOf R - 1) :=
        mul_nonneg (by positivity) (by linarith)
      nlinarith
  have hG := (tendsto_const_nhds (x := 1 + 1 / lam)).mul ((h1.add h2).add h3)
  simp only [add_zero, mul_zero] at hG
  refine hG.congr' (Eventually.of_forall fun R => ?_)
  simp only [targetErr, hc]

/-- **The relative error of the root count tends to `0`.** -/
lemma tendsto_rootTargetErr_paper (M : ℕ) (D lam : ℝ) {b b' : ℝ} (hb : 0 < b) (hbb : b < b') :
    Tendsto (fun R => rootTargetErr M lam D (lowOf b R) (lowOf b' R)) atTop (𝓝 0) := by
  have hb' : 0 < b' := by linarith
  have hR : Tendsto (fun R : ℝ => 1 / R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hlR : Tendsto (fun R : ℝ => Real.log R / R) atTop (𝓝 0) := by
    have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa using this
  have hA : Tendsto (fun R => 2 / (lowOf b R : ℝ)) atTop (𝓝 0) := by
    have hl3 := hR.const_mul (4 / b)
    rw [mul_zero] at hl3
    refine squeeze_zero' ?_ ?_ hl3
    · exact Eventually.of_forall fun R => by positivity
    · filter_upwards [eventually_ge_atTop (2 / b), eventually_gt_atTop 0] with R hR2 hR0
      have hbR : 2 ≤ b * R := by rwa [div_le_iff₀ hb, mul_comm] at hR2
      obtain ⟨h4, -⟩ := lowOf_bounds (by linarith : 0 < b * R)
      rw [mul_one_div, div_div, div_le_div_iff₀ (by linarith) (by positivity)]
      linarith
  have hB : Tendsto (fun R => (2 + Real.log (lowOf b' R : ℝ)) / (lowOf b R : ℝ)) atTop (𝓝 0) := by
    have hlim := (hR.const_mul (2 * (2 + Real.log b') / b)).add (hlR.const_mul (2 / b))
    simp only [mul_zero, add_zero] at hlim
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_ge_atTop (2 / b), eventually_ge_atTop (2 / b')]
        with R hR2 hR2'
      have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR2
      have hb'R : 2 ≤ b' * R := by rwa [div_le_iff₀ hb', mul_comm] at hR2'
      obtain ⟨h4, -⟩ := lowOf_bounds (by linarith : 0 < b' * R)
      have : 0 ≤ Real.log (lowOf b' R : ℝ) := Real.log_nonneg (by linarith)
      positivity
    · filter_upwards [eventually_ge_atTop (2 / b), eventually_ge_atTop (2 / b'),
        eventually_ge_atTop (Real.exp 2 / b')] with R hR2 hR2' hRe
      have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR2
      have hbR : 2 ≤ b * R := by rwa [div_le_iff₀ hb, mul_comm] at hR2
      have hb'R : 2 ≤ b' * R := by rwa [div_le_iff₀ hb', mul_comm] at hR2'
      obtain ⟨h4, -⟩ := lowOf_bounds (by linarith : 0 < b * R)
      obtain ⟨h6, h7⟩ := lowOf_bounds (by linarith : 0 < b' * R)
      have hlog : Real.log (lowOf b' R : ℝ) ≤ Real.log b' + Real.log R := by
        rw [← Real.log_mul hb'.ne' hR0.ne']
        exact Real.log_le_log (by linarith) h7
      have hlog0 : 0 ≤ 2 + Real.log b' + Real.log R := by
        have : 2 ≤ Real.log (b' * R) := by
          rw [Real.le_log_iff_exp_le (by positivity)]
          rwa [div_le_iff₀ hb', mul_comm] at hRe
        rw [Real.log_mul hb'.ne' hR0.ne'] at this
        linarith
      have hl0 : 0 ≤ Real.log (lowOf b' R : ℝ) := Real.log_nonneg (by linarith)
      have e : 2 * (2 + Real.log b') / b * (1 / R) + 2 / b * (Real.log R / R) =
          (2 + Real.log b' + Real.log R) / (b * R / 2) := by field_simp
      rw [e]
      exact div_le_div₀ hlog0 (by linarith) (by positivity) (by linarith)
  have hcard : (0 : ℝ) ≤ (primClasses M).card := by positivity
  have hG := (tendsto_const_nhds (x := 1 + 1 / lam)).mul
    (hA.add (hB.const_mul ((1 + 4 * D) / (6 / Real.pi ^ 2 / (2 * (primClasses M).card) * D))))
  simp only [mul_zero, add_zero] at hG
  refine hG.congr' (Eventually.of_forall fun R => ?_)
  simp only [rootTargetErr]
  ring

/-- **Enough targets**: `#S ≥ c (β - α) λ/(4(1 + λ)²) · (n₂ + 1)²` once the root error is
`≤ 1/2`. -/
lemma sample_card_ge' {α β : ℝ} (hαβ : α < β) {M : ℕ} (hM : 0 < M) {a₀ b₀ : ℕ}
    (hab : (a₀, b₀) ∈ primClasses M) {n₁ n₂ : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (hn₁ : (1 : ℝ) ≤ n₁) (hn : (1 + lam) * n₁ ≤ n₂)
    (hrt : rootTargetErr M lam (β - α) n₁ n₂ ≤ 1 / 2) :
    6 / Real.pi ^ 2 / (2 * (primClasses M).card) * (β - α) * lam / (4 * (1 + lam) ^ 2) *
        ((n₂ : ℝ) + 1) ^ 2 ≤ (sample α β M a₀ (b₀ : ℤ) n₁ n₂).card := by
  have hcard : (0 : ℝ) < (primClasses M).card := by exact_mod_cast card_primClasses_pos hM
  set K := 6 / Real.pi ^ 2 / (2 * ((primClasses M).card : ℝ)) * (β - α) with hK
  have hK0 : 0 < K := by
    have := Real.pi_pos; have : 0 < β - α := by linarith
    positivity
  have h := sample_root_rel hαβ hM hab hn₁ hlam hn
  rw [← hK] at h
  have hn1 : (0 : ℝ) ≤ n₁ := by positivity
  have hn2 : (1 : ℝ) ≤ n₂ := by nlinarith
  have hsq : ((1 + lam) * n₁) ^ 2 ≤ (n₂ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hn 2
  have hX : 0 ≤ K * ((n₂ : ℝ) ^ 2 - (n₁ : ℝ) ^ 2) := by
    have h0 : (n₁ : ℝ) ≤ (1 + lam) * n₁ := by have := mul_nonneg hlam.le hn1; linarith
    have : (n₁ : ℝ) ^ 2 ≤ ((1 + lam) * n₁) ^ 2 := pow_le_pow_left₀ hn1 h0 2
    exact mul_nonneg hK0.le (by linarith)
  have h1 := (abs_le.1 h).1
  have h2 := mul_le_mul_of_nonneg_left hrt hX
  have hS : K * ((n₂ : ℝ) ^ 2 - (n₁ : ℝ) ^ 2) / 2 ≤ (sample α β M a₀ (b₀ : ℤ) n₁ n₂).card := by
    linarith
  refine le_trans ?_ hS
  have key : lam * ((n₂ : ℝ) + 1) ^ 2 ≤ 2 * (1 + lam) ^ 2 * ((n₂ : ℝ) ^ 2 - (n₁ : ℝ) ^ 2) := by
    have e1 : ((1 + lam) * n₁) ^ 2 = (1 + lam) ^ 2 * (n₁ : ℝ) ^ 2 := by ring
    have h3 : ((n₂ : ℝ) + 1) ^ 2 ≤ 4 * (n₂ : ℝ) ^ 2 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 hlam.le
    have h5 : 0 ≤ lam ^ 2 * (n₂ : ℝ) ^ 2 := by positivity
    nlinarith
  have hpos : 0 < 4 * (1 + lam) ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hpos (by norm_num)]
  have := mul_le_mul_of_nonneg_left key hK0.le
  nlinarith

end ConicFarey
