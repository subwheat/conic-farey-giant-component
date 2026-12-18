/-
Step 4d: the window `X₁ < m + γ n ≤ X₂` with the weights `1/(m + γ n)²`.

Since `q' = Q (m + γ n)`, this is the window `Q X₁ < q' ≤ Q X₂` of Step 4 with the weights
`Q²/q'²`. We cut the window geometrically, `Xⱼ = X₁ ρʲ` with `ρ = (X₂/X₁)^(1/J)`. On each slice
the weight lies between `1/X_{j+1}²` and `1/Xⱼ²`, and the count is known from
`TiltedArea.lean`. Since `1 - ρ⁻² ≤ 2 log ρ ≤ ρ² - 1` (from `log x ≤ x - 1`), no integral is
needed:

`|∑ 1/(m + γn)² - 2 c V log(X₂/X₁)| ≤ c V J (ρ - ρ⁻¹)² + ∑ⱼ (e(Xⱼ) + e(Xⱼ₊₁))/Xⱼ²`,

where `e` is the error of `abs_card_tilted_sub_le`. This is (4.3) of the paper before the
summation over classes: `2 log 2 · c V` with `X₂ = 2 X₁`.
-/
import ConicFarey.TiltedArea

open Finset

namespace ConicFarey

/-- The error term of `abs_card_tilted_sub_le`. -/
noncomputable def errT (M K : ℕ) (α β γ X : ℝ) : ℝ :=
  6 / Real.pi ^ 2 / (2 * (primClasses M).card) * X ^ 2 * γ * (β - α) ^ 2 /
      (K * (1 + γ * α) ^ 3) +
    2 * (6 / Real.pi ^ 2 / (2 * (primClasses M).card)) * (β - α) * X / (1 + γ * α) +
    K * errU M ((β - α) / K) (X / (1 + γ * α))

lemma tilted_mono {α β γ X X' : ℝ} (hγ : 0 ≤ γ) (hα : 0 < 1 + γ * α) (hXX : X ≤ X')
    {M a : ℕ} {b : ℤ} : tilted α β γ X M a b ⊆ tilted α β γ X' M a b := by
  intro x hx
  rw [mem_tilted hγ hα] at hx ⊢
  exact ⟨⟨hx.1.1, hx.1.2.1, hx.1.2.2.1, hx.1.2.2.2.trans hXX⟩, hx.2⟩

/-- The weight `1/(m + γ n)²`. -/
noncomputable def wt (γ : ℝ) (x : ℕ × ℤ) : ℝ := 1 / ((x.1 : ℝ) + γ * x.2) ^ 2

/-- One slice: weights between `1/X'²` and `1/X²`. -/
lemma slice_bounds {α β γ X X' : ℝ} (hγ : 0 ≤ γ) (hα : 0 < 1 + γ * α) (hX : 0 < X)
    (hXX : X ≤ X') {M a : ℕ} {b : ℤ} :
    let s := tilted α β γ X' M a b \ tilted α β γ X M a b
    (s.card : ℝ) / X' ^ 2 ≤ ∑ x ∈ s, wt γ x ∧ ∑ x ∈ s, wt γ x ≤ (s.card : ℝ) / X ^ 2 := by
  intro s
  have hmem : ∀ x ∈ s, X < (x.1 : ℝ) + γ * x.2 ∧ (x.1 : ℝ) + γ * x.2 ≤ X' := by
    intro x hx
    rw [mem_sdiff, mem_tilted hγ hα, mem_tilted hγ hα] at hx
    obtain ⟨⟨⟨h1, h2, h3, h4⟩, hc⟩, hn⟩ := hx
    refine ⟨?_, h4⟩
    by_contra hcon
    exact hn ⟨⟨h1, h2, h3, not_lt.1 hcon⟩, hc⟩
  constructor
  · have : ∀ x ∈ s, 1 / X' ^ 2 ≤ wt γ x := by
      intro x hx
      obtain ⟨h1, h2⟩ := hmem x hx
      unfold wt
      have hp : 0 < (x.1 : ℝ) + γ * x.2 := by linarith
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_left₀ hp.le h2 2
    have h := card_nsmul_le_sum s (wt γ) (1 / X' ^ 2) this
    rw [nsmul_eq_mul] at h
    calc (s.card : ℝ) / X' ^ 2 = s.card * (1 / X' ^ 2) := by ring
      _ ≤ _ := h
  · have : ∀ x ∈ s, wt γ x ≤ 1 / X ^ 2 := by
      intro x hx
      obtain ⟨h1, h2⟩ := hmem x hx
      unfold wt
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_left₀ hX.le h1.le 2
    have h := sum_le_card_nsmul s (wt γ) (1 / X ^ 2) this
    rw [nsmul_eq_mul] at h
    calc ∑ x ∈ s, wt γ x ≤ s.card * (1 / X ^ 2) := h
      _ = (s.card : ℝ) / X ^ 2 := by ring

/-- `1 - ρ⁻² ≤ 2 log ρ ≤ ρ² - 1`. -/
lemma two_log_bounds {ρ : ℝ} (hρ : 0 < ρ) :
    1 - 1 / ρ ^ 2 ≤ 2 * Real.log ρ ∧ 2 * Real.log ρ ≤ ρ ^ 2 - 1 := by
  have h2 : 2 * Real.log ρ = Real.log (ρ ^ 2) := by rw [Real.log_pow]; norm_num
  constructor
  · have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / ρ ^ 2)
    rw [one_div, Real.log_inv] at this
    rw [h2, one_div]; linarith
  · rw [h2]; exact Real.log_le_sub_one_of_pos (by positivity)

/-- **The weighted window.** -/
theorem abs_sum_wt_window_sub_le {α β γ X₁ X₂ : ℝ} (hγ : 0 ≤ γ) (hα : 0 < 1 + γ * α)
    (hαβ : α ≤ β) (hX₁ : 1 + γ * β ≤ X₁) (hX₁₂ : X₁ ≤ X₂) {M a : ℕ} {b : ℤ} (hM : 0 < M)
    (hab : Nat.Coprime (Nat.gcd a b.natAbs) M) {K J : ℕ} (hK : 0 < K) (hJ : 0 < J) :
    let c := 6 / Real.pi ^ 2 / (2 * (primClasses M).card)
    let V := (β - α) / ((1 + γ * α) * (1 + γ * β))
    let ρ := (X₂ / X₁) ^ ((1 : ℝ) / J)
    let Xj : ℕ → ℝ := fun j => X₁ * ρ ^ j
    |∑ x ∈ tilted α β γ X₂ M a b \ tilted α β γ X₁ M a b, wt γ x -
        2 * (c * V) * Real.log (X₂ / X₁)| ≤
      c * V * J * ((ρ ^ 2 - 1) - (1 - 1 / ρ ^ 2)) +
        ∑ j ∈ range J, (errT M K α β γ (Xj j) + errT M K α β γ (Xj (j + 1))) / Xj j ^ 2 := by
  intro c V ρ Xj
  have hβ0 : 0 < 1 + γ * β := by nlinarith
  have hX₁0 : 0 < X₁ := by linarith
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  have hr0 : 0 < X₂ / X₁ := div_pos (by linarith) hX₁0
  have hr1 : 1 ≤ X₂ / X₁ := (one_le_div hX₁0).2 hX₁₂
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hr0 _
  have hρ1 : 1 ≤ ρ := Real.one_le_rpow hr1 (by positivity)
  have hρJ : ρ ^ J = X₂ / X₁ := by
    simp only [ρ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le, one_div, inv_mul_cancel₀ hJR.ne',
      Real.rpow_one]
  have hXj0 : Xj 0 = X₁ := by simp [Xj]
  have hXjJ : Xj J = X₂ := by simp only [Xj]; rw [hρJ]; field_simp
  have hXj_ge : ∀ j, X₁ ≤ Xj j := fun j => by
    simp only [Xj]; exact le_mul_of_one_le_right hX₁0.le (one_le_pow₀ hρ1)
  have hXj_pos : ∀ j, 0 < Xj j := fun j => lt_of_lt_of_le hX₁0 (hXj_ge j)
  have hXj_succ : ∀ j, Xj (j + 1) = ρ * Xj j := fun j => by simp only [Xj]; ring
  have hXj_mono : ∀ j, Xj j ≤ Xj (j + 1) := fun j => by
    rw [hXj_succ]; exact le_mul_of_one_le_left (hXj_pos j).le hρ1
  have hc0 : 0 ≤ c := by
    have : (0 : ℝ) < (primClasses M).card := by exact_mod_cast card_primClasses_pos hM
    positivity
  have hV0 : 0 ≤ V := div_nonneg (by linarith) (by positivity)
  set A := c * V with hA
  have hA0 : 0 ≤ A := mul_nonneg hc0 hV0
  -- counts
  set T : ℝ → Finset (ℕ × ℤ) := fun X => tilted α β γ X M a b with hT
  have hcount : ∀ j, |((T (Xj j)).card : ℝ) - A * Xj j ^ 2| ≤ errT M K α β γ (Xj j) := by
    intro j
    have := abs_card_tilted_sub_le hγ hα hαβ (hX₁.trans (hXj_ge j)) hM hab hK
      (M := M) (a := a) (b := b)
    simp only [errT, hT]
    have e : 6 / Real.pi ^ 2 / (2 * (primClasses M).card) * Xj j ^ 2 *
        ((β - α) / ((1 + γ * α) * (1 + γ * β))) = A * Xj j ^ 2 := by rw [hA]; ring
    rw [e] at this
    exact this
  -- telescoping the sum over slices
  have hsub : ∀ j, T (Xj j) ⊆ T (Xj (j + 1)) := fun j => tilted_mono hγ hα (hXj_mono j)
  have hsub' : ∀ j, T (Xj 0) ⊆ T (Xj j) := by
    intro j
    induction j with
    | zero => exact subset_refl _
    | succ k ih => exact ih.trans (hsub k)
  have hsplit : ∑ x ∈ T (Xj J) \ T (Xj 0), wt γ x =
      ∑ j ∈ range J, ∑ x ∈ T (Xj (j + 1)) \ T (Xj j), wt γ x := by
    have hs : ∀ j, ∑ x ∈ T (Xj (j + 1)) \ T (Xj j), wt γ x =
        ∑ x ∈ T (Xj (j + 1)), wt γ x - ∑ x ∈ T (Xj j), wt γ x := fun j => by
      rw [eq_sub_iff_add_eq, sum_sdiff (hsub j)]
    simp only [hs]
    rw [sum_range_sub (fun j => ∑ x ∈ T (Xj j), wt γ x), eq_sub_iff_add_eq, sum_sdiff (hsub' J)]
  -- per slice
  have hslice : ∀ j, |∑ x ∈ T (Xj (j + 1)) \ T (Xj j), wt γ x - A * (2 * Real.log ρ)| ≤
      A * ((ρ ^ 2 - 1) - (1 - 1 / ρ ^ 2)) +
        (errT M K α β γ (Xj j) + errT M K α β γ (Xj (j + 1))) / Xj j ^ 2 := by
    intro j
    obtain ⟨hlo, hhi⟩ := slice_bounds (M := M) (a := a) (b := b) hγ hα (hXj_pos j) (hXj_mono j)
    have hcard : (((T (Xj (j + 1))) \ T (Xj j)).card : ℝ) =
        (T (Xj (j + 1))).card - (T (Xj j)).card := by
      have := card_sdiff_add_card_eq_card (hsub j)
      have : (((T (Xj (j + 1))) \ T (Xj j)).card : ℝ) + (T (Xj j)).card = (T (Xj (j + 1))).card := by
        exact_mod_cast this
      linarith
    simp only [hT] at hlo hhi hcard ⊢
    rw [hcard] at hlo hhi
    have h1 := hcount j
    have h2 := hcount (j + 1)
    simp only [hT] at h1 h2
    rw [abs_le] at h1 h2
    obtain ⟨hl1, hu1⟩ := h1
    obtain ⟨hl2, hu2⟩ := h2
    set e₁ := errT M K α β γ (Xj j)
    set e₂ := errT M K α β γ (Xj (j + 1))
    set Na := ((tilted α β γ (Xj j) M a b).card : ℝ)
    set Nb := ((tilted α β γ (Xj (j + 1)) M a b).card : ℝ)
    set S := ∑ x ∈ tilted α β γ (Xj (j + 1)) M a b \ tilted α β γ (Xj j) M a b, wt γ x
    have hXa := hXj_pos j
    have hXb : Xj (j + 1) = ρ * Xj j := hXj_succ j
    obtain ⟨hlog1, hlog2⟩ := two_log_bounds hρ0
    have hXa2 : 0 < Xj j ^ 2 := by positivity
    -- upper
    have hup : S ≤ A * (ρ ^ 2 - 1) + (e₁ + e₂) / Xj j ^ 2 := by
      refine hhi.trans ?_
      rw [div_le_iff₀ hXa2]
      have : A * (ρ ^ 2 - 1) * Xj j ^ 2 = A * (Xj (j + 1)) ^ 2 - A * Xj j ^ 2 := by rw [hXb]; ring
      rw [add_mul, div_mul_cancel₀ _ hXa2.ne', this]
      linarith
    -- lower
    have hlow : A * (1 - 1 / ρ ^ 2) - (e₁ + e₂) / Xj j ^ 2 ≤ S := by
      refine le_trans ?_ hlo
      have hXb2 : 0 < Xj (j + 1) ^ 2 := by positivity
      have hge : (e₁ + e₂) / Xj (j + 1) ^ 2 ≤ (e₁ + e₂) / Xj j ^ 2 := by
        have he : 0 ≤ e₁ + e₂ := by
          have := abs_nonneg (Na - A * Xj j ^ 2)
          have := abs_nonneg (Nb - A * Xj (j + 1) ^ 2)
          linarith
        exact div_le_div_of_nonneg_left he hXa2 (pow_le_pow_left₀ hXa.le (hXj_mono j) 2)
      have hmain : A * (1 - 1 / ρ ^ 2) - (e₁ + e₂) / Xj (j + 1) ^ 2 ≤ (Nb - Na) / Xj (j + 1) ^ 2 := by
        rw [le_div_iff₀ hXb2]
        have : A * (1 - 1 / ρ ^ 2) * Xj (j + 1) ^ 2 = A * (Xj (j + 1)) ^ 2 - A * Xj j ^ 2 := by
          rw [hXb]; field_simp
        rw [sub_mul, div_mul_cancel₀ _ hXb2.ne', this]
        linarith
      linarith
    rw [abs_le]
    constructor
    · have : A * (1 - 1 / ρ ^ 2) ≥ A * (2 * Real.log ρ) - A * ((ρ ^ 2 - 1) - (1 - 1 / ρ ^ 2)) := by
        have := mul_le_mul_of_nonneg_left hlog2 hA0
        nlinarith
      linarith
    · have : A * (ρ ^ 2 - 1) ≤ A * (2 * Real.log ρ) + A * ((ρ ^ 2 - 1) - (1 - 1 / ρ ^ 2)) := by
        have := mul_le_mul_of_nonneg_left hlog1 hA0
        nlinarith
      linarith
  -- assemble
  have hlogJ : 2 * A * Real.log (X₂ / X₁) = ∑ _j ∈ range J, A * (2 * Real.log ρ) := by
    rw [sum_const, card_range, nsmul_eq_mul, ← hρJ, Real.log_pow]; ring
  rw [hXj0, hXjJ] at hsplit
  simp only [hT] at hsplit
  rw [hsplit, hlogJ, ← sum_sub_distrib]
  calc |∑ j ∈ range J, (∑ x ∈ tilted α β γ (Xj (j + 1)) M a b \ tilted α β γ (Xj j) M a b, wt γ x -
        A * (2 * Real.log ρ))|
      ≤ ∑ j ∈ range J, |∑ x ∈ tilted α β γ (Xj (j + 1)) M a b \ tilted α β γ (Xj j) M a b, wt γ x -
        A * (2 * Real.log ρ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range J, (A * ((ρ ^ 2 - 1) - (1 - 1 / ρ ^ 2)) +
        (errT M K α β γ (Xj j) + errT M K α β γ (Xj (j + 1))) / Xj j ^ 2) :=
        sum_le_sum fun j _ => by have := hslice j; simp only [hT] at this; exact this
    _ = A * J * ((ρ ^ 2 - 1) - (1 - 1 / ρ ^ 2)) +
        ∑ j ∈ range J, (errT M K α β γ (Xj j) + errT M K α β γ (Xj (j + 1))) / Xj j ^ 2 := by
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]; ring

end ConicFarey
