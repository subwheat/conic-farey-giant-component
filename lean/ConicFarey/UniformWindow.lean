import ConicFarey.ConcreteWindows

/-!
# Brick 4d-ii-a: a uniform error for every small window of Step 4

For a basis with `0 ≤ Q₀ < Q` and a window `[P/Q - R₁, P/Q + R₂]` with `Q²(R₁ + R₂) ≤ 1/4`,
the angles `A(-R₁) < 0 ≤ A(R₂)` of `angleOf` satisfy all the hypotheses of `errW_angle_le`
with `Γ = B = 1`, and their gap is `Q²(R₁ + R₂)` up to the factors `4/5` and `4/3`.  So if
`e₀ ≤ Q²(R₁ + R₂) s² ≤ e₁`, `X ≥ max(2, s⁸)` and `s ≤ J ≤ 2s`, then
`errW ≤ c Q²(R₁ + R₂) · C/s` with `C = 4 + 128 (4e₁/3) + 448/(c (4e₀/5))` (`herr_window`):
the same constant for every candidate, whatever its basis.
-/

open Finset

namespace ConicFarey

/-- `A ≤ A/(1-t) ≤ 4A/3` for `0 ≤ t ≤ 1/4`. -/
lemma div_one_sub_bounds {A t : ℝ} (hA : 0 ≤ A) (ht : 0 ≤ t) (ht1 : t ≤ 1 / 4) :
    A ≤ A / (1 - t) ∧ A / (1 - t) ≤ 4 / 3 * A := by
  have h : 0 < 1 - t := by linarith
  constructor
  · rw [le_div_iff₀ h]; nlinarith
  · rw [div_le_iff₀ h]; nlinarith

/-- `4A/5 ≤ A/(1+t) ≤ A` for `0 ≤ t ≤ 1/4`. -/
lemma div_one_add_bounds {A t : ℝ} (hA : 0 ≤ A) (ht : 0 ≤ t) (ht1 : t ≤ 1 / 4) :
    4 / 5 * A ≤ A / (1 + t) ∧ A / (1 + t) ≤ A := by
  have h : 0 < 1 + t := by linarith
  constructor
  · rw [le_div_iff₀ h]; nlinarith
  · rw [div_le_iff₀ h]; nlinarith

/-- **A uniform error for every small window.** -/
theorem herr_window {Q Q₀ : ℤ} (hQ : 0 < Q) (hQ₀ : 0 ≤ Q₀) (hQQ : Q₀ < Q) {R₁ R₂ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 < R₂) (hsmall : (Q : ℝ) ^ 2 * (R₁ + R₂) ≤ 1 / 4)
    {s e₀ e₁ X : ℝ} (hs : 1 ≤ s) (he₀ : 0 < e₀)
    (hV₀ : e₀ ≤ (Q : ℝ) ^ 2 * (R₁ + R₂) * s ^ 2) (hV₁ : (Q : ℝ) ^ 2 * (R₁ + R₂) * s ^ 2 ≤ e₁)
    (hX : 2 ≤ X) (hXs : s ^ 8 ≤ X) {M J : ℕ} (hM : 0 < M) (hJs : s ≤ J)
    (hJ2 : (J : ℝ) ≤ 2 * s) :
    errW M 1 J (angleOf Q Q₀ (-R₁)) (angleOf Q Q₀ R₂) ((Q₀ : ℝ) / Q) X (2 * X) ≤
      6 / Real.pi ^ 2 / (2 * (primClasses M).card) * ((Q : ℝ) ^ 2 * (R₂ - -R₁)) *
        ((4 + 128 * (4 / 3 * e₁) +
          448 / (6 / Real.pi ^ 2 / (2 * (primClasses M).card) * (4 / 5 * e₀))) / s) := by
  set q : ℝ := (Q : ℝ) with hq
  set q0 : ℝ := (Q₀ : ℝ) with hq0
  have hq' : 0 < q := by simp only [hq]; exact_mod_cast hQ
  have hq0' : 0 ≤ q0 := by simp only [hq0]; exact_mod_cast hQ₀
  have hqq : q0 ≤ q := by simp only [hq, hq0]; exact_mod_cast hQQ.le
  have hR1q : q ^ 2 * R₁ ≤ 1 / 4 := by nlinarith
  have hR2q : q ^ 2 * R₂ ≤ 1 / 4 := by nlinarith
  -- t₁ = R₁ q q₀ and t₂ = R₂ q q₀ are in [0, 1/4]
  have ht1 : 0 ≤ R₁ * q * q0 := by positivity
  have ht2 : 0 ≤ R₂ * q * q0 := by positivity
  have ht1' : R₁ * q * q0 ≤ 1 / 4 := by nlinarith [mul_le_mul_of_nonneg_left hqq (by positivity : 0 ≤ R₁ * q)]
  have ht2' : R₂ * q * q0 ≤ 1 / 4 := by nlinarith [mul_le_mul_of_nonneg_left hqq (by positivity : 0 ≤ R₂ * q)]
  have ha₁ : 0 < 1 - -R₁ * q * q0 := by nlinarith
  have ha₂ : 0 < 1 - R₂ * q * q0 := by linarith
  have eA1 : angleOf Q Q₀ (-R₁) = -(q ^ 2 * R₁ / (1 + R₁ * q * q0)) := by
    rw [angleOf, ← hq, ← hq0]
    have : (1 - -R₁ * q * q0) = 1 + R₁ * q * q0 := by ring
    rw [this]; ring
  have eA2 : angleOf Q Q₀ R₂ = q ^ 2 * R₂ / (1 - R₂ * q * q0) := by
    rw [angleOf, ← hq, ← hq0]; ring
  obtain ⟨b1lo, b1hi⟩ := div_one_add_bounds (by positivity : 0 ≤ q ^ 2 * R₁) ht1 ht1'
  obtain ⟨b2lo, b2hi⟩ := div_one_sub_bounds (by positivity : 0 ≤ q ^ 2 * R₂) ht2 ht2'
  have hdiff : angleOf Q Q₀ R₂ - angleOf Q Q₀ (-R₁) =
      q ^ 2 * R₂ / (1 - R₂ * q * q0) + q ^ 2 * R₁ / (1 + R₁ * q * q0) := by
    rw [eA1, eA2]; ring
  have hdlo : 4 / 5 * (q ^ 2 * (R₁ + R₂)) ≤ angleOf Q Q₀ R₂ - angleOf Q Q₀ (-R₁) := by
    rw [hdiff]; nlinarith
  have hdhi : angleOf Q Q₀ R₂ - angleOf Q Q₀ (-R₁) ≤ 4 / 3 * (q ^ 2 * (R₁ + R₂)) := by
    rw [hdiff]; nlinarith
  have hs2 : 0 < s ^ 2 := by positivity
  have hpos2 : 0 < q ^ 2 * R₂ / (1 - R₂ * q * q0) := div_pos (by positivity) ha₂
  have h := errW_angle_le (Q := Q) (Q₀ := Q₀) (a₁ := -R₁) (a₂ := R₂) hQ (by rw [← hq, ← hq0]; exact ha₁)
    (by rw [← hq, ← hq0]; exact ha₂) (Γ := 1) (B := 1) (X := X) (s := s)
    (by rw [← hq, ← hq0]; positivity)
    (by rw [← hq, ← hq0, div_le_one hq']; exact hqq)
    (by
      rw [eA1, ← hq, ← hq0]
      have : q0 / q * (q ^ 2 * R₁ / (1 + R₁ * q * q0)) = R₁ * q * q0 / (1 + R₁ * q * q0) := by
        field_simp
      rw [mul_neg, this]
      have : R₁ * q * q0 / (1 + R₁ * q * q0) ≤ 1 / 4 :=
        (div_le_self ht1 (by linarith)).trans ht1'
      linarith)
    (by rw [eA2]; exact hpos2.le)
    (by rw [eA2, eA1]; have : 0 ≤ q ^ 2 * R₁ / (1 + R₁ * q * q0) := by positivity
        linarith)
    (by rw [eA2]; linarith)
    (by linarith) hs (d₀ := 4 / 5 * e₀) (d₁ := 4 / 3 * e₁) (by positivity)
    (by nlinarith [mul_le_mul_of_nonneg_right hdlo hs2.le])
    (by nlinarith [mul_le_mul_of_nonneg_right hdhi hs2.le])
    (by linarith) hXs hM hJs hJ2
  refine h.trans (le_of_eq ?_)
  ring

end ConicFarey

namespace ConicFarey

/-- The window factors `f` of the four windows, as numbers. -/
lemma eta_facts {η : ℝ} (hη : 0 ≤ η) (hη1 : η < 1) :
    2 * (1 - η) ≤ 2 * (1 + η) ∧ 2 * (1 + η) ≤ 2 * (1 + η) ^ 2 ∧
    2 * (1 - η) ≤ (1 + η) * (2 + η) ∧ (1 + η) * (2 + η) ≤ 2 * (1 + η) ^ 2 ∧
    2 * (1 - η) ≤ 2 * (1 + η) ^ 2 ∧ 2 * (1 - η) ≤ (1 - η) * (2 + η) ∧
    (1 - η) * (2 + η) ≤ 2 * (1 + η) ^ 2 ∧ (1 + η) ^ 2 ≤ 4 ∧
    0 ≤ (1 + η) * (1 - η) ∧ (1 + η) * (1 - η) ≤ 4 ∧ (1 + η) * (1 + η) ≤ 4 := by
  refine ⟨by linarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith,
    by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- **Brick 4d-ii-b: the level sums at every candidate, with one uniform constant.**
The parent `x = (q, p)` is any primitive point (a candidate); its basis comes from
`exists_basis`; its radius `r` enters only through `A = q² r` (`= a w(class x)` for the true
radii), with `A ≤ 1/32` and `e₀ ≤ 2(1-η) A s²`, `2(1+η)² A s² ≤ e₁`. -/
theorem cand_level_sums (cand : ℕ → Finset (ℤ × ℤ)) (s rad : ℤ × ℤ → ℝ) {i : ℕ}
    {x : ℤ × ℤ} (hQ : 0 < x.1) (hg : Int.gcd x.1 x.2 = 1) {H : ℤ} (hH : 1 ≤ H) {u v : ℝ}
    (hcand : cand (i + 1) = candBlock H u v) (hs : ∀ y ∈ candBlock H u v, s y = (y.2 : ℝ) / y.1)
    (hsx : s x = (x.2 : ℝ) / x.1) {M : ℕ}
    (hM : 0 < M) (w : ℕ × ℕ → ℝ) (hw : ∀ κ, 0 ≤ w κ) {a ν : ℝ} (ha : 0 ≤ a) (hν : 0 ≤ ν)
    (hrad : ∀ y ∈ candBlock H u v, rad y = a * w (resN M y) / ((y.1 : ℤ) : ℝ) ^ 2)
    {η : ℝ} (hη : 0 < η) (hη1 : η < 1) (hr : 0 < rad x)
    (hu : u ≤ (x.2 : ℝ) / x.1 - (1 + η) * rad x) (hv : (x.2 : ℝ) / x.1 + (1 + η) * rad x ≤ v)
    (hA : (x.1 : ℝ) ^ 2 * rad x ≤ 1 / 32) {sc e₀ e₁ : ℝ} (hsc : 1 ≤ sc) (he₀ : 0 < e₀)
    (hA₀ : e₀ ≤ 2 * (1 - η) * ((x.1 : ℝ) ^ 2 * rad x) * sc ^ 2)
    (hA₁ : 2 * (1 + η) ^ 2 * ((x.1 : ℝ) ^ 2 * rad x) * sc ^ 2 ≤ e₁)
    (hX : 2 ≤ ((H : ℝ) - 1 / 2) / x.1) (hXs : sc ^ 8 ≤ ((H : ℝ) - 1 / 2) / x.1)
    {J : ℕ} (hJs : sc ≤ J) (hJ2 : (J : ℝ) ≤ 2 * sc) :
    let m := 6 / Real.pi ^ 2 * (∑ κ ∈ primClasses M, w κ) / (primClasses M).card * Real.log 2
    let C := 4 + 128 * (4 / 3 * e₁) +
      448 / (6 / Real.pi ^ 2 / (2 * (primClasses M).card) * (4 / 5 * e₀))
    let κ := C / (2 * Real.log 2 * sc)
    let ε := (1 + η) ^ 2 * (1 + κ) - 1
    (∑ y ∈ succWin cand s rad (1 + η) i x, 2 * ν * rad y ≤
        (1 + ε) * (2 * a * m) * (2 * ν * rad x)) ∧
      ((1 - ε) * (2 * a * m) * (2 * ν * rad x) ≤
        ∑ y ∈ succWin cand s rad (1 - η) i x, 2 * ν * rad y) := by
  intro m C κ ε
  obtain ⟨Q₀, P₀, hb, hQ₀, hQQ⟩ := exists_basis hQ hg
  set r := rad x with hrdef
  set A := (x.1 : ℝ) ^ 2 * r with hAdef
  have hq : (0 : ℝ) < x.1 := by exact_mod_cast hQ
  have hq0 : (0 : ℝ) ≤ Q₀ := by exact_mod_cast hQ₀
  have hqq : (Q₀ : ℝ) ≤ x.1 := by exact_mod_cast hQQ.le
  have hA0 : 0 ≤ A := by positivity
  have hs1 : (0 : ℝ) < sc := by linarith
  have he₁ : 0 ≤ e₁ := le_trans (by positivity) hA₁
  -- `R q q₀ ≤ R q² = f A` for a window `R = f r`
  have hRq : ∀ f : ℝ, 0 ≤ f → f * r * x.1 * Q₀ ≤ f * A := by
    intro f hf
    have : f * r * x.1 * Q₀ ≤ f * r * x.1 * x.1 :=
      mul_le_mul_of_nonneg_left hqq (by positivity)
    have e : f * r * (x.1 : ℝ) * x.1 = f * A := by rw [hAdef]; ring
    linarith
  have hden : ∀ f : ℝ, 0 ≤ f → f ≤ 4 → 0 < 1 - f * r * x.1 * Q₀ ∧
      1 / (1 - f * r * x.1 * Q₀) ≤ ((H : ℝ) - 1 / 2) / x.1 := by
    intro f hf hf4
    have h1 := hRq f hf
    have h2 : f * A ≤ 1 / 8 := by
      have := mul_le_mul_of_nonneg_right hf4 hA0
      have := mul_le_mul_of_nonneg_left hA (by norm_num : (0 : ℝ) ≤ 4)
      linarith
    refine ⟨by linarith, le_trans ?_ hX⟩
    rw [div_le_iff₀ (by linarith)]; linarith
  obtain ⟨hf1, hf1', hf2, hf2', hf3', hf4, hf4', h4, hpm0, hpm4, hpp4⟩ := eta_facts hη.le hη1
  have hfP := hden ((1 + η) * (1 + η)) (by positivity) hpp4
  have hfM := hden ((1 + η) * (1 - η)) hpm0 hpm4
  have key : ∀ R₁ R₂ f : ℝ, R₁ + R₂ = f * r → 2 * (1 - η) ≤ f → f ≤ 2 * (1 + η) ^ 2 →
      0 ≤ R₁ → 0 < R₂ →
      errW M 1 J (angleOf x.1 Q₀ (-R₁)) (angleOf x.1 Q₀ R₂) ((Q₀ : ℝ) / x.1)
        (((H : ℝ) - 1 / 2) / x.1) (2 * (((H : ℝ) - 1 / 2) / x.1)) ≤
      6 / Real.pi ^ 2 / (2 * (primClasses M).card) * ((x.1 : ℝ) ^ 2 * (R₂ - -R₁)) *
        (C / sc) := by
    intro R₁ R₂ f hRf hf0 hf1 hR₁ hR₂
    have hV : (x.1 : ℝ) ^ 2 * (R₁ + R₂) = f * A := by rw [hRf, hAdef]; ring
    have hs2 : 0 ≤ A * sc ^ 2 := by positivity
    have k1 : f * A ≤ 2 * (1 + η) ^ 2 * A := mul_le_mul_of_nonneg_right hf1 hA0
    have k2 : 2 * (1 + η) ^ 2 * A ≤ 2 * 4 * A :=
      mul_le_mul_of_nonneg_right (by linarith) hA0
    have k3 := mul_le_mul_of_nonneg_right hf0 hs2
    have k4 := mul_le_mul_of_nonneg_right hf1 hs2
    have e1 : f * A * sc ^ 2 = f * (A * sc ^ 2) := by ring
    have e2 : 2 * (1 - η) * A * sc ^ 2 = 2 * (1 - η) * (A * sc ^ 2) := by ring
    have e3 : 2 * (1 + η) ^ 2 * A * sc ^ 2 = 2 * (1 + η) ^ 2 * (A * sc ^ 2) := by ring
    exact herr_window hQ hQ₀ hQQ hR₁ hR₂ (by rw [hV]; linarith) hsc he₀
      (by rw [hV, e1]; rw [e2] at hA₀; linarith)
      (by rw [hV, e1]; rw [e3] at hA₁; linarith) hX hXs hM hJs hJ2
  have hη0 := hη.le
  have hη1' : 0 < 1 - η := by linarith
  have eP : (1 + η) * ((1 + η) * r) * (x.1 : ℝ) * Q₀ = (1 + η) * (1 + η) * r * x.1 * Q₀ := by
    ring
  have eM : (1 + η) * ((1 - η) * r) * (x.1 : ℝ) * Q₀ = (1 + η) * (1 - η) * r * x.1 * Q₀ := by
    ring
  have hRP : 0 < 1 - (1 + η) * ((1 + η) * r) * x.1 * Q₀ := by rw [eP]; exact hfP.1
  have hRM : 0 < 1 - (1 + η) * ((1 - η) * r) * x.1 * Q₀ := by rw [eM]; exact hfM.1
  have hXP : 1 / (1 - (1 + η) * ((1 + η) * r) * x.1 * Q₀) ≤ ((H : ℝ) - 1 / 2) / x.1 := by
    rw [eP]; exact hfP.2
  have hXM : 1 / (1 - (1 + η) * ((1 - η) * r) * x.1 * Q₀) ≤ ((H : ℝ) - 1 / 2) / x.1 := by
    rw [eM]; exact hfM.2
  have hJ : 0 < J := by
    have : (0 : ℝ) < J := by linarith
    exact_mod_cast this
  have hC : 0 ≤ C := by positivity
  have hP₁ := key ((1 + η) * r) ((1 + η) * r) (2 * (1 + η)) (by ring) hf1 hf1' (by positivity)
    (by positivity)
  have hP₂ := key ((1 + η) * r) ((1 + η) * ((1 + η) * r)) ((1 + η) * (2 + η)) (by ring) hf2 hf2'
    (by positivity) (by positivity)
  have hM₁ := key ((1 - η) * r) ((1 - η) * r) (2 * (1 - η)) (by ring) le_rfl hf3'
    (by positivity) (by positivity)
  have hM₂ := key ((1 - η) * r) ((1 + η) * ((1 - η) * r)) ((1 - η) * (2 + η)) (by ring) hf4 hf4'
    (by positivity) (by positivity)
  exact level_sums (P := x.2) (Q := x.1) (Q₀ := Q₀) (P₀ := P₀) hb hQ hQ₀ cand s rad
    (i := i) (x := x) hH hcand hs hsx hM w hw ha hν hrad hη hη1 hr hu hv hRP hRM hXP hXM hJ
    hs1 hC hP₁ hP₂ hM₁ hM₂

end ConicFarey
