import ConicFarey.SubArc

/-!
# Brick Q10b: the coordinate `x = a/c = (1 - τ)/2` and the change of variables (2.4)

The paper's coordinate of a departure is `x = a/c = (1 - τ)/2`, `τ = d/c`.  In the parameter
`θ` it is `x(θ) = (1 - τ(θ))/2` (`xOf`).  We put `ξ = (1 - 1/√2)/2`,
`B(x) = √|1 - 2(1 - 2x)²|`, `f_σ = 1/(J_σ B)` and `Ī_σ = [ξ, 1/2]` (`σ = 1`), `[0, ξ]` (`σ = -1`).

* `integral_Bfun_pos`, `integral_Bfun_neg`: `∫_{x₁}^{x₂} dx/B` by the antiderivatives
  `H₊ = -arcsin(√2(1 - 2x))/(2√2)` and `H₋ = -arcosh(√2(1 - 2x))/(2√2)` (the integrand is
  unbounded at `ξ`; integrability comes from the monotone antiderivative).
* `integral_arc_pos`, `integral_arc_neg`: `∫_a^b dθ/C₀` on a sub-arc, in terms of `H_σ(x(θ))`.
* `xOf` is strictly monotone on `Θ̄` (decreasing if `Δ > 0`, increasing if `Δ < 0`) and maps it
  onto `Ī_σ`.
* `rect_arc`: a strip `x₁ ≤ x ≤ x₂` of `Ī_σ` is the image of a sub-arc `[a, b]` of `Θ̄`, and
  `W*/2 · ∫_a^b dθ/C₀ = ν_S ∫_{x₁}^{x₂} f_σ(x) dx` — the change of variables (2.4).
-/

open Set Filter Topology Real

namespace ConicFarey

/-- `ξ = (1 - 1/√2)/2`. -/
noncomputable def xi : ℝ := (1 - 1 / √2) / 2

/-- `B(x) = √|1 - 2(1 - 2x)²|`. -/
noncomputable def Bfun (x : ℝ) : ℝ := √|1 - 2 * (1 - 2 * x) ^ 2|

/-- The limit density `f_σ(x) = 1/(J_σ B(x))`. -/
noncomputable def fsigma (σ : ℤ) (x : ℝ) : ℝ := 1 / (Jsigma σ * Bfun x)

/-- The closure of `I_σ`: `[ξ, 1/2]` if `σ = 1`, `[0, ξ]` otherwise. -/
noncomputable def Ibar (σ : ℤ) : Set ℝ := if σ = 1 then Icc xi (1 / 2) else Icc 0 xi

/-- `x(θ) = (1 - τ(θ))/2`. -/
noncomputable def xOf (c₀ d₀ θ : ℝ) : ℝ := (1 - tauOf c₀ d₀ θ) / 2

/-- Antiderivative of `1/B` on `I₊`. -/
noncomputable def Hpos (x : ℝ) : ℝ := -arcsin (√2 * (1 - 2 * x)) / (2 * √2)

/-- Antiderivative of `1/B` on `I₋`. -/
noncomputable def Hneg (x : ℝ) : ℝ := -arcosh (√2 * (1 - 2 * x)) / (2 * √2)

lemma one_sub_two_xi : 1 - 2 * xi = 1 / √2 := by unfold xi; ring

lemma sqrt_two_mul_inv : √2 * (1 / √2) = 1 := by
  have : (0 : ℝ) < √2 := by positivity
  field_simp

lemma inv_sqrt_two_sq : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by
  rw [div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

lemma hasDerivAt_lin (x : ℝ) :
    HasDerivAt (fun y : ℝ => √2 * (1 - 2 * y)) (√2 * -(2 * 1)) x :=
  (((hasDerivAt_id' x).const_mul 2).const_sub 1).const_mul √2

lemma hasDerivAt_Hpos {x : ℝ} (h : 2 * (1 - 2 * x) ^ 2 < 1) :
    HasDerivAt Hpos (1 / Bfun x) x := by
  have hs2 : (0 : ℝ) < √2 := by positivity
  have ht2 : (√2 * (1 - 2 * x)) ^ 2 = 2 * (1 - 2 * x) ^ 2 := by
    rw [mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hlt : (√2 * (1 - 2 * x)) ^ 2 < 1 := by rw [ht2]; exact h
  have hne1 : √2 * (1 - 2 * x) ≠ 1 := by intro e; rw [e] at hlt; norm_num at hlt
  have hne2 : √2 * (1 - 2 * x) ≠ -1 := by intro e; rw [e] at hlt; norm_num at hlt
  have harc : HasDerivAt (fun y => arcsin (√2 * (1 - 2 * y)))
      (1 / √(1 - (√2 * (1 - 2 * x)) ^ 2) * (√2 * -(2 * 1))) x :=
    HasDerivAt.comp (h₂ := arcsin) x (hasDerivAt_arcsin hne2 hne1) (hasDerivAt_lin x)
  have h' := harc.neg.div_const (2 * √2)
  have hB : Bfun x = √(1 - (√2 * (1 - 2 * x)) ^ 2) := by
    unfold Bfun; rw [ht2, abs_of_pos (by linarith)]
  have hBpos : 0 < √(1 - (√2 * (1 - 2 * x)) ^ 2) := Real.sqrt_pos.2 (by linarith)
  unfold Hpos
  convert h' using 1
  rw [hB]
  field_simp

lemma hasDerivAt_Hneg {x : ℝ} (h : 1 < √2 * (1 - 2 * x)) :
    HasDerivAt Hneg (1 / Bfun x) x := by
  have hs2 : (0 : ℝ) < √2 := by positivity
  have ht2 : (√2 * (1 - 2 * x)) ^ 2 = 2 * (1 - 2 * x) ^ 2 := by
    rw [mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hgt : 1 < (√2 * (1 - 2 * x)) ^ 2 := by nlinarith
  have harc : HasDerivAt (fun y => arcosh (√2 * (1 - 2 * y)))
      ((√((√2 * (1 - 2 * x)) ^ 2 - 1))⁻¹ * (√2 * -(2 * 1))) x :=
    HasDerivAt.comp (h₂ := arcosh) x (hasDerivAt_arcosh h) (hasDerivAt_lin x)
  have h' := harc.neg.div_const (2 * √2)
  have hB : Bfun x = √((√2 * (1 - 2 * x)) ^ 2 - 1) := by
    unfold Bfun; rw [← ht2, abs_of_neg (by linarith), neg_sub]
  have hBpos : 0 < √((√2 * (1 - 2 * x)) ^ 2 - 1) := Real.sqrt_pos.2 (by linarith)
  unfold Hneg
  convert h' using 1
  rw [hB]
  field_simp

lemma continuous_Hpos : Continuous Hpos := by
  unfold Hpos
  exact (continuous_arcsin.comp (continuous_const.mul (continuous_const.sub
    (continuous_const.mul continuous_id)))).neg.div_const _

lemma continuousOn_Hneg {s : Set ℝ} (hs : ∀ x ∈ s, 1 ≤ √2 * (1 - 2 * x)) :
    ContinuousOn Hneg s := by
  unfold Hneg
  exact ((continuousOn_arcosh.comp (continuous_const.mul (continuous_const.sub
    (continuous_const.mul continuous_id))).continuousOn (fun x hx => hs x hx)).neg).div_const _

lemma hasDerivAt_Hpos_of_mem {x : ℝ} (h1 : xi < x) (h2 : x < 1 / 2) :
    HasDerivAt Hpos (1 / Bfun x) x := by
  apply hasDerivAt_Hpos
  have e := one_sub_two_xi
  have hs := inv_sqrt_two_sq
  have k0 : (0 : ℝ) < 1 / √2 := by positivity
  have k1 : 0 < 1 - 2 * x := by linarith
  have k2 : 1 - 2 * x < 1 / √2 := by linarith
  nlinarith [mul_pos (sub_pos.2 k2) (add_pos k0 k1)]

lemma intervalIntegrable_inv_Bfun_pos {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) (h1 : xi ≤ x₁)
    (h2 : x₂ ≤ 1 / 2) : IntervalIntegrable (fun x => 1 / Bfun x) MeasureTheory.volume x₁ x₂ := by
  apply intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := Hpos)
  · exact continuous_Hpos.continuousOn
  · rw [min_eq_left hx, max_eq_right hx]
    exact fun x hx' => hasDerivAt_Hpos_of_mem (by linarith [hx'.1]) (by linarith [hx'.2])
  · intro x _; unfold Bfun; positivity

/-- `∫_{x₁}^{x₂} dx/B(x) = H₊(x₂) - H₊(x₁)` on `[ξ, 1/2]`. -/
theorem integral_Bfun_pos {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) (h1 : xi ≤ x₁) (h2 : x₂ ≤ 1 / 2) :
    ∫ x in x₁..x₂, 1 / Bfun x = Hpos x₂ - Hpos x₁ :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx continuous_Hpos.continuousOn
    (fun x hx' => hasDerivAt_Hpos_of_mem (by linarith [hx'.1]) (by linarith [hx'.2]))
    (intervalIntegrable_inv_Bfun_pos hx h1 h2)

lemma one_le_of_le_xi {x : ℝ} (hx : x ≤ xi) : 1 ≤ √2 * (1 - 2 * x) := by
  have e := one_sub_two_xi
  have : 1 / √2 ≤ 1 - 2 * x := by linarith
  calc (1 : ℝ) = √2 * (1 / √2) := sqrt_two_mul_inv.symm
    _ ≤ √2 * (1 - 2 * x) := mul_le_mul_of_nonneg_left this (by positivity)

lemma hasDerivAt_Hneg_of_lt {x : ℝ} (h : x < xi) : HasDerivAt Hneg (1 / Bfun x) x := by
  apply hasDerivAt_Hneg
  have e := one_sub_two_xi
  have : 1 / √2 < 1 - 2 * x := by linarith
  calc (1 : ℝ) = √2 * (1 / √2) := sqrt_two_mul_inv.symm
    _ < √2 * (1 - 2 * x) := mul_lt_mul_of_pos_left this (by positivity)

lemma intervalIntegrable_inv_Bfun_neg {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) (h2 : x₂ ≤ xi) :
    IntervalIntegrable (fun x => 1 / Bfun x) MeasureTheory.volume x₁ x₂ := by
  apply intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := Hneg)
  · rw [uIcc_of_le hx]
    exact continuousOn_Hneg (fun x hx' => one_le_of_le_xi (hx'.2.trans h2))
  · rw [min_eq_left hx, max_eq_right hx]
    exact fun x hx' => hasDerivAt_Hneg_of_lt (by linarith [hx'.2])
  · intro x _; unfold Bfun; positivity

/-- `∫_{x₁}^{x₂} dx/B(x) = H₋(x₂) - H₋(x₁)` on `[0, ξ]` (indeed on `(-∞, ξ]`). -/
theorem integral_Bfun_neg {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) (h2 : x₂ ≤ xi) :
    ∫ x in x₁..x₂, 1 / Bfun x = Hneg x₂ - Hneg x₁ :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx
    (continuousOn_Hneg (fun x hx' => one_le_of_le_xi (hx'.2.trans h2)))
    (fun x hx' => hasDerivAt_Hneg_of_lt (by linarith [hx'.2]))
    (intervalIntegrable_inv_Bfun_neg hx h2)

/-! ### Sub-arcs of `Θ` -/

/-- `∫_a^b dθ/C₀ = (H₊(x(a)) - H₊(x(b)))/√Δ` on a sub-arc, `Δ > 0`. -/
theorem integral_arc_pos {c₀ d₀ : ℝ} (hd : 0 < d₀) (hdc : d₀ < c₀)
    (hΔ : 0 < c₀ ^ 2 - 2 * d₀ ^ 2) {a b : ℝ} (hab : a ≤ b) (ha : sInf (Theta c₀ d₀) ≤ a)
    (hb : b ≤ sSup (Theta c₀ d₀)) :
    ∫ θ in a..b, 1 / C0 c₀ d₀ θ =
      (Hpos (xOf c₀ d₀ a) - Hpos (xOf c₀ d₀ b)) / √(c₀ ^ 2 - 2 * d₀ ^ 2) := by
  obtain ⟨hΘ, -, -, -, -⟩ := Theta_eq_Ioo hd hdc hΔ.ne'
  obtain ⟨m, hm, hg⟩ := Theta_C0_lower hd hdc hΔ.ne'
  set Δ := c₀ ^ 2 - 2 * d₀ ^ 2 with hΔdef
  set θ₁ := sInf (Theta c₀ d₀)
  set θ₂ := sSup (Theta c₀ d₀)
  have hCpos : ∀ θ ∈ Icc θ₁ θ₂, 0 < C0 c₀ d₀ θ := fun θ hθ => lt_of_lt_of_le hm (hg θ hθ)
  have hsub : Icc a b ⊆ Icc θ₁ θ₂ := Icc_subset_Icc ha hb
  have hsΔ : 0 < √Δ := Real.sqrt_pos.2 hΔ
  have hs2 : (0 : ℝ) < √2 := by positivity
  set G : ℝ → ℝ := fun θ => arcsin (√2 * tauOf c₀ d₀ θ) / (2 * √2 * √Δ) with hG
  have hcont : ContinuousOn G (Icc a b) := by
    have : ContinuousOn (tauOf c₀ d₀) (Icc a b) :=
      (continuous_D0 c₀ d₀).continuousOn.div (continuous_C0 c₀ d₀).continuousOn
        (fun θ hθ => (hCpos θ (hsub hθ)).ne')
    exact (continuous_arcsin.comp_continuousOn (continuousOn_const.mul this)).div_const _
  have hderiv : ∀ θ ∈ Ioo a b, HasDerivAt G (1 / C0 c₀ d₀ θ) θ := by
    intro θ hθ
    have hθ' : θ ∈ Theta c₀ d₀ := by
      rw [hΘ]; exact ⟨lt_of_le_of_lt ha hθ.1, lt_of_lt_of_le hθ.2 hb⟩
    obtain ⟨t1, -, -⟩ := hθ'
    have hC : 0 < C0 c₀ d₀ θ :=
      hCpos θ ⟨(lt_of_le_of_lt ha hθ.1).le, (lt_of_lt_of_le hθ.2 hb).le⟩
    have hu : 0 < 1 - 2 * θ ^ 2 := by linarith
    have hτ := hasDerivAt_tau hC.ne'
    have hpos : 0 < √Δ * (1 - 2 * θ ^ 2) / C0 c₀ d₀ θ := by positivity
    have hsq : 1 - (√2 * tauOf c₀ d₀ θ) ^ 2 = (√Δ * (1 - 2 * θ ^ 2) / C0 c₀ d₀ θ) ^ 2 := by
      rw [mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), div_pow, mul_pow, sq_sqrt hΔ.le,
        ← one_sub_two_tau_sq hC.ne']
    have hlt : (√2 * tauOf c₀ d₀ θ) ^ 2 < 1 := by nlinarith
    have hne1 : √2 * tauOf c₀ d₀ θ ≠ 1 := by intro h; rw [h] at hlt; norm_num at hlt
    have hne2 : √2 * tauOf c₀ d₀ θ ≠ -1 := by intro h; rw [h] at hlt; norm_num at hlt
    have hτ2 : HasDerivAt (fun y => √2 * tauOf c₀ d₀ y)
        (√2 * (2 * Δ * (1 - 2 * θ ^ 2) / C0 c₀ d₀ θ ^ 2)) θ := hτ.const_mul √2
    have harc0 : HasDerivAt (fun y => arcsin (√2 * tauOf c₀ d₀ y))
        (1 / √(1 - (√2 * tauOf c₀ d₀ θ) ^ 2) *
          (√2 * (2 * Δ * (1 - 2 * θ ^ 2) / C0 c₀ d₀ θ ^ 2))) θ :=
      HasDerivAt.comp (h₂ := arcsin) θ (hasDerivAt_arcsin hne2 hne1) hτ2
    have harc := harc0.div_const (2 * √2 * √Δ)
    convert harc using 1
    rw [hsq, sqrt_sq hpos.le]
    have hΔs : √Δ * √Δ = Δ := mul_self_sqrt hΔ.le
    field_simp
    linear_combination hΔs + hΔdef
  have hint : IntervalIntegrable (fun θ => 1 / C0 c₀ d₀ θ) MeasureTheory.volume a b :=
    (continuousOn_const.div (continuous_C0 c₀ d₀).continuousOn
      (fun θ hθ => (hCpos θ (hsub hθ)).ne')).intervalIntegrable_of_Icc hab
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv hint]
  simp only [hG, Hpos, xOf]
  have e : ∀ t : ℝ, √2 * (1 - 2 * ((1 - t) / 2)) = √2 * t := fun t => by ring
  rw [e, e]
  field_simp
  ring

/-- `∫_a^b dθ/C₀ = (H₋(x(b)) - H₋(x(a)))/√|Δ|` on a sub-arc, `Δ < 0`. -/
theorem integral_arc_neg {c₀ d₀ : ℝ} (hd : 0 < d₀) (hdc : d₀ < c₀)
    (hΔ : c₀ ^ 2 - 2 * d₀ ^ 2 < 0) {a b : ℝ} (hab : a ≤ b) (ha : sInf (Theta c₀ d₀) ≤ a)
    (hb : b ≤ sSup (Theta c₀ d₀)) :
    ∫ θ in a..b, 1 / C0 c₀ d₀ θ =
      (Hneg (xOf c₀ d₀ b) - Hneg (xOf c₀ d₀ a)) / √(-(c₀ ^ 2 - 2 * d₀ ^ 2)) := by
  obtain ⟨hΘ, -, -, -, -⟩ := Theta_eq_Ioo hd hdc hΔ.ne
  obtain ⟨m, hm, hg⟩ := Theta_C0_lower hd hdc hΔ.ne
  have hcl := Theta_closure hd hdc hΔ.ne
  set Δ := c₀ ^ 2 - 2 * d₀ ^ 2 with hΔdef
  set θ₁ := sInf (Theta c₀ d₀)
  set θ₂ := sSup (Theta c₀ d₀)
  have hCpos : ∀ θ ∈ Icc θ₁ θ₂, 0 < C0 c₀ d₀ θ := fun θ hθ => lt_of_lt_of_le hm (hg θ hθ)
  have hsub : Icc a b ⊆ Icc θ₁ θ₂ := Icc_subset_Icc ha hb
  have hsΔ : 0 < √(-Δ) := Real.sqrt_pos.2 (by linarith)
  have hs2 : (0 : ℝ) < √2 := by positivity
  set G : ℝ → ℝ := fun θ => -arcosh (√2 * tauOf c₀ d₀ θ) / (2 * √2 * √(-Δ)) with hG
  have hge : ∀ θ ∈ Icc θ₁ θ₂, 1 ≤ √2 * tauOf c₀ d₀ θ := by
    intro θ hθ
    have hC := hCpos θ hθ
    obtain ⟨-, k2, -⟩ := hcl θ hθ
    have ht0 : 0 ≤ tauOf c₀ d₀ θ := div_nonneg k2 hC.le
    have hs := one_sub_two_tau_sq (c₀ := c₀) (d₀ := d₀) (θ := θ) hC.ne'
    have : Δ * (1 - 2 * θ ^ 2) ^ 2 / C0 c₀ d₀ θ ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hΔ.le (sq_nonneg _))
        (sq_nonneg _)
    have hsq : 1 ≤ (√2 * tauOf c₀ d₀ θ) ^ 2 := by
      rw [mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; linarith
    have hnn : 0 ≤ √2 * tauOf c₀ d₀ θ := by positivity
    nlinarith
  have hcont : ContinuousOn G (Icc a b) := by
    have : ContinuousOn (tauOf c₀ d₀) (Icc a b) :=
      (continuous_D0 c₀ d₀).continuousOn.div (continuous_C0 c₀ d₀).continuousOn
        (fun θ hθ => (hCpos θ (hsub hθ)).ne')
    exact ((continuousOn_arcosh.comp (continuousOn_const.mul this)
      (fun θ hθ => hge θ (hsub hθ))).neg).div_const _
  have hderiv : ∀ θ ∈ Ioo a b, HasDerivAt G (1 / C0 c₀ d₀ θ) θ := by
    intro θ hθ
    have hθI : θ ∈ Icc θ₁ θ₂ := ⟨(lt_of_le_of_lt ha hθ.1).le, (lt_of_lt_of_le hθ.2 hb).le⟩
    have hθ' : θ ∈ Theta c₀ d₀ := by
      rw [hΘ]; exact ⟨lt_of_le_of_lt ha hθ.1, lt_of_lt_of_le hθ.2 hb⟩
    obtain ⟨t1, -, -⟩ := hθ'
    have hC : 0 < C0 c₀ d₀ θ := hCpos θ hθI
    have hu : 0 < 1 - 2 * θ ^ 2 := by linarith
    have hτ := hasDerivAt_tau hC.ne'
    have hpos : 0 < √(-Δ) * (1 - 2 * θ ^ 2) / C0 c₀ d₀ θ := by positivity
    have hsq : (√2 * tauOf c₀ d₀ θ) ^ 2 - 1 = (√(-Δ) * (1 - 2 * θ ^ 2) / C0 c₀ d₀ θ) ^ 2 := by
      rw [mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), div_pow, mul_pow,
        sq_sqrt (by linarith : (0 : ℝ) ≤ -Δ)]
      have := one_sub_two_tau_sq (c₀ := c₀) (d₀ := d₀) (θ := θ) hC.ne'
      rw [neg_mul, neg_div, ← this]
      ring
    have hgt : 1 < √2 * tauOf c₀ d₀ θ := by
      have h0 := hge θ hθI
      rcases eq_or_lt_of_le h0 with h | h
      · exfalso
        rw [← h] at hsq
        have : 0 < (√(-Δ) * (1 - 2 * θ ^ 2) / C0 c₀ d₀ θ) ^ 2 := by positivity
        linarith
      · exact h
    have hτ2 : HasDerivAt (fun y => √2 * tauOf c₀ d₀ y)
        (√2 * (2 * Δ * (1 - 2 * θ ^ 2) / C0 c₀ d₀ θ ^ 2)) θ := hτ.const_mul √2
    have harc0 : HasDerivAt (fun y => arcosh (√2 * tauOf c₀ d₀ y))
        ((√((√2 * tauOf c₀ d₀ θ) ^ 2 - 1))⁻¹ *
          (√2 * (2 * Δ * (1 - 2 * θ ^ 2) / C0 c₀ d₀ θ ^ 2))) θ :=
      HasDerivAt.comp (h₂ := arcosh) θ (hasDerivAt_arcosh hgt) hτ2
    have harc := harc0.neg.div_const (2 * √2 * √(-Δ))
    convert harc using 1
    rw [hsq, sqrt_sq hpos.le]
    have hΔs : √(-Δ) * √(-Δ) = -Δ := mul_self_sqrt (by linarith)
    field_simp
    linear_combination hΔs - hΔdef
  have hint : IntervalIntegrable (fun θ => 1 / C0 c₀ d₀ θ) MeasureTheory.volume a b :=
    (continuousOn_const.div (continuous_C0 c₀ d₀).continuousOn
      (fun θ hθ => (hCpos θ (hsub hθ)).ne')).intervalIntegrable_of_Icc hab
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv hint]
  simp only [hG, Hneg, xOf]
  have e : ∀ t : ℝ, √2 * (1 - 2 * ((1 - t) / 2)) = √2 * t := fun t => by ring
  rw [e, e]
  field_simp

/-! ### `x(θ)` is a monotone bijection `Θ̄ → Ī_σ` -/

lemma continuousOn_xOf {c₀ d₀ : ℝ} (hd : 0 < d₀) (hdc : d₀ < c₀)
    (hΔ : c₀ ^ 2 - 2 * d₀ ^ 2 ≠ 0) :
    ContinuousOn (xOf c₀ d₀) (Icc (sInf (Theta c₀ d₀)) (sSup (Theta c₀ d₀))) := by
  obtain ⟨m, hm, hg⟩ := Theta_C0_lower hd hdc hΔ
  have : ContinuousOn (tauOf c₀ d₀) (Icc (sInf (Theta c₀ d₀)) (sSup (Theta c₀ d₀))) :=
    (continuous_D0 c₀ d₀).continuousOn.div (continuous_C0 c₀ d₀).continuousOn
      (fun θ hθ => (lt_of_lt_of_le hm (hg θ hθ)).ne')
  exact (continuousOn_const.sub this).div_const 2

/-- `Δ (x(s) - x(t)) > 0` for `θ₁ ≤ s < t ≤ θ₂`. -/
lemma xOf_strict {c₀ d₀ : ℝ} (hd : 0 < d₀) (hdc : d₀ < c₀) (hΔ : c₀ ^ 2 - 2 * d₀ ^ 2 ≠ 0)
    {s t : ℝ} (hs : sInf (Theta c₀ d₀) ≤ s) (hst : s < t) (ht : t ≤ sSup (Theta c₀ d₀)) :
    0 < (c₀ ^ 2 - 2 * d₀ ^ 2) * (xOf c₀ d₀ s - xOf c₀ d₀ t) := by
  obtain ⟨m, hm, hg⟩ := Theta_C0_lower hd hdc hΔ
  have hcl := Theta_closure hd hdc hΔ
  have hsI : s ∈ Icc (sInf (Theta c₀ d₀)) (sSup (Theta c₀ d₀)) := ⟨hs, hst.le.trans ht⟩
  have htI : t ∈ Icc (sInf (Theta c₀ d₀)) (sSup (Theta c₀ d₀)) := ⟨hs.trans hst.le, ht⟩
  have hCs : 0 < C0 c₀ d₀ s := lt_of_lt_of_le hm (hg s hsI)
  have hCt : 0 < C0 c₀ d₀ t := lt_of_lt_of_le hm (hg t htI)
  obtain ⟨s1, -, -⟩ := hcl s hsI
  obtain ⟨t1, -, -⟩ := hcl t htI
  have e : xOf c₀ d₀ s - xOf c₀ d₀ t =
      (D0 c₀ d₀ t * C0 c₀ d₀ s - D0 c₀ d₀ s * C0 c₀ d₀ t) / (2 * (C0 c₀ d₀ t * C0 c₀ d₀ s)) := by
    unfold xOf tauOf
    field_simp
    ring
  rw [e, cross_real]
  have hts : 0 < 1 - 2 * t * s := by nlinarith [mul_pos (sub_pos.2 hst) (sub_pos.2 hst)]
  have hts' : 0 < t - s := sub_pos.2 hst
  have hsq : 0 < (c₀ ^ 2 - 2 * d₀ ^ 2) * (c₀ ^ 2 - 2 * d₀ ^ 2) := mul_self_pos.2 hΔ
  have : 0 < (c₀ ^ 2 - 2 * d₀ ^ 2) * (c₀ ^ 2 - 2 * d₀ ^ 2) * (1 - 2 * t * s) * (t - s) /
      (C0 c₀ d₀ t * C0 c₀ d₀ s) := by positivity
  calc (0 : ℝ) < _ := this
    _ = _ := by field_simp

lemma xOf_strictAntiOn {c₀ d₀ : ℝ} (hd : 0 < d₀) (hdc : d₀ < c₀)
    (hΔ : 0 < c₀ ^ 2 - 2 * d₀ ^ 2) :
    StrictAntiOn (xOf c₀ d₀) (Icc (sInf (Theta c₀ d₀)) (sSup (Theta c₀ d₀))) := by
  intro s hs t ht hst
  have := xOf_strict hd hdc hΔ.ne' hs.1 hst ht.2
  have := (pos_iff_pos_of_mul_pos this).1 hΔ
  linarith

lemma xOf_strictMonoOn {c₀ d₀ : ℝ} (hd : 0 < d₀) (hdc : d₀ < c₀)
    (hΔ : c₀ ^ 2 - 2 * d₀ ^ 2 < 0) :
    StrictMonoOn (xOf c₀ d₀) (Icc (sInf (Theta c₀ d₀)) (sSup (Theta c₀ d₀))) := by
  intro s hs t ht hst
  have := xOf_strict hd hdc hΔ.ne hs.1 hst ht.2
  have := (neg_iff_neg_of_mul_pos this).1 hΔ
  linarith

lemma xOf_ends_pos {c₀ d₀ : ℝ} (hd : 0 < d₀) (hdc : d₀ < c₀) (hΔ : 0 < c₀ ^ 2 - 2 * d₀ ^ 2) :
    xOf c₀ d₀ (sInf (Theta c₀ d₀)) = 1 / 2 ∧ xOf c₀ d₀ (sSup (Theta c₀ d₀)) = xi := by
  obtain ⟨e1, e2⟩ := Theta_ends_pos hd hdc hΔ
  have hs2 : (0 : ℝ) < √2 := by positivity
  refine ⟨by unfold xOf; rw [e1]; norm_num, ?_⟩
  have : tauOf c₀ d₀ (sSup (Theta c₀ d₀)) = 1 / √2 := by
    rw [eq_div_iff hs2.ne', mul_comm]; exact e2
  unfold xOf xi; rw [this]

lemma xOf_ends_neg {c₀ d₀ : ℝ} (hd : 0 < d₀) (hdc : d₀ < c₀) (hΔ : c₀ ^ 2 - 2 * d₀ ^ 2 < 0) :
    xOf c₀ d₀ (sInf (Theta c₀ d₀)) = 0 ∧ xOf c₀ d₀ (sSup (Theta c₀ d₀)) = xi := by
  obtain ⟨e1, e2⟩ := Theta_ends_neg hd hdc hΔ
  have hs2 : (0 : ℝ) < √2 := by positivity
  refine ⟨by unfold xOf; rw [e1]; norm_num, ?_⟩
  have : tauOf c₀ d₀ (sSup (Theta c₀ d₀)) = 1 / √2 := by
    rw [eq_div_iff hs2.ne', mul_comm]; exact e2
  unfold xOf xi; rw [this]

/-- **Change of variables (2.4) on a strip**: a strip `x₁ ≤ x ≤ x₂` of `Ī_σ` is the image of a
sub-arc `[a, b]` of `Θ̄`, and `W*/2 · ∫_a^b dθ/C₀ = ν_S ∫_{x₁}^{x₂} f_σ`. -/
theorem rect_arc {σ S c₀ d₀ u₀ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS0 : 0 < S)
    (h0 : IsDeparture σ S c₀ d₀ u₀) {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) (h1 : x₁ ∈ Ibar σ)
    (h2 : x₂ ∈ Ibar σ) :
    ∃ a b : ℝ, sInf (Theta (c₀ : ℝ) d₀) ≤ a ∧ a ≤ b ∧ b ≤ sSup (Theta (c₀ : ℝ) d₀) ∧
      (∀ θ ∈ Icc (sInf (Theta (c₀ : ℝ) d₀)) (sSup (Theta (c₀ : ℝ) d₀)),
        (x₁ ≤ xOf c₀ d₀ θ ∧ xOf c₀ d₀ θ ≤ x₂ ↔ a ≤ θ ∧ θ ≤ b)) ∧
      Wstar c₀ d₀ / 2 * ∫ θ in a..b, 1 / C0 c₀ d₀ θ =
        nuS σ c₀ d₀ * ∫ x in x₁..x₂, fsigma σ x := by
  have hd' : (0 : ℝ) < d₀ := by exact_mod_cast h0.pos_d
  have hdc' : (d₀ : ℝ) < c₀ := by exact_mod_cast h0.lt_c
  have htr : (c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2 = σ * S * u₀ ^ 2 := by exact_mod_cast h0.trace
  have hu : (0 : ℝ) < u₀ := by exact_mod_cast h0.pos_u
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS0
  have hSu : (0 : ℝ) < S * u₀ ^ 2 := by positivity
  have hJ := Jsigma_pos hσ
  have hfs : ∫ x in x₁..x₂, fsigma σ x = (Jsigma σ)⁻¹ * ∫ x in x₁..x₂, 1 / Bfun x := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext x
    unfold fsigma
    rw [one_div, mul_inv, one_div]
  rcases hσ with rfl | rfl
  · have hΔ : 0 < (c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2 := by rw [htr]; push_cast; linarith
    obtain ⟨-, hθ₁, hθ₂, -, -⟩ := Theta_eq_Ioo hd' hdc' hΔ.ne'
    replace h1 : x₁ ∈ Icc xi (1 / 2) := by simpa [Ibar] using h1
    replace h2 : x₂ ∈ Icc xi (1 / 2) := by simpa [Ibar] using h2
    obtain ⟨e1, e2⟩ := xOf_ends_pos hd' hdc' hΔ
    have hanti := xOf_strictAntiOn hd' hdc' hΔ
    have hIVT := intermediate_value_Icc' (by linarith) (continuousOn_xOf hd' hdc' hΔ.ne')
    rw [e1, e2] at hIVT
    obtain ⟨a, ha, hxa⟩ := hIVT h2
    obtain ⟨b, hb, hxb⟩ := hIVT h1
    have hab : a ≤ b := by
      by_contra h
      have := hanti hb ha (not_le.1 h)
      rw [hxa, hxb] at this
      linarith
    refine ⟨a, b, ha.1, hab, hb.2, ?_, ?_⟩
    · intro θ hθ
      rw [← hxa, ← hxb, hanti.le_iff_ge hb hθ, hanti.le_iff_ge hθ ha]
      exact and_comm
    · rw [integral_arc_pos hd' hdc' hΔ hab ha.1 hb.2, hxa, hxb, hfs,
        integral_Bfun_pos hx h1.1 h2.2, nuS]
      push_cast
      rw [abs_of_pos hΔ]
      have hsΔ : 0 < √((c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2) := Real.sqrt_pos.2 hΔ
      field_simp
  · have hΔ : (c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2 < 0 := by rw [htr]; push_cast; linarith
    obtain ⟨-, hθ₁, hθ₂, -, -⟩ := Theta_eq_Ioo hd' hdc' hΔ.ne
    replace h1 : x₁ ∈ Icc 0 xi := by simpa [Ibar] using h1
    replace h2 : x₂ ∈ Icc 0 xi := by simpa [Ibar] using h2
    obtain ⟨e1, e2⟩ := xOf_ends_neg hd' hdc' hΔ
    have hmono := xOf_strictMonoOn hd' hdc' hΔ
    have hIVT := intermediate_value_Icc (by linarith) (continuousOn_xOf hd' hdc' hΔ.ne)
    rw [e1, e2] at hIVT
    obtain ⟨a, ha, hxa⟩ := hIVT h1
    obtain ⟨b, hb, hxb⟩ := hIVT h2
    have hab : a ≤ b := by
      by_contra h
      have := hmono hb ha (not_le.1 h)
      rw [hxa, hxb] at this
      linarith
    refine ⟨a, b, ha.1, hab, hb.2, ?_, ?_⟩
    · intro θ hθ
      rw [← hxa, ← hxb, hmono.le_iff_le ha hθ, hmono.le_iff_le hθ hb]
    · rw [integral_arc_neg hd' hdc' hΔ hab ha.1 hb.2, hxa, hxb, hfs,
        integral_Bfun_neg hx h2.2, nuS]
      push_cast
      rw [abs_of_neg hΔ]
      have hsΔ : 0 < √(-((c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2)) := Real.sqrt_pos.2 (by linarith)
      field_simp

end ConicFarey
