import ConicFarey.BoxCount

/-!
# Brick Q16: `F_σ(ν_S λ)` as an integral over `Θ`

The substitution `x = x(θ)` (monotone, `x'(θ) = -Δ(1 - 2θ²)/C₀(θ)²`) turns the definition of `F_σ`
into an integral over `Θ`:

* `integral_comp_xOf`: `∫_Θ g(x(θ)) x'(θ) dθ = ∫_{x(θ₁)}^{x(θ₂)} g` for every `g`;
* `nu_mul_Fsigma`: `ν_S F_σ(ν_S λ) = W*/2 ∫_Θ (1 - E₂(β(θ)))/C₀(θ) dθ`,
  `β(θ) = λ W* C₀(θ)/(|Δ|(1 - 2θ²))`;
* `nu_mul_one_sub_Fsigma`: `ν_S (1 - F_σ(ν_S λ)) = W*/2 ∫_Θ E₂(β(θ))/C₀(θ) dθ`.
-/

open Set Filter Topology Real MeasureTheory

namespace ConicFarey

/-- `β(θ) = λ W C₀(θ)/(|Δ|(1 - 2θ²))`. -/
noncomputable def betaOf (c₀ d₀ : ℤ) (lam W θ : ℝ) : ℝ :=
  lam * W * C0 c₀ d₀ θ / (|((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ)| * (1 - 2 * θ ^ 2))

/-- The derivative of `x(θ)`. -/
noncomputable def xOfDeriv (c₀ d₀ θ : ℝ) : ℝ :=
  -((c₀ ^ 2 - 2 * d₀ ^ 2) * (1 - 2 * θ ^ 2) / C0 c₀ d₀ θ ^ 2)

lemma hasDerivAt_xOf {c₀ d₀ θ : ℝ} (hC : C0 c₀ d₀ θ ≠ 0) :
    HasDerivAt (xOf c₀ d₀) (xOfDeriv c₀ d₀ θ) θ := by
  have h := ((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_tau hC)).div_const 2
  have e : xOf c₀ d₀ = fun y => (1 - tauOf c₀ d₀ y) / 2 := rfl
  rw [e]
  convert h using 1
  unfold xOfDeriv
  ring

lemma Bfun_xOf {c₀ d₀ θ : ℝ} (hC : 0 < C0 c₀ d₀ θ) (hθ : 2 * θ ^ 2 < 1) :
    Bfun (xOf c₀ d₀ θ) = √|c₀ ^ 2 - 2 * d₀ ^ 2| * (1 - 2 * θ ^ 2) / C0 c₀ d₀ θ := by
  unfold Bfun xOf
  have e : 1 - 2 * ((1 - tauOf c₀ d₀ θ) / 2) = tauOf c₀ d₀ θ := by ring
  rw [e]
  have hu : 0 < 1 - 2 * θ ^ 2 := by linarith
  have hnn : 0 ≤ √|c₀ ^ 2 - 2 * d₀ ^ 2| * (1 - 2 * θ ^ 2) / C0 c₀ d₀ θ := by positivity
  rw [← Real.sqrt_sq hnn, one_sub_two_tau_sq hC.ne']
  congr 1
  rw [div_pow, mul_pow, Real.sq_sqrt (abs_nonneg _), abs_div, abs_mul,
    abs_of_pos (pow_pos hu 2), abs_of_pos (pow_pos hC 2)]

/-- **The substitution `x = x(θ)`**, for any integrand. -/
theorem integral_comp_xOf {c₀ d₀ : ℝ} (hd : 0 < d₀) (hdc : d₀ < c₀)
    (hΔ : c₀ ^ 2 - 2 * d₀ ^ 2 ≠ 0) (g : ℝ → ℝ) :
    ∫ θ in sInf (Theta c₀ d₀)..sSup (Theta c₀ d₀), (g ∘ xOf c₀ d₀) θ * xOfDeriv c₀ d₀ θ =
      ∫ x in xOf c₀ d₀ (sInf (Theta c₀ d₀))..xOf c₀ d₀ (sSup (Theta c₀ d₀)), g x := by
  obtain ⟨hΘ, h1, h2, -, -⟩ := Theta_eq_Ioo hd hdc hΔ
  have hle : sInf (Theta c₀ d₀) ≤ sSup (Theta c₀ d₀) := by linarith
  have hcont : ContinuousOn (xOf c₀ d₀) (uIcc (sInf (Theta c₀ d₀)) (sSup (Theta c₀ d₀))) := by
    rw [uIcc_of_le hle]; exact continuousOn_xOf hd hdc hΔ
  have hmem : ∀ θ ∈ Ioo (min (sInf (Theta c₀ d₀)) (sSup (Theta c₀ d₀)))
      (max (sInf (Theta c₀ d₀)) (sSup (Theta c₀ d₀))), θ ∈ Theta c₀ d₀ := by
    intro θ hθ
    rw [min_eq_left hle, max_eq_right hle] at hθ
    rw [hΘ]; exact hθ
  have hC : ∀ θ ∈ Theta c₀ d₀, 0 < C0 c₀ d₀ θ := fun θ hθ => by
    obtain ⟨-, a, b⟩ := hθ; linarith
  have hder : ∀ θ ∈ Ioo (min (sInf (Theta c₀ d₀)) (sSup (Theta c₀ d₀)))
      (max (sInf (Theta c₀ d₀)) (sSup (Theta c₀ d₀))),
      HasDerivAt (xOf c₀ d₀) (xOfDeriv c₀ d₀ θ) θ :=
    fun θ hθ => hasDerivAt_xOf (hC θ (hmem θ hθ)).ne'
  rcases lt_or_gt_of_ne hΔ with hneg | hpos
  · refine intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg hcont hder ?_
    intro θ hθ
    obtain ⟨t1, -, -⟩ := hmem θ hθ
    have := hC θ (hmem θ hθ)
    unfold xOfDeriv
    have : 0 < 1 - 2 * θ ^ 2 := by linarith
    have : 0 ≤ -(c₀ ^ 2 - 2 * d₀ ^ 2) * (1 - 2 * θ ^ 2) / C0 c₀ d₀ θ ^ 2 := by
      apply div_nonneg _ (sq_nonneg _)
      exact mul_nonneg (by linarith) this.le
    linarith [show -(c₀ ^ 2 - 2 * d₀ ^ 2) * (1 - 2 * θ ^ 2) / C0 c₀ d₀ θ ^ 2 =
      -((c₀ ^ 2 - 2 * d₀ ^ 2) * (1 - 2 * θ ^ 2) / C0 c₀ d₀ θ ^ 2) by ring]
  · refine intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos hcont hder ?_
    intro θ hθ
    obtain ⟨t1, -, -⟩ := hmem θ hθ
    unfold xOfDeriv
    have : 0 < 1 - 2 * θ ^ 2 := by linarith
    have : 0 ≤ (c₀ ^ 2 - 2 * d₀ ^ 2) * (1 - 2 * θ ^ 2) / C0 c₀ d₀ θ ^ 2 :=
      div_nonneg (mul_nonneg hpos.le this.le) (sq_nonneg _)
    linarith

lemma measurable_betaOf (c₀ d₀ : ℤ) (lam W : ℝ) : Measurable (betaOf c₀ d₀ lam W) := by
  unfold betaOf
  have hmC : Measurable (C0 (c₀ : ℝ) d₀) := (continuous_C0 _ _).measurable
  exact (hmC.const_mul _).div (measurable_const.mul
    (measurable_const.sub ((measurable_id.pow_const 2).const_mul 2)))

/-- The pointwise identity behind `nu_mul_Fsigma`. -/
lemma fsigma_xOf {σ c₀ d₀ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hΔ : ((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ) ≠ 0) {θ : ℝ} (hθ : θ ∈ Theta (c₀ : ℝ) d₀) (lam : ℝ) :
    2 * (nuS σ c₀ d₀ * lam) * fsigma σ (xOf c₀ d₀ θ) = betaOf c₀ d₀ lam (Wstar c₀ d₀) θ ∧
    fsigma σ (xOf c₀ d₀ θ) * xOfDeriv c₀ d₀ θ =
      -((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ) / (Jsigma σ * √|((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ)|) *
        (1 / C0 c₀ d₀ θ) := by
  obtain ⟨t1, t2, t3⟩ := hθ
  have hC : 0 < C0 (c₀ : ℝ) d₀ θ := by linarith
  have hu : 0 < 1 - 2 * θ ^ 2 := by linarith
  have hJ := Jsigma_pos hσ
  set D : ℝ := ((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ) with hD
  have hD' : D = (c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2 := by rw [hD]; push_cast; ring
  have hsD : 0 < √|D| := Real.sqrt_pos.2 (abs_pos.2 hΔ)
  have hss : √|D| * √|D| = |D| := Real.mul_self_sqrt (abs_nonneg _)
  have hB := Bfun_xOf hC t1
  rw [← hD'] at hB
  have hf : fsigma σ (xOf c₀ d₀ θ) = C0 c₀ d₀ θ / (Jsigma σ * √|D| * (1 - 2 * θ ^ 2)) := by
    unfold fsigma; rw [hB]; field_simp
  refine ⟨?_, ?_⟩
  · rw [hf]; unfold nuS betaOf
    rw [← hD]
    field_simp
    rw [sq, hss]; ring
  · rw [hf]; unfold xOfDeriv
    rw [← hD']
    field_simp

/-- **`F_σ` as an integral over `Θ`**: `ν_S F_σ(ν_S λ) = W*/2 ∫_Θ (1 - E₂(β(θ)))/C₀(θ) dθ`. -/
theorem nu_mul_Fsigma {σ S c₀ d₀ u₀ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS0 : 0 < S)
    (h0 : IsDeparture σ S c₀ d₀ u₀) {lam : ℝ} (hlam : 0 ≤ lam) :
    nuS σ c₀ d₀ * Fsigma σ (nuS σ c₀ d₀ * lam) =
      Wstar c₀ d₀ / 2 * ∫ θ in sInf (Theta (c₀ : ℝ) d₀)..sSup (Theta (c₀ : ℝ) d₀),
        (1 - E2c (betaOf c₀ d₀ lam (Wstar c₀ d₀) θ)) / C0 c₀ d₀ θ := by
  have hd' : (0 : ℝ) < d₀ := by exact_mod_cast h0.pos_d
  have hdc' : (d₀ : ℝ) < c₀ := by exact_mod_cast h0.lt_c
  have htr : (c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2 = σ * S * u₀ ^ 2 := by exact_mod_cast h0.trace
  have hu : (0 : ℝ) < u₀ := by exact_mod_cast h0.pos_u
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS0
  have hSu : (0 : ℝ) < S * u₀ ^ 2 := by positivity
  have hJ := Jsigma_pos hσ
  set D : ℝ := ((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ) with hD
  have hD' : D = (c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2 := by rw [hD]; push_cast; ring
  have hΔ : D ≠ 0 := by
    rw [hD', htr]; rcases hσ with rfl | rfl <;> push_cast <;> intro h <;> nlinarith
  have hΔr : (c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2 ≠ 0 := by rwa [← hD']
  obtain ⟨hΘ, h1, h2, -, -⟩ := Theta_eq_Ioo hd' hdc' hΔr
  have hle : sInf (Theta (c₀ : ℝ) d₀) ≤ sSup (Theta (c₀ : ℝ) d₀) := by linarith
  have hsD : 0 < √|D| := Real.sqrt_pos.2 (abs_pos.2 hΔ)
  have hss : √|D| * √|D| = |D| := Real.mul_self_sqrt (abs_nonneg _)
  set z := nuS σ c₀ d₀ * lam with hz
  have hν : 0 < nuS σ c₀ d₀ := by
    unfold nuS; have := Wstar_pos hσ hS0 h0; positivity
  set g : ℝ → ℝ := fun x => fsigma σ x * (1 - E2 (2 * z * fsigma σ x)) with hg
  have key := integral_comp_xOf hd' hdc' hΔr g
  set I := ∫ θ in sInf (Theta (c₀ : ℝ) d₀)..sSup (Theta (c₀ : ℝ) d₀),
    (1 - E2c (betaOf c₀ d₀ lam (Wstar c₀ d₀) θ)) / C0 c₀ d₀ θ with hI
  have hL : ∫ θ in sInf (Theta (c₀ : ℝ) d₀)..sSup (Theta (c₀ : ℝ) d₀),
      (g ∘ xOf c₀ d₀) θ * xOfDeriv c₀ d₀ θ = -D / (Jsigma σ * √|D|) * I := by
    rw [hI, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_Ioo_of_le hle (fun θ hθ => ?_)
    have hθ' : θ ∈ Theta (c₀ : ℝ) d₀ := by rw [hΘ]; exact hθ
    obtain ⟨e1, e2⟩ := fsigma_xOf hσ hΔ hθ' lam
    have hβ : 0 ≤ betaOf c₀ d₀ lam (Wstar c₀ d₀) θ := by
      rw [← e1]
      exact mul_nonneg (by positivity) (fsigma_nonneg hσ _)
    simp only [Function.comp, hg]
    rw [← hz] at e1
    rw [mul_assoc 2 z, ← mul_assoc, e1, E2_eq_E2c hβ, mul_comm, ← mul_assoc, mul_comm _ (fsigma σ _),
      e2]
    ring
  rw [hL] at key
  rcases hσ with rfl | rfl
  · have hpos : 0 < (c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2 := by rw [htr]; push_cast; linarith
    obtain ⟨x1, x2⟩ := xOf_ends_pos hd' hdc' hpos
    rw [x1, x2, intervalIntegral.integral_symm] at key
    have hF : Fsigma 1 z = ∫ x in xi..1 / 2, g x := by
      simp [Fsigma, ilo, ihi, hg]
    have hDp : 0 < D := by rwa [hD']
    have key' : ∫ x in xi..1 / 2, g x = D / (Jsigma 1 * √|D|) * I := by
      rw [neg_div, neg_mul] at key; linarith
    rw [hF, key']
    unfold nuS; rw [abs_of_pos hDp] at hss ⊢
    field_simp
    rw [sq, hss]
  · have hneg : (c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2 < 0 := by rw [htr]; push_cast; linarith
    obtain ⟨x1, x2⟩ := xOf_ends_neg hd' hdc' hneg
    rw [x1, x2] at key
    have hF : Fsigma (-1) z = ∫ x in (0 : ℝ)..xi, g x := by
      simp [Fsigma, ilo, ihi, hg]
    have hDn : D < 0 := by rwa [hD']
    rw [hF, ← key]
    unfold nuS; rw [abs_of_neg hDn] at hss ⊢
    field_simp
    rw [sq, hss]
    field_simp

/-- A measurable `0 ≤ φ ≤ 1` divided by `C₀` is integrable on `Θ̄`. -/
lemma intervalIntegrable_div_C0 {c₀ d₀ : ℝ} (hd : 0 < d₀) (hdc : d₀ < c₀)
    (hΔ : c₀ ^ 2 - 2 * d₀ ^ 2 ≠ 0) {φ : ℝ → ℝ} (hφm : Measurable φ) (hφ0 : ∀ θ, 0 ≤ φ θ)
    (hφ1 : ∀ θ, φ θ ≤ 1) :
    IntervalIntegrable (fun θ => φ θ / C0 c₀ d₀ θ) volume (sInf (Theta c₀ d₀))
      (sSup (Theta c₀ d₀)) := by
  obtain ⟨-, h1, h2, -, -⟩ := Theta_eq_Ioo hd hdc hΔ
  have hle : sInf (Theta c₀ d₀) ≤ sSup (Theta c₀ d₀) := by linarith
  obtain ⟨m, hm, hg⟩ := Theta_C0_lower hd hdc hΔ
  have hCpos : ∀ θ ∈ Icc (sInf (Theta c₀ d₀)) (sSup (Theta c₀ d₀)), 0 < C0 c₀ d₀ θ :=
    fun θ hθ => lt_of_lt_of_le hm (hg θ hθ)
  have hi1 : IntervalIntegrable (fun θ => 1 / C0 c₀ d₀ θ) volume (sInf (Theta c₀ d₀))
      (sSup (Theta c₀ d₀)) :=
    (continuousOn_const.div (continuous_C0 c₀ d₀).continuousOn
      (fun θ hθ => (hCpos θ hθ).ne')).intervalIntegrable_of_Icc hle
  refine hi1.mono_fun' (hφm.div (continuous_C0 c₀ d₀).measurable).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun θ hθ => ?_)
  have hθ' : θ ∈ Icc (sInf (Theta c₀ d₀)) (sSup (Theta c₀ d₀)) := by
    have := uIoc_subset_uIcc hθ; rwa [uIcc_of_le hle] at this
  have hC := hCpos θ hθ'
  show ‖φ θ / C0 c₀ d₀ θ‖ ≤ 1 / C0 c₀ d₀ θ
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hφ0 θ) hC.le)]
  exact div_le_div_of_nonneg_right (hφ1 θ) hC.le

/-- **`1 - F_σ` as an integral over `Θ`**: `ν_S (1 - F_σ(ν_S λ)) = W*/2 ∫_Θ E₂(β(θ))/C₀(θ) dθ`. -/
theorem nu_mul_one_sub_Fsigma {σ S c₀ d₀ u₀ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS0 : 0 < S)
    (h0 : IsDeparture σ S c₀ d₀ u₀) {lam : ℝ} (hlam : 0 ≤ lam) :
    nuS σ c₀ d₀ * (1 - Fsigma σ (nuS σ c₀ d₀ * lam)) =
      Wstar c₀ d₀ / 2 * ∫ θ in sInf (Theta (c₀ : ℝ) d₀)..sSup (Theta (c₀ : ℝ) d₀),
        E2c (betaOf c₀ d₀ lam (Wstar c₀ d₀) θ) / C0 c₀ d₀ θ := by
  have hd' : (0 : ℝ) < d₀ := by exact_mod_cast h0.pos_d
  have hdc' : (d₀ : ℝ) < c₀ := by exact_mod_cast h0.lt_c
  have hΔ := h0.delta_ne_zero hσ hS0
  have hΔr : (c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2 ≠ 0 := by exact_mod_cast hΔ
  have hJ := Jsigma_pos hσ
  have hDne : ((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hΔ
  have hsD : 0 < √|((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ)| := Real.sqrt_pos.2 (abs_pos.2 hDne)
  have hm1 := measurable_betaOf c₀ d₀ lam (Wstar c₀ d₀)
  have hi1 := intervalIntegrable_div_C0 hd' hdc' hΔr (φ := fun _ => 1) measurable_const
    (fun _ => zero_le_one) (fun _ => le_rfl)
  have hi2 := intervalIntegrable_div_C0 hd' hdc' hΔr
    (φ := fun θ => 1 - E2c (betaOf c₀ d₀ lam (Wstar c₀ d₀) θ))
    (measurable_const.sub (continuous_E2c.measurable.comp hm1))
    (fun θ => by linarith [E2c_le_one (betaOf c₀ d₀ lam (Wstar c₀ d₀) θ)])
    (fun θ => by linarith [E2c_nonneg (betaOf c₀ d₀ lam (Wstar c₀ d₀) θ)])
  have hsplit : ∫ θ in sInf (Theta (c₀ : ℝ) d₀)..sSup (Theta (c₀ : ℝ) d₀),
      E2c (betaOf c₀ d₀ lam (Wstar c₀ d₀) θ) / C0 c₀ d₀ θ =
      (∫ θ in sInf (Theta (c₀ : ℝ) d₀)..sSup (Theta (c₀ : ℝ) d₀), 1 / C0 c₀ d₀ θ) -
      ∫ θ in sInf (Theta (c₀ : ℝ) d₀)..sSup (Theta (c₀ : ℝ) d₀),
        (1 - E2c (betaOf c₀ d₀ lam (Wstar c₀ d₀) θ)) / C0 c₀ d₀ θ := by
    rw [← intervalIntegral.integral_sub hi1 hi2]
    congr 1; ext θ; ring
  have hT := integral_Theta_eq hσ hS0 h0
  rw [hsplit, mul_sub (Wstar c₀ d₀ / 2), ← nu_mul_Fsigma hσ hS0 h0 hlam, mul_one_sub, hT]
  congr 1
  unfold nuS
  field_simp

end ConicFarey
