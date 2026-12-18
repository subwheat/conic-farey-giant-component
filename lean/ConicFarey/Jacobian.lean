import ConicFarey.Counting
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Brick Q7: the Jacobian (Proposition 2.2) and the constant `ν_S` (Theorem 1.1)

`τ(θ) = D₀(θ)/C₀(θ)` (so that `x = (1 - τ)/2`).  On `Θ`,
`τ' = 2Δ(1 - 2θ²)/C₀²` and `1 - 2τ² = Δ(1 - 2θ²)²/C₀²`, hence
`dθ/C₀ = dτ/(2√|Δ| √|1 - 2τ²|)`: this is (2.4), `dθ/C₀ = dx/(√|Δ| B(x))`.

* `Theta_endpoints_pos` (`Δ > 0`): `τ(θ₁) = 0`, `√2 τ(θ₂) = 1`;
  `Theta_endpoints_neg` (`Δ < 0`): `τ(θ₁) = 1`, `√2 τ(θ₂) = 1`.
* `integral_Theta_pos`: `∫_Θ dθ/C₀ = π/(4√2 √Δ)` (antiderivative `arcsin(√2 τ)/(2√2 √Δ)`);
  `integral_Theta_neg`: `∫_Θ dθ/C₀ = log(1 + √2)/(2√2 √|Δ|)` (antiderivative
  `-arcosh(√2 τ)/(2√2 √|Δ|)`).  These are `J_σ/√|Δ|` with `J_+ = π/(4√2)`,
  `J_- = log(1 + √2)/(2√2)`.
* `tendsto_departures_nu` (**Theorem 1.1**, main term, with the paper's constant):
  `N_S(X)/X → ν_S = W* J_σ/(2√|Δ|)`.
-/

open Set Filter Topology Real

namespace ConicFarey

/-- `τ(θ) = D₀(θ)/C₀(θ)`. -/
noncomputable def tauOf (c₀ d₀ θ : ℝ) : ℝ := D0 c₀ d₀ θ / C0 c₀ d₀ θ

lemma C0_sq_sub (c₀ d₀ θ : ℝ) :
    C0 c₀ d₀ θ ^ 2 - 2 * D0 c₀ d₀ θ ^ 2 = (c₀ ^ 2 - 2 * d₀ ^ 2) * (1 - 2 * θ ^ 2) ^ 2 := by
  unfold C0 D0; ring

lemma one_sub_two_tau_sq {c₀ d₀ θ : ℝ} (hC : C0 c₀ d₀ θ ≠ 0) :
    1 - 2 * tauOf c₀ d₀ θ ^ 2 = (c₀ ^ 2 - 2 * d₀ ^ 2) * (1 - 2 * θ ^ 2) ^ 2 / C0 c₀ d₀ θ ^ 2 := by
  unfold tauOf
  rw [eq_div_iff (pow_ne_zero 2 hC), ← C0_sq_sub]
  field_simp

lemma hasDerivAt_C0 (c₀ d₀ θ : ℝ) : HasDerivAt (C0 c₀ d₀) (4 * c₀ * θ + 4 * d₀) θ := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * θ) θ := by simpa using hasDerivAt_pow 2 θ
  have h4 := (((h1.const_mul 2).const_add 1).const_mul c₀).add ((hasDerivAt_id θ).const_mul (4 * d₀))
  have e : C0 c₀ d₀ = fun x => c₀ * (1 + 2 * x ^ 2) + 4 * d₀ * id x := by
    ext x; simp [C0]
  rw [e]
  convert h4 using 1
  ring

lemma hasDerivAt_D0 (c₀ d₀ θ : ℝ) : HasDerivAt (D0 c₀ d₀) (4 * d₀ * θ + 2 * c₀) θ := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * θ) θ := by simpa using hasDerivAt_pow 2 θ
  have h4 := (((h1.const_mul 2).const_add 1).const_mul d₀).add ((hasDerivAt_id θ).const_mul (2 * c₀))
  have e : D0 c₀ d₀ = fun x => d₀ * (1 + 2 * x ^ 2) + 2 * c₀ * id x := by
    ext x; simp [D0]
  rw [e]
  convert h4 using 1
  ring

lemma hasDerivAt_tau {c₀ d₀ θ : ℝ} (hC : C0 c₀ d₀ θ ≠ 0) :
    HasDerivAt (tauOf c₀ d₀)
      (2 * (c₀ ^ 2 - 2 * d₀ ^ 2) * (1 - 2 * θ ^ 2) / C0 c₀ d₀ θ ^ 2) θ := by
  have h := (hasDerivAt_D0 c₀ d₀ θ).div (hasDerivAt_C0 c₀ d₀ θ) hC
  convert h using 1
  congr 1
  unfold C0 D0; ring

/-- On the closure of `Θ`: `2θ² ≤ 1` and `0 ≤ D₀ ≤ C₀`. -/
lemma Theta_closure {c₀ d₀ : ℝ} (hd : 0 < d₀) (hdc : d₀ < c₀) (hΔ : c₀ ^ 2 - 2 * d₀ ^ 2 ≠ 0) :
    ∀ θ ∈ Icc (sInf (Theta c₀ d₀)) (sSup (Theta c₀ d₀)),
      2 * θ ^ 2 ≤ 1 ∧ 0 ≤ D0 c₀ d₀ θ ∧ D0 c₀ d₀ θ ≤ C0 c₀ d₀ θ := by
  obtain ⟨hΘ, h1, h2, -, -⟩ := Theta_eq_Ioo hd hdc hΔ
  have hclosed : IsClosed ({θ : ℝ | 2 * θ ^ 2 ≤ 1} ∩ ({θ : ℝ | 0 ≤ D0 c₀ d₀ θ} ∩
      {θ : ℝ | D0 c₀ d₀ θ ≤ C0 c₀ d₀ θ})) :=
    (isClosed_le (by fun_prop) continuous_const).inter
      ((isClosed_le continuous_const (continuous_D0 c₀ d₀)).inter
        (isClosed_le (continuous_D0 c₀ d₀) (continuous_C0 c₀ d₀)))
  have hsub : Ioo (sInf (Theta c₀ d₀)) (sSup (Theta c₀ d₀)) ⊆ {θ : ℝ | 2 * θ ^ 2 ≤ 1} ∩
      ({θ : ℝ | 0 ≤ D0 c₀ d₀ θ} ∩ {θ : ℝ | D0 c₀ d₀ θ ≤ C0 c₀ d₀ θ}) := by
    intro θ hθ
    rw [← hΘ] at hθ
    exact ⟨hθ.1.le, hθ.2.1.le, hθ.2.2.le⟩
  intro θ hθ
  have := hclosed.closure_subset_iff.2 hsub
  rw [closure_Ioo (by linarith)] at this
  exact this hθ

/-- At an end of `Θ`: `√2 τ = 1`, `τ = 0` or `τ = 1`. -/
lemma Theta_end_tau {c₀ d₀ : ℝ} (hd : 0 < d₀) (hdc : d₀ < c₀) (hΔ : c₀ ^ 2 - 2 * d₀ ^ 2 ≠ 0)
    {e : ℝ} (he : e = sInf (Theta c₀ d₀) ∨ e = sSup (Theta c₀ d₀)) :
    (√2 * tauOf c₀ d₀ e = 1 ∨ tauOf c₀ d₀ e = 0 ∨ tauOf c₀ d₀ e = 1) ∧
      0 ≤ tauOf c₀ d₀ e ∧ tauOf c₀ d₀ e ≤ 1 ∧ 0 < C0 c₀ d₀ e ∧
      1 - 2 * tauOf c₀ d₀ e ^ 2 =
        (c₀ ^ 2 - 2 * d₀ ^ 2) * (1 - 2 * e ^ 2) ^ 2 / C0 c₀ d₀ e ^ 2 := by
  obtain ⟨hΘ, h1, h2, -, -⟩ := Theta_eq_Ioo hd hdc hΔ
  obtain ⟨m, hm, hg⟩ := Theta_C0_lower hd hdc hΔ
  have heI : e ∈ Icc (sInf (Theta c₀ d₀)) (sSup (Theta c₀ d₀)) := by
    rcases he with rfl | rfl
    · exact ⟨le_rfl, by linarith⟩
    · exact ⟨by linarith, le_rfl⟩
  have heΘ : e ∉ Theta c₀ d₀ := by
    rw [hΘ]
    rcases he with rfl | rfl
    · exact fun h => lt_irrefl _ h.1
    · exact fun h => lt_irrefl _ h.2
  obtain ⟨k1, k2, k3⟩ := Theta_closure hd hdc hΔ e heI
  have hC : 0 < C0 c₀ d₀ e := lt_of_lt_of_le hm (hg e heI)
  have hs := one_sub_two_tau_sq (c₀ := c₀) (d₀ := d₀) hC.ne'
  have ht0 : 0 ≤ tauOf c₀ d₀ e := div_nonneg k2 hC.le
  have ht1 : tauOf c₀ d₀ e ≤ 1 := (div_le_one hC).2 k3
  refine ⟨?_, ht0, ht1, hC, hs⟩
  have hnot : ¬ (2 * e ^ 2 < 1 ∧ 0 < D0 c₀ d₀ e ∧ D0 c₀ d₀ e < C0 c₀ d₀ e) := heΘ
  rcases eq_or_lt_of_le k1 with h | h
  · left
    have h0 : 1 - 2 * tauOf c₀ d₀ e ^ 2 = 0 := by rw [hs, h]; simp
    have hsq : (√2 * tauOf c₀ d₀ e) ^ 2 = 1 := by
      rw [mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; linarith
    have hnn : 0 ≤ √2 * tauOf c₀ d₀ e := by positivity
    nlinarith
  rcases eq_or_lt_of_le k2 with h' | h'
  · right; left
    unfold tauOf; rw [← h', zero_div]
  rcases eq_or_lt_of_le k3 with h'' | h''
  · right; right
    unfold tauOf; rw [h'', div_self hC.ne']
  · exact absurd ⟨h, h', h''⟩ hnot

/-- `τ` increases on `Θ` if `Δ > 0` and decreases if `Δ < 0`, ends included. -/
lemma tau_ends_order {c₀ d₀ : ℝ} (hd : 0 < d₀) (hdc : d₀ < c₀) (hΔ : c₀ ^ 2 - 2 * d₀ ^ 2 ≠ 0) :
    0 < (c₀ ^ 2 - 2 * d₀ ^ 2) *
      (tauOf c₀ d₀ (sSup (Theta c₀ d₀)) - tauOf c₀ d₀ (sInf (Theta c₀ d₀))) := by
  obtain ⟨-, h1, h2, -, -⟩ := Theta_eq_Ioo hd hdc hΔ
  obtain ⟨-, -, -, hC1, -⟩ := Theta_end_tau hd hdc hΔ (Or.inl rfl)
  obtain ⟨-, -, -, hC2, -⟩ := Theta_end_tau hd hdc hΔ (Or.inr rfl)
  set a := sInf (Theta c₀ d₀)
  set b := sSup (Theta c₀ d₀)
  have e : tauOf c₀ d₀ b - tauOf c₀ d₀ a =
      2 * (c₀ ^ 2 - 2 * d₀ ^ 2) * (1 - 2 * b * a) * (b - a) / (C0 c₀ d₀ b * C0 c₀ d₀ a) := by
    rw [← cross_real]
    unfold tauOf
    field_simp
  rw [e]
  have hba : 0 < 1 - 2 * b * a := by nlinarith
  have hsq : 0 < (c₀ ^ 2 - 2 * d₀ ^ 2) * (c₀ ^ 2 - 2 * d₀ ^ 2) := mul_self_pos.2 hΔ
  have : 0 < 2 * ((c₀ ^ 2 - 2 * d₀ ^ 2) * (c₀ ^ 2 - 2 * d₀ ^ 2)) * (1 - 2 * b * a) * (b - a) /
      (C0 c₀ d₀ b * C0 c₀ d₀ a) := by
    apply div_pos _ (mul_pos hC2 hC1)
    have : 0 < b - a := by linarith
    positivity
  calc (0 : ℝ) < _ := this
    _ = _ := by ring

/-- **Ends of `Θ` for `Δ > 0`**: `τ(θ₁) = 0`, `τ(θ₂) = 1/√2`. -/
theorem Theta_ends_pos {c₀ d₀ : ℝ} (hd : 0 < d₀) (hdc : d₀ < c₀) (hΔ : 0 < c₀ ^ 2 - 2 * d₀ ^ 2) :
    tauOf c₀ d₀ (sInf (Theta c₀ d₀)) = 0 ∧ √2 * tauOf c₀ d₀ (sSup (Theta c₀ d₀)) = 1 := by
  obtain ⟨c1, n1, -, hC1, s1⟩ := Theta_end_tau hd hdc hΔ.ne' (Or.inl rfl)
  obtain ⟨c2, n2, -, hC2, s2⟩ := Theta_end_tau hd hdc hΔ.ne' (Or.inr rfl)
  have hord := tau_ends_order hd hdc hΔ.ne'
  have hlt : tauOf c₀ d₀ (sInf (Theta c₀ d₀)) < tauOf c₀ d₀ (sSup (Theta c₀ d₀)) := by
    by_contra h; have h := not_lt.1 h; nlinarith
  -- `τ ≤ 1/√2` at both ends
  have hle : ∀ e, 1 - 2 * tauOf c₀ d₀ e ^ 2 =
      (c₀ ^ 2 - 2 * d₀ ^ 2) * (1 - 2 * e ^ 2) ^ 2 / C0 c₀ d₀ e ^ 2 → tauOf c₀ d₀ e ≠ 1 := by
    intro e hs h1
    rw [h1] at hs
    have : 0 ≤ (c₀ ^ 2 - 2 * d₀ ^ 2) * (1 - 2 * e ^ 2) ^ 2 / C0 c₀ d₀ e ^ 2 := by positivity
    linarith
  have hs2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have hr : (0 : ℝ) < √2 := by positivity
  constructor
  · rcases c1 with h | h | h
    · exfalso
      rcases c2 with h' | h' | h'
      · have : tauOf c₀ d₀ (sInf (Theta c₀ d₀)) = tauOf c₀ d₀ (sSup (Theta c₀ d₀)) :=
          mul_left_cancel₀ hr.ne' (h.trans h'.symm)
        linarith
      · linarith
      · exact hle _ s2 h'
    · exact h
    · exact absurd h (hle _ s1)
  · rcases c2 with h' | h' | h'
    · exact h'
    · linarith
    · exact absurd h' (hle _ s2)

/-- **Ends of `Θ` for `Δ < 0`**: `τ(θ₁) = 1`, `τ(θ₂) = 1/√2`. -/
theorem Theta_ends_neg {c₀ d₀ : ℝ} (hd : 0 < d₀) (hdc : d₀ < c₀) (hΔ : c₀ ^ 2 - 2 * d₀ ^ 2 < 0) :
    tauOf c₀ d₀ (sInf (Theta c₀ d₀)) = 1 ∧ √2 * tauOf c₀ d₀ (sSup (Theta c₀ d₀)) = 1 := by
  obtain ⟨c1, n1, t1, hC1, s1⟩ := Theta_end_tau hd hdc hΔ.ne (Or.inl rfl)
  obtain ⟨c2, n2, t2, hC2, s2⟩ := Theta_end_tau hd hdc hΔ.ne (Or.inr rfl)
  have hord := tau_ends_order hd hdc hΔ.ne
  have hlt : tauOf c₀ d₀ (sSup (Theta c₀ d₀)) < tauOf c₀ d₀ (sInf (Theta c₀ d₀)) := by
    by_contra h; have h := not_lt.1 h; nlinarith
  -- `τ ≥ 1/√2` at both ends
  have hge : ∀ e, 1 - 2 * tauOf c₀ d₀ e ^ 2 =
      (c₀ ^ 2 - 2 * d₀ ^ 2) * (1 - 2 * e ^ 2) ^ 2 / C0 c₀ d₀ e ^ 2 → tauOf c₀ d₀ e ≠ 0 := by
    intro e hs h0
    rw [h0] at hs
    have : (c₀ ^ 2 - 2 * d₀ ^ 2) * (1 - 2 * e ^ 2) ^ 2 / C0 c₀ d₀ e ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hΔ.le (sq_nonneg _))
        (sq_nonneg _)
    linarith
  have hr : (0 : ℝ) < √2 := by positivity
  constructor
  · rcases c1 with h | h | h
    · exfalso
      rcases c2 with h' | h' | h'
      · have : tauOf c₀ d₀ (sInf (Theta c₀ d₀)) = tauOf c₀ d₀ (sSup (Theta c₀ d₀)) :=
          mul_left_cancel₀ hr.ne' (h.trans h'.symm)
        linarith
      · exact hge _ s2 h'
      · linarith
    · exact absurd h (hge _ s1)
    · exact h
  · rcases c2 with h' | h' | h'
    · exact h'
    · exact absurd h' (hge _ s2)
    · linarith

/-- **The Jacobian for `Δ > 0`**: `∫_Θ dθ/C₀ = π/(4√2 √Δ) = J₊/√Δ`. -/
theorem integral_Theta_pos {c₀ d₀ : ℝ} (hd : 0 < d₀) (hdc : d₀ < c₀)
    (hΔ : 0 < c₀ ^ 2 - 2 * d₀ ^ 2) :
    ∫ θ in sInf (Theta c₀ d₀)..sSup (Theta c₀ d₀), 1 / C0 c₀ d₀ θ =
      π / (4 * √2 * √(c₀ ^ 2 - 2 * d₀ ^ 2)) := by
  obtain ⟨hΘ, h1, h2, -, -⟩ := Theta_eq_Ioo hd hdc hΔ.ne'
  obtain ⟨m, hm, hg⟩ := Theta_C0_lower hd hdc hΔ.ne'
  obtain ⟨e1, e2⟩ := Theta_ends_pos hd hdc hΔ
  set Δ := c₀ ^ 2 - 2 * d₀ ^ 2 with hΔdef
  set θ₁ := sInf (Theta c₀ d₀)
  set θ₂ := sSup (Theta c₀ d₀)
  have hCpos : ∀ θ ∈ Icc θ₁ θ₂, 0 < C0 c₀ d₀ θ := fun θ hθ => lt_of_lt_of_le hm (hg θ hθ)
  have hsΔ : 0 < √Δ := Real.sqrt_pos.2 hΔ
  have hs2 : (0 : ℝ) < √2 := by positivity
  set G : ℝ → ℝ := fun θ => arcsin (√2 * tauOf c₀ d₀ θ) / (2 * √2 * √Δ) with hG
  have hcont : ContinuousOn G (Icc θ₁ θ₂) := by
    have : ContinuousOn (tauOf c₀ d₀) (Icc θ₁ θ₂) :=
      (continuous_D0 c₀ d₀).continuousOn.div (continuous_C0 c₀ d₀).continuousOn
        (fun θ hθ => (hCpos θ hθ).ne')
    exact (continuous_arcsin.comp_continuousOn (continuousOn_const.mul this)).div_const _
  have hderiv : ∀ θ ∈ Ioo θ₁ θ₂, HasDerivAt G (1 / C0 c₀ d₀ θ) θ := by
    intro θ hθ
    have hθ' : θ ∈ Theta c₀ d₀ := by rw [hΘ]; exact hθ
    obtain ⟨t1, -, -⟩ := hθ'
    have hC : 0 < C0 c₀ d₀ θ := hCpos θ (Ioo_subset_Icc_self hθ)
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
  have hint : IntervalIntegrable (fun θ => 1 / C0 c₀ d₀ θ) MeasureTheory.volume θ₁ θ₂ :=
    (continuousOn_const.div (continuous_C0 c₀ d₀).continuousOn
      (fun θ hθ => (hCpos θ hθ).ne')).intervalIntegrable_of_Icc (by linarith)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hcont hderiv hint]
  simp only [hG]
  rw [e2, e1, mul_zero, arcsin_one, arcsin_zero]
  field_simp
  ring

/-- **The Jacobian for `Δ < 0`**: `∫_Θ dθ/C₀ = log(1 + √2)/(2√2 √|Δ|) = J₋/√|Δ|`. -/
theorem integral_Theta_neg {c₀ d₀ : ℝ} (hd : 0 < d₀) (hdc : d₀ < c₀)
    (hΔ : c₀ ^ 2 - 2 * d₀ ^ 2 < 0) :
    ∫ θ in sInf (Theta c₀ d₀)..sSup (Theta c₀ d₀), 1 / C0 c₀ d₀ θ =
      Real.log (1 + √2) / (2 * √2 * √(-(c₀ ^ 2 - 2 * d₀ ^ 2))) := by
  obtain ⟨hΘ, h1, h2, -, -⟩ := Theta_eq_Ioo hd hdc hΔ.ne
  obtain ⟨m, hm, hg⟩ := Theta_C0_lower hd hdc hΔ.ne
  obtain ⟨e1, e2⟩ := Theta_ends_neg hd hdc hΔ
  have hcl := Theta_closure hd hdc hΔ.ne
  set Δ := c₀ ^ 2 - 2 * d₀ ^ 2 with hΔdef
  set θ₁ := sInf (Theta c₀ d₀)
  set θ₂ := sSup (Theta c₀ d₀)
  have hCpos : ∀ θ ∈ Icc θ₁ θ₂, 0 < C0 c₀ d₀ θ := fun θ hθ => lt_of_lt_of_le hm (hg θ hθ)
  have hsΔ : 0 < √(-Δ) := Real.sqrt_pos.2 (by linarith)
  have hs2 : (0 : ℝ) < √2 := by positivity
  have hs22 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  set G : ℝ → ℝ := fun θ => -arcosh (√2 * tauOf c₀ d₀ θ) / (2 * √2 * √(-Δ)) with hG
  -- `√2 τ ≥ 1` on the closure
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
  have hcont : ContinuousOn G (Icc θ₁ θ₂) := by
    have : ContinuousOn (tauOf c₀ d₀) (Icc θ₁ θ₂) :=
      (continuous_D0 c₀ d₀).continuousOn.div (continuous_C0 c₀ d₀).continuousOn
        (fun θ hθ => (hCpos θ hθ).ne')
    exact ((continuousOn_arcosh.comp (continuousOn_const.mul this)
      (fun θ hθ => hge θ hθ)).neg).div_const _
  have hderiv : ∀ θ ∈ Ioo θ₁ θ₂, HasDerivAt G (1 / C0 c₀ d₀ θ) θ := by
    intro θ hθ
    have hθ' : θ ∈ Theta c₀ d₀ := by rw [hΘ]; exact hθ
    obtain ⟨t1, t2, -⟩ := hθ'
    have hC : 0 < C0 c₀ d₀ θ := hCpos θ (Ioo_subset_Icc_self hθ)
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
      have h0 := hge θ (Ioo_subset_Icc_self hθ)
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
  have hint : IntervalIntegrable (fun θ => 1 / C0 c₀ d₀ θ) MeasureTheory.volume θ₁ θ₂ :=
    (continuousOn_const.div (continuous_C0 c₀ d₀).continuousOn
      (fun θ hθ => (hCpos θ hθ).ne')).intervalIntegrable_of_Icc (by linarith)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hcont hderiv hint]
  simp only [hG]
  rw [e2, e1, mul_one, arcosh_zero]
  have ha : arcosh √2 = Real.log (1 + √2) := by
    unfold arcosh
    rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
    ring_nf
  rw [ha]
  ring

/-! ### The constant `ν_S` -/

/-- `J₊ = π/(4√2)`, `J₋ = log(1 + √2)/(2√2)`. -/
noncomputable def Jsigma (σ : ℤ) : ℝ :=
  if σ = 1 then π / (4 * √2) else Real.log (1 + √2) / (2 * √2)

lemma Jsigma_one : Jsigma 1 = π / (4 * √2) := by simp [Jsigma]

lemma Jsigma_neg_one : Jsigma (-1) = Real.log (1 + √2) / (2 * √2) := by simp [Jsigma]

lemma Jsigma_pos {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) : 0 < Jsigma σ := by
  have hs2 : (0 : ℝ) < √2 := by positivity
  rcases hσ with rfl | rfl
  · rw [Jsigma_one]; have := Real.pi_pos; positivity
  · rw [Jsigma_neg_one]
    have : 0 < Real.log (1 + √2) := Real.log_pos (by linarith)
    positivity

/-- `ν_S = W* J_σ/(2√|Δ|)`, equation (2.5) of the paper. -/
noncomputable def nuS (σ c₀ d₀ : ℤ) : ℝ :=
  Wstar c₀ d₀ * Jsigma σ / (2 * √|((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ)|)

/-- **The Jacobian (2.4) integrated**: `∫_Θ dθ/C₀ = J_σ/√|Δ|`. -/
theorem integral_Theta_eq {σ S c₀ d₀ u₀ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS0 : 0 < S)
    (h0 : IsDeparture σ S c₀ d₀ u₀) :
    ∫ θ in sInf (Theta c₀ d₀)..sSup (Theta c₀ d₀), 1 / C0 c₀ d₀ θ =
      Jsigma σ / √|((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ)| := by
  have hd' : (0 : ℝ) < d₀ := by exact_mod_cast h0.pos_d
  have hdc' : (d₀ : ℝ) < c₀ := by exact_mod_cast h0.lt_c
  have htr : (c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2 = σ * S * u₀ ^ 2 := by exact_mod_cast h0.trace
  have hu : (0 : ℝ) < u₀ := by exact_mod_cast h0.pos_u
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS0
  have hSu : (0 : ℝ) < S * u₀ ^ 2 := by positivity
  push_cast
  rcases hσ with rfl | rfl
  · have hΔ : 0 < (c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2 := by rw [htr]; push_cast; linarith
    rw [integral_Theta_pos hd' hdc' hΔ, abs_of_pos hΔ, Jsigma_one, div_div]
  · have hΔ : (c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2 < 0 := by rw [htr]; push_cast; linarith
    rw [integral_Theta_neg hd' hdc' hΔ, abs_of_neg hΔ, Jsigma_neg_one, div_div]

lemma classWeight_pos {c₀ d₀ : ℤ} {M : ℕ} {κ : ℕ × ℕ}
    (hex : ∃ v : ℤ × ℤ, InClass M κ v ∧ IsCoprime v.1 v.2 ∧ ArithAdm c₀ d₀ v) :
    0 < classWeight c₀ d₀ M κ := by
  have hw : classWeight c₀ d₀ M κ = (hOf c₀ d₀ hex.choose.1 hex.choose.2 : ℝ) := by
    unfold classWeight; exact dite_eq_left_of_eq_true (eq_true hex)
  obtain ⟨-, -, hvar⟩ := hex.choose_spec
  have hC : Cof c₀ d₀ hex.choose.1 hex.choose.2 ≠ 0 := by
    intro h0
    have := hvar.1
    rw [h0, Int.zero_ediv, Int.odd_iff] at this
    simp at this
  rw [hw]
  exact_mod_cast hOf_pos hC

/-- `W* > 0`: the class of `(1, 0)` (the departure `(c₀, d₀)` itself) is admitted. -/
theorem Wstar_pos {σ S c₀ d₀ u₀ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS0 : 0 < S)
    (h0 : IsDeparture σ S c₀ d₀ u₀) : 0 < Wstar c₀ d₀ := by
  have hΔ := h0.delta_ne_zero hσ hS0
  have hMpos := modulus_pos hΔ
  have hM20 : 20 ≤ modulus c₀ d₀ := by
    unfold modulus
    have := Int.natAbs_pos.2 hΔ
    omega
  have hκ : ((1 : ℕ), (0 : ℕ)) ∈ primClasses (modulus c₀ d₀) := by
    simp only [primClasses, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    simp
  have hC : Cof c₀ d₀ 1 0 = c₀ := by unfold Cof; ring
  have hD : Dof c₀ d₀ 1 0 = d₀ := by unfold Dof; ring
  have hh : hOf c₀ d₀ 1 0 = 1 := by
    unfold hOf
    rw [hC, hD, Int.isCoprime_iff_gcd_eq_one.1 h0.cop]
    rfl
  have hex : ∃ v : ℤ × ℤ, InClass (modulus c₀ d₀) ((1 : ℕ), (0 : ℕ)) v ∧ IsCoprime v.1 v.2 ∧
      ArithAdm c₀ d₀ v := by
    refine ⟨((1 : ℤ), (0 : ℤ)), ⟨?_, ?_⟩, isCoprime_one_left, ?_⟩
    · simp only [Nat.cast_one]; exact Int.ModEq.refl _
    · simp only [Nat.cast_zero]; exact Int.ModEq.refl _
    · unfold ArithAdm
      simp only [hC, hD, hh, Int.ediv_one]
      exact ⟨h0.odd_c, h0.odd_d, h0.five⟩
  have hw := classWeight_pos hex
  have hsum : 0 < ∑ κ ∈ primClasses (modulus c₀ d₀), classWeight c₀ d₀ (modulus c₀ d₀) κ :=
    lt_of_lt_of_le hw (Finset.single_le_sum (fun κ _ => classWeight_nonneg _ _ _ κ) hκ)
  have hcl : (0 : ℝ) < (primClasses (modulus c₀ d₀)).card := by
    exact_mod_cast card_primClasses_pos hMpos
  unfold Wstar
  have := Real.pi_pos
  positivity

theorem nuS_pos {σ S c₀ d₀ u₀ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS0 : 0 < S)
    (h0 : IsDeparture σ S c₀ d₀ u₀) : 0 < nuS σ c₀ d₀ := by
  have hW := Wstar_pos hσ hS0 h0
  have hJ := Jsigma_pos hσ
  have hΔ : ((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast h0.delta_ne_zero hσ hS0
  have : 0 < √|((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ)| := Real.sqrt_pos.2 (abs_pos.2 hΔ)
  unfold nuS
  positivity

/-- **Theorem 1.1 (counting), main term, with the constant of the paper**:
`N_S(X)/X → ν_S = W* J_σ/(2√|Δ|) > 0`. -/
theorem tendsto_departures_nu {σ S c₀ d₀ u₀ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : Squarefree S)
    (hS0 : 0 < S) (h0 : IsDeparture σ S c₀ d₀ u₀) :
    Tendsto (fun X : ℝ => ((departures σ S X).card : ℝ) / X) atTop (𝓝 (nuS σ c₀ d₀)) := by
  have h := tendsto_departures hσ hS hS0 h0
  rw [integral_Theta_eq hσ hS0 h0] at h
  convert h using 2
  unfold nuS
  ring

end ConicFarey
