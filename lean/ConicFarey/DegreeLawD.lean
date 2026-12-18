import ConicFarey.DGraph

/-!
# Brick Q21: the degree law of the graph `G^D_μ` (Corollary 5.1)

On a grid box (`θ ∈ [θᵢ, θᵢ + h)`), every departure has `τ ∈ [τ(θᵢ), τ(θᵢ + h)]` and `c ≫ X`, so
its neighbours have `τ' = τ + O(1/log X)` and the vertex sandwich of `DGraph.lean` compares its
`D`-isolation with its `K₁`-isolation at the thresholds `λ₊ = μ/(2(2τ(θᵢ) - h))` and
`λ₋ = μ/(2(2τ(θᵢ + h) + h))` (`boxD_law`).  Summing over the grid as in `DegreeLaw.lean` gives
`V_D(μX/log X)/N_S(X) → F_D(μ) = H_S(μ/√2)` (`degreeLawVD`, `tendsto_VD`).
-/

open Set Filter Topology Real MeasureTheory

namespace ConicFarey

/-- `λ₊(θ, s) = μ/(2(2τ(θ) - s))`. -/
noncomputable def lamHi (c₀ d₀ : ℤ) (μ θ s : ℝ) : ℝ := μ / (2 * (2 * tauOf c₀ d₀ θ - s))

/-- `λ₋(θ, s) = μ/(2(2τ(θ + s) + s))`. -/
noncomputable def lamLo (c₀ d₀ : ℤ) (μ θ s : ℝ) : ℝ := μ / (2 * (2 * tauOf c₀ d₀ (θ + s) + s))

lemma mem_departures_facts {σ S : ℤ} {X : ℝ} {y : ℤ × ℤ × ℤ} (hy : y ∈ departures σ S X) :
    0 < y.1 ∧ 0 ≤ y.2.1 := by
  classical
  unfold departures at hy
  have h := (Finset.mem_filter.1 hy).2
  exact ⟨h.pos_d.trans h.lt_c, h.pos_d.le⟩

/-- **The law of a grid box for `G^D_μ`** (`σ = +`). -/
theorem boxD_law {S c₀ d₀ u₀ : ℤ} (hS : Squarefree S) (hS0 : 0 < S)
    (h0 : IsDeparture 1 S c₀ d₀ u₀) {α β : ℝ} (hα : sInf (Theta (c₀ : ℝ) d₀) < α)
    (hβ : β < sSup (Theta (c₀ : ℝ) d₀)) {θ h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2)
    (hθα : α ≤ θ) (hθβ : θ + h ≤ β) (hg : 4 * h < 1 - 2 * θ ^ 2) (hτh : h < tauOf c₀ d₀ θ)
    {κ : ℕ × ℕ} (hκ : κ ∈ primClasses (modulus c₀ d₀)) (hw : 0 < wk c₀ d₀ κ) {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n) {μ : ℝ} (hμ : 0 < μ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X in atTop,
      |((boxT c₀ d₀ θ h n k κ X).card : ℝ) / X - boxVol c₀ d₀ θ h n κ| ≤ δ ∧
      boxVol c₀ d₀ θ h n κ * exp (-cPlus c₀ d₀ (lamHi c₀ d₀ μ θ h) θ h / ((k : ℝ) / n)) - δ ≤
        (((boxT c₀ d₀ θ h n k κ X).filter (fun t =>
          degD 1 S X (μ * X / Real.log X) (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0)).card : ℝ) /
          X ∧
      boxVol c₀ d₀ θ h n κ *
          (1 - exp (-cMinus c₀ d₀ (lamLo c₀ d₀ μ θ h) θ h / (((k + 1 : ℕ) : ℝ) / n))) - 2 * δ ≤
        (((boxT c₀ d₀ θ h n k κ X).filter (fun t =>
          ¬ degD 1 S X (μ * X / Real.log X) (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0)).card : ℝ) /
          X ∧
      boxT c₀ d₀ θ h n k κ X ⊆ paramSet c₀ d₀ X := by
  classical
  have hσ : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := Or.inl rfl
  have hd' : (0 : ℝ) < d₀ := by exact_mod_cast h0.pos_d
  have hdc' : (d₀ : ℝ) < c₀ := by exact_mod_cast h0.lt_c
  have hΔ := h0.delta_ne_zero hσ hS0
  have hΔ' : (c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2 ≠ 0 := by exact_mod_cast hΔ
  have htr : (c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2 = 1 * S * u₀ ^ 2 := by exact_mod_cast h0.trace
  have hu : (0 : ℝ) < u₀ := by exact_mod_cast h0.pos_u
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS0
  have hΔpos : 0 < (c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2 := by rw [htr]; positivity
  set Dr : ℝ := |((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ)| with hDr
  have hDr0 : 0 < Dr := abs_pos.2 (by exact_mod_cast hΔ)
  obtain ⟨hΘ, -, -, -, -⟩ := Theta_eq_Ioo hd' hdc' hΔ'
  obtain ⟨m₀, hm₀, hg₀⟩ := Theta_C0_lower hd' hdc' hΔ'
  have hmemΘ : ∀ θ' ∈ Icc θ (θ + h), θ' ∈ Theta (c₀ : ℝ) d₀ := fun θ' h' => by
    rw [hΘ]; exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
  have hθΘ := hmemΘ θ ⟨le_rfl, by linarith⟩
  have hθhΘ := hmemΘ (θ + h) ⟨by linarith, le_rfl⟩
  set τa := tauOf (c₀ : ℝ) d₀ θ with hτa
  set τb := tauOf (c₀ : ℝ) d₀ (θ + h) with hτb
  have hτa0 : 0 < τa := tauOf_pos hθΘ
  have hτab : τa ≤ τb := tauOf_le hΔpos hθΘ hθhΘ (by linarith)
  set lh := lamHi c₀ d₀ μ θ h with hlh
  set ll := lamLo c₀ d₀ μ θ h with hll
  have hlh0 : 0 < lh := by
    rw [hlh]; unfold lamHi
    rw [← hτa]
    have : 0 < 2 * τa - h := by linarith
    positivity
  have hll0 : 0 < ll := by
    rw [hll]; unfold lamLo
    rw [← hτb]
    have : 0 < 2 * τb + h := by linarith
    positivity
  have hllμ : ll * (2 * (2 * τb + h)) = μ := by
    rw [hll]; unfold lamLo; rw [← hτb]
    have : 0 < 2 * τb + h := by linarith
    field_simp
  -- the two box laws
  have HA := boxT_law hσ hS hS0 h0 hα hβ hh0 hh1 hθα hθβ hg hκ hw hk1 hkn hlh0 hδ
  have HB := boxT_law hσ hS hS0 h0 hα hβ hh0 hh1 hθα hθβ hg hκ hw hk1 hkn hll0 hδ
  -- the scale `b` of the box
  have hCm : 0 < Cmx c₀ d₀ θ h := by
    unfold Cmx
    have : 0 < C0 (c₀ : ℝ) d₀ θ := by obtain ⟨-, a, b⟩ := hθΘ; linarith
    have : 0 ≤ 4 * ((c₀ : ℝ) + d₀) * h := by
      have : (0 : ℝ) ≤ c₀ + d₀ := by linarith
      positivity
    linarith
  have hn0 : 0 < n := by omega
  have hn : (0 : ℝ) < n := by exact_mod_cast hn0
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  set b := √((k : ℝ) / n * wk c₀ d₀ κ / Cmx c₀ d₀ θ h) with hbdef
  set b' := √(((k + 1 : ℕ) : ℝ) / n * wk c₀ d₀ κ / Cmx c₀ d₀ θ h) with hb'def
  have hb : 0 < b := Real.sqrt_pos.2 (by positivity)
  have hb' : 0 < b' := Real.sqrt_pos.2 (by positivity)
  have hb2 : b ^ 2 = (k : ℝ) / n * wk c₀ d₀ κ / Cmx c₀ d₀ θ h := Real.sq_sqrt (by positivity)
  set κ₀ := b ^ 2 * m₀ / (2 * Dr) with hκ₀
  have hκ₀0 : 0 < κ₀ := by positivity
  -- the smallness conditions
  have hL : Tendsto (fun X : ℝ => (Real.log X)⁻¹) atTop (𝓝 0) :=
    Real.tendsto_log_atTop.inv_tendsto_atTop
  have E1 : ∀ᶠ X : ℝ in atTop, μ / (τa * κ₀) * (Real.log X)⁻¹ ≤ h / 2 := by
    have := hL.const_mul (μ / (τa * κ₀))
    rw [mul_zero] at this
    exact this.eventually_le_const (by positivity)
  have E3 : ∀ᶠ X : ℝ in atTop, 2 * ll / κ₀ * (Real.log X)⁻¹ ≤ h := by
    have := hL.const_mul (2 * ll / κ₀)
    rw [mul_zero] at this
    exact this.eventually_le_const (by positivity)
  set gap := lh - μ / (2 * (2 * τa - h / 2)) with hgap
  have hgap0 : 0 < gap := by
    rw [hgap, hlh]; unfold lamHi; rw [← hτa]
    have k1 : 0 < 2 * τa - h := by linarith
    have k2 : 2 * τa - h < 2 * τa - h / 2 := by linarith
    have : μ / (2 * (2 * τa - h / 2)) < μ / (2 * (2 * τa - h)) :=
      div_lt_div_of_pos_left hμ (by positivity) (by linarith)
    linarith
  have E2 : ∀ᶠ X : ℝ in atTop, Real.log X / X ≤ gap := by
    have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simp only [pow_one, one_mul, add_zero] at this
    exact this.eventually_le_const hgap0
  filter_upwards [HA, HB, E1, E2, E3, eventually_gt_atTop 1, eventually_ge_atTop (1 / m₀)]
    with X hA hB e1 e2 e3 hX1 hXm
  have hX0 : 0 < X := by linarith
  have hlog : 0 < Real.log X := Real.log_pos hX1
  have hXm' : 1 ≤ m₀ * X := by rwa [div_le_iff₀' hm₀] at hXm
  have e2' : 1 ≤ gap * (X / Real.log X) := by
    have k := mul_le_mul_of_nonneg_right e2 (by positivity : 0 ≤ X / Real.log X)
    have k' : Real.log X / X * (X / Real.log X) = 1 := by field_simp
    linarith
  -- the facts on a target of the box
  have hfacts : ∀ t ∈ boxT c₀ d₀ θ h n k κ X,
      τa ≤ ((param c₀ d₀ u₀ ((t.1 : ℤ), t.2)).2.1 : ℝ) / (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)).1 ∧
      ((param c₀ d₀ u₀ ((t.1 : ℤ), t.2)).2.1 : ℝ) / (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)).1 ≤ τb ∧
      κ₀ * X ≤ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)).1 := by
    intro t ht
    have hR : 0 < √X := Real.sqrt_pos.2 hX0
    unfold boxT at ht
    obtain ⟨⟨hbq, -, hJ⟩, -, hgcd⟩ :=
      (mem_targetsJ Set.Ico_subset_Icc_self (mul_pos hb hR) (mul_pos hb' hR)).1 ht
    have hq1 : 1 ≤ t.1 := by
      have : (0 : ℝ) < t.1 := lt_of_lt_of_le (mul_pos hb hR) hbq
      exact_mod_cast this
    have hcop : IsCoprime (t.1 : ℤ) t.2 := coprime_iff_gcd.2 hgcd
    have hθt : (t.2 : ℝ) / t.1 ∈ Theta (c₀ : ℝ) d₀ := hmemΘ _ ⟨hJ.1, hJ.2.le⟩
    obtain ⟨-, hD, hDC⟩ := (mem_Theta_iff hq1 t.2).1 hθt
    have hC : 0 < Cof c₀ d₀ (t.1 : ℤ) t.2 := hD.trans hDC
    have hq : (0 : ℤ) < t.1 := by exact_mod_cast hq1
    have htau := tau_param (u₀ := u₀) hq hC
    have hcast : (((t.1 : ℤ) : ℝ)) = (t.1 : ℝ) := Int.cast_natCast _
    rw [hcast] at htau
    rw [htau]
    refine ⟨tauOf_le hΔpos hθΘ hθt hJ.1, tauOf_le hΔpos hθt hθhΘ hJ.2.le, ?_⟩
    have hcge := c_param_ge (u₀ := u₀) hΔ hq hcop hC
    rw [hcast] at hcge
    have hθI : (t.2 : ℝ) / t.1 ∈ Icc (sInf (Theta (c₀ : ℝ) d₀)) (sSup (Theta (c₀ : ℝ) d₀)) := by
      rw [hΘ] at hθt; exact ⟨hθt.1.le, hθt.2.le⟩
    have hCm0 := hg₀ _ hθI
    have hq2 : b ^ 2 * X ≤ (t.1 : ℝ) ^ 2 := by
      have : (b * √X) ^ 2 ≤ (t.1 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hbq 2
      rwa [mul_pow, Real.sq_sqrt hX0.le] at this
    refine le_trans ?_ hcge
    rw [hκ₀, ← hDr]
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
    calc b ^ 2 * m₀ * X = b ^ 2 * X * m₀ := by ring
      _ ≤ (t.1 : ℝ) ^ 2 * C0 (c₀ : ℝ) d₀ ((t.2 : ℝ) / t.1) :=
        mul_le_mul hq2 hCm0 hm₀.le (by positivity)
  -- (A) `K₁`-isolated at `λ₊` implies `D`-isolated
  have hAimp : ∀ t ∈ boxT c₀ d₀ θ h n k κ X,
      degK 1 S X ⌊lh * X / Real.log X⌋₊ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0 →
      degD 1 S X (μ * X / Real.log X) (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0 := by
    intro t ht hK
    obtain ⟨f1, -, f3⟩ := hfacts t ht
    rw [degD_eq_zero_iff]
    rintro ⟨y, hy⟩
    rw [degK_eq_zero_iff] at hK
    apply hK
    refine ⟨y, hy.1, hy.2.1, hy.2.2.1, ?_⟩
    obtain ⟨hx1, hx2⟩ := mem_departures_facts hy.1
    obtain ⟨hy1, hy2⟩ := mem_departures_facts hy.2.1
    have hc : (0 : ℝ) < (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)).1 := by exact_mod_cast hx1
    have hη : μ * X / Real.log X / (τa * (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)).1) ≤ h / 2 := by
      have k1 : μ * X / Real.log X / (τa * (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)).1) ≤
          μ * X / Real.log X / (τa * (κ₀ * X)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left f3 hτa0.le)
      have k2 : μ * X / Real.log X / (τa * (κ₀ * X)) = μ / (τa * κ₀) * (Real.log X)⁻¹ := by
        field_simp
      linarith
    have hK1 := K1_le_of_Dist_le hx1 hy1 hx2 hy2 hy.2.2.2 hτa0 f1 hη (by linarith)
    have hfl := Nat.sub_one_lt_floor (lh * X / Real.log X)
    have k3 : μ * X / Real.log X / (2 * (2 * τa - h / 2)) =
        (μ / (2 * (2 * τa - h / 2))) * (X / Real.log X) := by
      field_simp
    have k4 : lh * X / Real.log X = lh * (X / Real.log X) := by ring
    rw [k3] at hK1
    rw [k4] at hfl ⊢
    have : (μ / (2 * (2 * τa - h / 2))) * (X / Real.log X) =
        lh * (X / Real.log X) - gap * (X / Real.log X) := by rw [hgap]; ring
    linarith
  -- (B) `D`-isolated implies `K₁`-isolated at `λ₋`
  have hBimp : ∀ t ∈ boxT c₀ d₀ θ h n k κ X,
      degD 1 S X (μ * X / Real.log X) (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0 →
      degK 1 S X ⌊ll * X / Real.log X⌋₊ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0 := by
    intro t ht hD
    obtain ⟨-, f2, f3⟩ := hfacts t ht
    rw [degK_eq_zero_iff]
    rintro ⟨y, hy⟩
    rw [degD_eq_zero_iff] at hD
    apply hD
    refine ⟨y, hy.1, hy.2.1, hy.2.2.1, ?_⟩
    obtain ⟨hx1, hx2⟩ := mem_departures_facts hy.1
    obtain ⟨hy1, hy2⟩ := mem_departures_facts hy.2.1
    have hc : (0 : ℝ) < (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)).1 := by exact_mod_cast hx1
    have hKle : K1 (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) y ≤ ll * X / Real.log X :=
      hy.2.2.2.trans (Nat.floor_le (by positivity))
    have hη : 2 * (ll * X / Real.log X) / (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)).1 ≤ h := by
      have k1 : 2 * (ll * X / Real.log X) / (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)).1 ≤
          2 * (ll * X / Real.log X) / (κ₀ * X) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) f3
      have k2 : 2 * (ll * X / Real.log X) / (κ₀ * X) = 2 * ll / κ₀ * (Real.log X)⁻¹ := by
        field_simp
      linarith
    have hDist := Dist_le_of_K1_le hx1 hy1 hx2 hy2 hKle f2 hη
    have e : 2 * (ll * X / Real.log X) * (2 * τb + h) = μ * X / Real.log X := by
      rw [← hllμ]; ring
    linarith
  -- the counts
  have hcA : ((boxT c₀ d₀ θ h n k κ X).filter (fun t =>
      degK 1 S X ⌊lh * X / Real.log X⌋₊ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0)).card ≤
      ((boxT c₀ d₀ θ h n k κ X).filter (fun t =>
        degD 1 S X (μ * X / Real.log X) (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0)).card :=
    Finset.card_le_card (fun t ht => by
      rw [Finset.mem_filter] at ht ⊢
      exact ⟨ht.1, hAimp t ht.1 ht.2⟩)
  have hcB : ((boxT c₀ d₀ θ h n k κ X).filter (fun t =>
      ¬ degK 1 S X ⌊ll * X / Real.log X⌋₊ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0)).card ≤
      ((boxT c₀ d₀ θ h n k κ X).filter (fun t =>
        ¬ degD 1 S X (μ * X / Real.log X) (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0)).card :=
    Finset.card_le_card (fun t ht => by
      rw [Finset.mem_filter] at ht ⊢
      exact ⟨ht.1, fun h' => ht.2 (hBimp t ht.1 h')⟩)
  obtain ⟨A1, A2, -, A4⟩ := hA
  obtain ⟨-, -, B3, -⟩ := hB
  refine ⟨A1, ?_, ?_, A4⟩
  · refine A2.trans ?_
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcA) hX0.le
  · have hc := Finset.card_filter_add_card_filter_not (s := boxT c₀ d₀ θ h n k κ X)
      (fun t => degK 1 S X ⌊ll * X / Real.log X⌋₊ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0)
    have e : (((boxT c₀ d₀ θ h n k κ X).filter (fun t =>
        ¬ degK 1 S X ⌊ll * X / Real.log X⌋₊ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0)).card : ℝ) =
        (boxT c₀ d₀ θ h n k κ X).card -
        (((boxT c₀ d₀ θ h n k κ X).filter (fun t =>
          degK 1 S X ⌊ll * X / Real.log X⌋₊ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0)).card : ℝ) := by
      rw [← hc]; push_cast; ring
    have hB' : (((boxT c₀ d₀ θ h n k κ X).filter (fun t =>
        ¬ degK 1 S X ⌊ll * X / Real.log X⌋₊ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0)).card : ℝ) / X
        ≤ (((boxT c₀ d₀ θ h n k κ X).filter (fun t =>
          ¬ degD 1 S X (μ * X / Real.log X) (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0)).card : ℝ) /
          X := div_le_div_of_nonneg_right (by exact_mod_cast hcB) hX0.le
    rw [e, sub_div] at hB'
    rw [abs_le] at A1
    have : boxVol c₀ d₀ θ h n κ *
        (1 - exp (-cMinus c₀ d₀ ll θ h / (((k + 1 : ℕ) : ℝ) / n))) =
        boxVol c₀ d₀ θ h n κ - boxVol c₀ d₀ θ h n κ *
          exp (-cMinus c₀ d₀ ll θ h / (((k + 1 : ℕ) : ℝ) / n)) := by ring
    linarith [A1.1, B3]

/-! ### The thresholds `λ₊`, `λ₋` and the integrands -/

lemma lamHi_zero (c₀ d₀ : ℤ) (μ θ : ℝ) : lamHi c₀ d₀ μ θ 0 = lamD c₀ d₀ μ θ := by
  unfold lamHi lamD; ring_nf

lemma lamLo_zero (c₀ d₀ : ℤ) (μ θ : ℝ) : lamLo c₀ d₀ μ θ 0 = lamD c₀ d₀ μ θ := by
  unfold lamLo lamD; simp only [add_zero]; ring_nf

lemma continuousOn_tauOf_comp (c₀ d₀ : ℤ) {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    {D : Set (ℝ × ℝ)} (hD : ∀ p ∈ D, 0 < C0 (c₀ : ℝ) d₀ (f p)) :
    ContinuousOn (fun p => tauOf (c₀ : ℝ) d₀ (f p)) D := by
  unfold tauOf
  have h1 : Continuous fun p => D0 (c₀ : ℝ) d₀ (f p) := by unfold D0; fun_prop
  have h2 : Continuous fun p => C0 (c₀ : ℝ) d₀ (f p) := by unfold C0; fun_prop
  exact h1.continuousOn.div h2.continuousOn (fun p hp => (hD p hp).ne')

lemma continuousOn_lamHi (c₀ d₀ : ℤ) (μ : ℝ) {D : Set (ℝ × ℝ)}
    (hD : ∀ p ∈ D, 0 < C0 (c₀ : ℝ) d₀ p.1 ∧ p.2 < 2 * tauOf (c₀ : ℝ) d₀ p.1) :
    ContinuousOn (fun p : ℝ × ℝ => lamHi c₀ d₀ μ p.1 p.2) D := by
  unfold lamHi
  have ht := continuousOn_tauOf_comp c₀ d₀ continuous_fst (fun p hp => (hD p hp).1)
  have hden : ContinuousOn (fun p : ℝ × ℝ => 2 * (2 * tauOf (c₀ : ℝ) d₀ p.1 - p.2)) D :=
    continuousOn_const.mul ((continuousOn_const.mul ht).sub continuous_snd.continuousOn)
  refine continuousOn_const.div hden fun p hp => ?_
  have := (hD p hp).2
  have : 0 < 2 * tauOf (c₀ : ℝ) d₀ p.1 - p.2 := by linarith
  exact (mul_pos two_pos this).ne'

lemma continuousOn_lamLo (c₀ d₀ : ℤ) (μ : ℝ) {D : Set (ℝ × ℝ)}
    (hD : ∀ p ∈ D, 0 < C0 (c₀ : ℝ) d₀ (p.1 + p.2) ∧ 0 < 2 * tauOf (c₀ : ℝ) d₀ (p.1 + p.2) + p.2) :
    ContinuousOn (fun p : ℝ × ℝ => lamLo c₀ d₀ μ p.1 p.2) D := by
  unfold lamLo
  have ht := continuousOn_tauOf_comp c₀ d₀ (f := fun p : ℝ × ℝ => p.1 + p.2) (by fun_prop)
    (fun p hp => (hD p hp).1)
  have hden : ContinuousOn (fun p : ℝ × ℝ => 2 * (2 * tauOf (c₀ : ℝ) d₀ (p.1 + p.2) + p.2)) D :=
    continuousOn_const.mul ((continuousOn_const.mul ht).add continuous_snd.continuousOn)
  refine continuousOn_const.div hden fun p hp => ?_
  exact (mul_pos two_pos (hD p hp).2).ne'

lemma continuousOn_PsiP_fun (c₀ d₀ : ℤ) {Λ : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hΛ : ContinuousOn Λ D)
    (hD : ∀ p ∈ D, 0 < Cmx c₀ d₀ p.1 p.2 ∧ 0 < 1 - 2 * p.1 ^ 2 - 4 * p.2)
    (habs : 0 < absD c₀ d₀) :
    ContinuousOn (fun p : ℝ × ℝ => PsiP c₀ d₀ (Λ p) p.1 p.2) D := by
  have hC := continuous_Cmx c₀ d₀
  unfold PsiP cPlus
  apply ContinuousOn.mul
  · exact continuousOn_const.div (continuous_const.mul hC).continuousOn
      (fun p hp => (mul_pos two_pos (hD p hp).1).ne')
  · apply continuous_E2c.comp_continuousOn
    apply ContinuousOn.div
    · exact ((((continuous_const.add continuous_snd).continuousOn.mul hΛ).mul
        continuousOn_const).mul hC.continuousOn)
    · exact (by fun_prop : Continuous fun p : ℝ × ℝ =>
        absD c₀ d₀ * (1 - 2 * p.1 ^ 2 - 4 * p.2)).continuousOn
    · intro p hp; exact (mul_pos habs (hD p hp).2).ne'

lemma continuousOn_PsiM_fun (c₀ d₀ : ℤ) {Λ : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hΛ : ContinuousOn Λ D)
    (hD : ∀ p ∈ D, 0 < Cmx c₀ d₀ p.1 p.2 ∧ 0 < 1 - 2 * p.1 ^ 2 + 4 * p.2)
    (habs : 0 < absD c₀ d₀) :
    ContinuousOn (fun p : ℝ × ℝ => PsiM c₀ d₀ (Λ p) p.1 p.2) D := by
  have hC := continuous_Cmx c₀ d₀
  unfold PsiM cMinus
  apply ContinuousOn.mul
  · exact continuousOn_const.div (continuous_const.mul hC).continuousOn
      (fun p hp => (mul_pos two_pos (hD p hp).1).ne')
  · apply continuousOn_const.sub
    apply continuous_E2c.comp_continuousOn
    apply ContinuousOn.div
    · exact ((((continuous_const.sub continuous_snd).continuousOn.mul hΛ).mul
        continuousOn_const).mul hC.continuousOn)
    · exact (by fun_prop : Continuous fun p : ℝ × ℝ =>
        absD c₀ d₀ * (1 - 2 * p.1 ^ 2 + 4 * p.2)).continuousOn
    · intro p hp; exact (mul_pos habs (hD p hp).2).ne'

/-! ### The mixture over the grid -/

/-- **The mixture for `G^D_μ`**: for every `δ > 0`, eventually `V_D/X ≥ ν_S F_D(μ) - δ` and
`(N_S - V_D)/X ≥ ν_S (1 - F_D(μ)) - δ`. -/
theorem boxD_mixture {S c₀ d₀ u₀ : ℤ} (hS : Squarefree S) (hS0 : 0 < S)
    (h0 : IsDeparture 1 S c₀ d₀ u₀) {μ : ℝ} (hμ : 0 < μ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X in atTop,
      nuS 1 c₀ d₀ * FD c₀ d₀ μ - δ ≤ (VDcount 1 S X (μ * X / Real.log X) : ℝ) / X ∧
      nuS 1 c₀ d₀ * (1 - FD c₀ d₀ μ) - δ ≤
        (((departures 1 S X).card : ℝ) - VDcount 1 S X (μ * X / Real.log X)) / X := by
  have hσ : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := Or.inl rfl
  have htr : (c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2 = 1 * S * u₀ ^ 2 := by exact_mod_cast h0.trace
  have hu : (0 : ℝ) < u₀ := by exact_mod_cast h0.pos_u
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS0
  have hΔpos : 0 < (c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2 := by rw [htr]; positivity
  have hd' : (0 : ℝ) < d₀ := by exact_mod_cast h0.pos_d
  have hdc' : (d₀ : ℝ) < c₀ := by exact_mod_cast h0.lt_c
  have hΔ := h0.delta_ne_zero hσ hS0
  have hΔ' : (c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2 ≠ 0 := by exact_mod_cast hΔ
  have hD : 0 < absD c₀ d₀ := by unfold absD; exact abs_pos.2 (by exact_mod_cast hΔ)
  have hW := Wstar_pos hσ hS0 h0
  obtain ⟨hΘ, h1, h2, -, -⟩ := Theta_eq_Ioo hd' hdc' hΔ'
  obtain ⟨m₀, hm₀, hg₀⟩ := Theta_C0_lower hd' hdc' hΔ'
  set θ₁ := sInf (Theta (c₀ : ℝ) d₀) with hθ₁
  set θ₂ := sSup (Theta (c₀ : ℝ) d₀) with hθ₂
  set W := Wstar c₀ d₀ with hWdef
  -- the ends of `Θ`
  set r := min ((θ₂ - θ₁) / 4) (δ * m₀ / (4 * (W + 1))) with hr
  have hr0 : 0 < r := lt_min (by linarith) (by positivity)
  have hr1 : r ≤ (θ₂ - θ₁) / 4 := min_le_left _ _
  have hr2 : r ≤ δ * m₀ / (4 * (W + 1)) := min_le_right _ _
  set α := θ₁ + r with hα
  set β := θ₂ - r with hβ
  have hαβ : α < β := by linarith
  have hmemΘ : ∀ θ ∈ Icc α β, θ ∈ Theta (c₀ : ℝ) d₀ := fun θ hθ => by
    rw [hΘ]; exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hαΘ := hmemΘ α ⟨le_rfl, hαβ.le⟩
  have hβΘ := hmemΘ β ⟨hαβ.le, le_rfl⟩
  have hCm₀ : ∀ θ ∈ Icc α β, m₀ ≤ C0 (c₀ : ℝ) d₀ θ := fun θ hθ =>
    hg₀ θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hWr : W * r / m₀ ≤ δ / 4 := by
    have k1 : W * r / m₀ ≤ W * (δ * m₀ / (4 * (W + 1))) / m₀ := by gcongr
    have k2 : W * (δ * m₀ / (4 * (W + 1))) / m₀ = δ / 4 * (W / (W + 1)) := by
      field_simp
    have k3 : W / (W + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have k4 : δ / 4 * (W / (W + 1)) ≤ δ / 4 * 1 := mul_le_mul_of_nonneg_left k3 (by positivity)
    linarith
  -- `1 - 2θ²` on `[α, β]`
  set g₀ := min (1 - 2 * α ^ 2) (1 - 2 * β ^ 2) with hg₀def
  have hg₀0 : 0 < g₀ := lt_min (by linarith [hαΘ.1]) (by linarith [hβΘ.1])
  have hgθ : ∀ θ ∈ Icc α β, g₀ ≤ 1 - 2 * θ ^ 2 := by
    intro θ hθ
    rcases le_total 0 θ with h | h
    · have : θ ^ 2 ≤ β ^ 2 := by nlinarith [hθ.2]
      exact (min_le_right _ _).trans (by linarith)
    · have : θ ^ 2 ≤ α ^ 2 := by nlinarith [hθ.1]
      exact (min_le_left _ _).trans (by linarith)
  have hτα := tauOf_pos hαΘ
  have hτθ : ∀ θ ∈ Icc α β, tauOf (c₀ : ℝ) d₀ α ≤ tauOf (c₀ : ℝ) d₀ θ := fun θ hθ =>
    tauOf_le hΔpos hαΘ (hmemΘ θ hθ) hθ.1
  set s0 := min (min (g₀ / 8) (1 / 2)) (min (tauOf (c₀ : ℝ) d₀ α / 2) (r / 2)) with hs0
  have hs00 : 0 < s0 :=
    lt_min (lt_min (by linarith) (by norm_num)) (lt_min (by linarith) (by linarith))
  have hs0g : s0 ≤ g₀ / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hs01 : s0 ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hs0τ : s0 ≤ tauOf (c₀ : ℝ) d₀ α / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hs0r : s0 ≤ r / 2 := (min_le_right _ _).trans (min_le_right _ _)
  -- the thresholds `λ₊`, `λ₋` on the domain of the Riemann sums
  have hdomL : ∀ p ∈ Icc α β ×ˢ Icc (0 : ℝ) s0,
      (0 < C0 (c₀ : ℝ) d₀ p.1 ∧ p.2 < 2 * tauOf (c₀ : ℝ) d₀ p.1) ∧
      (0 < C0 (c₀ : ℝ) d₀ (p.1 + p.2) ∧ 0 < 2 * tauOf (c₀ : ℝ) d₀ (p.1 + p.2) + p.2) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Set.mem_prod.1 hp
    have hq : p.1 + p.2 ∈ Theta (c₀ : ℝ) d₀ := by
      rw [hΘ]; exact ⟨by linarith [hp1.1, hp2.1], by linarith [hp1.2, hp2.2]⟩
    refine ⟨⟨lt_of_lt_of_le hm₀ (hCm₀ p.1 hp1), ?_⟩, ⟨?_, ?_⟩⟩
    · have := hτθ p.1 hp1
      linarith [hp2.2]
    · obtain ⟨-, a, b⟩ := hq; linarith
    · have := tauOf_pos hq
      linarith [hp2.1]
  have hL : 0 ≤ 4 * ((c₀ : ℝ) + d₀) := by linarith
  have hdom : ∀ p ∈ Icc α β ×ˢ Icc (0 : ℝ) s0,
      m₀ ≤ Cmx c₀ d₀ p.1 p.2 ∧ g₀ / 2 ≤ 1 - 2 * p.1 ^ 2 - 4 * p.2 ∧ 0 ≤ p.2 := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Set.mem_prod.1 hp
    refine ⟨?_, ?_, hp2.1⟩
    · unfold Cmx
      have := hCm₀ p.1 hp1
      have : 0 ≤ 4 * ((c₀ : ℝ) + d₀) * p.2 := mul_nonneg hL hp2.1
      linarith
    · have := hgθ p.1 hp1
      linarith [hp2.2]
  -- the strips: Riemann sums
  have hRp := riemann_param hαβ hs00 (f := fun θ s => PsiP c₀ d₀ (lamHi c₀ d₀ μ θ s) θ s)
    (continuousOn_PsiP_fun c₀ d₀ (continuousOn_lamHi c₀ d₀ μ (fun p hp => (hdomL p hp).1))
      (fun p hp => ⟨lt_of_lt_of_le hm₀ (hdom p hp).1,
      lt_of_lt_of_le (by linarith) (hdom p hp).2.1⟩) hD) (η := δ / 4) (by positivity)
  have hRm := riemann_param hαβ hs00 (f := fun θ s => PsiM c₀ d₀ (lamLo c₀ d₀ μ θ s) θ s)
    (continuousOn_PsiM_fun c₀ d₀ (continuousOn_lamLo c₀ d₀ μ (fun p hp => (hdomL p hp).2))
      (fun p hp => ⟨lt_of_lt_of_le hm₀ (hdom p hp).1,
      by have := (hdom p hp).2; linarith⟩) hD) (η := δ / 4) (by positivity)
  have hhs : Tendsto (fun m : ℕ => (β - α) / m) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  obtain ⟨m, hm1, hm2, hm3, hm4⟩ := (hRp.and (hRm.and (((tendsto_order.1 hhs).2 s0 hs00).and
    (eventually_ge_atTop 1)))).exists
  set h := (β - α) / m with hh
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm4
  have hh0 : 0 < h := div_pos (by linarith) hmr
  have hmh : (m : ℝ) * h = β - α := by rw [hh]; field_simp
  have hhs0 : h < s0 := hm3
  -- the slices
  have hnC : Tendsto (fun n : ℕ => (β - α) * W / m₀ / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  obtain ⟨n, hn1, hn2⟩ := (((tendsto_order.1 hnC).2 (δ / 8) (by positivity)).and
    (eventually_ge_atTop 1)).exists
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn2
  -- the cells
  have hstrip : ∀ i ∈ Finset.range m, α ≤ α + i * h ∧ α + i * h + h ≤ β ∧
      α + i * h ∈ Icc α β := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hi' : ((i + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hi
    push_cast at hi'
    have k1 : 0 ≤ (i : ℝ) * h := by positivity
    have k2 := mul_le_mul_of_nonneg_right hi' hh0.le
    rw [add_mul, one_mul, hmh] at k2
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hcell : ∀ i ∈ Finset.range m, m₀ ≤ Cmx c₀ d₀ (α + i * h) h ∧
      4 * h < 1 - 2 * (α + i * h) ^ 2 ∧ h < tauOf (c₀ : ℝ) d₀ (α + i * h) ∧
      0 < lamHi c₀ d₀ μ (α + i * h) h ∧ 0 < lamLo c₀ d₀ μ (α + i * h) h := by
    intro i hi
    obtain ⟨-, -, hθ⟩ := hstrip i hi
    have := hdom (α + i * h, h) (Set.mk_mem_prod hθ ⟨hh0.le, hhs0.le⟩)
    have hL2 := hdomL (α + i * h, h) (Set.mk_mem_prod hθ ⟨hh0.le, hhs0.le⟩)
    refine ⟨this.1, ?_, ?_, ?_, ?_⟩
    · have := hgθ _ hθ
      linarith
    · have := hτθ _ hθ
      linarith
    · unfold lamHi
      have : 0 < 2 * tauOf (c₀ : ℝ) d₀ (α + i * h) - h := by linarith [hL2.1.2]
      positivity
    · unfold lamLo
      have := hL2.2.2
      positivity
  -- the boxes
  set B := Finset.range m ×ˢ (admClasses c₀ d₀ ×ˢ Finset.Ico 1 n) with hB
  set δ' := δ / (8 * ((B.card : ℝ) + 1)) with hδ'
  have hδ'0 : 0 < δ' := by positivity
  have hBδ : (B.card : ℝ) * δ' ≤ δ / 8 := by
    have hB0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
    have e : (B.card : ℝ) * δ' = δ / 8 * (B.card / (B.card + 1)) := by
      rw [hδ']; field_simp
    rw [e]
    have : (B.card : ℝ) / (B.card + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ δ / 8)
    linarith
  have hmemB : ∀ j ∈ B, j.1 ∈ Finset.range m ∧
      (j.2.1 ∈ primClasses (modulus c₀ d₀) ∧ 0 < wk c₀ d₀ j.2.1) ∧ 1 ≤ j.2.2 ∧ j.2.2 < n := by
    intro j hj
    rw [hB, Finset.mem_product, Finset.mem_product] at hj
    obtain ⟨hi, hκ, hk⟩ := hj
    unfold admClasses at hκ
    rw [Finset.mem_filter] at hκ
    rw [Finset.mem_Ico] at hk
    exact ⟨hi, hκ, hk⟩
  have hall := (Filter.eventually_all_finset B).2 (fun j hj => by
    obtain ⟨hi, ⟨hκ, hw⟩, hk1, hkn⟩ := hmemB j hj
    obtain ⟨hθα, hθβ, -⟩ := hstrip j.1 hi
    exact boxD_law hS hS0 h0 (α := α) (β := β) (by linarith) (by linarith) hh0
      (by linarith) hθα hθβ (hcell j.1 hi).2.1 (hcell j.1 hi).2.2.1 hκ hw hk1 hkn hμ hδ'0)
  filter_upwards [hall, eventually_gt_atTop 0, eventually_ge_atTop (1 / m₀)] with X hX hX0 hXm
  have hXm' : 1 ≤ m₀ * X := by rwa [div_le_iff₀' hm₀] at hXm
  -- the counts
  have hsub : ∀ j ∈ B, boxT c₀ d₀ (α + j.1 * h) h n j.2.2 j.2.1 X ⊆ paramSet c₀ d₀ X :=
    fun j hj => (hX j hj).2.2.2
  have hdisj : ∀ j ∈ B, ∀ j' ∈ B, ∀ t, t ∈ boxT c₀ d₀ (α + j.1 * h) h n j.2.2 j.2.1 X →
      t ∈ boxT c₀ d₀ (α + j'.1 * h) h n j'.2.2 j'.2.1 X → j = j' := by
    intro j hj j' hj' t ht ht'
    obtain ⟨hi, ⟨hκ, hw⟩, hk1, -⟩ := hmemB j hj
    obtain ⟨hi', ⟨hκ', hw'⟩, hk1', -⟩ := hmemB j' hj'
    obtain ⟨e1, e2, e3⟩ := boxT_disjoint hh0 hX0 hκ hκ' hw hw' hk1 hk1' (by omega)
      (lt_of_lt_of_le hm₀ (hcell _ hi).1) (lt_of_lt_of_le hm₀ (hcell _ hi').1) ht ht'
    exact Prod.ext e1 (Prod.ext e2 e3)
  have hIso := sum_card_filter_le hsub hdisj
    (fun t => degD 1 S X (μ * X / Real.log X) (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0)
  have hVp := sum_card_filter_le hsub hdisj
    (fun t => ¬ degD 1 S X (μ * X / Real.log X) (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0)
  have hVeq : (VDcount 1 S X (μ * X / Real.log X) : ℝ) = ((paramSet c₀ d₀ X).filter (fun t =>
      ¬ degD 1 S X (μ * X / Real.log X) (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0)).card := by
    rw [VDcount_eq_paramSet hσ hS hS0 h0 hm₀ hg₀ hXm']
  have hNeq : ((departures 1 S X).card : ℝ) = ((paramSet c₀ d₀ X).filter (fun t =>
      degD 1 S X (μ * X / Real.log X) (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0)).card +
      ((paramSet c₀ d₀ X).filter (fun t =>
      ¬ degD 1 S X (μ * X / Real.log X) (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0)).card := by
    rw [card_departures_eq_paramSet hσ hS hS0 h0 hm₀ hg₀ hXm',
      ← Finset.card_filter_add_card_filter_not (s := paramSet c₀ d₀ X) (fun t =>
        degD 1 S X (μ * X / Real.log X) (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0)]
    push_cast; ring
  set K := μ * X / Real.log X with hK
  -- each box
  have hboxV : ∀ j ∈ B, boxVol c₀ d₀ (α + j.1 * h) h n j.2.1 *
      (1 - exp (-cMinus c₀ d₀ (lamLo c₀ d₀ μ (α + j.1 * h) h) (α + j.1 * h) h / (((j.2.2 + 1 : ℕ) : ℝ) / n))) - 2 * δ' ≤
      (((boxT c₀ d₀ (α + j.1 * h) h n j.2.2 j.2.1 X).filter (fun t =>
        ¬ degD 1 S X K (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0)).card : ℝ) / X := by
    intro j hj
    exact (hX j hj).2.2.1
  -- summing the boxes
  have hI1 : ∑ j ∈ B, (boxVol c₀ d₀ (α + j.1 * h) h n j.2.1 *
      exp (-cPlus c₀ d₀ (lamHi c₀ d₀ μ (α + j.1 * h) h) (α + j.1 * h) h / ((j.2.2 : ℝ) / n)) - δ') ≤
      (((paramSet c₀ d₀ X).filter (fun t =>
        degD 1 S X K (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0)).card : ℝ) / X := by
    refine (Finset.sum_le_sum (fun j hj => (hX j hj).2.1)).trans ?_
    rw [← Finset.sum_div, ← Nat.cast_sum]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hIso) hX0.le
  have hV1 : ∑ j ∈ B, (boxVol c₀ d₀ (α + j.1 * h) h n j.2.1 *
      (1 - exp (-cMinus c₀ d₀ (lamLo c₀ d₀ μ (α + j.1 * h) h) (α + j.1 * h) h / (((j.2.2 + 1 : ℕ) : ℝ) / n))) - 2 * δ') ≤
      (((paramSet c₀ d₀ X).filter (fun t =>
        ¬ degD 1 S X K (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0)).card : ℝ) / X := by
    refine (Finset.sum_le_sum hboxV).trans ?_
    rw [← Finset.sum_div, ← Nat.cast_sum]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hVp) hX0.le
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hI1 hV1
  have hsumP : ∑ j ∈ B, boxVol c₀ d₀ (α + j.1 * h) h n j.2.1 *
      exp (-cPlus c₀ d₀ (lamHi c₀ d₀ μ (α + j.1 * h) h) (α + j.1 * h) h / ((j.2.2 : ℝ) / n)) =
      ∑ i ∈ Finset.range m, ∑ κ ∈ admClasses c₀ d₀, ∑ k ∈ Finset.Ico 1 n,
        boxVol c₀ d₀ (α + i * h) h n κ * exp (-cPlus c₀ d₀ (lamHi c₀ d₀ μ (α + i * h) h) (α + i * h) h / ((k : ℝ) / n)) := by
    rw [hB, Finset.sum_product]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_product]
  have hsumM : ∑ j ∈ B, boxVol c₀ d₀ (α + j.1 * h) h n j.2.1 *
      (1 - exp (-cMinus c₀ d₀ (lamLo c₀ d₀ μ (α + j.1 * h) h) (α + j.1 * h) h / (((j.2.2 + 1 : ℕ) : ℝ) / n))) =
      ∑ i ∈ Finset.range m, ∑ κ ∈ admClasses c₀ d₀, ∑ k ∈ Finset.Ico 1 n,
        boxVol c₀ d₀ (α + i * h) h n κ *
          (1 - exp (-cMinus c₀ d₀ (lamLo c₀ d₀ μ (α + i * h) h) (α + i * h) h / (((k + 1 : ℕ) : ℝ) / n))) := by
    rw [hB, Finset.sum_product]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_product]
  -- the strips
  have hstripP : ∀ i ∈ Finset.range m, h * PsiP c₀ d₀ (lamHi c₀ d₀ μ (α + i * h) h) (α + i * h) h - h * W / (m₀ * n) ≤
      ∑ κ ∈ admClasses c₀ d₀, ∑ k ∈ Finset.Ico 1 n,
        boxVol c₀ d₀ (α + i * h) h n κ * exp (-cPlus c₀ d₀ (lamHi c₀ d₀ μ (α + i * h) h) (α + i * h) h / ((k : ℝ) / n)) := by
    intro i hi
    have hC := (hcell i hi).1
    have hCp : 0 < Cmx c₀ d₀ (α + i * h) h := lt_of_lt_of_le hm₀ hC
    have hcP : 0 ≤ cPlus c₀ d₀ (lamHi c₀ d₀ μ (α + i * h) h) (α + i * h) h := by
      unfold cPlus
      have : 0 < 1 - 2 * (α + i * h) ^ 2 - 4 * h := by linarith [(hcell i hi).2.1]
      have := (hcell i hi).2.2.2.1
      positivity
    have := strip_lower_plus hcP hh0.le hCp hW.le hn2
    have k1 := mul_le_mul_of_nonneg_right hC hnr.le
    have k2 := mul_pos hCp hnr
    have hle : h * W / (2 * Cmx c₀ d₀ (α + i * h) h * n) ≤ h * W / (m₀ * n) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    unfold PsiP
    linarith
  have hstripM : ∀ i ∈ Finset.range m, h * PsiM c₀ d₀ (lamLo c₀ d₀ μ (α + i * h) h) (α + i * h) h - h * W / (m₀ * n) ≤
      ∑ κ ∈ admClasses c₀ d₀, ∑ k ∈ Finset.Ico 1 n,
        boxVol c₀ d₀ (α + i * h) h n κ *
          (1 - exp (-cMinus c₀ d₀ (lamLo c₀ d₀ μ (α + i * h) h) (α + i * h) h / (((k + 1 : ℕ) : ℝ) / n))) := by
    intro i hi
    have hC := (hcell i hi).1
    have hCp : 0 < Cmx c₀ d₀ (α + i * h) h := lt_of_lt_of_le hm₀ hC
    have hcM : 0 ≤ cMinus c₀ d₀ (lamLo c₀ d₀ μ (α + i * h) h) (α + i * h) h := by
      unfold cMinus
      have : 0 < 1 - 2 * (α + i * h) ^ 2 + 4 * h := by linarith [(hcell i hi).2.1]
      have : 0 ≤ 1 - h := by linarith
      have := (hcell i hi).2.2.2.2
      positivity
    have := strip_lower_minus hcM hh0.le hCp hW.le hn2
    have k1 := mul_le_mul_of_nonneg_right hC hnr.le
    have hle : h * W / (Cmx c₀ d₀ (α + i * h) h * n) ≤ h * W / (m₀ * n) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) k1
    unfold PsiM
    linarith
  have hsP := Finset.sum_le_sum hstripP
  have hsM := Finset.sum_le_sum hstripM
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsP hsM
  have hmW : (m : ℝ) * (h * W / (m₀ * n)) = (β - α) * W / m₀ / n := by
    rw [← hmh]; field_simp
  -- Riemann
  rw [abs_le] at hm1 hm2
  have hintP : ∫ θ in α..β, PsiP c₀ d₀ (lamHi c₀ d₀ μ θ 0) θ 0 =
      W / 2 * ∫ θ in α..β, E2c (betaOf c₀ d₀ (lamD c₀ d₀ μ θ) W θ) / C0 c₀ d₀ θ := by
    simp_rw [lamHi_zero, PsiP_zero]; rw [intervalIntegral.integral_const_mul]
  have hintM : ∫ θ in α..β, PsiM c₀ d₀ (lamLo c₀ d₀ μ θ 0) θ 0 =
      W / 2 * ∫ θ in α..β, (1 - E2c (betaOf c₀ d₀ (lamD c₀ d₀ μ θ) W θ)) / C0 c₀ d₀ θ := by
    simp_rw [lamLo_zero, PsiM_zero]; rw [intervalIntegral.integral_const_mul]
  -- the ends
  have hbm := measurable_betaOf_lamD c₀ d₀ μ W
  have hendP := integral_Theta_le_inner hd' hdc' hΔ'
    (φ := fun θ => E2c (betaOf c₀ d₀ (lamD c₀ d₀ μ θ) W θ)) (continuous_E2c.measurable.comp hbm)
    (fun θ => E2c_nonneg _) (fun θ => E2c_le_one _) hm₀ hg₀ (α := α) (β := β)
    (by linarith) hαβ.le (by linarith)
  have hendM := integral_Theta_le_inner hd' hdc' hΔ'
    (φ := fun θ => 1 - E2c (betaOf c₀ d₀ (lamD c₀ d₀ μ θ) W θ))
    (measurable_const.sub (continuous_E2c.measurable.comp hbm))
    (fun θ => by linarith [E2c_le_one (betaOf c₀ d₀ (lamD c₀ d₀ μ θ) W θ)])
    (fun θ => by linarith [E2c_nonneg (betaOf c₀ d₀ (lamD c₀ d₀ μ θ) W θ)]) hm₀ hg₀ (α := α) (β := β)
    (by linarith) hαβ.le (by linarith)
  beta_reduce at hendP hendM
  have hW2 : 0 ≤ W / 2 := by positivity
  have hendP' := mul_le_mul_of_nonneg_left hendP hW2
  have hendM' := mul_le_mul_of_nonneg_left hendM hW2
  have hends : W / 2 * ((α - θ₁ + (θ₂ - β)) / m₀) = W * r / m₀ := by
    rw [hα, hβ]; ring
  rw [mul_add, hends] at hendP' hendM'
  have hνP := nu_mul_one_sub_FD hS0 h0 hμ.le
  have hνM := nu_mul_FD hS0 h0 hμ.le
  rw [← hWdef] at hνP hνM
  rw [← hνP] at hendP'
  rw [← hνM] at hendM'
  rw [hsumP] at hI1
  rw [hsumM] at hV1
  rw [hintP] at hm1
  rw [hintM] at hm2
  have hBδ2 : (B.card : ℝ) * (2 * δ') ≤ δ / 4 := by linarith
  constructor
  · rw [hVeq]
    linarith [hm2.1]
  · rw [hNeq, hVeq, add_sub_cancel_right]
    linarith [hm1.1]



/-! ### The degree law of `G^D_μ` (Corollary 5.1) -/

/-- **The degree law of `G^D_μ`**: `V_D(μX/log X)/N_S(X) → F_D(μ)` for every `μ > 0`. -/
theorem degreeLawVD {S c₀ d₀ u₀ : ℤ} (hS : Squarefree S) (hS0 : 0 < S)
    (h0 : IsDeparture 1 S c₀ d₀ u₀) {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun X : ℝ => (VDcount 1 S X (μ * X / Real.log X) : ℝ) / (departures 1 S X).card)
      atTop (𝓝 (FD c₀ d₀ μ)) := by
  have hσ : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := Or.inl rfl
  have hν := nuS_pos hσ hS0 h0
  have hN := tendsto_departures_nu hσ hS hS0 h0
  have hVX : Tendsto (fun X : ℝ => (VDcount 1 S X (μ * X / Real.log X) : ℝ) / X) atTop
      (𝓝 (nuS 1 c₀ d₀ * FD c₀ d₀ μ)) := by
    rw [tendsto_order]
    constructor
    · intro a ha
      filter_upwards [boxD_mixture hS hS0 h0 hμ (δ := (nuS 1 c₀ d₀ * FD c₀ d₀ μ - a) / 2)
        (by linarith)] with X hX
      linarith [hX.1]
    · intro b hb
      have hδ : 0 < (b - nuS 1 c₀ d₀ * FD c₀ d₀ μ) / 3 := by linarith
      filter_upwards [boxD_mixture hS hS0 h0 hμ hδ,
        (tendsto_order.1 hN).2 (nuS 1 c₀ d₀ + (b - nuS 1 c₀ d₀ * FD c₀ d₀ μ) / 3) (by linarith)]
        with X hX hNX
      have h2 := hX.2
      have h3 : (((departures 1 S X).card : ℝ) - VDcount 1 S X (μ * X / Real.log X)) / X =
          ((departures 1 S X).card : ℝ) / X - (VDcount 1 S X (μ * X / Real.log X) : ℝ) / X :=
        sub_div _ _ _
      have h4 := mul_one_sub (nuS 1 c₀ d₀) (FD c₀ d₀ μ)
      linarith
  have h := hVX.div hN hν.ne'
  rw [mul_div_cancel_left₀ _ hν.ne'] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with X hX
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ hX.ne']

/-- **Corollary 5.1 (the factor `√2`), degree part**: for `σ = +` and `μ > 0`,
`V_D(μX/log X)/N_S(X) → H_S(μ/√2)`. -/
theorem tendsto_VD_HS {S c₀ d₀ u₀ : ℤ} (hS : Squarefree S) (hS0 : 0 < S)
    (h0 : IsDeparture 1 S c₀ d₀ u₀) {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun X : ℝ => (VDcount 1 S X (μ * X / Real.log X) : ℝ) / (departures 1 S X).card)
      atTop (𝓝 (HS c₀ d₀ (μ / √2))) := by
  have hν := nuS_pos (Or.inl rfl) hS0 h0
  rw [← FD_eq_HS c₀ d₀ hμ.le hν.le]
  exact degreeLawVD hS hS0 h0 hμ

end ConicFarey
