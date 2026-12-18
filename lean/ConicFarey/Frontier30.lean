import ConicFarey.CorollarySqrt2

/-!
# Brick Q23: the joint law of the two activity tests (Corollary 5.2, vertex part)

`V_J(K, μ)` counts the departures that are non-isolated both in `G_K` and in `G^D_μ`.  On a grid
box the `D`-test is the `K₁`-test at the threshold `μ/(4τ)` up to the strip error (`boxD_imp`), so
both tests are, up to `o(N_S)` exceptions, the single test "`K₁`-distance to the nearest neighbour
`≤ min(λ, μ/(4τ))`" (`boxJ_law`).  Summing over the grid (`boxJ_mixture`) gives
`V_J(⌊λX/log X⌋, μX/log X)/N_S(X) → F_J(λ, μ)` (`tendsto_VJ`), and in the angle `φ` of §5
(`FJ_eq_phi`), at `μ = √2 λ` the limit is the frontier integral `(r + 3B_r)/2` (`FJ_frontier`).
Hence the symmetric difference of the two sets of active vertices has density
`2(r - I_r) > 0` (`tendsto_symmDiff_frontier`).
-/

open Set Filter Topology Real MeasureTheory

namespace ConicFarey

/-- `V_J(K, μ)`: departures non-isolated both in `G_K` and in `G^D_μ`. -/
noncomputable def VJcount (S : ℤ) (X K μ : ℝ) : ℕ := by
  classical
  exact ((departures 1 S X).filter fun x =>
    (∃ y, (graphK 1 S X K).Adj x y) ∧ ∃ y, (graphD 1 S X μ).Adj x y).card

/-- `V_J` counted on the parameters. -/
lemma VJcount_eq_paramSet {S c₀ d₀ u₀ : ℤ} (hS : Squarefree S)
    (hS0 : 0 < S) (h0 : IsDeparture 1 S c₀ d₀ u₀) {m : ℝ} (hm : 0 < m)
    (hg : ∀ θ ∈ Set.Icc (sInf (Theta c₀ d₀)) (sSup (Theta c₀ d₀)), m ≤ C0 c₀ d₀ θ)
    {X : ℝ} (hX : 1 ≤ m * X) (K μ : ℝ) :
    VJcount S X K μ = ((paramSet c₀ d₀ X).filter
      (fun t => degK 1 S X K (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) ≠ 0 ∧
        degD 1 S X μ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) ≠ 0)).card := by
  classical
  have hb := paramSet_bijOn (Or.inl rfl) hS hS0 h0 hm hg hX
  unfold VJcount
  symm
  apply Finset.card_nbij (fun x : ℕ × ℤ => param c₀ d₀ u₀ ((x.1 : ℤ), x.2))
  · intro t ht
    rw [Finset.mem_coe, Finset.mem_filter] at ht ⊢
    refine ⟨hb.mapsTo ht.1, ?_, ?_⟩
    · by_contra hne
      exact ht.2.1 ((degK_eq_zero_iff _ _ _ _ _).2 hne)
    · by_contra hne
      exact ht.2.2 ((degD_eq_zero_iff _ _ _ _ _).2 hne)
  · exact hb.injOn.mono (fun t ht => (Finset.mem_filter.1 ht).1)
  · intro y hy
    rw [Finset.mem_coe, Finset.mem_filter] at hy
    obtain ⟨t, ht, rfl⟩ := hb.surjOn hy.1
    refine ⟨t, ?_, rfl⟩
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨ht, fun h0' => ((degK_eq_zero_iff _ _ _ _ _).1 h0') hy.2.1,
      fun h0' => ((degD_eq_zero_iff _ _ _ _ _).1 h0') hy.2.2⟩

lemma degK_eq_zero_mono {σ S : ℤ} {X K K' : ℝ} (h : K ≤ K') {x : ℤ × ℤ × ℤ}
    (hx : degK σ S X K' x = 0) : degK σ S X K x = 0 := by
  rw [degK_eq_zero_iff] at hx ⊢
  rintro ⟨y, hy⟩
  exact hx ⟨y, graphK_mono σ S X h hy⟩

/-- **The vertex sandwich on a grid box** (`σ = +`): `K₁`-isolation at `λ₊` implies
`D`-isolation, which implies `K₁`-isolation at `λ₋`. -/
theorem boxD_imp {S c₀ d₀ u₀ : ℤ} (_hS : Squarefree S) (hS0 : 0 < S)
    (h0 : IsDeparture 1 S c₀ d₀ u₀) {α β : ℝ} (hα : sInf (Theta (c₀ : ℝ) d₀) < α)
    (hβ : β < sSup (Theta (c₀ : ℝ) d₀)) {θ h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2)
    (hθα : α ≤ θ) (hθβ : θ + h ≤ β) (_hg : 4 * h < 1 - 2 * θ ^ 2) (hτh : h < tauOf c₀ d₀ θ)
    {κ : ℕ × ℕ} (_hκ : κ ∈ primClasses (modulus c₀ d₀)) (hw : 0 < wk c₀ d₀ κ) {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n) {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ X in atTop, ∀ t ∈ boxT c₀ d₀ θ h n k κ X,
      (degK 1 S X ⌊lamHi c₀ d₀ μ θ h * X / Real.log X⌋₊ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0 →
        degD 1 S X (μ * X / Real.log X) (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0) ∧
      (degD 1 S X (μ * X / Real.log X) (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0 →
        degK 1 S X ⌊lamLo c₀ d₀ μ θ h * X / Real.log X⌋₊ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0) := by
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
  filter_upwards [E1, E2, E3, eventually_gt_atTop 1, eventually_ge_atTop (1 / m₀)]
    with X e1 e2 e3 hX1 hXm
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
  exact fun t ht => ⟨hAimp t ht, hBimp t ht⟩

/-- **The joint law of a grid box** (`σ = +`): at least
`vol·exp(-c₊(min(λ, λ₊)))` boxes fail one of the two tests, and at least
`vol·(1 - exp(-c₋(min(λ, λ₋))))` pass both. -/
theorem boxJ_law {S c₀ d₀ u₀ : ℤ} (hS : Squarefree S) (hS0 : 0 < S)
    (h0 : IsDeparture 1 S c₀ d₀ u₀) {α β : ℝ} (hα : sInf (Theta (c₀ : ℝ) d₀) < α)
    (hβ : β < sSup (Theta (c₀ : ℝ) d₀)) {θ h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2)
    (hθα : α ≤ θ) (hθβ : θ + h ≤ β) (hg : 4 * h < 1 - 2 * θ ^ 2) (hτh : h < tauOf c₀ d₀ θ)
    {κ : ℕ × ℕ} (hκ : κ ∈ primClasses (modulus c₀ d₀)) (hw : 0 < wk c₀ d₀ κ) {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n) {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ)
    (hlh : 0 < lamHi c₀ d₀ μ θ h) (hll : 0 < lamLo c₀ d₀ μ θ h) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X in atTop,
      |((boxT c₀ d₀ θ h n k κ X).card : ℝ) / X - boxVol c₀ d₀ θ h n κ| ≤ δ ∧
      boxVol c₀ d₀ θ h n κ *
          exp (-cPlus c₀ d₀ (min lam (lamHi c₀ d₀ μ θ h)) θ h / ((k : ℝ) / n)) - δ ≤
        (((boxT c₀ d₀ θ h n k κ X).filter (fun t =>
          ¬ (degK 1 S X ⌊lam * X / Real.log X⌋₊ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) ≠ 0 ∧
            degD 1 S X (μ * X / Real.log X) (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) ≠ 0))).card : ℝ) /
          X ∧
      boxVol c₀ d₀ θ h n κ *
          (1 - exp (-cMinus c₀ d₀ (min lam (lamLo c₀ d₀ μ θ h)) θ h /
            (((k + 1 : ℕ) : ℝ) / n))) - 2 * δ ≤
        (((boxT c₀ d₀ θ h n k κ X).filter (fun t =>
          degK 1 S X ⌊lam * X / Real.log X⌋₊ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) ≠ 0 ∧
            degD 1 S X (μ * X / Real.log X) (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) ≠ 0)).card : ℝ) /
          X ∧
      boxT c₀ d₀ θ h n k κ X ⊆ paramSet c₀ d₀ X := by
  classical
  have hσ : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := Or.inl rfl
  set m := min lam (lamLo c₀ d₀ μ θ h) with hm
  have hm0 : 0 < m := lt_min hlam hll
  have HT := boxT_law hσ hS hS0 h0 hα hβ hh0 hh1 hθα hθβ hg hκ hw hk1 hkn hlam hδ
  have HH := boxT_law hσ hS hS0 h0 hα hβ hh0 hh1 hθα hθβ hg hκ hw hk1 hkn hlh hδ
  have HL := boxT_law hσ hS hS0 h0 hα hβ hh0 hh1 hθα hθβ hg hκ hw hk1 hkn hm0 hδ
  have HI := boxD_imp hS hS0 h0 hα hβ hh0 hh1 hθα hθβ hg hτh hκ hw hk1 hkn hμ
  filter_upwards [HT, HH, HL, HI, eventually_gt_atTop 1] with X hT hH hL hI hX1
  have hX0 : 0 < X := by linarith
  have hlog : 0 < Real.log X := Real.log_pos hX1
  have hfl : ∀ a b : ℝ, a ≤ b → ((⌊a * X / Real.log X⌋₊ : ℕ) : ℝ) ≤ ⌊b * X / Real.log X⌋₊ :=
    fun a b hab => Nat.cast_le.2 (Nat.floor_le_floor
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hab hX0.le) hlog.le))
  set B := boxT c₀ d₀ θ h n k κ X with hB
  refine ⟨hT.1, ?_, ?_, hT.2.2.2⟩
  · rcases le_total lam (lamHi c₀ d₀ μ θ h) with hle | hle
    · rw [min_eq_left hle]
      refine hT.2.1.trans (div_le_div_of_nonneg_right ?_ hX0.le)
      exact_mod_cast Finset.card_le_card (fun t ht => by
        rw [Finset.mem_filter] at ht ⊢
        exact ⟨ht.1, fun h' => h'.1 ht.2⟩)
    · rw [min_eq_right hle]
      refine hH.2.1.trans (div_le_div_of_nonneg_right ?_ hX0.le)
      exact_mod_cast Finset.card_le_card (fun t ht => by
        rw [Finset.mem_filter] at ht ⊢
        exact ⟨ht.1, fun h' => h'.2 ((hI t ht.1).1 ht.2)⟩)
  · have hsub : B.filter (fun t =>
        ¬ degK 1 S X ⌊m * X / Real.log X⌋₊ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0) ⊆
        B.filter (fun t =>
          degK 1 S X ⌊lam * X / Real.log X⌋₊ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) ≠ 0 ∧
            degD 1 S X (μ * X / Real.log X) (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) ≠ 0) := by
      intro t ht
      rw [Finset.mem_filter] at ht ⊢
      refine ⟨ht.1, fun h' => ht.2 (degK_eq_zero_mono (hfl _ _ (min_le_left _ _)) h'),
        fun h' => ht.2 (degK_eq_zero_mono (hfl _ _ (min_le_right _ _)) ((hI t ht.1).2 h'))⟩
    have hc := Finset.card_filter_add_card_filter_not (s := B)
      (fun t => degK 1 S X ⌊m * X / Real.log X⌋₊ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0)
    have e : ((B.filter (fun t =>
        ¬ degK 1 S X ⌊m * X / Real.log X⌋₊ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0)).card : ℝ) =
        B.card - ((B.filter (fun t =>
          degK 1 S X ⌊m * X / Real.log X⌋₊ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0)).card : ℝ) := by
      rw [← hc]; push_cast; ring
    have hB' : ((B.filter (fun t =>
        ¬ degK 1 S X ⌊m * X / Real.log X⌋₊ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0)).card : ℝ) / X
        ≤ ((B.filter (fun t =>
          degK 1 S X ⌊lam * X / Real.log X⌋₊ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) ≠ 0 ∧
            degD 1 S X (μ * X / Real.log X) (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) ≠ 0)).card : ℝ) /
          X := div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hX0.le
    rw [e, sub_div] at hB'
    have A1 := hT.1
    rw [abs_le] at A1
    have L3 := hL.2.2.1
    have : boxVol c₀ d₀ θ h n κ *
        (1 - exp (-cMinus c₀ d₀ m θ h / (((k + 1 : ℕ) : ℝ) / n))) =
        boxVol c₀ d₀ θ h n κ - boxVol c₀ d₀ θ h n κ *
          exp (-cMinus c₀ d₀ m θ h / (((k + 1 : ℕ) : ℝ) / n)) := by ring
    linarith [A1.1]

/-! ### The limit function `F_J` -/

/-- `λ_J(θ) = min(λ, μ/(4τ(θ)))`: the joint test at angle `θ`. -/
noncomputable def lamJ (c₀ d₀ : ℤ) (lam μ θ : ℝ) : ℝ := min lam (lamD c₀ d₀ μ θ)

/-- `F_J(λ, μ) = ∫_{I₊} f₊(x)(1 - E₂(2ν_S min(λ, μ/(4(1 - 2x))) f₊(x))) dx`. -/
noncomputable def FJ (c₀ d₀ : ℤ) (lam μ : ℝ) : ℝ :=
  ∫ x in xi..1 / 2, fsigma 1 x * (1 - E2 (2 * (nuS 1 c₀ d₀ * min lam (μ / (4 * (1 - 2 * x)))) *
    fsigma 1 x))

lemma measurable_betaOf_lamJ (c₀ d₀ : ℤ) (lam μ W : ℝ) :
    Measurable fun θ => betaOf c₀ d₀ (lamJ c₀ d₀ lam μ θ) W θ := by
  unfold betaOf lamJ
  have hmC : Measurable (C0 (c₀ : ℝ) d₀) := (continuous_C0 _ _).measurable
  exact (((measurable_const.min (measurable_lamD c₀ d₀ μ)).mul measurable_const).mul hmC).div
    (measurable_const.mul (measurable_const.sub ((measurable_id.pow_const 2).const_mul 2)))

/-- **`F_J` as an integral over `Θ`**: `ν_S F_J(λ, μ) = W*/2 ∫_Θ (1 - E₂(β(λ_J(θ), θ)))/C₀(θ) dθ`. -/
theorem nu_mul_FJ {S c₀ d₀ u₀ : ℤ} (hS0 : 0 < S) (h0 : IsDeparture 1 S c₀ d₀ u₀) {lam μ : ℝ}
    (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) :
    nuS 1 c₀ d₀ * FJ c₀ d₀ lam μ =
      Wstar c₀ d₀ / 2 * ∫ θ in sInf (Theta (c₀ : ℝ) d₀)..sSup (Theta (c₀ : ℝ) d₀),
        (1 - E2c (betaOf c₀ d₀ (lamJ c₀ d₀ lam μ θ) (Wstar c₀ d₀) θ)) / C0 c₀ d₀ θ := by
  have hσ : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := Or.inl rfl
  have hd' : (0 : ℝ) < d₀ := by exact_mod_cast h0.pos_d
  have hdc' : (d₀ : ℝ) < c₀ := by exact_mod_cast h0.lt_c
  have htr : (c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2 = 1 * S * u₀ ^ 2 := by exact_mod_cast h0.trace
  have hu : (0 : ℝ) < u₀ := by exact_mod_cast h0.pos_u
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS0
  have hJ := Jsigma_pos hσ
  set D : ℝ := ((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ) with hD
  have hD' : D = (c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2 := by rw [hD]; push_cast; ring
  have hDp : 0 < D := by rw [hD', htr]; positivity
  have hΔ : D ≠ 0 := hDp.ne'
  have hΔr : (c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2 ≠ 0 := by rwa [← hD']
  have hpos : 0 < (c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2 := by rwa [← hD']
  obtain ⟨hΘ, h1, h2, -, -⟩ := Theta_eq_Ioo hd' hdc' hΔr
  have hle : sInf (Theta (c₀ : ℝ) d₀) ≤ sSup (Theta (c₀ : ℝ) d₀) := by linarith
  have hsD : 0 < √|D| := Real.sqrt_pos.2 (abs_pos.2 hΔ)
  have hss : √|D| * √|D| = |D| := Real.mul_self_sqrt (abs_nonneg _)
  have hν : 0 < nuS 1 c₀ d₀ := by
    unfold nuS; have := Wstar_pos hσ hS0 h0; positivity
  set g : ℝ → ℝ := fun x => fsigma 1 x * (1 - E2 (2 * (nuS 1 c₀ d₀ * min lam (μ / (4 * (1 - 2 * x)))) *
    fsigma 1 x)) with hg
  have key := integral_comp_xOf hd' hdc' hΔr g
  set I := ∫ θ in sInf (Theta (c₀ : ℝ) d₀)..sSup (Theta (c₀ : ℝ) d₀),
    (1 - E2c (betaOf c₀ d₀ (lamJ c₀ d₀ lam μ θ) (Wstar c₀ d₀) θ)) / C0 c₀ d₀ θ with hI
  have hL : ∫ θ in sInf (Theta (c₀ : ℝ) d₀)..sSup (Theta (c₀ : ℝ) d₀),
      (g ∘ xOf c₀ d₀) θ * xOfDeriv c₀ d₀ θ = -D / (Jsigma 1 * √|D|) * I := by
    rw [hI, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_Ioo_of_le hle (fun θ hθ => ?_)
    have hθ' : θ ∈ Theta (c₀ : ℝ) d₀ := by rw [hΘ]; exact hθ
    obtain ⟨e1, e2⟩ := fsigma_xOf hσ hΔ hθ' (lamJ c₀ d₀ lam μ θ)
    have htau : 1 - 2 * xOf c₀ d₀ θ = tauOf c₀ d₀ θ := by unfold xOf; ring
    have hτ := tauOf_pos hθ'
    have hβ : 0 ≤ betaOf c₀ d₀ (lamJ c₀ d₀ lam μ θ) (Wstar c₀ d₀) θ := by
      rw [← e1]
      have : 0 ≤ lamJ c₀ d₀ lam μ θ := le_min hlam (by unfold lamD; positivity)
      exact mul_nonneg (by positivity) (fsigma_nonneg hσ _)
    simp only [Function.comp, hg]
    rw [htau, show min lam (μ / (4 * tauOf c₀ d₀ θ)) = lamJ c₀ d₀ lam μ θ from rfl, e1, E2_eq_E2c hβ,
      mul_comm, ← mul_assoc, mul_comm _ (fsigma 1 _), e2]
    ring
  rw [hL] at key
  obtain ⟨x1, x2⟩ := xOf_ends_pos hd' hdc' hpos
  rw [x1, x2, intervalIntegral.integral_symm] at key
  have key' : ∫ x in xi..1 / 2, g x = D / (Jsigma 1 * √|D|) * I := by
    rw [neg_div, neg_mul] at key; linarith
  have hF : FJ c₀ d₀ lam μ = ∫ x in xi..1 / 2, g x := rfl
  rw [hF, key']
  unfold nuS; rw [abs_of_pos hDp] at hss ⊢
  field_simp
  rw [sq, hss]

/-- **`1 - F_J` as an integral over `Θ`**. -/
theorem nu_mul_one_sub_FJ {S c₀ d₀ u₀ : ℤ} (hS0 : 0 < S) (h0 : IsDeparture 1 S c₀ d₀ u₀)
    {lam μ : ℝ} (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) :
    nuS 1 c₀ d₀ * (1 - FJ c₀ d₀ lam μ) =
      Wstar c₀ d₀ / 2 * ∫ θ in sInf (Theta (c₀ : ℝ) d₀)..sSup (Theta (c₀ : ℝ) d₀),
        E2c (betaOf c₀ d₀ (lamJ c₀ d₀ lam μ θ) (Wstar c₀ d₀) θ) / C0 c₀ d₀ θ := by
  have hσ : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := Or.inl rfl
  have hd' : (0 : ℝ) < d₀ := by exact_mod_cast h0.pos_d
  have hdc' : (d₀ : ℝ) < c₀ := by exact_mod_cast h0.lt_c
  have hΔ := h0.delta_ne_zero hσ hS0
  have hΔr : (c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2 ≠ 0 := by exact_mod_cast hΔ
  have hJ := Jsigma_pos hσ
  have hDne : ((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hΔ
  have hsD : 0 < √|((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ)| := Real.sqrt_pos.2 (abs_pos.2 hDne)
  have hm1 := measurable_betaOf_lamJ c₀ d₀ lam μ (Wstar c₀ d₀)
  have hi1 := intervalIntegrable_div_C0 hd' hdc' hΔr (φ := fun _ => 1) measurable_const
    (fun _ => zero_le_one) (fun _ => le_rfl)
  have hi2 := intervalIntegrable_div_C0 hd' hdc' hΔr
    (φ := fun θ => 1 - E2c (betaOf c₀ d₀ (lamJ c₀ d₀ lam μ θ) (Wstar c₀ d₀) θ))
    (measurable_const.sub (continuous_E2c.measurable.comp hm1))
    (fun θ => by linarith [E2c_le_one (betaOf c₀ d₀ (lamJ c₀ d₀ lam μ θ) (Wstar c₀ d₀) θ)])
    (fun θ => by linarith [E2c_nonneg (betaOf c₀ d₀ (lamJ c₀ d₀ lam μ θ) (Wstar c₀ d₀) θ)])
  have hsplit : ∫ θ in sInf (Theta (c₀ : ℝ) d₀)..sSup (Theta (c₀ : ℝ) d₀),
      E2c (betaOf c₀ d₀ (lamJ c₀ d₀ lam μ θ) (Wstar c₀ d₀) θ) / C0 c₀ d₀ θ =
      (∫ θ in sInf (Theta (c₀ : ℝ) d₀)..sSup (Theta (c₀ : ℝ) d₀), 1 / C0 c₀ d₀ θ) -
      ∫ θ in sInf (Theta (c₀ : ℝ) d₀)..sSup (Theta (c₀ : ℝ) d₀),
        (1 - E2c (betaOf c₀ d₀ (lamJ c₀ d₀ lam μ θ) (Wstar c₀ d₀) θ)) / C0 c₀ d₀ θ := by
    rw [← intervalIntegral.integral_sub hi1 hi2]
    congr 1; ext θ; ring
  have hT := integral_Theta_eq hσ hS0 h0
  rw [hsplit, mul_sub (Wstar c₀ d₀ / 2), ← nu_mul_FJ hS0 h0 hlam hμ, mul_one_sub, hT]
  congr 1
  unfold nuS
  field_simp


/-! ### The mixture over the grid -/

lemma continuousOn_min_const {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} (a : ℝ) (hf : ContinuousOn f D) :
    ContinuousOn (fun p => min a (f p)) D :=
  continuous_min.comp_continuousOn (continuousOn_const.prodMk hf)

set_option maxHeartbeats 1000000 in
/-- **The mixture for the joint test**: for every `δ > 0`, eventually `V_J/X ≥ ν_S F_J(λ, μ) - δ`
and `(N_S - V_J)/X ≥ ν_S (1 - F_J(λ, μ)) - δ`. -/
theorem boxJ_mixture {S c₀ d₀ u₀ : ℤ} (hS : Squarefree S) (hS0 : 0 < S)
    (h0 : IsDeparture 1 S c₀ d₀ u₀) {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ X in atTop,
      nuS 1 c₀ d₀ * FJ c₀ d₀ lam μ - δ ≤ (VJcount S X ⌊lam * X / Real.log X⌋₊ (μ * X / Real.log X) : ℝ) / X ∧
      nuS 1 c₀ d₀ * (1 - FJ c₀ d₀ lam μ) - δ ≤
        (((departures 1 S X).card : ℝ) - VJcount S X ⌊lam * X / Real.log X⌋₊ (μ * X / Real.log X)) / X := by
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
  have hRp := riemann_param hαβ hs00 (f := fun θ s => PsiP c₀ d₀ (min lam (lamHi c₀ d₀ μ θ s)) θ s)
    (continuousOn_PsiP_fun c₀ d₀ (continuousOn_min_const lam
      (continuousOn_lamHi c₀ d₀ μ (fun p hp => (hdomL p hp).1)))
      (fun p hp => ⟨lt_of_lt_of_le hm₀ (hdom p hp).1,
      lt_of_lt_of_le (by linarith) (hdom p hp).2.1⟩) hD) (η := δ / 4) (by positivity)
  have hRm := riemann_param hαβ hs00 (f := fun θ s => PsiM c₀ d₀ (min lam (lamLo c₀ d₀ μ θ s)) θ s)
    (continuousOn_PsiM_fun c₀ d₀ (continuousOn_min_const lam
      (continuousOn_lamLo c₀ d₀ μ (fun p hp => (hdomL p hp).2)))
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
    exact boxJ_law hS hS0 h0 (α := α) (β := β) (by linarith) (by linarith) hh0
      (by linarith) hθα hθβ (hcell j.1 hi).2.1 (hcell j.1 hi).2.2.1 hκ hw hk1 hkn hlam hμ
      (hcell j.1 hi).2.2.2.1 (hcell j.1 hi).2.2.2.2 hδ'0)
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
    (fun t => ¬ (degK 1 S X ⌊lam * X / Real.log X⌋₊ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) ≠ 0 ∧ degD 1 S X (μ * X / Real.log X) (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) ≠ 0))
  have hVp := sum_card_filter_le hsub hdisj
    (fun t => degK 1 S X ⌊lam * X / Real.log X⌋₊ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) ≠ 0 ∧ degD 1 S X (μ * X / Real.log X) (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) ≠ 0)
  have hVeq : (VJcount S X ⌊lam * X / Real.log X⌋₊ (μ * X / Real.log X) : ℝ) = ((paramSet c₀ d₀ X).filter (fun t =>
      degK 1 S X ⌊lam * X / Real.log X⌋₊ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) ≠ 0 ∧ degD 1 S X (μ * X / Real.log X) (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) ≠ 0)).card := by
    rw [VJcount_eq_paramSet hS hS0 h0 hm₀ hg₀ hXm']
  have hNeq : ((departures 1 S X).card : ℝ) = ((paramSet c₀ d₀ X).filter (fun t =>
      ¬ (degK 1 S X ⌊lam * X / Real.log X⌋₊ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) ≠ 0 ∧ degD 1 S X (μ * X / Real.log X) (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) ≠ 0))).card +
      ((paramSet c₀ d₀ X).filter (fun t =>
      degK 1 S X ⌊lam * X / Real.log X⌋₊ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) ≠ 0 ∧ degD 1 S X (μ * X / Real.log X) (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) ≠ 0)).card := by
    rw [card_departures_eq_paramSet hσ hS hS0 h0 hm₀ hg₀ hXm',
      ← Finset.card_filter_add_card_filter_not (s := paramSet c₀ d₀ X) (fun t =>
        degK 1 S X ⌊lam * X / Real.log X⌋₊ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) ≠ 0 ∧
          degD 1 S X (μ * X / Real.log X) (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) ≠ 0)]
    push_cast; ring
  set K := μ * X / Real.log X with hK
  -- each box
  have hboxV : ∀ j ∈ B, boxVol c₀ d₀ (α + j.1 * h) h n j.2.1 *
      (1 - exp (-cMinus c₀ d₀ (min lam (lamLo c₀ d₀ μ (α + j.1 * h) h)) (α + j.1 * h) h / (((j.2.2 + 1 : ℕ) : ℝ) / n))) - 2 * δ' ≤
      (((boxT c₀ d₀ (α + j.1 * h) h n j.2.2 j.2.1 X).filter (fun t =>
        degK 1 S X ⌊lam * X / Real.log X⌋₊ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) ≠ 0 ∧ degD 1 S X K (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) ≠ 0)).card : ℝ) / X := by
    intro j hj
    exact (hX j hj).2.2.1
  -- summing the boxes
  have hI1 : ∑ j ∈ B, (boxVol c₀ d₀ (α + j.1 * h) h n j.2.1 *
      exp (-cPlus c₀ d₀ (min lam (lamHi c₀ d₀ μ (α + j.1 * h) h)) (α + j.1 * h) h / ((j.2.2 : ℝ) / n)) - δ') ≤
      (((paramSet c₀ d₀ X).filter (fun t =>
        ¬ (degK 1 S X ⌊lam * X / Real.log X⌋₊ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) ≠ 0 ∧ degD 1 S X K (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) ≠ 0))).card : ℝ) / X := by
    refine (Finset.sum_le_sum (fun j hj => (hX j hj).2.1)).trans ?_
    rw [← Finset.sum_div, ← Nat.cast_sum]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hIso) hX0.le
  have hV1 : ∑ j ∈ B, (boxVol c₀ d₀ (α + j.1 * h) h n j.2.1 *
      (1 - exp (-cMinus c₀ d₀ (min lam (lamLo c₀ d₀ μ (α + j.1 * h) h)) (α + j.1 * h) h / (((j.2.2 + 1 : ℕ) : ℝ) / n))) - 2 * δ') ≤
      (((paramSet c₀ d₀ X).filter (fun t =>
        degK 1 S X ⌊lam * X / Real.log X⌋₊ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) ≠ 0 ∧ degD 1 S X K (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) ≠ 0)).card : ℝ) / X := by
    refine (Finset.sum_le_sum hboxV).trans ?_
    rw [← Finset.sum_div, ← Nat.cast_sum]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hVp) hX0.le
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hI1 hV1
  have hsumP : ∑ j ∈ B, boxVol c₀ d₀ (α + j.1 * h) h n j.2.1 *
      exp (-cPlus c₀ d₀ (min lam (lamHi c₀ d₀ μ (α + j.1 * h) h)) (α + j.1 * h) h / ((j.2.2 : ℝ) / n)) =
      ∑ i ∈ Finset.range m, ∑ κ ∈ admClasses c₀ d₀, ∑ k ∈ Finset.Ico 1 n,
        boxVol c₀ d₀ (α + i * h) h n κ * exp (-cPlus c₀ d₀ (min lam (lamHi c₀ d₀ μ (α + i * h) h)) (α + i * h) h / ((k : ℝ) / n)) := by
    rw [hB, Finset.sum_product]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_product]
  have hsumM : ∑ j ∈ B, boxVol c₀ d₀ (α + j.1 * h) h n j.2.1 *
      (1 - exp (-cMinus c₀ d₀ (min lam (lamLo c₀ d₀ μ (α + j.1 * h) h)) (α + j.1 * h) h / (((j.2.2 + 1 : ℕ) : ℝ) / n))) =
      ∑ i ∈ Finset.range m, ∑ κ ∈ admClasses c₀ d₀, ∑ k ∈ Finset.Ico 1 n,
        boxVol c₀ d₀ (α + i * h) h n κ *
          (1 - exp (-cMinus c₀ d₀ (min lam (lamLo c₀ d₀ μ (α + i * h) h)) (α + i * h) h / (((k + 1 : ℕ) : ℝ) / n))) := by
    rw [hB, Finset.sum_product]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_product]
  -- the strips
  have hstripP : ∀ i ∈ Finset.range m, h * PsiP c₀ d₀ (min lam (lamHi c₀ d₀ μ (α + i * h) h)) (α + i * h) h - h * W / (m₀ * n) ≤
      ∑ κ ∈ admClasses c₀ d₀, ∑ k ∈ Finset.Ico 1 n,
        boxVol c₀ d₀ (α + i * h) h n κ * exp (-cPlus c₀ d₀ (min lam (lamHi c₀ d₀ μ (α + i * h) h)) (α + i * h) h / ((k : ℝ) / n)) := by
    intro i hi
    have hC := (hcell i hi).1
    have hCp : 0 < Cmx c₀ d₀ (α + i * h) h := lt_of_lt_of_le hm₀ hC
    have hcP : 0 ≤ cPlus c₀ d₀ (min lam (lamHi c₀ d₀ μ (α + i * h) h)) (α + i * h) h := by
      unfold cPlus
      have : 0 < 1 - 2 * (α + i * h) ^ 2 - 4 * h := by linarith [(hcell i hi).2.1]
      have := lt_min hlam (hcell i hi).2.2.2.1
      positivity
    have := strip_lower_plus hcP hh0.le hCp hW.le hn2
    have k1 := mul_le_mul_of_nonneg_right hC hnr.le
    have k2 := mul_pos hCp hnr
    have hle : h * W / (2 * Cmx c₀ d₀ (α + i * h) h * n) ≤ h * W / (m₀ * n) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    unfold PsiP
    linarith
  have hstripM : ∀ i ∈ Finset.range m, h * PsiM c₀ d₀ (min lam (lamLo c₀ d₀ μ (α + i * h) h)) (α + i * h) h - h * W / (m₀ * n) ≤
      ∑ κ ∈ admClasses c₀ d₀, ∑ k ∈ Finset.Ico 1 n,
        boxVol c₀ d₀ (α + i * h) h n κ *
          (1 - exp (-cMinus c₀ d₀ (min lam (lamLo c₀ d₀ μ (α + i * h) h)) (α + i * h) h / (((k + 1 : ℕ) : ℝ) / n))) := by
    intro i hi
    have hC := (hcell i hi).1
    have hCp : 0 < Cmx c₀ d₀ (α + i * h) h := lt_of_lt_of_le hm₀ hC
    have hcM : 0 ≤ cMinus c₀ d₀ (min lam (lamLo c₀ d₀ μ (α + i * h) h)) (α + i * h) h := by
      unfold cMinus
      have : 0 < 1 - 2 * (α + i * h) ^ 2 + 4 * h := by linarith [(hcell i hi).2.1]
      have : 0 ≤ 1 - h := by linarith
      have := lt_min hlam (hcell i hi).2.2.2.2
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
  have hintP : ∫ θ in α..β, PsiP c₀ d₀ (min lam (lamHi c₀ d₀ μ θ 0)) θ 0 =
      W / 2 * ∫ θ in α..β, E2c (betaOf c₀ d₀ (lamJ c₀ d₀ lam μ θ) W θ) / C0 c₀ d₀ θ := by
    unfold lamJ; simp_rw [lamHi_zero, PsiP_zero]; rw [intervalIntegral.integral_const_mul]
  have hintM : ∫ θ in α..β, PsiM c₀ d₀ (min lam (lamLo c₀ d₀ μ θ 0)) θ 0 =
      W / 2 * ∫ θ in α..β, (1 - E2c (betaOf c₀ d₀ (lamJ c₀ d₀ lam μ θ) W θ)) / C0 c₀ d₀ θ := by
    unfold lamJ; simp_rw [lamLo_zero, PsiM_zero]; rw [intervalIntegral.integral_const_mul]
  -- the ends
  have hbm := measurable_betaOf_lamJ c₀ d₀ lam μ W
  have hendP := integral_Theta_le_inner hd' hdc' hΔ'
    (φ := fun θ => E2c (betaOf c₀ d₀ (lamJ c₀ d₀ lam μ θ) W θ)) (continuous_E2c.measurable.comp hbm)
    (fun θ => E2c_nonneg _) (fun θ => E2c_le_one _) hm₀ hg₀ (α := α) (β := β)
    (by linarith) hαβ.le (by linarith)
  have hendM := integral_Theta_le_inner hd' hdc' hΔ'
    (φ := fun θ => 1 - E2c (betaOf c₀ d₀ (lamJ c₀ d₀ lam μ θ) W θ))
    (measurable_const.sub (continuous_E2c.measurable.comp hbm))
    (fun θ => by linarith [E2c_le_one (betaOf c₀ d₀ (lamJ c₀ d₀ lam μ θ) W θ)])
    (fun θ => by linarith [E2c_nonneg (betaOf c₀ d₀ (lamJ c₀ d₀ lam μ θ) W θ)]) hm₀ hg₀ (α := α) (β := β)
    (by linarith) hαβ.le (by linarith)
  beta_reduce at hendP hendM
  have hW2 : 0 ≤ W / 2 := by positivity
  have hendP' := mul_le_mul_of_nonneg_left hendP hW2
  have hendM' := mul_le_mul_of_nonneg_left hendM hW2
  have hends : W / 2 * ((α - θ₁ + (θ₂ - β)) / m₀) = W * r / m₀ := by
    rw [hα, hβ]; ring
  rw [mul_add, hends] at hendP' hendM'
  have hνP := nu_mul_one_sub_FJ hS0 h0 hlam.le hμ.le
  have hνM := nu_mul_FJ hS0 h0 hlam.le hμ.le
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



/-! ### The joint law -/

/-- **The joint law**: `V_J(⌊λX/log X⌋, μX/log X)/N_S(X) → F_J(λ, μ)` for `λ, μ > 0`. -/
theorem tendsto_VJ {S c₀ d₀ u₀ : ℤ} (hS : Squarefree S) (hS0 : 0 < S)
    (h0 : IsDeparture 1 S c₀ d₀ u₀) {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) :
    Tendsto (fun X : ℝ => (VJcount S X ⌊lam * X / Real.log X⌋₊ (μ * X / Real.log X) : ℝ) / (departures 1 S X).card)
      atTop (𝓝 (FJ c₀ d₀ lam μ)) := by
  have hσ : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := Or.inl rfl
  have hν := nuS_pos hσ hS0 h0
  have hN := tendsto_departures_nu hσ hS hS0 h0
  have hVX : Tendsto (fun X : ℝ => (VJcount S X ⌊lam * X / Real.log X⌋₊ (μ * X / Real.log X) : ℝ) / X) atTop
      (𝓝 (nuS 1 c₀ d₀ * FJ c₀ d₀ lam μ)) := by
    rw [tendsto_order]
    constructor
    · intro a ha
      filter_upwards [boxJ_mixture hS hS0 h0 hlam hμ (δ := (nuS 1 c₀ d₀ * FJ c₀ d₀ lam μ - a) / 2)
        (by linarith)] with X hX
      linarith [hX.1]
    · intro b hb
      have hδ : 0 < (b - nuS 1 c₀ d₀ * FJ c₀ d₀ lam μ) / 3 := by linarith
      filter_upwards [boxJ_mixture hS hS0 h0 hlam hμ hδ,
        (tendsto_order.1 hN).2 (nuS 1 c₀ d₀ + (b - nuS 1 c₀ d₀ * FJ c₀ d₀ lam μ) / 3) (by linarith)]
        with X hX hNX
      have h2 := hX.2
      have h3 : (((departures 1 S X).card : ℝ) - VJcount S X ⌊lam * X / Real.log X⌋₊ (μ * X / Real.log X)) / X =
          ((departures 1 S X).card : ℝ) / X - (VJcount S X ⌊lam * X / Real.log X⌋₊ (μ * X / Real.log X) : ℝ) / X :=
        sub_div _ _ _
      have h4 := mul_one_sub (nuS 1 c₀ d₀) (FJ c₀ d₀ lam μ)
      linarith
  have h := hVX.div hN hν.ne'
  rw [mul_div_cancel_left₀ _ hν.ne'] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with X hX
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ hX.ne']

/-! ### The angle form and the `30°` frontier -/

/-- **`F_J` in the angle `φ`** (`x = (1 - sin φ/√2)/2`): the joint test at angle `φ` has Poisson
parameter `β_S min(λ, μ/(2√2 sin φ))/(y cos φ)`. -/
theorem FJ_eq_phi (c₀ d₀ : ℤ) {lam μ : ℝ} (hlam : 0 ≤ lam) (hμ : 0 ≤ μ)
    (hν : 0 ≤ nuS 1 c₀ d₀) :
    FJ c₀ d₀ lam μ = 2 / π * ∫ φ in (0 : ℝ)..π / 2,
      (1 - E2c (betaS c₀ d₀ * min lam (μ / (2 * √2 * sin φ)) / cos φ)) := by
  have hpi := Real.pi_pos
  have hs2 : (0 : ℝ) < √2 := by positivity
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hle : (0 : ℝ) ≤ π / 2 := by positivity
  unfold FJ
  rw [← integral_comp_xPhi]
  have key : ∀ φ ∈ Ioo (0 : ℝ) (π / 2),
      fsigma 1 (xPhi φ) * (1 - E2 (2 * (nuS 1 c₀ d₀ * min lam (μ / (4 * (1 - 2 * xPhi φ)))) *
        fsigma 1 (xPhi φ))) * (cos φ / (2 * √2)) =
        2 / π * (1 - E2c (betaS c₀ d₀ * min lam (μ / (2 * √2 * sin φ)) / cos φ)) := by
    intro φ hφ
    have hc : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], hφ.2⟩
    have hs : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [hφ.2])
    have hf : fsigma 1 (xPhi φ) = 4 * √2 / (π * cos φ) := by
      unfold fsigma; rw [Bfun_xPhi, abs_of_pos hc, Jsigma_one]; field_simp
    have hx : 4 * (1 - 2 * xPhi φ) = 2 * √2 * sin φ := by
      rw [show 4 * (1 - 2 * xPhi φ) = 4 * sin φ / √2 by unfold xPhi; ring, div_eq_iff hs2.ne']
      linear_combination (-2 * sin φ) * h2
    rw [hf, hx]
    have hm : 0 ≤ min lam (μ / (2 * √2 * sin φ)) := le_min hlam (by positivity)
    have e : 2 * (nuS 1 c₀ d₀ * min lam (μ / (2 * √2 * sin φ))) * (4 * √2 / (π * cos φ)) =
        betaS c₀ d₀ * min lam (μ / (2 * √2 * sin φ)) / cos φ := by
      unfold betaS
      field_simp
      ring
    have h0 : 0 ≤ betaS c₀ d₀ * min lam (μ / (2 * √2 * sin φ)) / cos φ := by
      unfold betaS; positivity
    rw [e, E2_eq_E2c h0]
    field_simp
    ring
  rw [intervalIntegral.integral_congr_Ioo_of_le hle key, intervalIntegral.integral_const_mul]

/-- **The joint limit at `μ = √2 λ` is the frontier integral** (Corollary 5.2):
`F_J(λ, √2λ) = (r + 3B)/2` with `r = H_S(λ)` and `B = (2/π)∫₀^{π/6} P`, `A = β_S λ`. -/
theorem FJ_frontier (c₀ d₀ : ℤ) {lam : ℝ} (hlam : 0 ≤ lam) (hν : 0 ≤ nuS 1 c₀ d₀) :
    FJ c₀ d₀ lam (√2 * lam) =
      (HS c₀ d₀ lam + 3 * (2 / π * ∫ ϑ in (0 : ℝ)..π / 6, Pfront (betaS c₀ d₀ * lam) ϑ)) / 2 := by
  have hpi := Real.pi_pos
  have hs2 : (0 : ℝ) < √2 := by positivity
  have hβ : 0 ≤ betaS c₀ d₀ := by unfold betaS; positivity
  rw [FJ_eq_phi c₀ d₀ hlam (by positivity) hν, HS_eq_integral_Pfront c₀ d₀ (mul_nonneg hβ hlam),
    ← frontier_integral]
  congr 1
  have hm : Measurable fun φ : ℝ =>
      1 - E2c (betaS c₀ d₀ * min lam (√2 * lam / (2 * √2 * sin φ)) / cos φ) :=
    measurable_const.sub (continuous_E2c.measurable.comp ((measurable_const.mul
      (measurable_const.min (measurable_const.div (measurable_const.mul
        continuous_sin.measurable)))).div continuous_cos.measurable))
  have hTi : ∀ a b : ℝ, IntervalIntegrable (fun φ : ℝ =>
      1 - E2c (betaS c₀ d₀ * min lam (√2 * lam / (2 * √2 * sin φ)) / cos φ)) volume a b :=
    intervalIntegrable_of_unit hm
      (fun φ => by linarith [E2c_le_one (betaS c₀ d₀ * min lam (√2 * lam / (2 * √2 * sin φ)) /
        cos φ)])
      (fun φ => by linarith [E2c_nonneg (betaS c₀ d₀ * min lam (√2 * lam / (2 * √2 * sin φ)) /
        cos φ)])
  have e1 : ∫ φ in (0 : ℝ)..π / 6,
      (1 - E2c (betaS c₀ d₀ * min lam (√2 * lam / (2 * √2 * sin φ)) / cos φ)) =
      ∫ ϑ in (0 : ℝ)..π / 6, Pfront (betaS c₀ d₀ * lam) ϑ := by
    refine intervalIntegral.integral_congr_Ioo_of_le (by positivity) (fun φ hφ => ?_)
    have hs : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [hφ.2])
    have hsin : 2 * sin φ ≤ 1 := (two_sin_le_one_iff hφ.1.le (by linarith [hφ.2])).2 hφ.2.le
    have hle : lam ≤ √2 * lam / (2 * √2 * sin φ) := by
      rw [le_div_iff₀ (by positivity)]
      calc lam * (2 * √2 * sin φ) = (√2 * lam) * (2 * sin φ) := by ring
        _ ≤ (√2 * lam) * 1 := mul_le_mul_of_nonneg_left hsin (by positivity)
        _ = √2 * lam := mul_one _
    unfold Pfront
    rw [min_eq_left hle]
  have e2 : ∫ φ in (π / 6)..π / 2,
      (1 - E2c (betaS c₀ d₀ * min lam (√2 * lam / (2 * √2 * sin φ)) / cos φ)) =
      ∫ φ in (π / 6)..π / 2, Pfront (betaS c₀ d₀ * lam) |2 * φ - π / 2| := by
    refine intervalIntegral.integral_congr_Ioo_of_le (by linarith) (fun φ hφ => ?_)
    have hs : 0 < sin φ := sin_pos_of_pos_of_lt_pi (by linarith [hφ.1]) (by linarith [hφ.2])
    have hc : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], hφ.2⟩
    have hsin : 1 ≤ 2 * sin φ := by
      by_contra hlt
      have := (two_sin_le_one_iff (by linarith [hφ.1]) hφ.2.le).1 (not_le.1 hlt).le
      linarith [hφ.1]
    have hle : √2 * lam / (2 * √2 * sin φ) ≤ lam := by
      rw [div_le_iff₀ (by positivity)]
      calc √2 * lam = (√2 * lam) * 1 := (mul_one _).symm
        _ ≤ (√2 * lam) * (2 * sin φ) := mul_le_mul_of_nonneg_left hsin (by positivity)
        _ = lam * (2 * √2 * sin φ) := by ring
    rw [Pfront_abs]
    unfold Pfront
    rw [min_eq_right hle, ← two_sin_mul_cos]
    congr 2
    field_simp
  rw [← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := π / 6) (c := π / 2)
    (hTi _ _) (hTi _ _), e1, e2]

/-- **Corollary 5.2, vertex part**: with `λ > 0`, the departures active in both `G_K` at
`K = ⌊λX/log X⌋` and `G^D_μ` at `μ = √2 λX/log X` have density `I = (r + 3B)/2`, where
`r = H_S(λ)` is the density of each of the two sets (Theorem 4.2 and Corollary 5.1). -/
theorem tendsto_VJ_frontier {S c₀ d₀ u₀ : ℤ} (hS : Squarefree S) (hS0 : 0 < S)
    (h0 : IsDeparture 1 S c₀ d₀ u₀) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun X : ℝ => (VJcount S X ⌊lam * X / Real.log X⌋₊ (√2 * lam * X / Real.log X) : ℝ) /
      (departures 1 S X).card) atTop
      (𝓝 ((HS c₀ d₀ lam + 3 * (2 / π * ∫ ϑ in (0 : ℝ)..π / 6, Pfront (betaS c₀ d₀ * lam) ϑ)) / 2)) := by
  have hν := nuS_pos (Or.inl rfl) hS0 h0
  rw [← FJ_frontier c₀ d₀ hlam.le hν.le]
  exact tendsto_VJ hS hS0 h0 hlam (by positivity)

/-- **Corollary 5.2, the two sets differ**: `(V₁ + V_D - 2V_J)/N_S`, the density of the symmetric
difference of the active sets of `G_K` (`K = ⌊λX/log X⌋`) and `G^D_μ` (`μ = √2λX/log X`), tends to
`2(r - I) > 0`. -/
theorem tendsto_symmDiff_frontier {S c₀ d₀ u₀ : ℤ} (hS : Squarefree S) (hS0 : 0 < S)
    (h0 : IsDeparture 1 S c₀ d₀ u₀) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun X : ℝ => ((Vcount 1 S X ⌊lam * X / Real.log X⌋₊ : ℝ) +
      VDcount 1 S X (√2 * lam * X / Real.log X) -
      2 * VJcount S X ⌊lam * X / Real.log X⌋₊ (√2 * lam * X / Real.log X)) /
      (departures 1 S X).card) atTop
      (𝓝 (2 * (HS c₀ d₀ lam -
        (HS c₀ d₀ lam + 3 * (2 / π * ∫ ϑ in (0 : ℝ)..π / 6, Pfront (betaS c₀ d₀ * lam) ϑ)) / 2))) ∧
    0 < 2 * (HS c₀ d₀ lam -
        (HS c₀ d₀ lam + 3 * (2 / π * ∫ ϑ in (0 : ℝ)..π / 6, Pfront (betaS c₀ d₀ * lam) ϑ)) / 2) := by
  have hσ : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := Or.inl rfl
  have hν := nuS_pos hσ hS0 h0
  have hpi := Real.pi_pos
  have hs2 : (0 : ℝ) < √2 := by positivity
  have hβ : 0 < betaS c₀ d₀ := by unfold betaS; positivity
  have h1 := degreeLawV hσ hS hS0 h0 lam hlam
  rw [Fplus_eq_HS c₀ d₀ (by positivity)] at h1
  have h2 := tendsto_VD_HS hS hS0 h0 (μ := √2 * lam) (by positivity)
  rw [mul_div_cancel_left₀ _ hs2.ne'] at h2
  have h3 := tendsto_VJ_frontier hS hS0 h0 hlam
  refine ⟨?_, ?_⟩
  · have h := (h1.add h2).sub (h3.const_mul 2)
    convert h using 1
    · ext X
      rw [sub_div, add_div, mul_div_assoc (2 : ℝ)]
    · congr 1
      ring
  · have := frontier_symmDiff_pos (mul_pos hβ hlam)
    rw [HS_eq_integral_Pfront c₀ d₀ (mul_pos hβ hlam).le]
    exact this

end ConicFarey
