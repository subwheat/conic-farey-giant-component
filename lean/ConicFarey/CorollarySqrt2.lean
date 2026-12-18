import ConicFarey.DegreeLawD

/-!
# Brick Q22: Corollary 5.1 (the factor `√2`), components and threshold

* `one_component_strong`: Proposition 4.1 in the form used in §5 (`σ = +`): most departures have
  `τ ≥ t₀`, `c ≥ ηX` and `cc' ≤ A₀ K₁²` towards every other departure;
* `VD_sub_CD_le`, `tendsto_VD_sub_CD`: `(V_D - C_D)/N_S → 0` at `μX/log X` (a `D`-neighbour `x'`
  of such a departure has `c' = O(X/log² X)`, hence `D(x₀, x') < 2c₀c' = o(X/log X)`);
* `tendsto_CD_HS`: `C_D(μX/log X)/N_S(X) → H_S(μ/√2)`;
* `QD`, `tendsto_QD`: the threshold `Q_D(r) = inf{μ : C_D(μ) ≥ rN_S}` has
  `Q_D(r) log X/X → √2 F₊⁻¹(r)/ν_S`; **`tendsto_QD_div_Kthr`**: `Q_D(r)/K_r(X) → √2`.
-/

open Finset Filter Topology

namespace ConicFarey

/-- **Proposition 4.1, strong form** (`σ = +`): for `ε > 0` there are `t₀, η > 0` and `A₀` such
that, for `X` large, a set `A` of at least `(1 - ε) N_S(X)` departures has `τ ≥ t₀`, `c ≥ ηX`, and
`c c' ≤ A₀ K₁(x, x')²` for every other departure `x'` (from (4.1)). -/
theorem one_component_strong {S c₀ d₀ u₀ : ℤ} (hS : Squarefree S) (hS0 : 0 < S)
    (h0 : IsDeparture 1 S c₀ d₀ u₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ t₀ > 0, ∃ η > 0, ∃ A₀ ≥ 0, ∀ᶠ X in atTop, ∃ A ⊆ departures 1 S X,
      (1 - ε) * ((departures 1 S X).card : ℝ) ≤ A.card ∧
      ∀ x ∈ A, t₀ ≤ (x.2.1 : ℝ) / x.1 ∧ η * X ≤ x.1 ∧
        ∀ x' ∈ departures 1 S X, x' ≠ x → (x.1 : ℝ) * x'.1 ≤ A₀ * K1 x x' ^ 2 := by
  have hσ : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := Or.inl rfl
  have htr : (c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2 = 1 * S * u₀ ^ 2 := by exact_mod_cast h0.trace
  have hu : (0 : ℝ) < u₀ := by exact_mod_cast h0.pos_u
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS0
  have hΔpos : 0 < (c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2 := by rw [htr]; positivity
  classical
  have hd := h0.pos_d
  have hdc := h0.lt_c
  have hΔ := h0.delta_ne_zero hσ hS0
  have hd' : (0 : ℝ) < d₀ := by exact_mod_cast hd
  have hdc' : (d₀ : ℝ) < c₀ := by exact_mod_cast hdc
  have hΔ' : (c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2 ≠ 0 := by exact_mod_cast hΔ
  obtain ⟨hΘ, h1, h2, -, -⟩ := Theta_eq_Ioo hd' hdc' hΔ'
  obtain ⟨m, hm, hg⟩ := Theta_C0_lower hd' hdc' hΔ'
  set θ₁ := sInf (Theta (c₀ : ℝ) d₀) with hθ₁def
  set θ₂ := sSup (Theta (c₀ : ℝ) d₀) with hθ₂def
  set ν := nuS 1 c₀ d₀ with hνdef
  have hν : 0 < ν := nuS_pos hσ hS0 h0
  set W := Wstar c₀ d₀ with hWdef
  have hW : 0 < W := Wstar_pos hσ hS0 h0
  have hbij := param_bijOn hσ hS hS0 h0
  -- choices of `η`, `δ`, the compact sub-arc `[a', b']` and `κ`
  set η := ε / 2 with hη
  have hη0 : 0 < η := by positivity
  set δ := min ((θ₂ - θ₁) / 4) (ε * ν * m / (4 * W)) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by positivity)
  have hδ1 : δ ≤ (θ₂ - θ₁) / 4 := min_le_left _ _
  have hδ2 : δ ≤ ε * ν * m / (4 * W) := min_le_right _ _
  set a' := θ₁ + δ with ha'
  set b' := θ₂ - δ with hb'
  have ha'Θ : a' ∈ Theta (c₀ : ℝ) d₀ := by rw [hΘ]; constructor <;> linarith
  have hb'Θ : b' ∈ Theta (c₀ : ℝ) d₀ := by rw [hΘ]; constructor <;> linarith
  set κ := 1 - max (2 * a' ^ 2) (2 * b' ^ 2) with hκ
  have hκ0 : 0 < κ := by
    have := ha'Θ.1; have := hb'Θ.1
    have : max (2 * a' ^ 2) (2 * b' ^ 2) < 1 := max_lt (by linarith) (by linarith)
    linarith
  have hκ1 : κ ≤ 1 := by
    have : 0 ≤ max (2 * a' ^ 2) (2 * b' ^ 2) := le_max_of_le_left (by positivity)
    linarith
  set A₀ := (8 * |((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ)| * (2 * c₀ + 4 * d₀) / κ) ^ 2 with hA₀
  have hA₀0 : 0 ≤ A₀ := sq_nonneg _
  refine ⟨tauOf (c₀ : ℝ) d₀ a', tauOf_pos ha'Θ, η, hη0, A₀, hA₀0, ?_⟩
  -- the limits
  have L1 := tendsto_weighted_conicRegion hd hdc hΔ (a := θ₁) (b := a') (by linarith) le_rfl
    (by linarith)
  have L2 := tendsto_weighted_conicRegion hd hdc hΔ (a := b') (b := θ₂) (by linarith)
    (by linarith) le_rfl
  have L4 := tendsto_departures_nu hσ hS hS0 h0
  have L3 : Tendsto (fun X : ℝ => ((departures 1 S (η * X)).card : ℝ) / X) atTop
      (𝓝 (η * ν)) := by
    have := (L4.comp (tendsto_id.const_mul_atTop hη0)).const_mul η
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with X hX
    simp only [Function.comp, id]
    field_simp
  have I1 := integral_inv_C0_le (c₀ := (c₀ : ℝ)) (d₀ := (d₀ : ℝ)) (a := θ₁) (b := a')
    (by linarith) hm (fun θ hθ => hg θ ⟨hθ.1, by linarith [hθ.2]⟩)
  have I2 := integral_inv_C0_le (c₀ := (c₀ : ℝ)) (d₀ := (d₀ : ℝ)) (a := b') (b := θ₂)
    (by linarith) hm (fun θ hθ => hg θ ⟨by linarith [hθ.1], hθ.2⟩)
  set bnd := W / 2 * (∫ θ in θ₁..a', 1 / C0 c₀ d₀ θ) + W / 2 * (∫ θ in b'..θ₂, 1 / C0 c₀ d₀ θ) +
    η * ν with hbnd
  have hbnd_lt : bnd < 7 / 8 * (ε * ν) := by
    have e1 : W / 2 * (∫ θ in θ₁..a', 1 / C0 c₀ d₀ θ) ≤ W / 2 * (δ / m) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : a' - θ₁ = δ := by rw [ha']; ring
      rwa [this] at I1
    have e2 : W / 2 * (∫ θ in b'..θ₂, 1 / C0 c₀ d₀ θ) ≤ W / 2 * (δ / m) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : θ₂ - b' = δ := by rw [hb']; ring
      rwa [this] at I2
    have e3 : W * (δ / m) ≤ ε * ν / 4 := by
      rw [mul_div_assoc', div_le_iff₀ hm]
      have := mul_le_mul_of_nonneg_left hδ2 hW.le
      rw [mul_div_assoc', le_div_iff₀ (by positivity)] at this
      nlinarith
    have e4 : η * ν = ε * ν / 2 := by rw [hη]; ring
    have : 0 < ε * ν := by positivity
    linarith
  have Lsum := (L1.add L2).add L3
  have ev1 := Lsum.eventually (gt_mem_nhds hbnd_lt)
  have ev2 := L4.eventually (lt_mem_nhds (by linarith : 7 / 8 * ν < ν))
  have ev4 := eventually_ge_atTop (max (1 / m) (1 / (m * η)))
  filter_upwards [ev1, ev2, ev4] with X hX1 hX2 hX4
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) (le_trans (le_max_left _ _) hX4)
  have hmX : 1 ≤ m * X := by
    have := le_trans (le_max_left _ _) hX4
    rw [div_le_iff₀ hm] at this; linarith
  have hmηX : 1 ≤ m * (η * X) := by
    have := le_trans (le_max_right _ _) hX4
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have hbijX := paramSet_bijOn hσ hS hS0 h0 hm hg hmX
  have hmemX := mem_paramSet hd hdc hΔ hm hg hmX
  have hmemηX := mem_paramSet hd hdc hΔ hm hg hmηX
  set P := paramSet c₀ d₀ X with hP
  set φ := fun x : ℕ × ℤ => param c₀ d₀ u₀ ((x.1 : ℤ), x.2) with hφ
  set gp : ℕ × ℤ → Prop := fun x => a' ≤ (x.2 : ℝ) / x.1 ∧ (x.2 : ℝ) / x.1 ≤ b' ∧
    η * X ≤ ((Cof c₀ d₀ x.1 x.2 / hOf c₀ d₀ x.1 x.2 : ℤ) : ℝ) with hgp
  set good := P.filter gp with hgood
  refine ⟨good.image φ, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    exact hbijX.mapsTo (mem_filter.1 hx).1
  · -- the count
    have hcardA : (good.image φ).card = good.card :=
      card_image_of_injOn (hbijX.injOn.mono (by intro x hx; exact (mem_filter.1 hx).1))
    have hcardD : (departures 1 S X).card = P.card :=
      card_departures_eq_paramSet hσ hS hS0 h0 hm hg hmX
    have hsplit := card_filter_add_card_filter_not (s := P) gp
    set F1 := P.filter (fun x : ℕ × ℤ => (x.2 : ℝ) / x.1 < a')
    set F2 := P.filter (fun x : ℕ × ℤ => b' < (x.2 : ℝ) / x.1)
    set F3 := P.filter (fun x : ℕ × ℤ =>
      ((Cof c₀ d₀ x.1 x.2 / hOf c₀ d₀ x.1 x.2 : ℤ) : ℝ) ≤ η * X)
    have hbad : P.filter (fun x => ¬ gp x) ⊆ F1 ∪ F2 ∪ F3 := by
      intro x hx
      rw [mem_filter] at hx
      obtain ⟨hxP, hng⟩ := hx
      simp only [hgp, not_and_or, not_le] at hng
      rw [mem_union, mem_union]
      rcases hng with h | h | h
      · exact Or.inl (Or.inl (mem_filter.2 ⟨hxP, h⟩))
      · exact Or.inl (Or.inr (mem_filter.2 ⟨hxP, h⟩))
      · exact Or.inr (mem_filter.2 ⟨hxP, h.le⟩)
    have hF1 : F1.card ≤ ∑ κ ∈ primClasses (modulus c₀ d₀),
        (conicRegion (C0 c₀ d₀) θ₁ a' (classWeight c₀ d₀ (modulus c₀ d₀) κ * X) (modulus c₀ d₀)
          κ.1 κ.2).card :=
      (card_le_card (filter_slope_lt_subset X a')).trans card_biUnion_le
    have hF2 : F2.card ≤ ∑ κ ∈ primClasses (modulus c₀ d₀),
        (conicRegion (C0 c₀ d₀) b' θ₂ (classWeight c₀ d₀ (modulus c₀ d₀) κ * X) (modulus c₀ d₀)
          κ.1 κ.2).card :=
      (card_le_card (filter_slope_gt_subset X b')).trans card_biUnion_le
    have hF3 : F3.card ≤ (departures 1 S (η * X)).card := by
      rw [card_departures_eq_paramSet hσ hS hS0 h0 hm hg hmηX]
      apply card_le_card
      intro x hx
      rw [mem_filter] at hx
      obtain ⟨hxP, hle⟩ := hx
      rw [hmemηX]
      exact ⟨((hmemX x).1 hxP).1, hle⟩
    have hbadc : (P.filter (fun x => ¬ gp x)).card ≤ F1.card + F2.card + F3.card :=
      (card_le_card hbad).trans ((card_union_le _ _).trans (by
        have := card_union_le F1 F2; omega))
    -- reals
    have r1 : ((P.filter (fun x => ¬ gp x)).card : ℝ) <
        7 / 8 * (ε * ν) * X := by
      have k : ((P.filter (fun x => ¬ gp x)).card : ℝ) ≤
          (∑ κ ∈ primClasses (modulus c₀ d₀), ((conicRegion (C0 c₀ d₀) θ₁ a'
            (classWeight c₀ d₀ (modulus c₀ d₀) κ * X) (modulus c₀ d₀) κ.1 κ.2).card : ℝ)) +
          (∑ κ ∈ primClasses (modulus c₀ d₀), ((conicRegion (C0 c₀ d₀) b' θ₂
            (classWeight c₀ d₀ (modulus c₀ d₀) κ * X) (modulus c₀ d₀) κ.1 κ.2).card : ℝ)) +
          ((departures 1 S (η * X)).card : ℝ) := by
        have := hbadc.trans (add_le_add (add_le_add hF1 hF2) hF3)
        exact_mod_cast this
      have k2 := hX1
      rw [← add_div, ← add_div, div_lt_iff₀ hX0] at k2
      linarith
    have r2 : 7 / 8 * ν * X < ((departures 1 S X).card : ℝ) := by
      have := hX2
      rwa [lt_div_iff₀ hX0] at this
    have r3 : ((departures 1 S X).card : ℝ) = good.card + (P.filter (fun x => ¬ gp x)).card := by
      rw [hcardD]; exact_mod_cast hsplit.symm
    rw [hcardA]
    have r4 : ε * (7 / 8 * ν * X) < ε * ((departures 1 S X).card : ℝ) :=
      mul_lt_mul_of_pos_left r2 hε
    have r5 : 7 / 8 * (ε * ν) * X = ε * (7 / 8 * ν * X) := by ring
    linarith
  · -- the anchor data
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    rw [mem_filter] at hx
    obtain ⟨hxP, hxa, hxb, hxc⟩ := hx
    obtain ⟨hadm, -⟩ := (hmemX x).1 hxP
    have hθ := theta_bound hadm.1 hxa hxb
    rw [show max (2 * a' ^ 2) (2 * b' ^ 2) = 1 - κ by rw [hκ]; ring] at hθ
    have hC : 0 < Cof c₀ d₀ x.1 x.2 := hadm.2.2.2.1.trans hadm.2.2.2.2.1
    refine ⟨?_, hxc, ?_⟩
    · show tauOf (c₀ : ℝ) d₀ a' ≤ ((param c₀ d₀ u₀ ((x.1 : ℤ), x.2)).2.1 : ℝ) /
        (param c₀ d₀ u₀ ((x.1 : ℤ), x.2)).1
      have htau := tau_param (u₀ := u₀) hadm.1 hC
      have hcast : (((x.1 : ℤ) : ℝ)) = (x.1 : ℝ) := Int.cast_natCast _
      rw [hcast] at htau
      rw [htau]
      have hθx : (x.2 : ℝ) / x.1 ∈ Theta (c₀ : ℝ) d₀ := by
        rw [hΘ]; exact ⟨by linarith, by linarith⟩
      exact tauOf_le hΔpos ha'Θ hθx hxa
    · intro x' hx' hne
      rw [mem_departures hσ hS0] at hx'
      obtain ⟨v', hv', hv'eq⟩ := (param_bijOn hσ hS hS0 h0).surjOn hx'.1
      have hcc := cc_le_K1_sq (u₀ := u₀) hd hdc hΔ hadm hv' hκ0 hκ1 hθ
        (by rw [hv'eq]; exact fun h => hne h.symm)
      rw [hv'eq] at hcc
      exact hcc


/-! ### The largest component of `G^D_μ` -/

/-- `C_D(μ)`: the size of the largest component of `G^D_μ`. -/
noncomputable def CDcount (σ S : ℤ) (X μ : ℝ) : ℕ := by
  classical
  exact (departures σ S X).sup fun x =>
    ((departures σ S X).filter fun y => (graphD σ S X μ).Reachable x y).card

/-- `C_D ≤ V_D + 1`. -/
lemma CDcount_le (σ S : ℤ) (X μ : ℝ) : CDcount σ S X μ ≤ VDcount σ S X μ + 1 := by
  classical
  unfold CDcount VDcount
  apply Finset.sup_le
  intro x hx
  set R := (departures σ S X).filter fun y => (graphD σ S X μ).Reachable x y
  by_cases h : R.card ≤ 1
  · omega
  · have hsub : R ⊆ (departures σ S X).filter fun x => ∃ y, (graphD σ S X μ).Adj x y := by
      intro w hw
      rw [mem_filter] at hw ⊢
      refine ⟨hw.1, ?_⟩
      obtain ⟨u, hu, huw⟩ := Finset.exists_mem_ne (not_le.1 h) w
      have hxu := (mem_filter.1 hu).2
      have hwu : (graphD σ S X μ).Reachable w u := hw.2.symm.trans hxu
      obtain ⟨p⟩ := hwu
      cases p with
      | nil => exact absurd rfl huw
      | cons hadj _ => exact ⟨_, hadj⟩
    have := card_le_card hsub
    convert this.trans (Nat.le_succ _) using 2

lemma tau_lt_one {σ S : ℤ} {X : ℝ} {y : ℤ × ℤ × ℤ} (hy : y ∈ departures σ S X) :
    (y.2.1 : ℝ) / y.1 < 1 := by
  classical
  unfold departures at hy
  have h := (Finset.mem_filter.1 hy).2
  have h1 : (0 : ℝ) < y.1 := by exact_mod_cast h.pos_d.trans h.lt_c
  have h2 : (y.2.1 : ℝ) < y.1 := by exact_mod_cast h.lt_c
  rwa [div_lt_one h1]

/-- **`V_D - C_D ≤ εN_S`** at `μX/log X`, for `X` large. -/
theorem VD_sub_CD_le {S c₀ d₀ u₀ : ℤ} (hS : Squarefree S) (hS0 : 0 < S)
    (h0 : IsDeparture 1 S c₀ d₀ u₀) {μ : ℝ} (hμ : 0 < μ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X in atTop, (VDcount 1 S X (μ * X / Real.log X) : ℝ) ≤
      CDcount 1 S X (μ * X / Real.log X) + ε * (departures 1 S X).card := by
  classical
  have hσ : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := Or.inl rfl
  obtain ⟨t₀, ht₀, η, hη, A₀, hA₀, hev⟩ := one_component_strong hS hS0 h0 hε
  have hc₀ : ∀ᶠ X in atTop, ((c₀, d₀, u₀) : ℤ × ℤ × ℤ) ∈ departures 1 S X := by
    filter_upwards [eventually_ge_atTop (c₀ : ℝ)] with X hX
    rw [mem_departures hσ hS0]
    exact ⟨h0, hX⟩
  have hc₀r : (0 : ℝ) < c₀ := by exact_mod_cast h0.pos_d.trans h0.lt_c
  have hL : Tendsto (fun X : ℝ => (Real.log X)⁻¹) atTop (𝓝 0) :=
    Real.tendsto_log_atTop.inv_tendsto_atTop
  have Esmall : ∀ᶠ X : ℝ in atTop,
      c₀ * A₀ * μ / (2 * t₀ ^ 2 * η) * (Real.log X)⁻¹ ≤ 1 := by
    have := hL.const_mul (c₀ * A₀ * μ / (2 * t₀ ^ 2 * η))
    rw [mul_zero] at this
    exact this.eventually_le_const one_pos
  filter_upwards [hev, hc₀, Esmall, eventually_gt_atTop 1] with X hX hx₀ hsm hX1
  have hX0 : 0 < X := by linarith
  have hlog : 0 < Real.log X := Real.log_pos hX1
  obtain ⟨A, hA, hcard, hprop⟩ := hX
  set M := μ * X / Real.log X with hM
  have hM0 : 0 < M := by positivity
  set D := departures 1 S X with hD
  set G := graphD 1 S X M with hG
  have hsm' : c₀ * A₀ * M ≤ 2 * t₀ ^ 2 * η * X := by
    have e : c₀ * A₀ * M / (2 * t₀ ^ 2 * η * X) =
        c₀ * A₀ * μ / (2 * t₀ ^ 2 * η) * (Real.log X)⁻¹ := by
      rw [hM]; field_simp
    rw [← e, div_le_one (by positivity)] at hsm
    exact hsm
  -- the non-isolated members of `A` are reachable from `x₀`
  have hreach : A.filter (fun x => ∃ y, G.Adj x y) ⊆
      D.filter (fun y => G.Reachable (c₀, d₀, u₀) y) := by
    intro x hx
    rw [mem_filter] at hx ⊢
    obtain ⟨hxA, y, hxy⟩ := hx
    refine ⟨hA hxA, ?_⟩
    obtain ⟨hxD, hyD, hne, hDxy⟩ := hxy
    obtain ⟨hτx, hcx, hcc⟩ := hprop x hxA
    obtain ⟨hx1, hx2⟩ := mem_departures_facts hxD
    obtain ⟨hy1, hy2⟩ := mem_departures_facts hyD
    have hyx : G.Adj y x := ⟨hyD, hxD, hne.symm, by rw [Dist_comm]; exact hDxy⟩
    by_cases hy : y = (c₀, d₀, u₀)
    · rw [← hy]
      exact hyx.reachable
    · -- `K₁(x, y) ≤ M/(2t₀)`
      have hτy : (0 : ℝ) ≤ (y.2.1 : ℝ) / y.1 := by
        have : (0 : ℝ) ≤ y.2.1 := by exact_mod_cast hy2
        have : (0 : ℝ) < y.1 := by exact_mod_cast hy1
        positivity
      have hK0 := K1_nonneg x y
      have hDeq := Dist_eq_K1 hx1 hy1 hx2 hy2
      have hK1 : 2 * t₀ * K1 x y ≤ M := by
        have : 2 * K1 x y * t₀ ≤ 2 * K1 x y * ((x.2.1 : ℝ) / x.1 + (y.2.1 : ℝ) / y.1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      -- `c_y ≤ A₀ K₁²/(ηX)`
      have hcy := hcc y hyD (fun h => hne h.symm)
      have hy1r : (0 : ℝ) ≤ y.1 := by exact_mod_cast hy1.le
      have k1 : η * X * y.1 ≤ A₀ * K1 x y ^ 2 :=
        le_trans (mul_le_mul_of_nonneg_right hcx hy1r) hcy
      have k2 : (2 * t₀) ^ 2 * (A₀ * K1 x y ^ 2) ≤ A₀ * M ^ 2 := by
        have : (2 * t₀ * K1 x y) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by positivity) hK1 2
        nlinarith
      -- `D(x₀, y) < 2c₀ c_y ≤ M`
      have hbase := K1_base_lt (c := y.1) (d := y.2.1) (u := y.2.2) h0
        ((mem_departures hσ hS0).1 hyD).1
      have hτ0 : (d₀ : ℝ) / c₀ < 1 := by
        rw [div_lt_one hc₀r]; exact_mod_cast h0.lt_c
      have hτy1 := tau_lt_one hyD
      have hD0 := Dist_eq_K1 (x := ((c₀, d₀, u₀) : ℤ × ℤ × ℤ)) (y := y)
        (h0.pos_d.trans h0.lt_c) hy1 h0.pos_d.le hy2
      simp only at hD0
      have hK0y := K1_nonneg ((c₀, d₀, u₀) : ℤ × ℤ × ℤ) y
      have k3 : Dist (c₀, d₀, u₀) y ≤ 2 * c₀ * y.1 := by
        rw [hD0]
        have : (d₀ : ℝ) / c₀ + (y.2.1 : ℝ) / y.1 ≤ 2 := by linarith
        calc 2 * K1 (c₀, d₀, u₀) y * ((d₀ : ℝ) / c₀ + (y.2.1 : ℝ) / y.1)
            ≤ 2 * K1 (c₀, d₀, u₀) y * 2 := mul_le_mul_of_nonneg_left this (by positivity)
          _ ≤ 2 * ((c₀ : ℝ) * y.1 / 2) * 2 := by
            have := hbase.le
            nlinarith
          _ = 2 * c₀ * y.1 := by ring
      have k4 : 2 * c₀ * y.1 ≤ M := by
        have hηX : 0 < η * X := by positivity
        have e1 : 2 * c₀ * y.1 * (η * X) * (2 * t₀) ^ 2 ≤ 2 * c₀ * (A₀ * M ^ 2) := by
          have := mul_le_mul_of_nonneg_left k1 (by positivity : (0 : ℝ) ≤ 2 * c₀)
          have := mul_le_mul_of_nonneg_left k2 (by positivity : (0 : ℝ) ≤ 2 * c₀)
          nlinarith
        have e2 : 2 * c₀ * (A₀ * M ^ 2) ≤ M * (2 * (2 * t₀ ^ 2 * η * X)) := by
          have := mul_le_mul_of_nonneg_left hsm' (by positivity : (0 : ℝ) ≤ 2 * M)
          nlinarith
        have e3 : 2 * c₀ * y.1 * ((η * X) * (2 * t₀) ^ 2) ≤ M * ((η * X) * (2 * t₀) ^ 2) := by
          nlinarith
        exact le_of_mul_le_mul_right e3 (by positivity)
      have hadj : G.Adj (c₀, d₀, u₀) y := ⟨hx₀, hyD, fun h => hy h.symm, k3.trans k4⟩
      exact hadj.reachable.trans hyx.reachable
  have hC : (D.filter (fun y => G.Reachable (c₀, d₀, u₀) y)).card ≤ CDcount 1 S X M := by
    unfold CDcount
    exact Finset.le_sup (f := fun x => (D.filter fun y => G.Reachable x y).card) hx₀
  have hV : D.filter (fun x => ∃ y, G.Adj x y) ⊆
      A.filter (fun x => ∃ y, G.Adj x y) ∪ (D \ A) := by
    intro x hx
    rw [mem_filter] at hx
    by_cases hxA : x ∈ A
    · exact mem_union_left _ (mem_filter.2 ⟨hxA, hx.2⟩)
    · exact mem_union_right _ (mem_sdiff.2 ⟨hx.1, hxA⟩)
  have hcardV : VDcount 1 S X M ≤
      (A.filter (fun x => ∃ y, G.Adj x y)).card + (D \ A).card := by
    unfold VDcount
    exact (card_le_card hV).trans (card_union_le _ _)
  have hsd := card_sdiff_add_card_eq_card hA
  have r1 : (VDcount 1 S X M : ℝ) ≤ CDcount 1 S X M + (D \ A).card := by
    have := (card_le_card hreach).trans hC
    have : VDcount 1 S X M ≤ CDcount 1 S X M + (D \ A).card := by omega
    exact_mod_cast this
  have r2 : ((D \ A).card : ℝ) + A.card = D.card := by exact_mod_cast hsd
  linarith

/-- **One component for `G^D_μ`**: `(V_D - C_D)/N_S → 0` at `μX/log X`. -/
theorem tendsto_VD_sub_CD {S c₀ d₀ u₀ : ℤ} (hS : Squarefree S) (hS0 : 0 < S)
    (h0 : IsDeparture 1 S c₀ d₀ u₀) {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun X => ((VDcount 1 S X (μ * X / Real.log X) : ℝ) -
      CDcount 1 S X (μ * X / Real.log X)) / (departures 1 S X).card) atTop (𝓝 0) := by
  have hN := tendsto_card_departures (Or.inl rfl) hS hS0 h0
  rw [tendsto_order]
  constructor
  · intro a ha
    have h1 : Tendsto (fun X => (-1 : ℝ) / (departures 1 S X).card) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hN
    filter_upwards [h1.eventually (lt_mem_nhds ha), hN.eventually_gt_atTop 0] with X hX hNpos
    have hle : (-1 : ℝ) ≤ (VDcount 1 S X (μ * X / Real.log X) : ℝ) -
        CDcount 1 S X (μ * X / Real.log X) := by
      have := CDcount_le 1 S X (μ * X / Real.log X)
      have : (CDcount 1 S X (μ * X / Real.log X) : ℝ) ≤
          VDcount 1 S X (μ * X / Real.log X) + 1 := by exact_mod_cast this
      linarith
    exact lt_of_lt_of_le hX (div_le_div_of_nonneg_right hle hNpos.le)
  · intro b hb
    filter_upwards [VD_sub_CD_le hS hS0 h0 hμ (half_pos hb), hN.eventually_gt_atTop 0]
      with X hX hNpos
    rw [div_lt_iff₀ hNpos]
    nlinarith

/-- **Corollary 5.1, components**: `C_D(μX/log X)/N_S(X) → H_S(μ/√2)`. -/
theorem tendsto_CD_HS {S c₀ d₀ u₀ : ℤ} (hS : Squarefree S) (hS0 : 0 < S)
    (h0 : IsDeparture 1 S c₀ d₀ u₀) {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun X : ℝ => (CDcount 1 S X (μ * X / Real.log X) : ℝ) / (departures 1 S X).card)
      atTop (𝓝 (HS c₀ d₀ (μ / √2))) := by
  have h := (tendsto_VD_HS hS hS0 h0 hμ).sub (tendsto_VD_sub_CD hS hS0 h0 hμ)
  rw [sub_zero] at h
  refine h.congr' (Eventually.of_forall fun X => ?_)
  simp only
  ring

/-! ### The threshold `Q_D(r)` -/

lemma graphD_mono (σ S : ℤ) (X : ℝ) {μ μ' : ℝ} (h : μ ≤ μ') :
    graphD σ S X μ ≤ graphD σ S X μ' :=
  fun _ _ hxy => ⟨hxy.1, hxy.2.1, hxy.2.2.1, hxy.2.2.2.trans h⟩

/-- `C_D(μ)` is non-decreasing in `μ`. -/
lemma CDcount_mono (σ S : ℤ) (X : ℝ) {μ μ' : ℝ} (h : μ ≤ μ') :
    CDcount σ S X μ ≤ CDcount σ S X μ' := by
  classical
  unfold CDcount
  apply Finset.sup_mono_fun
  intro x _
  apply card_le_card
  intro y hy
  rw [mem_filter] at hy ⊢
  exact ⟨hy.1, hy.2.mono (graphD_mono σ S X h)⟩

/-- The threshold `Q_D(r) = inf{μ ≥ 0 : C_D(μ) ≥ r N_S(X)}`. -/
noncomputable def QD (S : ℤ) (X r : ℝ) : ℝ :=
  sInf {μ : ℝ | 0 ≤ μ ∧ r * (departures 1 S X).card ≤ CDcount 1 S X μ}

/-- `C_D(lX/log X)/N_S → F₊(ν_S l/√2)`. -/
lemma tendsto_CD_F {S c₀ d₀ u₀ : ℤ} (hS : Squarefree S) (hS0 : 0 < S)
    (h0 : IsDeparture 1 S c₀ d₀ u₀) {l : ℝ} (hl : 0 < l) :
    Tendsto (fun X : ℝ => (CDcount 1 S X (l * X / Real.log X) : ℝ) / (departures 1 S X).card)
      atTop (𝓝 (Fsigma 1 (nuS 1 c₀ d₀ * (l / √2)))) := by
  have hν := nuS_pos (Or.inl rfl) hS0 h0
  rw [Fplus_eq_HS c₀ d₀ (by positivity)]
  exact tendsto_CD_HS hS hS0 h0 hl

/-- **Corollary 5.1, threshold**: `Q_D(r) log X/X → √2 F₊⁻¹(r)/ν_S`. -/
theorem tendsto_QD {S c₀ d₀ u₀ : ℤ} (hS : Squarefree S) (hS0 : 0 < S)
    (h0 : IsDeparture 1 S c₀ d₀ u₀) {r z : ℝ} (hz : 0 < z) (hFz : Fsigma 1 z = r) :
    Tendsto (fun X : ℝ => QD S X r * Real.log X / X) atTop (𝓝 (√2 * z / nuS 1 c₀ d₀)) := by
  have hσ : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := Or.inl rfl
  have hν := nuS_pos hσ hS0 h0
  have hs2 : (0 : ℝ) < √2 := by positivity
  set mr := √2 * z / nuS 1 c₀ d₀ with hmr
  have hmr0 : 0 < mr := by positivity
  have hN := tendsto_card_departures hσ hS hS0 h0
  -- above the threshold
  have hin : ∀ l, mr < l → ∀ᶠ X in atTop, r * (departures 1 S X).card <
      CDcount 1 S X (l * X / Real.log X) := by
    intro l hl
    have hl0 : 0 < l := hmr0.trans hl
    have hzl : z < nuS 1 c₀ d₀ * (l / √2) := by
      rw [hmr, div_lt_iff₀ hν] at hl
      rw [mul_div_assoc', lt_div_iff₀ hs2]
      linarith
    have hF : r < Fsigma 1 (nuS 1 c₀ d₀ * (l / √2)) := by
      rw [← hFz]
      exact Fsigma_strictMonoOn hσ (Set.mem_Ici.2 hz.le) (Set.mem_Ici.2 (by positivity)) hzl
    filter_upwards [(tendsto_CD_F hS hS0 h0 hl0).eventually (lt_mem_nhds hF),
      hN.eventually_gt_atTop 0] with X hX hNX
    rwa [lt_div_iff₀ hNX] at hX
  have hup : ∀ l, mr < l → ∀ᶠ X in atTop, QD S X r * Real.log X / X ≤ l := by
    intro l hl
    have hl0 : 0 < l := hmr0.trans hl
    filter_upwards [hin l hl, eventually_gt_atTop 1] with X hX hX1
    have hL : 0 < Real.log X := Real.log_pos hX1
    have hX0 : 0 < X := by linarith
    have hQ : QD S X r ≤ l * X / Real.log X :=
      csInf_le ⟨0, fun μ hμ => hμ.1⟩ ⟨by positivity, hX.le⟩
    rw [div_le_iff₀ hX0]
    calc QD S X r * Real.log X ≤ l * X / Real.log X * Real.log X :=
          mul_le_mul_of_nonneg_right hQ hL.le
      _ = l * X := by field_simp
  -- below the threshold
  have hlow : ∀ l, 0 < l → l < mr → ∀ᶠ X in atTop, l ≤ QD S X r * Real.log X / X := by
    intro l hl0 hl
    have hzl : nuS 1 c₀ d₀ * (l / √2) < z := by
      rw [hmr, lt_div_iff₀ hν] at hl
      rw [mul_div_assoc', div_lt_iff₀ hs2]
      linarith
    have hνl : 0 < nuS 1 c₀ d₀ * (l / √2) := by positivity
    have hF : Fsigma 1 (nuS 1 c₀ d₀ * (l / √2)) < r := by
      rw [← hFz]
      exact Fsigma_strictMonoOn hσ (Set.mem_Ici.2 hνl.le) (Set.mem_Ici.2 (hνl.trans hzl).le) hzl
    filter_upwards [(tendsto_CD_F hS hS0 h0 hl0).eventually (gt_mem_nhds hF),
      hN.eventually_gt_atTop 0, hin (mr + 1) (by linarith), eventually_gt_atTop 1]
      with X hX hNX hX2 hX1
    have hL : 0 < Real.log X := Real.log_pos hX1
    have hX0 : 0 < X := by linarith
    rw [div_lt_iff₀ hNX] at hX
    have hne : {μ : ℝ | 0 ≤ μ ∧ r * (departures 1 S X).card ≤ CDcount 1 S X μ}.Nonempty :=
      ⟨_, by positivity, hX2.le⟩
    have hQ : l * X / Real.log X ≤ QD S X r := by
      apply le_csInf hne
      intro μ hμ
      by_contra hcon
      have hle := CDcount_mono 1 S X (not_le.1 hcon).le
      have hle' : (CDcount 1 S X μ : ℝ) ≤ CDcount 1 S X (l * X / Real.log X) := by
        exact_mod_cast hle
      linarith [hμ.2]
    rw [le_div_iff₀ hX0]
    calc l * X = l * X / Real.log X * Real.log X := by field_simp
      _ ≤ QD S X r * Real.log X := mul_le_mul_of_nonneg_right hQ hL.le
  rw [tendsto_order]
  constructor
  · intro a ha
    have hl0 : 0 < max ((a + mr) / 2) (mr / 2) := lt_of_lt_of_le (half_pos hmr0) (le_max_right _ _)
    have hllr : max ((a + mr) / 2) (mr / 2) < mr := max_lt (by linarith) (half_lt_self hmr0)
    filter_upwards [hlow _ hl0 hllr] with X hX
    have : a < max ((a + mr) / 2) (mr / 2) := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    linarith
  · intro b hb
    filter_upwards [hup ((mr + b) / 2) (by linarith)] with X hX
    linarith

/-- **Corollary 5.1 (the factor `√2`)**: `Q_D(r)/K_r(X) → √2` for `0 < r < 1`
(with `z = F₊⁻¹(r)`). -/
theorem tendsto_QD_div_Kthr {S c₀ d₀ u₀ : ℤ} (hS : Squarefree S) (hS0 : 0 < S)
    (h0 : IsDeparture 1 S c₀ d₀ u₀) {r z : ℝ} (hz : 0 < z) (hFz : Fsigma 1 z = r) :
    Tendsto (fun X : ℝ => QD S X r / Kthr 1 S X r) atTop (𝓝 √2) := by
  have hν := nuS_pos (Or.inl rfl) hS0 h0
  have h := (tendsto_QD hS hS0 h0 hz hFz).div (tendsto_threshold (Or.inl rfl) hS hS0 h0 hz hFz)
    (div_pos hz hν).ne'
  have e : √2 * z / nuS 1 c₀ d₀ / (z / nuS 1 c₀ d₀) = √2 := by field_simp
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with X hX
  have hL : 0 < Real.log X := Real.log_pos hX
  have hX0 : 0 < X := by linarith
  show QD S X r * Real.log X / X / ((Kthr 1 S X r : ℝ) * Real.log X / X) = QD S X r / Kthr 1 S X r
  rw [show QD S X r * Real.log X / X = QD S X r * (Real.log X / X) by ring,
    show (Kthr 1 S X r : ℝ) * Real.log X / X = (Kthr 1 S X r : ℝ) * (Real.log X / X) by ring,
    mul_div_mul_right _ _ (div_pos hL hX0).ne']

end ConicFarey
