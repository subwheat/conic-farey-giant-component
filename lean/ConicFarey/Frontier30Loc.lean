import ConicFarey.Frontier30Comp

/-!
# Brick Q25: Corollary 5.2, localisation of the exceptions in the angle

With `τ = d/c = sin φ/√2`, the angle `φ = π/6` is `τ = 1/(2√2)` (that is `8d² = c²`).  Up to
`o(N_S)` exceptions, a departure of `C_D \ C₁` has `φ < π/6`, and a departure of `C₁ \ C_D` has
`φ > π/6`: for every `t > 1/(2√2)`, `#{x ∈ C_D \ C₁ : τ_x ≥ t} = o(N_S)` (`tendsto_localise_D`),
and for every `t < 1/(2√2)`, `#{x ∈ C₁ \ C_D : τ_x ≤ t} = o(N_S)` (`tendsto_localise_K`).

The argument is deterministic on the vertices with `c ≫ X` (Proposition 4.1): at such a vertex,
`D = (4τ + O(1/log X)) K₁`, so above the angle the `D`-test at `Q_D(r) ≈ √2 λ X/log X` implies the
`K₁`-test at `K_r ≈ λX/log X`, and below the angle the converse holds; the active vertices outside
the largest components are `o(N_S)` (Theorem 1.2 and `VD_sub_CD_le_gen`).
-/

open Set Filter Topology Real MeasureTheory

namespace ConicFarey

/-- A small `e ∈ (0, 1)` keeping a continuous function positive. -/
lemma exists_small_e {f : ℝ → ℝ} (hf : Continuous f) (h0 : 0 < f 0) :
    ∃ e, 0 < e ∧ e < 1 ∧ 0 < f e := by
  have hev := ((hf.tendsto 0).eventually (lt_mem_nhds h0)).and
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨e, ⟨h1, h2⟩, h3⟩ :=
    ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and self_mem_nhdsWithin).exists
  exact ⟨e, h3, h2, h1⟩

lemma eventually_QD_bounds {S c₀ d₀ u₀ : ℤ} (hS : Squarefree S) (hS0 : 0 < S)
    (h0 : IsDeparture 1 S c₀ d₀ u₀) {r z : ℝ} (hz : 0 < z) (hFz : Fsigma 1 z = r) :
    ∀ᶠ X in atTop, 0 < QD S X r ∧
      QD S X r ≤ 2 * (√2 * (z / nuS 1 c₀ d₀)) * X / Real.log X := by
  have hν := nuS_pos (Or.inl rfl) hS0 h0
  have hs2 : (0 : ℝ) < √2 := by positivity
  have hlam : 0 < z / nuS 1 c₀ d₀ := div_pos hz hν
  have hQ := tendsto_QD hS hS0 h0 hz hFz
  have hQ' : √2 * z / nuS 1 c₀ d₀ = √2 * (z / nuS 1 c₀ d₀) := by ring
  rw [hQ'] at hQ
  have hQup : ∀ᶠ X in atTop, QD S X r * Real.log X / X < 2 * (√2 * (z / nuS 1 c₀ d₀)) :=
    (tendsto_order.1 hQ).2 _ (by nlinarith [mul_pos hs2 hlam])
  have hQlow : ∀ᶠ X in atTop, √2 * (z / nuS 1 c₀ d₀) / 2 < QD S X r * Real.log X / X :=
    (tendsto_order.1 hQ).1 _ (by nlinarith [mul_pos hs2 hlam])
  filter_upwards [hQup, hQlow, eventually_gt_atTop 1] with X h1 h2 hX
  have hL := Real.log_pos hX
  have hX0 : 0 < X := by linarith
  rw [lt_div_iff₀ hX0] at h2
  rw [div_lt_iff₀ hX0] at h1
  constructor
  · have : 0 < √2 * (z / nuS 1 c₀ d₀) / 2 * X := by positivity
    by_contra hc
    have hq := not_lt.1 hc
    nlinarith
  · rw [le_div_iff₀ hL]; linarith

/-- Most departures have `c ≥ ηX`: `|D \ A| ≤ εN` for the set `A` of Proposition 4.1. -/
lemma eventually_large_c {S c₀ d₀ u₀ : ℤ} (hS : Squarefree S) (hS0 : 0 < S)
    (h0 : IsDeparture 1 S c₀ d₀ u₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ᶠ X in atTop, ∃ A ⊆ departures 1 S X,
      (((departures 1 S X) \ A).card : ℝ) ≤ ε * (departures 1 S X).card ∧
      ∀ x ∈ A, η * X ≤ x.1 := by
  obtain ⟨t₀, -, η, hη, A₀, -, hev⟩ := one_component_strong hS hS0 h0 hε
  refine ⟨η, hη, ?_⟩
  filter_upwards [hev] with X hX
  obtain ⟨A, hA, hcard, hprop⟩ := hX
  refine ⟨A, hA, ?_, fun x hx => (hprop x hx).2.1⟩
  have h := Finset.card_sdiff_add_card_eq_card hA
  have h' : (((departures 1 S X) \ A).card : ℝ) + A.card = (departures 1 S X).card := by
    exact_mod_cast h
  linarith

lemma tendsto_Kthr_div {S c₀ d₀ u₀ : ℤ} (hS : Squarefree S) (hS0 : 0 < S)
    (h0 : IsDeparture 1 S c₀ d₀ u₀) {r z : ℝ} (hz : 0 < z) (hFz : Fsigma 1 z = r) :
    Tendsto (fun X => (Kthr 1 S X r : ℝ) / X) atTop (𝓝 0) := by
  have hK := tendsto_threshold (Or.inl rfl) hS hS0 h0 hz hFz
  have h := hK.mul Real.tendsto_log_atTop.inv_tendsto_atTop
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with X hX
  have hL : 0 < Real.log X := Real.log_pos hX
  simp only [Pi.inv_apply]
  field_simp

open Classical in
/-- **Corollary 5.2, localisation on `C_D \ C₁`**: for every `t > 1/(2√2)` (angle `φ > π/6`), the
departures of `C_D \ C₁` with `τ = d/c ≥ t` are `o(N_S)`.  Here `C₁` is a largest component of `G_K`
at `K = K_r(X)` and `C_D` is any component of `G^D_μ` at `μ = Q_D(r)`. -/
theorem tendsto_localise_D {S c₀ d₀ u₀ : ℤ} (hS : Squarefree S) (hS0 : 0 < S)
    (h0 : IsDeparture 1 S c₀ d₀ u₀) {r z : ℝ} (hz : 0 < z) (hFz : Fsigma 1 z = r)
    {x₁ x₂ : ℝ → ℤ × ℤ × ℤ}
    (h₁ : ∀ᶠ X in atTop, ((departures 1 S X).filter fun y =>
      (graphK 1 S X (Kthr 1 S X r)).Reachable (x₁ X) y).card = Ccount 1 S X (Kthr 1 S X r))
    {t : ℝ} (ht : 1 / (2 * √2) < t) :
    Tendsto (fun X : ℝ => (((((departures 1 S X).filter fun y =>
        (graphD 1 S X (QD S X r)).Reachable (x₂ X) y) \
        ((departures 1 S X).filter fun y =>
          (graphK 1 S X (Kthr 1 S X r)).Reachable (x₁ X) y)).filter
        (fun x => t ≤ (x.2.1 : ℝ) / x.1)).card : ℝ) / (departures 1 S X).card) atTop (𝓝 0) := by
  have hσ : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := Or.inl rfl
  have hν := nuS_pos hσ hS0 h0
  have hs2 : (0 : ℝ) < √2 := by positivity
  have h22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  set lam := z / nuS 1 c₀ d₀ with hlamdef
  have hlam : 0 < lam := div_pos hz hν
  have hN := tendsto_card_departures hσ hS hS0 h0
  have hK := tendsto_threshold hσ hS hS0 h0 hz hFz
  rw [← hlamdef] at hK
  have hQ := tendsto_QD hS hS0 h0 hz hFz
  have hQ' : √2 * z / nuS 1 c₀ d₀ = √2 * lam := by rw [hlamdef]; ring
  rw [hQ'] at hQ
  have hVC := tendsto_V_sub_C hσ hS hS0 h0 (tendsto_Kthr_div hS hS0 h0 hz hFz)
  have ht0 : 0 < t := lt_trans (by positivity) ht
  have h4t : √2 < 4 * t := by
    rw [div_lt_iff₀ (by positivity)] at ht
    have k := mul_lt_mul_of_pos_left ht hs2
    have k2 : √2 * (t * (2 * √2)) = 4 * t := by
      rw [show √2 * (t * (2 * √2)) = 2 * t * (√2 * √2) by ring, h22]; ring
    linarith
  obtain ⟨e, he0, he1, hepos⟩ := exists_small_e
    (f := fun e : ℝ => (4 * t - 2 * e) * (1 - e) - √2 * (1 + e)) (by fun_prop)
    (by simp only [mul_zero, sub_zero, mul_one, add_zero]; linarith)
  have h2te : 0 < 2 * t - e := by nlinarith
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun X => lt_of_lt_of_le ha (by positivity), ?_⟩
  intro b hb
  obtain ⟨η, hη, hA⟩ := eventually_large_c hS hS0 h0 (ε := b / 4) (by positivity)
  have hL : Tendsto (fun X : ℝ => (Real.log X)⁻¹) atTop (𝓝 0) :=
    Real.tendsto_log_atTop.inv_tendsto_atTop
  have E3 : ∀ᶠ X : ℝ in atTop, (1 + e) * (√2 * lam) / (t * η) * (Real.log X)⁻¹ ≤ e := by
    have := hL.const_mul ((1 + e) * (√2 * lam) / (t * η))
    rw [mul_zero] at this
    exact this.eventually_le_const he0
  filter_upwards [hA, h₁, (tendsto_order.1 hK).1 ((1 - e) * lam) (by nlinarith),
    (tendsto_order.1 hQ).2 ((1 + e) * (√2 * lam)) (by nlinarith [mul_pos hs2 hlam]),
    E3, (tendsto_order.1 hVC).2 (b / 4) (by positivity), hN.eventually_ge_atTop (8 / b),
    eventually_gt_atTop 1] with X hAX e6 e1 e2 e3 e4 e5 hX
  obtain ⟨A, -, hAc, hAη⟩ := hAX
  have hLX := Real.log_pos hX
  have hX0 : 0 < X := by linarith
  have hNpos : (0 : ℝ) < (departures 1 S X).card := lt_of_lt_of_le (by positivity) e5
  have hbN : 2 ≤ b / 4 * (departures 1 S X).card := by
    rw [div_le_iff₀ hb] at e5; linarith
  have hc4 := card_active_sdiff_comp (graphK 1 S X (Kthr 1 S X r)) (departures 1 S X) (x₁ X)
  rw [e6, ← Vcount_eq] at hc4
  rw [div_lt_iff₀ hNpos] at e4
  set u := X / Real.log X with hu
  have hu0 : 0 < u := by positivity
  have hKr : (1 - e) * lam * u < (Kthr 1 S X r : ℝ) := by
    rw [lt_div_iff₀ hX0] at e1
    rw [hu, ← mul_div_assoc, div_lt_iff₀ hLX]; linarith
  have hQr : QD S X r < (1 + e) * (√2 * lam) * u := by
    rw [div_lt_iff₀ hX0] at e2
    rw [hu, ← mul_div_assoc, lt_div_iff₀ hLX]; linarith
  have hkey : (1 + e) * (√2 * lam) * u / (2 * (2 * t - e)) ≤ (1 - e) * lam * u := by
    rw [div_le_iff₀ (by positivity)]
    have k := mul_lt_mul_of_pos_right (show √2 * (1 + e) < (4 * t - 2 * e) * (1 - e) by linarith)
      (mul_pos hlam hu0)
    nlinarith
  have hsub : ((((departures 1 S X).filter fun y =>
        (graphD 1 S X (QD S X r)).Reachable (x₂ X) y) \
        ((departures 1 S X).filter fun y =>
          (graphK 1 S X (Kthr 1 S X r)).Reachable (x₁ X) y)).filter
        (fun x => t ≤ (x.2.1 : ℝ) / x.1)) ⊆
      ({x₂ X} ∪ ((departures 1 S X) \ A)) ∪
        (((departures 1 S X).filter fun w => ∃ y, (graphK 1 S X (Kthr 1 S X r)).Adj w y) \
          ((departures 1 S X).filter fun y =>
            (graphK 1 S X (Kthr 1 S X r)).Reachable (x₁ X) y)) := by
    intro w hw
    rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_filter] at hw
    obtain ⟨⟨⟨hwD, hwR⟩, hwC⟩, hwt⟩ := hw
    by_cases hw2 : w = x₂ X
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton.2 hw2))
    by_cases hwA : w ∈ A
    · refine Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨hwD, ?_⟩, hwC⟩)
      obtain ⟨y, hy⟩ := reach_ne_adj hwR hw2
      obtain ⟨-, hyD, hne, hDist⟩ := hy
      refine ⟨y, hwD, hyD, hne, ?_⟩
      obtain ⟨hw1, hw2'⟩ := mem_departures_facts hwD
      obtain ⟨hy1, hy2⟩ := mem_departures_facts hyD
      have hcw := hAη w hwA
      have hηc : (1 + e) * (√2 * lam) * u / (t * w.1) ≤ e := by
        have k1 : (1 + e) * (√2 * lam) * u / (t * w.1) ≤
            (1 + e) * (√2 * lam) * u / (t * (η * X)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hcw ht0.le)
        have k2 : (1 + e) * (√2 * lam) * u / (t * (η * X)) =
            (1 + e) * (√2 * lam) / (t * η) * (Real.log X)⁻¹ := by
          rw [hu]; field_simp
        linarith
      have hK1 := K1_le_of_Dist_le hw1 hy1 hw2' hy2 (hDist.trans hQr.le) ht0 hwt hηc h2te
      linarith
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hwD, hwA⟩))
  have hc1 := Finset.card_le_card hsub
  have hc3 := hc1.trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  rw [Finset.card_singleton] at hc3
  rw [div_lt_iff₀ hNpos]
  have hc3' : ((((((departures 1 S X).filter fun y =>
        (graphD 1 S X (QD S X r)).Reachable (x₂ X) y) \
        ((departures 1 S X).filter fun y =>
          (graphK 1 S X (Kthr 1 S X r)).Reachable (x₁ X) y)).filter
        (fun x => t ≤ (x.2.1 : ℝ) / x.1)).card : ℕ) : ℝ) ≤
      1 + (((departures 1 S X) \ A).card : ℝ) +
        ((((departures 1 S X).filter fun w => ∃ y, (graphK 1 S X (Kthr 1 S X r)).Adj w y) \
          ((departures 1 S X).filter fun y =>
            (graphK 1 S X (Kthr 1 S X r)).Reachable (x₁ X) y)).card : ℝ) := by
    exact_mod_cast hc3
  linarith

open Classical in
/-- **Corollary 5.2, localisation on `C₁ \ C_D`**: for every `t < 1/(2√2)` (angle `φ < π/6`), the
departures of `C₁ \ C_D` with `τ = d/c ≤ t` are `o(N_S)`.  Here `C_D` is a largest component of
`G^D_μ` at `μ = Q_D(r)` and `C₁` is any component of `G_K` at `K = K_r(X)`. -/
theorem tendsto_localise_K {S c₀ d₀ u₀ : ℤ} (hS : Squarefree S) (hS0 : 0 < S)
    (h0 : IsDeparture 1 S c₀ d₀ u₀) {r z : ℝ} (hz : 0 < z) (hFz : Fsigma 1 z = r)
    {x₁ x₂ : ℝ → ℤ × ℤ × ℤ}
    (h₂ : ∀ᶠ X in atTop, ((departures 1 S X).filter fun y =>
      (graphD 1 S X (QD S X r)).Reachable (x₂ X) y).card = CDcount 1 S X (QD S X r))
    {t : ℝ} (ht : t < 1 / (2 * √2)) :
    Tendsto (fun X : ℝ => (((((departures 1 S X).filter fun y =>
        (graphK 1 S X (Kthr 1 S X r)).Reachable (x₁ X) y) \
        ((departures 1 S X).filter fun y =>
          (graphD 1 S X (QD S X r)).Reachable (x₂ X) y)).filter
        (fun x => (x.2.1 : ℝ) / x.1 ≤ t)).card : ℝ) / (departures 1 S X).card) atTop (𝓝 0) := by
  have hσ : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := Or.inl rfl
  have hν := nuS_pos hσ hS0 h0
  have hs2 : (0 : ℝ) < √2 := by positivity
  have h22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  set lam := z / nuS 1 c₀ d₀ with hlamdef
  have hlam : 0 < lam := div_pos hz hν
  have hN := tendsto_card_departures hσ hS hS0 h0
  have hK := tendsto_threshold hσ hS hS0 h0 hz hFz
  rw [← hlamdef] at hK
  have hQ := tendsto_QD hS hS0 h0 hz hFz
  have hQ' : √2 * z / nuS 1 c₀ d₀ = √2 * lam := by rw [hlamdef]; ring
  rw [hQ'] at hQ
  have hMf := eventually_QD_bounds hS hS0 h0 hz hFz
  rw [← hlamdef] at hMf
  have h4t : 4 * t < √2 := by
    rw [lt_div_iff₀ (by positivity)] at ht
    have k := mul_lt_mul_of_pos_left ht hs2
    have k2 : √2 * (t * (2 * √2)) = 4 * t := by
      rw [show √2 * (t * (2 * √2)) = 2 * t * (√2 * √2) by ring, h22]; ring
    linarith
  obtain ⟨e, he0, he1, hepos⟩ := exists_small_e
    (f := fun e : ℝ => √2 * (1 - e) - (1 + e) * (4 * t + 2 * e)) (by fun_prop)
    (by simp only [mul_zero, sub_zero, mul_one, add_zero, one_mul]; linarith)
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun X => lt_of_lt_of_le ha (by positivity), ?_⟩
  intro b hb
  obtain ⟨η, hη, hA⟩ := eventually_large_c hS hS0 h0 (ε := b / 4) (by positivity)
  have hL : Tendsto (fun X : ℝ => (Real.log X)⁻¹) atTop (𝓝 0) :=
    Real.tendsto_log_atTop.inv_tendsto_atTop
  have E3 : ∀ᶠ X : ℝ in atTop, 2 * ((1 + e) * lam) / η * (Real.log X)⁻¹ ≤ e := by
    have := hL.const_mul (2 * ((1 + e) * lam) / η)
    rw [mul_zero] at this
    exact this.eventually_le_const he0
  have hVD := VD_sub_CD_le_gen hS hS0 h0 (μ := 2 * (√2 * lam)) (by positivity) hMf
    (ε := b / 4) (by positivity)
  filter_upwards [hA, h₂, (tendsto_order.1 hK).2 ((1 + e) * lam) (by nlinarith),
    (tendsto_order.1 hQ).1 ((1 - e) * (√2 * lam)) (by nlinarith [mul_pos hs2 hlam]),
    E3, hVD, hN.eventually_ge_atTop (8 / b), eventually_gt_atTop 1]
    with X hAX e6 e1 e2 e3 e4 e5 hX
  obtain ⟨A, -, hAc, hAη⟩ := hAX
  have hLX := Real.log_pos hX
  have hX0 : 0 < X := by linarith
  have hNpos : (0 : ℝ) < (departures 1 S X).card := lt_of_lt_of_le (by positivity) e5
  have hbN : 2 ≤ b / 4 * (departures 1 S X).card := by
    rw [div_le_iff₀ hb] at e5; linarith
  have hc4 := card_active_sdiff_comp (graphD 1 S X (QD S X r)) (departures 1 S X) (x₂ X)
  rw [e6, ← VDcount_eq] at hc4
  set u := X / Real.log X with hu
  have hu0 : 0 < u := by positivity
  have hKr : (Kthr 1 S X r : ℝ) < (1 + e) * lam * u := by
    rw [div_lt_iff₀ hX0] at e1
    rw [hu, ← mul_div_assoc, lt_div_iff₀ hLX]; linarith
  have hQr : (1 - e) * (√2 * lam) * u < QD S X r := by
    rw [lt_div_iff₀ hX0] at e2
    rw [hu, ← mul_div_assoc, div_lt_iff₀ hLX]; linarith
  have hkey : 2 * ((1 + e) * lam * u) * (2 * t + e) ≤ (1 - e) * (√2 * lam) * u := by
    have k := mul_lt_mul_of_pos_right
      (show (1 + e) * (4 * t + 2 * e) < √2 * (1 - e) by linarith) (mul_pos hlam hu0)
    nlinarith
  have hsub : ((((departures 1 S X).filter fun y =>
        (graphK 1 S X (Kthr 1 S X r)).Reachable (x₁ X) y) \
        ((departures 1 S X).filter fun y =>
          (graphD 1 S X (QD S X r)).Reachable (x₂ X) y)).filter
        (fun x => (x.2.1 : ℝ) / x.1 ≤ t)) ⊆
      ({x₁ X} ∪ ((departures 1 S X) \ A)) ∪
        (((departures 1 S X).filter fun w => ∃ y, (graphD 1 S X (QD S X r)).Adj w y) \
          ((departures 1 S X).filter fun y =>
            (graphD 1 S X (QD S X r)).Reachable (x₂ X) y)) := by
    intro w hw
    rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_filter] at hw
    obtain ⟨⟨⟨hwD, hwR⟩, hwC⟩, hwt⟩ := hw
    by_cases hw1' : w = x₁ X
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton.2 hw1'))
    by_cases hwA : w ∈ A
    · refine Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨hwD, ?_⟩, hwC⟩)
      obtain ⟨y, hy⟩ := reach_ne_adj hwR hw1'
      obtain ⟨-, hyD, hne, hK1⟩ := hy
      refine ⟨y, hwD, hyD, hne, ?_⟩
      obtain ⟨hw1, hw2'⟩ := mem_departures_facts hwD
      obtain ⟨hy1, hy2⟩ := mem_departures_facts hyD
      have hcw := hAη w hwA
      have hηc : 2 * ((1 + e) * lam * u) / w.1 ≤ e := by
        have k1 : 2 * ((1 + e) * lam * u) / w.1 ≤ 2 * ((1 + e) * lam * u) / (η * X) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hcw
        have k2 : 2 * ((1 + e) * lam * u) / (η * X) =
            2 * ((1 + e) * lam) / η * (Real.log X)⁻¹ := by
          rw [hu]; field_simp
        linarith
      have hD := Dist_le_of_K1_le hw1 hy1 hw2' hy2 (hK1.trans hKr.le) hwt hηc
      linarith
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hwD, hwA⟩))
  have hc1 := Finset.card_le_card hsub
  have hc3 := hc1.trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  rw [Finset.card_singleton] at hc3
  rw [div_lt_iff₀ hNpos]
  have hc3' : ((((((departures 1 S X).filter fun y =>
        (graphK 1 S X (Kthr 1 S X r)).Reachable (x₁ X) y) \
        ((departures 1 S X).filter fun y =>
          (graphD 1 S X (QD S X r)).Reachable (x₂ X) y)).filter
        (fun x => (x.2.1 : ℝ) / x.1 ≤ t)).card : ℕ) : ℝ) ≤
      1 + (((departures 1 S X) \ A).card : ℝ) +
        ((((departures 1 S X).filter fun w => ∃ y, (graphD 1 S X (QD S X r)).Adj w y) \
          ((departures 1 S X).filter fun y =>
            (graphD 1 S X (QD S X r)).Reachable (x₂ X) y)).card : ℝ) := by
    exact_mod_cast hc3
  linarith

end ConicFarey
