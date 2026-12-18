import ConicFarey.DegreeIdent

/-!
# Brick Q17: Riemann sums for the mixture over boxes

* `riemann_param`: for `f` continuous on `[α, β] × [0, s₀]`, the Riemann sums
  `∑_{i < m} h f(α + i h, h)`, `h = (β - α)/m`, tend to `∫_α^β f(θ, 0) dθ`;
* `ysum_lower`, `ysum_upper`: `(1/n) ∑_{k=1}^{n-1} e^{-c n/k} ≥ E₂(c) - 1/n` and
  `(1/n) ∑_{k=1}^{n-1} (1 - e^{-c n/(k+1)}) ≥ 1 - E₂(c) - 2/n` (`y ↦ e^{-c/y}` is monotone).
-/

open Set Filter Topology Real MeasureTheory

namespace ConicFarey

/-- **Riemann sums with a vanishing parameter.** -/
theorem riemann_param {f : ℝ → ℝ → ℝ} {α β s0 : ℝ} (hαβ : α < β) (hs0 : 0 < s0)
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Icc α β ×ˢ Icc 0 s0)) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, |∑ i ∈ Finset.range m,
      (β - α) / m * f (α + i * ((β - α) / m)) ((β - α) / m) - ∫ θ in α..β, f θ 0| ≤ η := by
  have hK : IsCompact (Icc α β ×ˢ Icc (0 : ℝ) s0) := isCompact_Icc.prod isCompact_Icc
  have huc := hK.uniformContinuousOn_of_continuous hf
  have hL : 0 < β - α := sub_pos.2 hαβ
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuousOn_iff.1 huc (η / (β - α)) (div_pos hη hL)
  have ht : Tendsto (fun m : ℕ => (β - α) / m) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  filter_upwards [(tendsto_order.1 ht).2 _ (lt_min hδ hs0), eventually_ge_atTop 1] with m hm hm1
  set h := (β - α) / m with hh
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hh0 : 0 < h := div_pos hL hmpos
  have hhδ : h < δ := lt_of_lt_of_le hm (min_le_left _ _)
  have hhs : h ≤ s0 := (lt_of_lt_of_le hm (min_le_right _ _)).le
  set a : ℕ → ℝ := fun i => α + i * h with ha
  have ham : a m = β := by simp only [ha, hh]; field_simp; ring
  have ha0 : a 0 = α := by simp [ha]
  have hcont0 : ContinuousOn (fun θ => f θ 0) (Icc α β) :=
    hf.comp (continuousOn_id.prodMk continuousOn_const)
      (fun θ hθ => Set.mk_mem_prod hθ ⟨le_rfl, hs0.le⟩)
  have hai : ∀ i, i < m → α ≤ a i ∧ a (i + 1) = a i + h ∧ a (i + 1) ≤ β := by
    intro i hi
    have hi' : ((i + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hi
    refine ⟨?_, ?_, ?_⟩
    · simp only [ha]; have : (0 : ℝ) ≤ i * h := by positivity
      linarith
    · simp only [ha]; push_cast; ring
    · rw [← ham]; simp only [ha]
      linarith [mul_le_mul_of_nonneg_right hi' hh0.le]
  have hint : ∀ k < m, IntervalIntegrable (fun θ => f θ 0) volume (a k) (a (k + 1)) := by
    intro k hk
    obtain ⟨h1, h2, h3⟩ := hai k hk
    exact (hcont0.mono (Icc_subset_Icc h1 h3)).intervalIntegrable_of_Icc (by rw [h2]; linarith)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [ha0, ham] at hsum
  rw [← hsum, ← Finset.sum_sub_distrib]
  have hpiece : ∀ i ∈ Finset.range m,
      |(β - α) / m * f (α + i * ((β - α) / m)) ((β - α) / m) - ∫ θ in a i..a (i + 1), f θ 0| ≤
        η / (β - α) * h := by
    intro i hi
    rw [Finset.mem_range] at hi
    obtain ⟨h1, h2, h3⟩ := hai i hi
    have e1 : (β - α) / m * f (α + i * ((β - α) / m)) ((β - α) / m) =
        ∫ _ in a i..a (i + 1), f (a i) h := by
      rw [intervalIntegral.integral_const, h2, smul_eq_mul]
      simp only [ha, hh]; ring
    rw [e1, ← intervalIntegral.integral_sub intervalIntegrable_const (hint i hi)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a i) (b := a (i + 1))
      (f := fun θ => f (a i) h - f θ 0) (C := η / (β - α)) (fun x hx => by
        rw [uIoc_of_le (by rw [h2]; linarith)] at hx
        have hm1 : (a i, h) ∈ Icc α β ×ˢ Icc 0 s0 :=
          Set.mk_mem_prod ⟨h1, by linarith⟩ ⟨hh0.le, hhs⟩
        have hm2 : (x, (0 : ℝ)) ∈ Icc α β ×ˢ Icc 0 s0 :=
          Set.mk_mem_prod ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨le_rfl, hs0.le⟩
        have hd : dist (a i, h) (x, (0 : ℝ)) < δ := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hh0]
          refine max_lt ?_ hhδ
          rw [abs_sub_comm, abs_of_pos (by linarith [hx.1])]
          linarith [hx.2]
        have := hδf _ hm1 _ hm2 hd
        rw [Real.dist_eq] at this
        exact (Real.norm_eq_abs _).le.trans this.le)
    rw [h2, add_sub_cancel_left, abs_of_pos hh0, ← h2] at this
    exact (Real.norm_eq_abs _ ▸ this)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hpiece).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hh]
  field_simp
  rfl

/-- The pieces `∫_{k/n}^{(k+1)/n} e^{-c/y} dy` of `E₂(c)`. -/
lemma E2_eq_sum_pieces {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : 1 ≤ n) :
    E2c c = ∑ k ∈ Finset.range n, ∫ y in (k : ℝ) / n..((k + 1 : ℕ) : ℝ) / n, exp (-c / y) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← E2_eq_E2c hc]
  have hint : ∀ k < n, IntervalIntegrable (fun y => exp (-c / y)) volume
      (((k : ℕ) : ℝ) / n) (((k + 1 : ℕ) : ℝ) / n) := by
    intro k hk
    refine (intervalIntegrable_exp_neg_div hc).mono_set ?_
    have hk' : ((k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hk
    rw [uIcc_of_le zero_le_one, uIcc_of_le (by gcongr; linarith)]
    exact Icc_subset_Icc (by positivity) ((div_le_one hnpos).2 hk')
  have h := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ) / n) hint
  simp only [Nat.cast_zero, zero_div] at h
  rw [div_self hnpos.ne'] at h
  rw [E2, ← h]

lemma exp_neg_div_le_of_le {c y z : ℝ} (hc : 0 ≤ c) (hy : 0 < y) (hyz : y ≤ z) :
    exp (-c / y) ≤ exp (-c / z) := by
  apply Real.exp_le_exp.2
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left hc hy hyz

/-- **Lower Riemann sum for `E₂`**: `(1/n) ∑_{k=1}^{n-1} e^{-c/(k/n)} ≥ E₂(c) - 1/n`. -/
theorem ysum_lower {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : 1 ≤ n) :
    E2c c - 1 / n ≤ 1 / n * ∑ k ∈ Finset.Ico 1 n, exp (-c / ((k : ℝ) / n)) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set e : ℕ → ℝ := fun k => exp (-c / ((k : ℝ) / n)) with he
  have hpiece : ∀ k ∈ Finset.range n,
      ∫ y in (k : ℝ) / n..((k + 1 : ℕ) : ℝ) / n, exp (-c / y) ≤ 1 / n * e (k + 1) := by
    intro k _
    have hab : (k : ℝ) / n ≤ ((k + 1 : ℕ) : ℝ) / n := by gcongr; linarith
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := e (k + 1)) ?_).trans
      (le_of_eq ?_)
    · intro y hy
      rw [uIoc_of_le hab] at hy
      have hy0 : 0 < y := lt_of_le_of_lt (by positivity) hy.1
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact exp_neg_div_le_of_le hc hy0 hy.2
    · rw [abs_of_nonneg (sub_nonneg.2 hab)]; push_cast; field_simp; ring
  have hsum := Finset.sum_le_sum hpiece
  rw [← E2_eq_sum_pieces hc hn, ← Finset.mul_sum] at hsum
  have hshift : ∑ k ∈ Finset.range n, e (k + 1) = ∑ k ∈ Finset.Ico 1 n, e k + e n := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' e 0 n 1, zero_add,
      Finset.sum_Ico_succ_top hn]
  have hen : e n ≤ 1 := by
    simp only [he]; rw [div_self hnpos.ne', div_one, Real.exp_le_one_iff]; linarith
  rw [hshift, mul_add] at hsum
  have : 1 / (n : ℝ) * e n ≤ 1 / n := by
    have : (0 : ℝ) ≤ 1 / n := by positivity
    nlinarith
  simp only [he] at hsum this ⊢
  linarith

/-- **Lower Riemann sum for `1 - E₂`**:
`(1/n) ∑_{k=1}^{n-1} (1 - e^{-c/((k+1)/n)}) ≥ 1 - E₂(c) - 2/n`. -/
theorem ysum_upper {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : 1 ≤ n) :
    1 - E2c c - 2 / n ≤
      1 / n * ∑ k ∈ Finset.Ico 1 n, (1 - exp (-c / (((k + 1 : ℕ) : ℝ) / n))) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set e : ℕ → ℝ := fun k => exp (-c / ((k : ℝ) / n)) with he
  have hpiece : ∀ k ∈ Finset.Ico 1 n,
      1 / n * e k ≤ ∫ y in (k : ℝ) / n..((k + 1 : ℕ) : ℝ) / n, exp (-c / y) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hab : (k : ℝ) / n ≤ ((k + 1 : ℕ) : ℝ) / n := by gcongr; linarith
    have hk0 : (0 : ℝ) < k / n := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
      positivity
    have hk' : ((k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hk.2
    have hII : IntervalIntegrable (fun y => exp (-c / y)) volume ((k : ℝ) / n)
        (((k + 1 : ℕ) : ℝ) / n) := by
      refine (intervalIntegrable_exp_neg_div hc).mono_set ?_
      rw [uIcc_of_le zero_le_one, uIcc_of_le hab]
      exact Icc_subset_Icc hk0.le ((div_le_one hnpos).2 hk')
    have := intervalIntegral.integral_mono_on hab intervalIntegrable_const hII
      (fun y hy => exp_neg_div_le_of_le hc hk0 hy.1 : ∀ y ∈ Icc ((k : ℝ) / n) (((k + 1 : ℕ) : ℝ) / n),
        e k ≤ exp (-c / y))
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    have hw : ((k + 1 : ℕ) : ℝ) / n - k / n = 1 / n := by push_cast; field_simp; ring
    rw [hw] at this
    exact this
  have hp0 : 0 ≤ ∫ y in ((0 : ℕ) : ℝ) / n..((0 + 1 : ℕ) : ℝ) / n, exp (-c / y) :=
    intervalIntegral.integral_nonneg (div_le_div_of_nonneg_right (by norm_num) hnpos.le)
      (fun y _ => (exp_pos _).le)
  have hE : 1 / n * ∑ k ∈ Finset.Ico 1 n, e k ≤ E2c c := by
    rw [E2_eq_sum_pieces hc hn, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hn,
      Finset.mul_sum]
    have := Finset.sum_le_sum hpiece
    linarith
  have htel : ∑ k ∈ Finset.Ico 1 n, e (k + 1) ≤ ∑ k ∈ Finset.Ico 1 n, e k + 1 := by
    rcases Nat.lt_or_ge 1 n with h2 | h1
    · rw [Finset.sum_Ico_add' e 1 n 1, Finset.sum_Ico_succ_top (by omega : 1 + 1 ≤ n),
        Finset.sum_eq_sum_Ico_succ_bot h2]
      have hen : e n ≤ 1 := by
        simp only [he]; rw [div_self hnpos.ne', div_one, Real.exp_le_one_iff]; linarith
      have he1 : 0 ≤ e 1 := (exp_pos _).le
      linarith
    · have : n = 1 := le_antisymm h1 hn
      subst this; simp
  rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
    Nat.cast_sub hn, Nat.cast_one]
  have hn1 : (1 : ℝ) / n * (n - 1) = 1 - 1 / n := by field_simp
  have hpos : (0 : ℝ) ≤ 1 / n := by positivity
  have h3 : 1 / (n : ℝ) * ∑ k ∈ Finset.Ico 1 n, e (k + 1) ≤
      1 / n * ∑ k ∈ Finset.Ico 1 n, e k + 1 / n := by nlinarith
  have h4 : 1 / (n : ℝ) * ∑ k ∈ Finset.Ico 1 n, e (k + 1) ≤ E2c c + 1 / n := by linarith
  simp only [he] at h4 ⊢
  rw [mul_sub, hn1]
  have h5 : (2 : ℝ) / n = 1 / n + 1 / n := by ring
  rw [h5]
  linarith

end ConicFarey
