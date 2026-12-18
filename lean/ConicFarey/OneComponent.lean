import ConicFarey.Jacobian

/-!
# Brick Q8: one component (Proposition 4.1)

`K1 x x' = |dc' - d'c|/2 = |ac' - a'c|` is the Farey determinant of two departures.

* `cc_le_K1_sq` (from (4.1)): if `x = param(q, p)` has `2θ² ≤ 1 - κ` and `x' ≠ x` is any
  departure, then `c c' ≤ (8|Δ|(2c₀ + 4d₀)/κ)² K₁(x, x')²`;
* `K1_base_lt`: for the base departure `x₀ = (c₀, d₀)`, `K₁(x₀, x') < c₀ c'/2`;
* `one_component` (**Proposition 4.1**): for `K = o(X)` and `ε > 0`, for `X` large there is a set
  of at least `(1 - ε) N_S(X)` departures every neighbour of which (in `G_K`) is `x₀` or a
  neighbour of `x₀`.
-/

open Finset Filter Topology

namespace ConicFarey

/-- The Farey determinant `K₁ = |ac' - a'c| = |dc' - d'c|/2`. -/
noncomputable def K1 (x x' : ℤ × ℤ × ℤ) : ℝ := |((x.2.1 * x'.1 - x'.2.1 * x.1 : ℤ) : ℝ)| / 2

/-- `qQ - 2pP ≥ κ qQ/2` when `2p² ≤ (1 - κ)q²` and `2P² < Q²`. -/
lemma cross_lower {q p Q P κ : ℝ} (hq : 0 < q) (hQ : 0 < Q) (hκ1 : κ ≤ 1)
    (hp : 2 * p ^ 2 ≤ (1 - κ) * q ^ 2) (hP : 2 * P ^ 2 < Q ^ 2) :
    κ * (q * Q) / 2 ≤ q * Q - 2 * p * P := by
  have hb : 0 < q * Q := mul_pos hq hQ
  have hsq : (2 * p * P) ^ 2 ≤ (1 - κ) * (q * Q) ^ 2 := by
    have : (2 * p * P) ^ 2 = (2 * p ^ 2) * (2 * P ^ 2) := by ring
    rw [this, mul_pow]
    have h2 : 0 ≤ 2 * P ^ 2 := by positivity
    calc 2 * p ^ 2 * (2 * P ^ 2) ≤ (1 - κ) * q ^ 2 * (2 * P ^ 2) :=
          mul_le_mul_of_nonneg_right hp h2
      _ ≤ (1 - κ) * q ^ 2 * Q ^ 2 := by
          apply mul_le_mul_of_nonneg_left hP.le
          have : 0 ≤ 1 - κ := by linarith
          positivity
      _ = (1 - κ) * (q ^ 2 * Q ^ 2) := by ring
  by_contra h
  have h' : (1 - κ / 2) * (q * Q) < 2 * p * P := by linarith
  have h0 : 0 ≤ (1 - κ / 2) * (q * Q) := by
    have : 0 ≤ 1 - κ / 2 := by linarith
    positivity
  have : ((1 - κ / 2) * (q * Q)) ^ 2 < (2 * p * P) ^ 2 := by nlinarith
  nlinarith [sq_nonneg κ, sq_nonneg (q * Q)]

/-- Two admitted vectors with the same slope are equal. -/
lemma eq_of_cross_eq_zero {q p Q P : ℤ} (hq : 0 < q) (hQ : 0 < Q) (hc : IsCoprime q p)
    (hc' : IsCoprime Q P) (h : p * Q - q * P = 0) : q = Q ∧ p = P := by
  have d1 : q ∣ Q := hc.dvd_of_dvd_mul_left ⟨P, by linarith⟩
  have d2 : Q ∣ q := hc'.dvd_of_dvd_mul_left ⟨p, by linarith⟩
  have e : q = Q := Int.dvd_antisymm hq.le hQ.le d1 d2
  subst e
  exact ⟨rfl, by
    have : (p - P) * q = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · omega⟩

/-- `C ≤ (2c₀ + 4d₀) q²` for `2p² < q²`. -/
lemma Cof_le {c₀ d₀ q p : ℤ} (hc : 0 ≤ c₀) (hd : 0 ≤ d₀) (hq : 0 < q) (hU : 0 < Uof q p) :
    Cof c₀ d₀ q p ≤ (2 * c₀ + 4 * d₀) * q ^ 2 := by
  unfold Uof at hU
  unfold Cof
  have hpq : p ≤ q := by nlinarith
  have h1 : c₀ * (q ^ 2 + 2 * p ^ 2) ≤ c₀ * (2 * q ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hc
  have h2 : 4 * d₀ * q * p ≤ 4 * d₀ * q * q :=
    mul_le_mul_of_nonneg_left hpq (by positivity)
  nlinarith

/-- **From (4.1)**: if `x = param(q, p)` has `2θ² ≤ 1 - κ`, then for every other departure `x'`,
`c c' ≤ (8|Δ|(2c₀ + 4d₀)/κ)² K₁(x, x')²`. -/
theorem cc_le_K1_sq {c₀ d₀ u₀ : ℤ} (hd : 0 < d₀) (hdc : d₀ < c₀)
    (hΔ : c₀ ^ 2 - 2 * d₀ ^ 2 ≠ 0) {v v' : ℤ × ℤ} (hv : Admitted c₀ d₀ v)
    (hv' : Admitted c₀ d₀ v') {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hθ : 2 * (v.2 : ℝ) ^ 2 ≤ (1 - κ) * (v.1 : ℝ) ^ 2)
    (hne : param c₀ d₀ u₀ v ≠ param c₀ d₀ u₀ v') :
    ((param c₀ d₀ u₀ v).1 : ℝ) * (param c₀ d₀ u₀ v').1 ≤
      (8 * |((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ)| * (2 * c₀ + 4 * d₀) / κ) ^ 2 *
        K1 (param c₀ d₀ u₀ v) (param c₀ d₀ u₀ v') ^ 2 := by
  obtain ⟨q, p⟩ := v
  obtain ⟨Q, P⟩ := v'
  obtain ⟨hq, hcop, hU, hD, hDC, -⟩ := hv
  obtain ⟨hQ, hcop', hU', hD', hDC', -⟩ := hv'
  simp only at hq hcop hU hD hDC hQ hcop' hU' hD' hDC' hθ
  set Δ := c₀ ^ 2 - 2 * d₀ ^ 2 with hΔdef
  set h := hOf c₀ d₀ q p with hh
  set h' := hOf c₀ d₀ Q P with hh'
  have hC0 : 0 < Cof c₀ d₀ q p := hD.trans hDC
  have hC0' : 0 < Cof c₀ d₀ Q P := hD'.trans hDC'
  have hpos : 0 < h := hOf_pos hC0.ne'
  have hpos' : 0 < h' := hOf_pos hC0'.ne'
  -- `h, h' ≤ 2|Δ|`
  have hA : 0 < |2 * Δ| := abs_pos.2 (mul_ne_zero two_ne_zero hΔ)
  have hle : h ≤ |2 * Δ| :=
    Int.le_of_dvd hA ((dvd_two_Delta hcop (hOf_dvd_C _ _ _ _) (hOf_dvd_D _ _ _ _)).trans
      (self_dvd_abs _))
  have hle' : h' ≤ |2 * Δ| :=
    Int.le_of_dvd hA ((dvd_two_Delta hcop' (hOf_dvd_C _ _ _ _) (hOf_dvd_D _ _ _ _)).trans
      (self_dvd_abs _))
  -- the determinant formula
  have eC := Int.mul_ediv_cancel' (hOf_dvd_C c₀ d₀ q p)
  have eD := Int.mul_ediv_cancel' (hOf_dvd_D c₀ d₀ q p)
  have eC' := Int.mul_ediv_cancel' (hOf_dvd_C c₀ d₀ Q P)
  have eD' := Int.mul_ediv_cancel' (hOf_dvd_D c₀ d₀ Q P)
  have hK := K1_formula eC.symm eD.symm eC'.symm eD'.symm
  set c := Cof c₀ d₀ q p / h
  set d := Dof c₀ d₀ q p / h
  set c' := Cof c₀ d₀ Q P / h'
  set d' := Dof c₀ d₀ Q P / h'
  -- the slopes differ
  have hcross : p * Q - q * P ≠ 0 := by
    intro h0
    obtain ⟨rfl, rfl⟩ := eq_of_cross_eq_zero hq hQ hcop hcop' h0
    exact hne rfl
  have hcross1 : (1 : ℝ) ≤ |((p * Q - q * P : ℤ) : ℝ)| := by
    have : (1 : ℤ) ≤ |p * Q - q * P| := Int.one_le_abs hcross
    exact_mod_cast this
  -- reals
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hPr : 2 * (P : ℝ) ^ 2 < (Q : ℝ) ^ 2 := by
    unfold Uof at hU'; exact_mod_cast (by linarith : 2 * P ^ 2 < Q ^ 2)
  have hlow := cross_lower hqr hQr hκ1 hθ hPr
  have hKr : (h : ℝ) * h' * ((d * c' - d' * c : ℤ) : ℝ) =
      2 * (Δ : ℝ) * ((q : ℝ) * Q - 2 * p * P) * ((p * Q - q * P : ℤ) : ℝ) := by
    exact_mod_cast hK
  have habs : (h : ℝ) * h' * |((d * c' - d' * c : ℤ) : ℝ)| =
      2 * |(Δ : ℝ)| * ((q : ℝ) * Q - 2 * p * P) * |((p * Q - q * P : ℤ) : ℝ)| := by
    have hx : 0 ≤ (q : ℝ) * Q - 2 * p * P := le_trans (by positivity) hlow
    have := congrArg abs hKr
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < h),
      abs_of_pos (by positivity : (0 : ℝ) < h'), abs_of_nonneg hx, abs_two] at this
    exact this
  have hhr : (h : ℝ) ≤ 2 * |(Δ : ℝ)| := by
    have : ((|2 * Δ| : ℤ) : ℝ) = 2 * |(Δ : ℝ)| := by push_cast; rw [abs_mul, abs_two]
    rw [← this]; exact_mod_cast hle
  have hhr' : (h' : ℝ) ≤ 2 * |(Δ : ℝ)| := by
    have : ((|2 * Δ| : ℤ) : ℝ) = 2 * |(Δ : ℝ)| := by push_cast; rw [abs_mul, abs_two]
    rw [← this]; exact_mod_cast hle'
  have hΔr : 0 < |(Δ : ℝ)| := abs_pos.2 (by exact_mod_cast hΔ)
  -- `κ qQ ≤ 8|Δ| K₁`
  show (c : ℝ) * c' ≤ _ * (|((d * c' - d' * c : ℤ) : ℝ)| / 2) ^ 2
  set X := |((d * c' - d' * c : ℤ) : ℝ)| with hX
  have hX0 : 0 ≤ X := abs_nonneg _
  -- `|Δ| κ qQ ≤ 4Δ² X`
  have k1 : |(Δ : ℝ)| * κ * (q * Q) ≤ (2 * |(Δ : ℝ)|) * (2 * |(Δ : ℝ)|) * X := by
    have e1 : |(Δ : ℝ)| * κ * (q * Q) ≤ (h : ℝ) * h' * X := by
      rw [habs]
      have hx : 0 ≤ (q : ℝ) * Q - 2 * p * P := le_trans (by positivity) hlow
      calc |(Δ : ℝ)| * κ * (q * Q) = 2 * |(Δ : ℝ)| * (κ * (q * Q) / 2) * 1 := by ring
        _ ≤ 2 * |(Δ : ℝ)| * ((q : ℝ) * Q - 2 * p * P) * |((p * Q - q * P : ℤ) : ℝ)| := by
          gcongr
    have e2 : (h : ℝ) * h' * X ≤ (2 * |(Δ : ℝ)|) * (2 * |(Δ : ℝ)|) * X := by
      gcongr
    linarith
  have k2 : κ * (q * Q) ≤ 8 * |(Δ : ℝ)| * (X / 2) := by
    have k1' : |(Δ : ℝ)| * (κ * (q * Q)) ≤ |(Δ : ℝ)| * (4 * |(Δ : ℝ)| * X) := by
      linarith
    have := le_of_mul_le_mul_left k1' hΔr
    linarith
  -- heights
  set Cm : ℝ := 2 * c₀ + 4 * d₀ with hCm
  have hc0 : (0 : ℤ) ≤ c₀ := by linarith
  have hcle : (c : ℝ) ≤ Cm * (q : ℝ) ^ 2 := by
    have h1 : c ≤ Cof c₀ d₀ q p := Int.ediv_le_self _ hC0.le
    have h2 := Cof_le hc0 hd.le hq hU
    have : c ≤ (2 * c₀ + 4 * d₀) * q ^ 2 := h1.trans h2
    simp only [hCm]; exact_mod_cast this
  have hcle' : (c' : ℝ) ≤ Cm * (Q : ℝ) ^ 2 := by
    have h1 : c' ≤ Cof c₀ d₀ Q P := Int.ediv_le_self _ hC0'.le
    have h2 := Cof_le hc0 hd.le hQ hU'
    have : c' ≤ (2 * c₀ + 4 * d₀) * Q ^ 2 := h1.trans h2
    simp only [hCm]; exact_mod_cast this
  have hcpos : (0 : ℝ) ≤ c := by
    have : 0 ≤ c := Int.ediv_nonneg hC0.le hpos.le
    exact_mod_cast this
  have hcpos' : (0 : ℝ) ≤ c' := by
    have : 0 ≤ c' := Int.ediv_nonneg hC0'.le hpos'.le
    exact_mod_cast this
  have hqQ : (q : ℝ) * Q ≤ 8 * |(Δ : ℝ)| * (X / 2) / κ := by
    rw [le_div_iff₀ hκ0]; linarith
  have hCm0 : 0 ≤ Cm := by
    simp only [hCm]
    have : (0 : ℝ) ≤ c₀ := by exact_mod_cast hc0
    have : (0 : ℝ) ≤ d₀ := by exact_mod_cast hd.le
    linarith
  calc (c : ℝ) * c' ≤ (Cm * (q : ℝ) ^ 2) * (Cm * (Q : ℝ) ^ 2) :=
        mul_le_mul hcle hcle' hcpos' (by positivity)
    _ = Cm ^ 2 * ((q : ℝ) * Q) ^ 2 := by ring
    _ ≤ Cm ^ 2 * (8 * |(Δ : ℝ)| * (X / 2) / κ) ^ 2 := by
        gcongr
    _ = (8 * |(Δ : ℝ)| * Cm / κ) ^ 2 * (X / 2) ^ 2 := by ring

/-- **The anchor**: `K₁(x₀, x') < c₀ c'/2` for the base departure `x₀ = (c₀, d₀)`. -/
lemma K1_base_lt {σ S c₀ d₀ u₀ c d u : ℤ} (h0 : IsDeparture σ S c₀ d₀ u₀)
    (hx : IsDeparture σ S c d u) : K1 (c₀, d₀, u₀) (c, d, u) < (c₀ : ℝ) * c / 2 := by
  have a1 := h0.pos_d
  have a2 := h0.lt_c
  have b1 := hx.pos_d
  have b2 := hx.lt_c
  unfold K1
  simp only
  have : |d₀ * c - d * c₀| < c₀ * c := by
    rw [abs_lt]; constructor <;> nlinarith
  have : (|((d₀ * c - d * c₀ : ℤ) : ℝ)| : ℝ) < (c₀ : ℝ) * c := by exact_mod_cast this
  linarith

/-- Weighted class counts on a sub-arc `[a, b]` of the closure of `Θ`. -/
lemma tendsto_weighted_conicRegion {c₀ d₀ : ℤ} (hd : 0 < d₀) (hdc : d₀ < c₀)
    (hΔ : c₀ ^ 2 - 2 * d₀ ^ 2 ≠ 0) {a b : ℝ} (hab : a < b) (ha : sInf (Theta c₀ d₀) ≤ a)
    (hb : b ≤ sSup (Theta c₀ d₀)) :
    Tendsto (fun X : ℝ => (∑ κ ∈ primClasses (modulus c₀ d₀),
        ((conicRegion (C0 c₀ d₀) a b (classWeight c₀ d₀ (modulus c₀ d₀) κ * X) (modulus c₀ d₀)
          κ.1 κ.2).card : ℝ)) / X) atTop
      (𝓝 (Wstar c₀ d₀ / 2 * ∫ θ in a..b, 1 / C0 c₀ d₀ θ)) := by
  have hd' : (0 : ℝ) < d₀ := by exact_mod_cast hd
  have hdc' : (d₀ : ℝ) < c₀ := by exact_mod_cast hdc
  have hΔ' : (c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2 ≠ 0 := by exact_mod_cast hΔ
  obtain ⟨-, -, -, hθ₁', hθ₂'⟩ := Theta_eq_Ioo hd' hdc' hΔ'
  obtain ⟨m, hm, hg⟩ := Theta_C0_lower hd' hdc' hΔ'
  set M := modulus c₀ d₀ with hMdef
  have hMpos := modulus_pos hΔ
  have hg' : ∀ θ ∈ Set.Icc a b, m ≤ C0 c₀ d₀ θ :=
    fun θ hθ => hg θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hLip : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      |C0 c₀ d₀ s - C0 c₀ d₀ t| ≤ 4 * ((c₀ : ℝ) + d₀) * |s - t| :=
    fun s hs t ht => C0_lipschitz (by linarith) hd'.le s ⟨by linarith [hs.1], by linarith [hs.2]⟩
      t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hK : (0 : ℝ) ≤ 4 * ((c₀ : ℝ) + d₀) := by linarith
  set I := ∫ θ in a..b, 1 / C0 c₀ d₀ θ with hI
  set L := 6 / Real.pi ^ 2 / (2 * (primClasses M).card) * I with hL
  have hclass : ∀ κ ∈ primClasses M, Tendsto
      (fun X : ℝ => ((conicRegion (C0 c₀ d₀) a b (classWeight c₀ d₀ M κ * X) M κ.1 κ.2).card : ℝ)
        / X) atTop (𝓝 (classWeight c₀ d₀ M κ * L)) := by
    intro κ hκ
    have hab' : Nat.Coprime (Nat.gcd κ.1 (κ.2 : ℤ).natAbs) M := by
      simp only [primClasses, mem_filter] at hκ
      simpa using hκ.2
    have hF := tendsto_conicRegion (g := C0 c₀ d₀) hab hm hK
      (continuous_C0 _ _).continuousOn hg' hLip hMpos hab'
    by_cases hw : classWeight c₀ d₀ M κ = 0
    · simp only [hw, zero_mul, conicRegion_zero, card_empty, Nat.cast_zero, zero_div]
      exact tendsto_const_nhds
    have hpos : 0 < classWeight c₀ d₀ M κ := (classWeight_nonneg _ _ _ _).lt_of_ne' hw
    have := (hF.comp (tendsto_id.const_mul_atTop hpos)).const_mul (classWeight c₀ d₀ M κ)
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with X hX
    simp only [Function.comp, id]
    field_simp
    rfl
  have hsum := tendsto_finsetSum (primClasses M) hclass
  have hval : ∑ κ ∈ primClasses M, classWeight c₀ d₀ M κ * L = Wstar c₀ d₀ / 2 * I := by
    rw [← Finset.sum_mul, Wstar, hL]
    ring
  rw [← hval]
  refine hsum.congr' (Eventually.of_forall fun X => ?_)
  simp only [Finset.sum_div]

/-- `∫_a^b dθ/C₀ ≤ (b - a)/m` when `C₀ ≥ m > 0` on `[a, b]`. -/
lemma integral_inv_C0_le {c₀ d₀ a b m : ℝ} (hab : a ≤ b) (hm : 0 < m)
    (hg : ∀ θ ∈ Set.Icc a b, m ≤ C0 c₀ d₀ θ) :
    ∫ θ in a..b, 1 / C0 c₀ d₀ θ ≤ (b - a) / m := by
  have hint : IntervalIntegrable (fun θ => 1 / C0 c₀ d₀ θ) MeasureTheory.volume a b :=
    (continuousOn_const.div (continuous_C0 c₀ d₀).continuousOn
      (fun θ hθ => (lt_of_lt_of_le hm (hg θ hθ)).ne')).intervalIntegrable_of_Icc hab
  have := intervalIntegral.integral_mono_on hab hint intervalIntegrable_const
    (fun θ hθ => one_div_le_one_div_of_le hm (hg θ hθ))
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  rw [div_eq_mul_one_div]
  exact this

lemma sq_le_max_of_mem {a b θ : ℝ} (h1 : a ≤ θ) (h2 : θ ≤ b) :
    2 * θ ^ 2 ≤ max (2 * a ^ 2) (2 * b ^ 2) := by
  rcases le_or_gt 0 θ with h | h
  · exact le_max_of_le_right (by nlinarith)
  · exact le_max_of_le_left (by nlinarith)

/-- The bad vectors with slope below `a'` lie in the class arcs `[θ₁, a')`. -/
lemma filter_slope_lt_subset {c₀ d₀ : ℤ} (X a' : ℝ) :
    (paramSet c₀ d₀ X).filter (fun x : ℕ × ℤ => (x.2 : ℝ) / x.1 < a') ⊆
      (primClasses (modulus c₀ d₀)).biUnion fun κ =>
        conicRegion (C0 c₀ d₀) (sInf (Theta c₀ d₀)) a'
          (classWeight c₀ d₀ (modulus c₀ d₀) κ * X) (modulus c₀ d₀) κ.1 κ.2 := by
  intro x hx
  rw [mem_filter, paramSet, mem_biUnion] at hx
  obtain ⟨⟨κ, hκ, hx⟩, hlt⟩ := hx
  rw [mem_biUnion]
  refine ⟨κ, hκ, ?_⟩
  have h1 := (mem_filter.1 hx).1
  rw [conicRegion, mem_filter] at h1 ⊢
  refine ⟨?_, h1.2⟩
  have h2 := h1.1
  rw [mem_primClassSector] at h2 ⊢
  obtain ⟨⟨q1, q2, q3, -⟩, hc, hp⟩ := h2
  have hq : (0 : ℝ) < x.1 := by exact_mod_cast q1
  exact ⟨⟨q1, q2, q3, (div_lt_iff₀ hq).1 hlt⟩, hc, hp⟩

/-- The bad vectors with slope above `b'` lie in the class arcs `[b', θ₂)`. -/
lemma filter_slope_gt_subset {c₀ d₀ : ℤ} (X b' : ℝ) :
    (paramSet c₀ d₀ X).filter (fun x : ℕ × ℤ => b' < (x.2 : ℝ) / x.1) ⊆
      (primClasses (modulus c₀ d₀)).biUnion fun κ =>
        conicRegion (C0 c₀ d₀) b' (sSup (Theta c₀ d₀))
          (classWeight c₀ d₀ (modulus c₀ d₀) κ * X) (modulus c₀ d₀) κ.1 κ.2 := by
  intro x hx
  rw [mem_filter, paramSet, mem_biUnion] at hx
  obtain ⟨⟨κ, hκ, hx⟩, hlt⟩ := hx
  rw [mem_biUnion]
  refine ⟨κ, hκ, ?_⟩
  have h1 := (mem_filter.1 hx).1
  rw [conicRegion, mem_filter] at h1 ⊢
  refine ⟨?_, h1.2⟩
  have h2 := h1.1
  rw [mem_primClassSector] at h2 ⊢
  obtain ⟨⟨q1, q2, -, q4⟩, hc, hp⟩ := h2
  have hq : (0 : ℝ) < x.1 := by exact_mod_cast q1
  exact ⟨⟨q1, q2, ((lt_div_iff₀ hq).1 hlt).le, q4⟩, hc, hp⟩

lemma theta_bound {x : ℕ × ℤ} (hq : (0 : ℤ) < x.1) {a' b' : ℝ} (ha : a' ≤ (x.2 : ℝ) / x.1)
    (hb : (x.2 : ℝ) / x.1 ≤ b') :
    2 * (x.2 : ℝ) ^ 2 ≤ max (2 * a' ^ 2) (2 * b' ^ 2) * ((x.1 : ℤ) : ℝ) ^ 2 := by
  have hq' : (0 : ℝ) < x.1 := by exact_mod_cast hq
  have hm' := sq_le_max_of_mem ha hb
  have e : (x.2 : ℝ) = (x.2 : ℝ) / x.1 * x.1 := by field_simp
  rw [Int.cast_natCast]
  calc 2 * (x.2 : ℝ) ^ 2 = 2 * ((x.2 : ℝ) / x.1) ^ 2 * (x.1 : ℝ) ^ 2 := by
        conv_lhs => rw [e]
        ring
    _ ≤ max (2 * a' ^ 2) (2 * b' ^ 2) * (x.1 : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hm' (sq_nonneg _)

/-- The step `x → x' → x₀`: a neighbour `x'` of a good departure `x` is adjacent to `x₀`. -/
lemma anchor_step {σ S c₀ d₀ u₀ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : Squarefree S) (hS0 : 0 < S)
    (h0 : IsDeparture σ S c₀ d₀ u₀) {x : ℕ × ℤ} (hadm : Admitted c₀ d₀ ((x.1 : ℤ), x.2))
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hθ : 2 * (x.2 : ℝ) ^ 2 ≤ (1 - κ) * ((x.1 : ℤ) : ℝ) ^ 2) {η X K : ℝ} (hηX : 0 < η * X)
    (hc : η * X ≤ ((Cof c₀ d₀ x.1 x.2 / hOf c₀ d₀ x.1 x.2 : ℤ) : ℝ))
    (hKr : (c₀ : ℝ) * (8 * |((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ)| * (2 * c₀ + 4 * d₀) / κ) ^ 2 * K ≤
      2 * η * X)
    {x' : ℤ × ℤ × ℤ} (hx' : IsDeparture σ S x'.1 x'.2.1 x'.2.2)
    (hne : x' ≠ param c₀ d₀ u₀ ((x.1 : ℤ), x.2))
    (hKx : K1 (param c₀ d₀ u₀ ((x.1 : ℤ), x.2)) x' ≤ K) : K1 (c₀, d₀, u₀) x' ≤ K := by
  have hd := h0.pos_d
  have hdc := h0.lt_c
  have hΔ := h0.delta_ne_zero hσ hS0
  obtain ⟨v', hv', hv'eq⟩ := (param_bijOn hσ hS hS0 h0).surjOn hx'
  set A₀ := (8 * |((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ)| * (2 * c₀ + 4 * d₀) / κ) ^ 2 with hA₀
  have hA₀0 : 0 ≤ A₀ := sq_nonneg _
  have hcc := cc_le_K1_sq (u₀ := u₀) hd hdc hΔ hadm hv' hκ0 hκ1 hθ
    (by rw [hv'eq]; exact fun h => hne h.symm)
  rw [hv'eq] at hcc
  set c : ℝ := ((param c₀ d₀ u₀ ((x.1 : ℤ), x.2)).1 : ℝ) with hcdef
  have hc' : η * X ≤ c := hc
  have hK1nn : 0 ≤ K1 (param c₀ d₀ u₀ ((x.1 : ℤ), x.2)) x' := by unfold K1; positivity
  have hKX : 0 ≤ K := hK1nn.trans hKx
  have hbase := K1_base_lt (c := x'.1) (d := x'.2.1) (u := x'.2.2) h0 hx'
  have hc'0 : (0 : ℝ) ≤ x'.1 := by
    have : (0 : ℤ) ≤ x'.1 := (hx'.pos_d.trans hx'.lt_c).le
    exact_mod_cast this
  have h1 : c * x'.1 ≤ A₀ * K ^ 2 :=
    hcc.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK1nn hKx 2) hA₀0)
  have h2 : (η * X) * x'.1 ≤ A₀ * K ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_right hc' hc'0) h1
  have hc₀ : (0 : ℝ) < c₀ := by
    have : (0 : ℤ) < c₀ := hd.trans hdc
    exact_mod_cast this
  have hfin : (c₀ : ℝ) * x'.1 / 2 ≤ K := by
    have e1 : (c₀ : ℝ) * ((η * X) * x'.1) ≤ (c₀ : ℝ) * (A₀ * K ^ 2) :=
      mul_le_mul_of_nonneg_left h2 hc₀.le
    have e2 : (c₀ : ℝ) * (A₀ * K ^ 2) ≤ 2 * η * X * K := by
      have := mul_le_mul_of_nonneg_right hKr hKX
      nlinarith
    nlinarith
  exact (hbase.trans_le hfin).le

/-- **Proposition 4.1 (one component)**.  Let `K = K(X)` with `K = o(X)` and `ε > 0`.  For `X`
large there is a set `A` of at least `(1 - ε) N_S(X)` departures such that every neighbour `x'`
in `G_K` of a member of `A` is adjacent to the base departure `x₀ = (c₀, d₀)` (`K₁(x₀, x') ≤ K`);
in particular the non-isolated members of `A` are at distance at most two from `x₀`. -/
theorem one_component {σ S c₀ d₀ u₀ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : Squarefree S)
    (hS0 : 0 < S) (h0 : IsDeparture σ S c₀ d₀ u₀) {K : ℝ → ℝ}
    (hK : Tendsto (fun X => K X / X) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X in atTop, ∃ A ⊆ departures σ S X,
      (1 - ε) * ((departures σ S X).card : ℝ) ≤ A.card ∧
      ∀ x ∈ A, ∀ x' ∈ departures σ S X, x' ≠ x → K1 x x' ≤ K X →
        K1 (c₀, d₀, u₀) x' ≤ K X := by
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
  set ν := nuS σ c₀ d₀ with hνdef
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
  -- the limits
  have L1 := tendsto_weighted_conicRegion hd hdc hΔ (a := θ₁) (b := a') (by linarith) le_rfl
    (by linarith)
  have L2 := tendsto_weighted_conicRegion hd hdc hΔ (a := b') (b := θ₂) (by linarith)
    (by linarith) le_rfl
  have L4 := tendsto_departures_nu hσ hS hS0 h0
  have L3 : Tendsto (fun X : ℝ => ((departures σ S (η * X)).card : ℝ) / X) atTop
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
  have hr : 0 < 2 * η / ((c₀ : ℝ) * A₀ + 1) := by
    have : (0 : ℝ) < c₀ := by linarith
    positivity
  have ev3 := hK.eventually (gt_mem_nhds hr)
  have ev4 := eventually_ge_atTop (max (1 / m) (1 / (m * η)))
  filter_upwards [ev1, ev2, ev3, ev4] with X hX1 hX2 hX3 hX4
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
    have hcardD : (departures σ S X).card = P.card :=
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
    have hF3 : F3.card ≤ (departures σ S (η * X)).card := by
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
          ((departures σ S (η * X)).card : ℝ) := by
        have := hbadc.trans (add_le_add (add_le_add hF1 hF2) hF3)
        exact_mod_cast this
      have k2 := hX1
      rw [← add_div, ← add_div, div_lt_iff₀ hX0] at k2
      linarith
    have r2 : 7 / 8 * ν * X < ((departures σ S X).card : ℝ) := by
      have := hX2
      rwa [lt_div_iff₀ hX0] at this
    have r3 : ((departures σ S X).card : ℝ) = good.card + (P.filter (fun x => ¬ gp x)).card := by
      rw [hcardD]; exact_mod_cast hsplit.symm
    rw [hcardA]
    have r4 : ε * (7 / 8 * ν * X) < ε * ((departures σ S X).card : ℝ) :=
      mul_lt_mul_of_pos_left r2 hε
    have r5 : 7 / 8 * (ε * ν) * X = ε * (7 / 8 * ν * X) := by ring
    linarith
  · -- the anchor
    intro y hy x' hx' hne hKx
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    rw [mem_filter] at hx
    obtain ⟨hxP, hxa, hxb, hxc⟩ := hx
    obtain ⟨hadm, -⟩ := (hmemX x).1 hxP
    rw [mem_departures hσ hS0] at hx'
    have hθ := theta_bound hadm.1 hxa hxb
    rw [show max (2 * a' ^ 2) (2 * b' ^ 2) = 1 - κ by rw [hκ]; ring] at hθ
    have hc₀r : (0 : ℝ) < c₀ := by linarith
    have hcA : 0 ≤ (c₀ : ℝ) * A₀ := by positivity
    have hKr : (c₀ : ℝ) * A₀ * (K X / X) ≤ 2 * η := by
      have h3 : K X / X < 2 * η / ((c₀ : ℝ) * A₀ + 1) := hX3
      rw [lt_div_iff₀ (by positivity)] at h3
      by_cases h4 : 0 ≤ K X / X
      · nlinarith
      · have : (c₀ : ℝ) * A₀ * (K X / X) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hcA (not_le.1 h4).le
        linarith
    have hKr' : (c₀ : ℝ) * A₀ * K X ≤ 2 * η * X := by
      have := mul_le_mul_of_nonneg_right hKr hX0.le
      rwa [mul_assoc, div_mul_cancel₀ _ hX0.ne'] at this
    exact anchor_step hσ hS hS0 h0 hadm hκ0 hκ1 hθ (by positivity) hxc hKr' hx'.1 hne hKx

end ConicFarey
