import ConicFarey.LabelCount
import ConicFarey.KminExamples

/-!
# Brick Q34: §6, lower bounds between labels and the matrix of `K_min` for `S = 7`

General lower bounds for two distinct departures of the same trace, from `pair_square`:

* `same_root_lower`: same square root of `2` modulo `S` (`S ∣ cd' − c'd`): `K₁ ≥ S`;
* `same_bit_lower`: same bit (`cu ≡ c'u' mod 4`): `K₁ ≥ 3`;
* `opposite_lower`: opposite orientations at one prime `p ∣ S`: `K₁ ≥ 2`.

For `S = 7` (labels `(e, ρ)`, `e ∈ {1, 3}`, `ρ ∈ {3, 4}`, `c u ≡ e mod 4`, `c ≡ ρ d mod 7`), these bounds
and `equal_labels_lower` are attained for every pair of labels: `Kmin_matrix_seven` proves the
matrix of the paper,
`(21 3 7 2; 3 21 2 7; 7 2 21 3; 2 7 3 21)` for the labels `(1,3), (1,4), (3,3), (3,4)`.
-/

namespace ConicFarey

lemma pair_n_ne_zero {σ S c d u c' d' u' q m n : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (h : IsDeparture σ S c d u) (h' : IsDeparture σ S c' d' u') (hne : (c, d) ≠ (c', d'))
    (hb : σ * (d * c' - d' * c) = 2 * q * m * n) : n ≠ 0 := by
  rintro rfl
  have hb0 : σ * (d * c' - d' * c) = 0 := by rw [hb]; ring
  have hb1 : d * c' - c * d' = 0 := by
    rcases hσ with rfl | rfl
    · linarith
    · linarith
  have hc := h.pos_d.trans h.lt_c
  have hc' := h'.pos_d.trans h'.lt_c
  obtain ⟨e1, e2⟩ := eq_of_cross_eq_zero hc hc' h.cop h'.cop hb1
  exact hne (by rw [e1, e2])

/-- **Same root**: two distinct departures with `S ∣ cd' − c'd` have `K₁ ≥ S`. -/
theorem same_root_lower {σ S c d u c' d' u' : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : 0 < S)
    (h : IsDeparture σ S c d u) (h' : IsDeparture σ S c' d' u')
    (hne : (c, d) ≠ (c', d')) (hρ : S ∣ c * d' - c' * d) :
    (S : ℝ) ≤ K1 (c, d, u) (c', d', u') := by
  obtain ⟨q, m, n, hq, hm, hmn, ha, hb, hk⟩ := pair_square hσ hS h h'
  rw [K1_pair hσ hq hb]
  have hn0 := pair_n_ne_zero hσ h h' hne hb
  have hcS : IsCoprime c S := by
    have h4 : IsCoprime c (2 * d ^ 2) :=
      h.odd_c.isCoprime_two.mul_right (h.cop.pow_right (n := 2))
    have h5 : IsCoprime c (-(2 * d ^ 2)) := h4.neg_right
    have := isCoprime_add_mul h5 (z := c)
    rw [show -(2 * d ^ 2) + c * c = c ^ 2 - 2 * d ^ 2 by ring, h.trace] at this
    exact (this.of_mul_right_left).of_mul_right_right
  have hSA : S ∣ σ * (c * c' - 2 * d * d') := by
    apply Dvd.dvd.mul_left
    apply hcS.symm.dvd_of_dvd_mul_left
    have e : c * (c * c' - 2 * d * d') = σ * S * u ^ 2 * c' - 2 * d * (c * d' - c' * d) := by
      rw [← h.trace]; ring
    rw [e]
    exact dvd_sub (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_mul_left S σ) _) _)
      (Dvd.dvd.mul_left hρ _)
  have hSB : S ∣ σ * (d * c' - d' * c) := by
    apply Dvd.dvd.mul_left
    rw [show d * c' - d' * c = -(c * d' - c' * d) by ring]
    exact hρ.neg_right
  have hSq : S ∣ q := by
    obtain ⟨α, β, hab⟩ := isCoprime_sum_prod hm hmn
    rw [ha] at hSA
    rw [hb] at hSB
    have : q = α * (q * (m ^ 2 + 2 * n ^ 2)) + β * (2 * q * m * n) := by
      linear_combination -q * hab
    rw [this]
    exact dvd_add (Dvd.dvd.mul_left hSA _) (Dvd.dvd.mul_left hSB _)
  have hSq' : S ≤ q := Int.le_of_dvd hq hSq
  have hm0 : m ≠ 0 := by rintro rfl; exact (Int.not_odd_iff_even.2 ⟨0, by norm_num⟩) hm
  have hmn1 : 1 ≤ |m * n| := Int.one_le_abs (mul_ne_zero hm0 hn0)
  have : S ≤ q * |m * n| := by nlinarith
  exact_mod_cast this

/-- **Same bit**: two distinct departures with `cu ≡ c'u' mod 4` have `K₁ ≥ 3`. -/
theorem same_bit_lower {σ S c d u c' d' u' : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : 0 < S)
    (h : IsDeparture σ S c d u) (h' : IsDeparture σ S c' d' u')
    (hne : (c, d) ≠ (c', d')) (he : c * u ≡ c' * u' [ZMOD 4]) :
    3 ≤ K1 (c, d, u) (c', d', u') := by
  obtain ⟨q, m, n, hq, hm, hmn, ha, hb, hk⟩ := pair_square hσ hS h h'
  rw [K1_pair hσ hq hb]
  have hgt : 2 * n ^ 2 < m ^ 2 := (pair_mod_four hσ h h' hm ha hk).2 he
  have hn0 := pair_n_ne_zero hσ h h' hne hb
  have hn1 : 1 ≤ |n| := Int.one_le_abs hn0
  have hm3 : 3 ≤ |m| := by
    obtain ⟨j, hj⟩ := odd_abs.2 hm
    have hm0 := abs_nonneg m
    by_contra hlt
    have h1 : |m| = 1 := by omega
    have : m ^ 2 = 1 := by rw [← sq_abs, h1]; norm_num
    have : 1 ≤ n ^ 2 := by rw [← sq_abs]; nlinarith
    linarith
  have hmn3 : 3 ≤ |m * n| := by rw [abs_mul]; nlinarith
  have : 3 ≤ q * |m * n| := by nlinarith
  exact_mod_cast this

/-- **Opposite orientations at a prime `p ∣ S`**: `K₁ ≥ 2`. -/
theorem opposite_lower {σ S c d u c' d' u' p R : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : 0 < S)
    (h : IsDeparture σ S c d u) (h' : IsDeparture σ S c' d' u')
    (hne : (c, d) ≠ (c', d')) (hp : Prime p) (hp2 : ¬ p ∣ 2) (hpS : p ∣ S)
    (hR2 : p ∣ R ^ 2 - 2) (hR : p ∣ c - R * d) (hR' : p ∣ c' + R * d') :
    2 ≤ K1 (c, d, u) (c', d', u') := by
  obtain ⟨q, m, n, hq, hm, hmn, ha, hb, hk⟩ := pair_square hσ hS h h'
  rw [K1_pair hσ hq hb]
  have hn0 := pair_n_ne_zero hσ h h' hne hb
  have hm0 : m ≠ 0 := by rintro rfl; exact (Int.not_odd_iff_even.2 ⟨0, by norm_num⟩) hm
  have hcong := ((pair_local hσ h h' hp hp2 hpS hR2 hR hm hmn ha hb).2 hR').2
  have hmn2 : 2 ≤ |m * n| := by
    by_contra hlt
    have h1 : |m * n| = 1 := by
      have := Int.one_le_abs (mul_ne_zero hm0 hn0); omega
    rw [abs_mul] at h1
    have hm1 : m ^ 2 = 1 := by
      have : |m| = 1 := by
        have := Int.one_le_abs hm0; have := Int.one_le_abs hn0; nlinarith
      rw [← sq_abs, this]; norm_num
    have hn1 : n ^ 2 = 1 := by
      have : |n| = 1 := by
        have := Int.one_le_abs hm0; have := Int.one_le_abs hn0; nlinarith
      rw [← sq_abs, this]; norm_num
    have h3 : p ∣ (m - R * n) * (m + R * n) := Dvd.dvd.mul_right hcong _
    have h4 : p ∣ 1 := by
      have e : (1 : ℤ) = -((m - R * n) * (m + R * n)) - (R ^ 2 - 2) := by
        linear_combination hm1 - R ^ 2 * hn1
      rw [e]
      exact dvd_sub (dvd_neg.2 h3) hR2
    exact hp.not_isUnit (isUnit_of_dvd_one h4)
  have : 2 ≤ q * |m * n| := by nlinarith
  exact_mod_cast this

/-! ### The matrix for `S = 7` -/

lemma dep7_5333_3771 : IsDeparture 1 7 5333 3771 1 where
  odd_c := by decide
  odd_d := by decide
  pos_d := by norm_num
  lt_c := by norm_num
  cop := Int.isCoprime_iff_gcd_eq_one.2 (by decide)
  five := by decide
  pos_u := by norm_num
  trace := by norm_num

lemma dep7_13411_9483 : IsDeparture 1 7 13411 9483 7 where
  odd_c := by decide
  odd_d := by decide
  pos_d := by norm_num
  lt_c := by norm_num
  cop := Int.isCoprime_iff_gcd_eq_one.2 (by decide)
  five := by decide
  pos_u := by norm_num
  trace := by norm_num

lemma dep7_2547_1801 : IsDeparture 1 7 2547 1801 1 where
  odd_c := by decide
  odd_d := by decide
  pos_d := by norm_num
  lt_c := by norm_num
  cop := Int.isCoprime_iff_gcd_eq_one.2 (by decide)
  five := by decide
  pos_u := by norm_num
  trace := by norm_num

lemma dep7_49629_35093 : IsDeparture 1 7 49629 35093 7 where
  odd_c := by decide
  odd_d := by decide
  pos_d := by norm_num
  lt_c := by norm_num
  cop := Int.isCoprime_iff_gcd_eq_one.2 (by decide)
  five := by decide
  pos_u := by norm_num
  trace := by norm_num

lemma dep7_27_19 : IsDeparture 1 7 27 19 1 where
  odd_c := by decide
  odd_d := by decide
  pos_d := by norm_num
  lt_c := by norm_num
  cop := Int.isCoprime_iff_gcd_eq_one.2 (by decide)
  five := by decide
  pos_u := by norm_num
  trace := by norm_num

lemma dep7_69_47 : IsDeparture 1 7 69 47 7 where
  odd_c := by decide
  odd_d := by decide
  pos_d := by norm_num
  lt_c := by norm_num
  cop := Int.isCoprime_iff_gcd_eq_one.2 (by decide)
  five := by decide
  pos_u := by norm_num
  trace := by norm_num

lemma dep7_437_309 : IsDeparture 1 7 437 309 1 where
  odd_c := by decide
  odd_d := by decide
  pos_d := by norm_num
  lt_c := by norm_num
  cop := Int.isCoprime_iff_gcd_eq_one.2 (by decide)
  five := by decide
  pos_u := by norm_num
  trace := by norm_num

lemma dep7_157_111 : IsDeparture 1 7 157 111 1 where
  odd_c := by decide
  odd_d := by decide
  pos_d := by norm_num
  lt_c := by norm_num
  cop := Int.isCoprime_iff_gcd_eq_one.2 (by decide)
  five := by decide
  pos_u := by norm_num
  trace := by norm_num

lemma dep7_3_1 : IsDeparture 1 7 3 1 1 where
  odd_c := by decide
  odd_d := by decide
  pos_d := by norm_num
  lt_c := by norm_num
  cop := Int.isCoprime_iff_gcd_eq_one.2 (by decide)
  five := by decide
  pos_u := by norm_num
  trace := by norm_num

lemma dep7_86523_61181 : IsDeparture 1 7 86523 61181 1 where
  odd_c := by decide
  odd_d := by decide
  pos_d := by norm_num
  lt_c := by norm_num
  cop := Int.isCoprime_iff_gcd_eq_one.2 (by decide)
  five := by decide
  pos_u := by norm_num
  trace := by norm_num

lemma dep7_31083_21979 : IsDeparture 1 7 31083 21979 1 where
  odd_c := by decide
  odd_d := by decide
  pos_d := by norm_num
  lt_c := by norm_num
  cop := Int.isCoprime_iff_gcd_eq_one.2 (by decide)
  five := by decide
  pos_u := by norm_num
  trace := by norm_num

/-- The matrix of `K_min` for `S = 7`: `21` for equal labels, `7` for the same root and different
bits, `3` for the same bit and different roots, `2` otherwise. -/
def Mseven (e ρ e' ρ' : ℤ) : ℤ :=
  if ρ = ρ' then (if e = e' then 21 else 7) else (if e = e' then 3 else 2)

/-- **The matrix of `K_min` for `S = 7`** (§6, after Corollary 6.2): for any two labels
`(e, ρ)`, `(e', ρ')` (`e ∈ {1, 3}`, `ρ ∈ {3, 4}`), two distinct departures of trace `(1, 7)` with these
labels have `K₁ ≥ Mseven`, and the bound is attained. -/
theorem Kmin_matrix_seven {e ρ e' ρ' : ℤ} (he : e = 1 ∨ e = 3) (hρ : ρ = 3 ∨ ρ = 4)
    (he' : e' = 1 ∨ e' = 3) (hρ' : ρ' = 3 ∨ ρ' = 4) :
    (∃ c d u c' d' u' : ℤ, IsDeparture 1 7 c d u ∧ IsDeparture 1 7 c' d' u' ∧
      (c, d) ≠ (c', d') ∧ c * u ≡ e [ZMOD 4] ∧ (7 : ℤ) ∣ c - ρ * d ∧
      c' * u' ≡ e' [ZMOD 4] ∧ (7 : ℤ) ∣ c' - ρ' * d' ∧
      K1 (c, d, u) (c', d', u') = (Mseven e ρ e' ρ' : ℝ)) ∧
    (∀ c d u c' d' u' : ℤ, IsDeparture 1 7 c d u → IsDeparture 1 7 c' d' u' →
      (c, d) ≠ (c', d') → c * u ≡ e [ZMOD 4] → (7 : ℤ) ∣ c - ρ * d →
      c' * u' ≡ e' [ZMOD 4] → (7 : ℤ) ∣ c' - ρ' * d' →
      (Mseven e ρ e' ρ' : ℝ) ≤ K1 (c, d, u) (c', d', u')) := by
  constructor
  · rcases he with rfl | rfl <;> rcases hρ with rfl | rfl <;> rcases he' with rfl | rfl <;>
      rcases hρ' with rfl | rfl
    · exact ⟨13, 9, 1, 251, 177, 7, dep_13_9, dep_251_177, by decide, by decide, by decide, by decide,
        by decide, by norm_num [K1, Mseven]⟩
    · exact ⟨437, 309, 1, 157, 111, 1, dep7_437_309, dep7_157_111, by decide, by decide, by decide, by decide,
        by decide, by norm_num [K1, Mseven]⟩
    · exact ⟨13, 9, 1, 3, 1, 1, dep_13_9, dep7_3_1, by decide, by decide, by decide, by decide,
        by decide, by norm_num [K1, Mseven]⟩
    · exact ⟨13, 9, 1, 27, 19, 1, dep_13_9, dep7_27_19, by decide, by decide, by decide, by decide,
        by decide, by norm_num [K1, Mseven]⟩
    · exact ⟨157, 111, 1, 437, 309, 1, dep7_157_111, dep7_437_309, by decide, by decide, by decide, by decide,
        by decide, by norm_num [K1, Mseven]⟩
    · exact ⟨5333, 3771, 1, 13411, 9483, 7, dep7_5333_3771, dep7_13411_9483, by decide, by decide, by decide, by decide,
        by decide, by norm_num [K1, Mseven]⟩
    · exact ⟨5333, 3771, 1, 2547, 1801, 1, dep7_5333_3771, dep7_2547_1801, by decide, by decide, by decide, by decide,
        by decide, by norm_num [K1, Mseven]⟩
    · exact ⟨157, 111, 1, 27, 19, 1, dep7_157_111, dep7_27_19, by decide, by decide, by decide, by decide,
        by decide, by norm_num [K1, Mseven]⟩
    · exact ⟨3, 1, 1, 13, 9, 1, dep7_3_1, dep_13_9, by decide, by decide, by decide, by decide,
        by decide, by norm_num [K1, Mseven]⟩
    · exact ⟨2547, 1801, 1, 5333, 3771, 1, dep7_2547_1801, dep7_5333_3771, by decide, by decide, by decide, by decide,
        by decide, by norm_num [K1, Mseven]⟩
    · exact ⟨2547, 1801, 1, 49629, 35093, 7, dep7_2547_1801, dep7_49629_35093, by decide, by decide, by decide, by decide,
        by decide, by norm_num [K1, Mseven]⟩
    · exact ⟨86523, 61181, 1, 31083, 21979, 1, dep7_86523_61181, dep7_31083_21979, by decide, by decide, by decide, by decide,
        by decide, by norm_num [K1, Mseven]⟩
    · exact ⟨27, 19, 1, 13, 9, 1, dep7_27_19, dep_13_9, by decide, by decide, by decide, by decide,
        by decide, by norm_num [K1, Mseven]⟩
    · exact ⟨27, 19, 1, 157, 111, 1, dep7_27_19, dep7_157_111, by decide, by decide, by decide, by decide,
        by decide, by norm_num [K1, Mseven]⟩
    · exact ⟨31083, 21979, 1, 86523, 61181, 1, dep7_31083_21979, dep7_86523_61181, by decide, by decide, by decide, by decide,
        by decide, by norm_num [K1, Mseven]⟩
    · exact ⟨27, 19, 1, 69, 47, 7, dep7_27_19, dep7_69_47, by decide, by decide, by decide, by decide,
        by decide, by norm_num [K1, Mseven]⟩
  · intro c d u c' d' u' h h' hne hce hcρ hce' hcρ'
    have hσ : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := Or.inl rfl
    by_cases hρρ : ρ = ρ'
    · subst hρρ
      have hrt : (7 : ℤ) ∣ c * d' - c' * d := by
        have e1 : c * d' - c' * d = (c - ρ * d) * d' - (c' - ρ * d') * d := by ring
        rw [e1]; exact dvd_sub (Dvd.dvd.mul_right hcρ _) (Dvd.dvd.mul_right hcρ' _)
      by_cases hee : e = e'
      · subst hee
        have := (equal_labels_lower hσ (by norm_num) h h' hne hrt (hce.trans hce'.symm)).1
        simp only [Mseven, ite_true]
        norm_num at this ⊢
        linarith
      · have := same_root_lower hσ (by norm_num) h h' hne hrt
        simp only [Mseven, hee, ite_true, ite_false]
        norm_num at this ⊢
        linarith
    · have hR' : (7 : ℤ) ∣ c' + ρ * d' := by
        have e1 : ρ = 7 - ρ' := by omega
        rw [e1, show c' + (7 - ρ') * d' = (c' - ρ' * d') + 7 * d' by ring]
        exact dvd_add hcρ' (dvd_mul_right 7 d')
      have hR2 : (7 : ℤ) ∣ ρ ^ 2 - 2 := by rcases hρ with rfl | rfl <;> decide
      by_cases hee : e = e'
      · subst hee
        have := same_bit_lower hσ (by norm_num) h h' hne (hce.trans hce'.symm)
        simp only [Mseven, hρρ, ite_true, ite_false]
        norm_num
        exact this
      · have := opposite_lower hσ (by norm_num) h h' hne (Int.prime_ofNat_iff.2 (by decide))
          (by decide) dvd_rfl hR2 hcρ hR'
        simp only [Mseven, hρρ, hee, ite_false]
        norm_num
        exact this

end ConicFarey
