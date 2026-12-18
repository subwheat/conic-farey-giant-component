import ConicFarey.PairSquare

/-!
# Brick Q27: §6, the bounds of Corollary 6.2 are attained (`S = 7` and `S = 31`)

`Kmin_seven`: `x = (13, 9, 1)` and `x' = (251, 177, 7)` are departures of trace `(1, 7)`
(`13 + 9√2 = (3 + √2)P`, `251 + 177√2 = (3 + √2)³P`, `P = 3 + 2√2`) with the same label and
`K₁ = 21 = 3S`; by `equal_labels_lower` no two distinct departures with that label do better, so
`K_min(X, X) = 3S` (`S = 7 ≢ ±1 mod 5`).

`Kmin_thirtyone`: `x = (191, 135, 1)` and `x' = (2457, 1735, 23)` are departures of trace `(1, 31)`
(`(7 + 3√2)P²` and `(7 + 3√2)(5 − √2)²P²`) with the same label and `K₁ = 155 = 5S`, and no two
distinct departures with that label do better: `K_min(X, X) = 5S` (`S = 31 ≡ 1 mod 5`).
-/

namespace ConicFarey

lemma dep_13_9 : IsDeparture 1 7 13 9 1 where
  odd_c := by decide
  odd_d := by decide
  pos_d := by norm_num
  lt_c := by norm_num
  cop := Int.isCoprime_iff_gcd_eq_one.2 (by decide)
  five := by decide
  pos_u := by norm_num
  trace := by norm_num

lemma dep_251_177 : IsDeparture 1 7 251 177 7 where
  odd_c := by decide
  odd_d := by decide
  pos_d := by norm_num
  lt_c := by norm_num
  cop := Int.isCoprime_iff_gcd_eq_one.2 (by decide)
  five := by decide
  pos_u := by norm_num
  trace := by norm_num

lemma dep_191_135 : IsDeparture 1 31 191 135 1 where
  odd_c := by decide
  odd_d := by decide
  pos_d := by norm_num
  lt_c := by norm_num
  cop := Int.isCoprime_iff_gcd_eq_one.2 (by decide)
  five := by decide
  pos_u := by norm_num
  trace := by norm_num

lemma dep_2457_1735 : IsDeparture 1 31 2457 1735 23 where
  odd_c := by decide
  odd_d := by decide
  pos_d := by norm_num
  lt_c := by norm_num
  cop := Int.isCoprime_iff_gcd_eq_one.2 (by decide)
  five := by decide
  pos_u := by norm_num
  trace := by norm_num

/-- **`S = 7`**: the label of `(13, 9, 1)` has `K_min = 21 = 3S`, attained by `(251, 177, 7)`. -/
theorem Kmin_seven :
    K1 (13, 9, 1) (251, 177, 7) = 21 ∧ (7 : ℤ) ∣ 13 * 177 - 251 * 9 ∧ 13 * 1 ≡ 251 * 7 [ZMOD 4] ∧
    ∀ c' d' u' : ℤ, IsDeparture 1 7 c' d' u' → (13, 9) ≠ (c', d') → (7 : ℤ) ∣ 13 * d' - c' * 9 →
      13 * 1 ≡ c' * u' [ZMOD 4] → 21 ≤ K1 (13, 9, 1) (c', d', u') := by
  refine ⟨?_, by decide, by decide, ?_⟩
  · unfold K1; norm_num
  · intro c' d' u' h' hne hρ he
    have := (equal_labels_lower (Or.inl rfl) (by norm_num) dep_13_9 h' hne hρ he).1
    norm_num at this
    linarith

/-- **`S = 31`**: the label of `(191, 135, 1)` has `K_min = 155 = 5S`, attained by
`(2457, 1735, 23)`. -/
theorem Kmin_thirtyone :
    K1 (191, 135, 1) (2457, 1735, 23) = 155 ∧ (31 : ℤ) ∣ 191 * 1735 - 2457 * 135 ∧
    191 * 1 ≡ 2457 * 23 [ZMOD 4] ∧
    ∀ c' d' u' : ℤ, IsDeparture 1 31 c' d' u' → (191, 135) ≠ (c', d') →
      (31 : ℤ) ∣ 191 * d' - c' * 135 → 191 * 1 ≡ c' * u' [ZMOD 4] →
      155 ≤ K1 (191, 135, 1) (c', d', u') := by
  refine ⟨?_, by decide, by decide, ?_⟩
  · unfold K1; norm_num
  · intro c' d' u' h' hne hρ he
    have := (equal_labels_lower (Or.inl rfl) (by norm_num) dep_191_135 h' hne hρ he).2
      (by norm_num)
    norm_num at this
    linarith

end ConicFarey
