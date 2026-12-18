import ConicFarey.Necessity

/-!
# Theorem 6.1, last sentence: infinitely many pairs, of unbounded heights

Also `Kmin_le_five_every`: Corollary 6.2's `K_min(X, Y) ≤ 5S` for every trace, `S = 1` included.

Multiplication by `P⁶ = 19601 + 13860√2` (`P = 3 + 2√2`, norm `1`) maps a departure to a departure
of the same trace, depth, label and bit (`P⁶ ≡ 1` modulo `4` in the first coordinate, modulo `5`,
and it preserves the vanishing at `√2 ↦ R` modulo `S`), keeps `K₁`, `cc' − 2dd'` and `Suu'` of a
pair, and increases `c`. Iterating it on the pair given by `classes_sufficiency` gives
`classes_unbounded`.
-/

namespace ConicFarey

/-- The first coordinate of `(c + d√2) P⁶`. -/
def c6 (c d : ℤ) : ℤ := 19601 * c + 27720 * d

/-- The second coordinate of `(c + d√2) P⁶`. -/
def d6 (c d : ℤ) : ℤ := 13860 * c + 19601 * d

lemma IsDeparture.mulP6 {σ S c d u : ℤ} (h : IsDeparture σ S c d u) :
    IsDeparture σ S (c6 c d) (d6 c d) u := by
  obtain ⟨k, hk⟩ := h.odd_c
  obtain ⟨l, hl⟩ := h.odd_d
  have hd := h.pos_d
  have hdc := h.lt_c
  refine ⟨⟨19601 * k + 27720 * l + 23660, by simp only [c6]; rw [hk, hl]; ring⟩,
    ⟨13860 * k + 19601 * l + 16730, by simp only [d6]; rw [hk, hl]; ring⟩,
    by simp only [d6]; linarith, by simp only [c6, d6]; linarith, ?_, ?_, h.pos_u,
    by simp only [c6, d6]; linear_combination h.trace⟩
  · obtain ⟨a, b, hab⟩ := h.cop
    exact ⟨19601 * a - 13860 * b, -27720 * a + 19601 * b, by
      simp only [c6, d6]; linear_combination hab⟩
  · have hc5 : c6 c d ≡ c [ZMOD 5] :=
      Int.modEq_iff_dvd.2 ⟨-(3920 * c + 5544 * d), by simp only [c6]; ring⟩
    have hd5 : d6 c d ≡ d [ZMOD 5] :=
      Int.modEq_iff_dvd.2 ⟨-(2772 * c + 3920 * d), by simp only [d6]; ring⟩
    have hmod : c6 c d * (c6 c d - d6 c d) * (c6 c d + d6 c d) ≡ c * (c - d) * (c + d) [ZMOD 5] :=
      (hc5.mul (hc5.sub hd5)).mul (hc5.add hd5)
    intro h5
    apply h.five
    rw [Int.dvd_iff_emod_eq_zero] at h5 ⊢
    rw [← hmod]
    exact h5

lemma c6_gt {c d : ℤ} (hd : 0 < d) (hdc : d < c) : c < c6 c d := by
  simp only [c6]; linarith

lemma label_mulP6 {S R c d : ℤ} (hR : S ∣ R ^ 2 - 2) (hor : S ∣ c - R * d) :
    S ∣ c6 c d - R * d6 c d := by
  have : c6 c d - R * d6 c d = (19601 - 13860 * R) * (c - R * d) - 13860 * d * (R ^ 2 - 2) := by
    simp only [c6, d6]; ring
  rw [this]
  exact dvd_sub (dvd_mul_of_dvd_right hor _) (dvd_mul_of_dvd_right hR _)

lemma bit_mulP6 {c d u e : ℤ} (hb : c * u ≡ e [ZMOD 4]) : c6 c d * u ≡ e [ZMOD 4] :=
  (Int.modEq_iff_dvd.2 ⟨-((4900 * c + 6930 * d) * u), by simp only [c6]; ring⟩).trans hb

lemma K1_mulP6 (c₁ d₁ u₁ c₂ d₂ u₂ : ℤ) :
    K1 (c6 c₁ d₁, d6 c₁ d₁, u₁) (c6 c₂ d₂, d6 c₂ d₂, u₂) = K1 (c₁, d₁, u₁) (c₂, d₂, u₂) := by
  have : d6 c₁ d₁ * c6 c₂ d₂ - d6 c₂ d₂ * c6 c₁ d₁ = d₁ * c₂ - d₂ * c₁ := by
    simp only [c6, d6]; ring
  simp only [K1, this]

lemma dot_mulP6 (c₁ d₁ c₂ d₂ : ℤ) :
    c6 c₁ d₁ * c6 c₂ d₂ - 2 * d6 c₁ d₁ * d6 c₂ d₂ = c₁ * c₂ - 2 * d₁ * d₂ := by
  simp only [c6, d6]; ring

lemma ne_mulP6 {c₁ d₁ c₂ d₂ : ℤ} (hne : (c₁, d₁) ≠ (c₂, d₂)) :
    (c6 c₁ d₁, d6 c₁ d₁) ≠ (c6 c₂ d₂, d6 c₂ d₂) := by
  intro heq
  apply hne
  simp only [Prod.mk.injEq, c6, d6] at heq ⊢
  obtain ⟨hC, hD⟩ := heq
  exact ⟨by linear_combination 19601 * hC - 27720 * hD,
    by linear_combination -13860 * hC + 19601 * hD⟩

/-- **Theorem 6.1, last sentence**: when conditions (2)–(5) hold, there are pairs of departures with
the prescribed labels, `K₁ = g|mn|`, `σ(cc' − 2dd') = g(m² + 2n²)` and `Suu' = g|m² − 2n²|`, of
heights `c, c'` as large as we like. -/
theorem classes_unbounded {S R R' e e' g f m₀ n₀ r : ℤ} (hS : 0 < S) (hsq : Squarefree S)
    (h8 : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ S → p % 8 = 1 ∨ p % 8 = 7)
    (hR : S ∣ R ^ 2 - 2) (hR' : S ∣ R' ^ 2 - 2) (he : Odd e) (he' : Odd e')
    (hg : g = ((S.gcd (R' - R) : ℕ) : ℤ)) (hfg : S = g * f)
    (hm : Odd (r * m₀)) (hmn : IsCoprime m₀ n₀) (hn0 : n₀ ≠ 0) (hr : 0 < r)
    (h2 : 2 * (r * n₀) ^ 2 < (r * m₀) ^ 2 ↔ e ≡ e' [ZMOD 4])
    (h3 : f ∣ r * m₀ - R * (r * n₀))
    (h4 : IsCoprime r f) (h4' : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ r → p % 8 = 1 ∨ p % 8 = 7)
    (h5 : S % 5 = 1 ∨ S % 5 = 4 → (5 : ℤ) ∣ (r * m₀) * (r * n₀)) (N : ℕ) :
    ∃ σ c₁ d₁ u₁ c₂ d₂ u₂ : ℤ, (σ = 1 ∨ σ = -1) ∧ IsDeparture σ S c₁ d₁ u₁ ∧
      IsDeparture σ S c₂ d₂ u₂ ∧ (c₁, d₁) ≠ (c₂, d₂) ∧ S ∣ c₁ - R * d₁ ∧ S ∣ c₂ - R' * d₂ ∧
      c₁ * u₁ ≡ e [ZMOD 4] ∧ c₂ * u₂ ≡ e' [ZMOD 4] ∧
      K1 (c₁, d₁, u₁) (c₂, d₂, u₂) = ((g * |(r * m₀) * (r * n₀)| : ℤ) : ℝ) ∧
      σ * (c₁ * c₂ - 2 * d₁ * d₂) = g * ((r * m₀) ^ 2 + 2 * (r * n₀) ^ 2) ∧
      S * u₁ * u₂ = g * |(r * m₀) ^ 2 - 2 * (r * n₀) ^ 2| ∧
      (N : ℤ) < c₁ ∧ (N : ℤ) < c₂ := by
  suffices H : ∀ k : ℕ, ∃ σ c₁ d₁ u₁ c₂ d₂ u₂ : ℤ, (σ = 1 ∨ σ = -1) ∧ IsDeparture σ S c₁ d₁ u₁ ∧
      IsDeparture σ S c₂ d₂ u₂ ∧ (c₁, d₁) ≠ (c₂, d₂) ∧ S ∣ c₁ - R * d₁ ∧ S ∣ c₂ - R' * d₂ ∧
      c₁ * u₁ ≡ e [ZMOD 4] ∧ c₂ * u₂ ≡ e' [ZMOD 4] ∧
      K1 (c₁, d₁, u₁) (c₂, d₂, u₂) = ((g * |(r * m₀) * (r * n₀)| : ℤ) : ℝ) ∧
      σ * (c₁ * c₂ - 2 * d₁ * d₂) = g * ((r * m₀) ^ 2 + 2 * (r * n₀) ^ 2) ∧
      S * u₁ * u₂ = g * |(r * m₀) ^ 2 - 2 * (r * n₀) ^ 2| ∧
      (k : ℤ) < c₁ ∧ (k : ℤ) < c₂ from H N
  intro k
  induction k with
  | zero =>
    obtain ⟨σ, c₁, d₁, u₁, c₂, d₂, u₂, hσ, h₁, h₂, hne, o₁, o₂, b₁, b₂, hK, hdot, hu⟩ :=
      classes_sufficiency hS hsq h8 hR hR' he he' hg hfg hm hmn hn0 hr h2 h3 h4 h4' h5
    exact ⟨σ, c₁, d₁, u₁, c₂, d₂, u₂, hσ, h₁, h₂, hne, o₁, o₂, b₁, b₂, hK, hdot, hu,
      by have := h₁.pos_d; have := h₁.lt_c; push_cast; linarith,
      by have := h₂.pos_d; have := h₂.lt_c; push_cast; linarith⟩
  | succ k ih =>
    obtain ⟨σ, c₁, d₁, u₁, c₂, d₂, u₂, hσ, h₁, h₂, hne, o₁, o₂, b₁, b₂, hK, hdot, hu, hk₁, hk₂⟩ :=
      ih
    refine ⟨σ, c6 c₁ d₁, d6 c₁ d₁, u₁, c6 c₂ d₂, d6 c₂ d₂, u₂, hσ, h₁.mulP6, h₂.mulP6,
      ne_mulP6 hne, label_mulP6 hR o₁, label_mulP6 hR' o₂, bit_mulP6 b₁, bit_mulP6 b₂,
      by rw [K1_mulP6]; exact hK, ?_, hu, ?_, ?_⟩
    · have h6 := dot_mulP6 c₁ d₁ c₂ d₂
      rw [← hdot, ← h6]
    · have := c6_gt h₁.pos_d h₁.lt_c
      push_cast
      omega
    · have := c6_gt h₂.pos_d h₂.lt_c
      push_cast
      omega

/-- **Corollary 6.2, `K_min(X, Y) ≤ 5S` for every trace**, including `S = 1` (`Kmin_le_five_all`
asks `1 < S`; for `S = 1` all labels share the root, and `Kmin_equal_labels`, `Kmin_same_root`
give `3`, `5` or `1`). -/
theorem Kmin_le_five_every {S R R' e e' : ℤ} (hS : 0 < S) (hsq : Squarefree S)
    (h8 : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ S → p % 8 = 1 ∨ p % 8 = 7)
    (hR : S ∣ R ^ 2 - 2) (hR' : S ∣ R' ^ 2 - 2) (he : Odd e) (he' : Odd e') :
    ∃ σ c₁ d₁ u₁ c₂ d₂ u₂ : ℤ, (σ = 1 ∨ σ = -1) ∧ IsDeparture σ S c₁ d₁ u₁ ∧
      IsDeparture σ S c₂ d₂ u₂ ∧ (c₁, d₁) ≠ (c₂, d₂) ∧ S ∣ c₁ - R * d₁ ∧ S ∣ c₂ - R' * d₂ ∧
      c₁ * u₁ ≡ e [ZMOD 4] ∧ c₂ * u₂ ≡ e' [ZMOD 4] ∧ K1 (c₁, d₁, u₁) (c₂, d₂, u₂) ≤ 5 * S := by
  rcases lt_or_eq_of_le (show (1 : ℤ) ≤ S by omega) with h1 | h1
  · exact Kmin_le_five_all h1 hsq h8 hR hR' he he'
  · subst h1
    by_cases hee : e ≡ e' [ZMOD 4]
    · obtain ⟨σ, hσ, ⟨c₁, d₁, u₁, c₂, d₂, u₂, h₁, h₂, hne, o₁, -, b₁, b₂, hK⟩, -⟩ :=
        Kmin_equal_labels hS hsq h8 hR he
      refine ⟨σ, c₁, d₁, u₁, c₂, d₂, u₂, hσ, h₁, h₂, hne, o₁, one_dvd _, b₁, b₂.trans hee, ?_⟩
      rw [hK]
      split_ifs <;> norm_num
    · obtain ⟨σ, hσ, ⟨c₁, d₁, u₁, c₂, d₂, u₂, h₁, h₂, hne, o₁, -, b₁, b₂, hK⟩, -⟩ :=
        Kmin_same_root hS hsq h8 hR he he' hee
      refine ⟨σ, c₁, d₁, u₁, c₂, d₂, u₂, hσ, h₁, h₂, hne, o₁, one_dvd _, b₁, b₂, ?_⟩
      rw [hK]
      split_ifs <;> norm_num

end ConicFarey
