import ConicFarey.SplitW

/-!
# Brick Q38: §6, sufficiency of Theorem 6.1 in general, and `K_min(X, Y) ≤ 5S` for all labels

`pair_of_vw`: the pair `v = ZB̄²`, `w = ZU²/f` of `pair_BU_alg` becomes a pair of departures after a
common even power of `P = 3 + 2√2` (as in `pair_of_mn_unbounded`, now with depths `|Nm B|` and `|t|`).
`pair_of_split` drops the condition `gcd(m − Rn, g) = 1` of `pair_of_mn`. `upper_mixed_root` and
**`Kmin_le_five_all`**: `K_min(X, Y) ≤ 5S` for every pair of labels of a squarefree trace `S`.
-/

namespace ConicFarey

lemma iter_dep_pos {w : ℤ × ℤ} {k : ℕ} (hk1 : 0 < (stepP^[k] w).1) (hk2 : 0 < (stepP^[k] w).2)
    (j : ℕ) (hj : k + 1 ≤ j) :
    0 < (stepP^[j] w).1 ∧ 0 < (stepP^[j] w).2 ∧ (stepP^[j] w).2 < (stepP^[j] w).1 := by
  have hjk : j = (j - (k + 1)) + 1 + k := by omega
  rw [hjk, Function.iterate_add_apply, Function.iterate_add_apply]
  obtain ⟨q1, q2⟩ := stepP_pos (j - (k + 1)) (stepP^[1] (stepP^[k] w))
    (stepP_pos 1 _ hk1 hk2).1 (stepP_pos 1 _ hk1 hk2).2
  refine ⟨q1, q2, ?_⟩
  rcases Nat.eq_zero_or_pos (j - (k + 1)) with h0 | h0
  · rw [h0]
    simp only [Function.iterate_zero, id, Function.iterate_one, stepP]
    omega
  · obtain ⟨m', hm'⟩ : ∃ m', j - (k + 1) = m' + 1 := ⟨j - (k + 1) - 1, by omega⟩
    rw [hm', Function.iterate_succ_apply']
    have := stepP_pos m' (stepP^[1] (stepP^[k] w))
      (stepP_pos 1 _ hk1 hk2).1 (stepP_pos 1 _ hk1 hk2).2
    simp only [stepP]
    omega

lemma sq_class5 : ∀ x y : ZMod 5, y ≠ 0 → (x * y ^ 2 = 1 ∨ x * y ^ 2 = 4) → (x = 1 ∨ x = 4) := by
  decide

lemma sq_mod_eight {x : ℤ} (hx : Odd x) : x ^ 2 % 8 = 1 := by
  obtain ⟨k, rfl⟩ := hx
  obtain ⟨j, hj⟩ := Int.even_mul_succ_self k
  have : (2 * k + 1) ^ 2 = 8 * j + 1 := by linear_combination 4 * hj
  omega

/-- The pair `v`, `w` (with `f Nm(B)² w = (m − n√2)² v`) gives two departures after a common power of
`P`. -/
lemma pair_of_vw {σ S R e f g m n Nb v₁ v₂ c' d' t : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (h7 : σ * S % 8 = 7) (hR : S ∣ R ^ 2 - 2)
    (hNo : Odd Nb) (h5N : ¬ (5 : ℤ) ∣ Nb) (h5S : ¬ (5 : ℤ) ∣ S)
    (ev0 : v₁ ^ 2 - 2 * v₂ ^ 2 = σ * S * Nb ^ 2) (copv : IsCoprime v₁ v₂)
    (posv0 : 0 < (v₁ : ℝ) + v₂ * √2) (orv : S ∣ v₁ - R * v₂) (bitv : v₁ * |Nb| ≡ e [ZMOD 4])
    (ew0 : c' ^ 2 - 2 * d' ^ 2 = σ * S * t ^ 2) (hto : Odd t) (copw : IsCoprime c' d')
    (posw0 : 0 < (c' : ℝ) + d' * √2)
    (hdot0 : σ * (v₁ * c' - 2 * v₂ * d') = g * (m ^ 2 + 2 * n ^ 2))
    (hcr0 : σ * (v₂ * c' - d' * v₁) = 2 * g * m * n)
    (hc' : f * Nb ^ 2 * c' = (m ^ 2 + 2 * n ^ 2) * v₁ + 2 * (-2 * m * n) * v₂)
    (hd' : f * Nb ^ 2 * d' = (-2 * m * n) * v₁ + (m ^ 2 + 2 * n ^ 2) * v₂)
    (hk0 : S * |Nb| * |t| = g * |m ^ 2 - 2 * n ^ 2|) (hg0 : g ≠ 0)
    (hm : Odd m) (hmn5 : ¬ ((5 : ℤ) ∣ m ∧ (5 : ℤ) ∣ n)) (hn0 : n ≠ 0)
    (h5 : σ * S % 5 = 1 ∨ σ * S % 5 = 4 → (5 : ℤ) ∣ m * n) :
    ∃ c₁ d₁ c₂ d₂ u₂ : ℤ, IsDeparture σ S c₁ d₁ |Nb| ∧ IsDeparture σ S c₂ d₂ u₂ ∧
      (c₁, d₁) ≠ (c₂, d₂) ∧ S ∣ c₁ - R * d₁ ∧ c₁ * |Nb| ≡ e [ZMOD 4] ∧
      σ * (c₁ * c₂ - 2 * d₁ * d₂) = g * (m ^ 2 + 2 * n ^ 2) ∧
      σ * (d₁ * c₂ - d₂ * c₁) = 2 * g * m * n ∧ S * |Nb| * u₂ = g * |m ^ 2 - 2 * n ^ 2| := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hm0 : m ≠ 0 := by rintro rfl; exact (Int.not_odd_iff_even.2 ⟨0, by norm_num⟩) hm
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hNb0 : Nb ≠ 0 := by rintro rfl; exact (Int.not_odd_iff_even.2 ⟨0, by norm_num⟩) hNo
  have ht0 : t ≠ 0 := by rintro rfl; exact (Int.not_odd_iff_even.2 ⟨0, by norm_num⟩) hto
  have hcr1 : v₂ * c' - d' * v₁ = σ * (2 * g * m * n) := by
    linear_combination σ * hcr0 - (v₂ * c' - d' * v₁) * hσ2
  have hdot1 : v₁ * c' - 2 * v₂ * d' = σ * (g * (m ^ 2 + 2 * n ^ 2)) := by
    linear_combination σ * hdot0 - (v₁ * c' - 2 * v₂ * d') * hσ2
  set a : ℤ := m ^ 2 + 2 * n ^ 2 with ha
  set b : ℤ := -2 * m * n with hb
  set v : ℤ × ℤ := (v₁, v₂) with hv
  set w : ℤ × ℤ := (c', d') with hw
  have ev : v.1 ^ 2 - 2 * v.2 ^ 2 = σ * S * Nb ^ 2 := ev0
  have ew : w.1 ^ 2 - 2 * w.2 ^ 2 = σ * S * t ^ 2 := ew0
  have posv : 0 < (v.1 : ℝ) + v.2 * √2 := posv0
  have posw : 0 < (w.1 : ℝ) + w.2 * √2 := posw0
  have hfw : mulW (f * Nb ^ 2) 0 w = mulW a b v := by
    simp only [mulW, hw, hv, Prod.mk.injEq]
    constructor
    · linear_combination hc'
    · linear_combination hd'
  have hS8 : σ * S * t ^ 2 % 8 = 7 := by rw [Int.mul_emod, h7, sq_mod_eight hto]; norm_num
  have hS8v : σ * S * Nb ^ 2 % 8 = 7 := by rw [Int.mul_emod, h7, sq_mod_eight hNo]; norm_num
  have hp5 : Prime (5 : ℤ) := Int.prime_ofNat_iff.2 Nat.prime_five
  have hNb5 : ((Nb : ℤ) : ZMod 5) ≠ 0 := fun h =>
    h5N (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd Nb 5).1 h)
  have hN5 : ((v₁ : ZMod 5)) ^ 2 - 2 * ((v₂ : ZMod 5)) ^ 2 =
      ((σ * S : ℤ) : ZMod 5) * ((Nb : ℤ) : ZMod 5) ^ 2 := by
    have : ((v₁ ^ 2 - 2 * v₂ ^ 2 : ℤ) : ZMod 5) = ((σ * S * Nb ^ 2 : ℤ) : ZMod 5) := by rw [ev0]
    push_cast at this ⊢
    exact this
  have hN5' : ((v₁ : ZMod 5)) ^ 2 - 2 * ((v₂ : ZMod 5)) ^ 2 ≠ 0 := by
    intro h0
    have h1 : ((σ * S * Nb ^ 2 : ℤ) : ZMod 5) = 0 := by
      rw [← ev0]; push_cast; exact h0
    have h2 : (5 : ℤ) ∣ σ * S * Nb ^ 2 := by
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).1 h1
    rcases hp5.dvd_or_dvd h2 with h3 | h3
    · rcases hp5.dvd_or_dvd h3 with h4 | h4
      · rcases hσ with rfl | rfl <;> omega
      · exact h5S h4
    · exact h5N (hp5.dvd_of_dvd_pow h3)
  obtain ⟨kv, hkv1, hkv2⟩ := exists_iter_pos posv
  obtain ⟨kw, hkw1, hkw2⟩ := exists_iter_pos posw
  have key : ∀ j : ℕ, kv + kw + 1 ≤ j → Even j →
      adm5 (step5^[j] ((v₁ : ZMod 5), (v₂ : ZMod 5))) →
      adm5 (mul5 (a : ZMod 5) (b : ZMod 5) (step5^[j] ((v₁ : ZMod 5), (v₂ : ZMod 5)))) →
      ∃ c₁ d₁ c₂ d₂ u₂ : ℤ, IsDeparture σ S c₁ d₁ |Nb| ∧ IsDeparture σ S c₂ d₂ u₂ ∧
        (c₁, d₁) ≠ (c₂, d₂) ∧ S ∣ c₁ - R * d₁ ∧ c₁ * |Nb| ≡ e [ZMOD 4] ∧
        σ * (c₁ * c₂ - 2 * d₁ * d₂) = g * (m ^ 2 + 2 * n ^ 2) ∧
        σ * (d₁ * c₂ - d₂ * c₁) = 2 * g * m * n ∧ S * |Nb| * u₂ = g * |m ^ 2 - 2 * n ^ 2| := by
    intro j hj hje hadm1 hadm2
    obtain ⟨ev', ov'⟩ := stepP_props hR j v ev orv
    obtain ⟨ew', -⟩ := stepP_props (m := 1) (R := R) (one_dvd _) j w ew (one_dvd _)
    have posv' := iter_dep_pos hkv1 hkv2 j (by omega)
    have posw' := iter_dep_pos hkw1 hkw2 j (by omega)
    obtain ⟨hvo1, hvo2⟩ := odd_odd_of_norm ev' hS8v
    obtain ⟨hwo1, hwo2⟩ := odd_odd_of_norm ew' hS8
    have five_of : ∀ x y : ℤ, adm5 ((x : ZMod 5), (y : ZMod 5)) →
        ¬ (5 : ℤ) ∣ x * (x - y) * (x + y) :=
      fun x y hxy hd => hxy (by
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd (x * (x - y) * (x + y)) 5).2 (by exact_mod_cast hd)
        push_cast at this
        exact this)
    have hm5v : ((stepP^[j] v).1 : ZMod 5) = (step5^[j] ((v₁ : ZMod 5), (v₂ : ZMod 5))).1 ∧
        ((stepP^[j] v).2 : ZMod 5) = (step5^[j] ((v₁ : ZMod 5), (v₂ : ZMod 5))).2 := by
      have := stepP_mod5 j v
      simp only [hv] at this ⊢
      rw [← this]; exact ⟨rfl, rfl⟩
    have hXY : mulW a b (stepP^[j] v) =
        (f * Nb ^ 2 * (stepP^[j] w).1, f * Nb ^ 2 * (stepP^[j] w).2) := by
      rw [← stepP_mulW, ← hfw, stepP_mulW]
      simp only [mulW]
      ext <;> ring
    have hm5w : (((mulW a b (stepP^[j] v)).1 : ZMod 5), ((mulW a b (stepP^[j] v)).2 : ZMod 5)) =
        mul5 (a : ZMod 5) (b : ZMod 5) (step5^[j] ((v₁ : ZMod 5), (v₂ : ZMod 5))) := by
      rw [mulW_mod5, ← stepP_mod5 j v]
    have fv : ¬ (5 : ℤ) ∣ (stepP^[j] v).1 * ((stepP^[j] v).1 - (stepP^[j] v).2) *
        ((stepP^[j] v).1 + (stepP^[j] v).2) := by
      apply five_of
      rw [hm5v.1, hm5v.2]
      exact hadm1
    have fw : ¬ (5 : ℤ) ∣ (stepP^[j] w).1 * ((stepP^[j] w).1 - (stepP^[j] w).2) *
        ((stepP^[j] w).1 + (stepP^[j] w).2) := by
      intro hdiv
      have hX := five_of _ _ (by rw [hm5w]; exact hadm2)
      apply hX
      rw [hXY]
      dsimp only
      have e : f * Nb ^ 2 * (stepP^[j] w).1 * (f * Nb ^ 2 * (stepP^[j] w).1 -
          f * Nb ^ 2 * (stepP^[j] w).2) * (f * Nb ^ 2 * (stepP^[j] w).1 +
          f * Nb ^ 2 * (stepP^[j] w).2) = (f * Nb ^ 2) ^ 3 * ((stepP^[j] w).1 *
          ((stepP^[j] w).1 - (stepP^[j] w).2) * ((stepP^[j] w).1 + (stepP^[j] w).2)) := by ring
      rw [e]
      exact Dvd.dvd.mul_left hdiv _
    have depv : IsDeparture σ S (stepP^[j] v).1 (stepP^[j] v).2 |Nb| :=
      ⟨hvo1, hvo2, posv'.2.1, posv'.2.2, stepP_coprime j v copv, fv, abs_pos.2 hNb0,
        by rw [ev', sq_abs]⟩
    have depw : IsDeparture σ S (stepP^[j] w).1 (stepP^[j] w).2 |t| :=
      ⟨hwo1, hwo2, posw'.2.1, posw'.2.2, stepP_coprime j w copw, fw, abs_pos.2 ht0,
        by rw [ew', sq_abs]⟩
    have hcr := stepP_cross j v w
    have hdt := stepP_dot j v w
    simp only [hv, hw] at hcr hdt
    rw [hcr1] at hcr
    rw [hdot1] at hdt
    refine ⟨_, _, _, _, _, depv, depw, ?_, ov', ?_, ?_, ?_, hk0⟩
    · intro heq
      simp only [Prod.mk.injEq] at heq
      rw [heq.1, heq.2] at hcr
      have : 2 * σ * g * m * n = 0 := by linarith
      simp only [mul_eq_zero] at this
      rcases this with (((h | h) | h) | h) | h
      · norm_num at h
      · exact hσ0 h
      · exact hg0 h
      · exact hm0 h
      · exact hn0 h
    · have h1 : (stepP^[j] v).1 ≡ v₁ [ZMOD 4] := by
        apply (ZMod.intCast_eq_intCast_iff _ _ 4).1
        rw [stepP_mod4, hje.neg_one_pow, one_mul]
      exact (h1.mul_right _).trans bitv
    · rw [hdt]; linear_combination g * (m ^ 2 + 2 * n ^ 2) * hσ2
    · rw [hcr]; linear_combination 2 * g * m * n * hσ2
  -- choose `j` among three consecutive even values
  set j₀ := 2 * (kv + kw + 1) with hj₀
  have hev0 : Even j₀ := ⟨kv + kw + 1, by omega⟩
  have hn5 : ((step5^[j₀] ((v₁ : ZMod 5), (v₂ : ZMod 5))).1) ^ 2 -
      2 * ((step5^[j₀] ((v₁ : ZMod 5), (v₂ : ZMod 5))).2) ^ 2 =
      (v₁ : ZMod 5) ^ 2 - 2 * (v₂ : ZMod 5) ^ 2 := by
    rw [← stepP_mod5 j₀ v]
    have := (stepP_props hR j₀ v ev orv).1
    have h1 : (((stepP^[j₀] v).1 ^ 2 - 2 * (stepP^[j₀] v).2 ^ 2 : ℤ) : ZMod 5) =
        ((v₁ ^ 2 - 2 * v₂ ^ 2 : ℤ) : ZMod 5) := by
      rw [this, ← ev]
    push_cast at h1
    exact h1
  have hab5 : ((a : ℤ) : ZMod 5) = (m : ZMod 5) ^ 2 + 2 * (n : ZMod 5) ^ 2 ∧
      ((b : ℤ) : ZMod 5) = -2 * (m : ZMod 5) * (n : ZMod 5) := by
    simp only [ha, hb]; push_cast; exact ⟨rfl, rfl⟩
  have hvj := zmod5_pair (step5^[j₀] ((v₁ : ZMod 5), (v₂ : ZMod 5))) (m : ZMod 5) (n : ZMod 5)
    (by rw [hn5]; exact hN5')
    (by
      rintro ⟨h1, h2⟩
      have d1 : (5 : ℤ) ∣ m := by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd m 5).1 h1
      have d2 : (5 : ℤ) ∣ n := by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd n 5).1 h2
      exact hmn5 ⟨d1, d2⟩)
    (by
      intro hsq
      rw [hn5, hN5] at hsq
      have hc := sq_class5 _ _ hNb5 hsq
      have := h5 (mod5_of_cast hc)
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (m * n) 5).2 (by exact_mod_cast this)
      push_cast at this
      exact this)
  rw [← hab5.1, ← hab5.2] at hvj
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at hvj
  rcases hvj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key j₀ (by omega) hev0 h1 h2
  · exact key (2 + j₀) (by omega) (by rw [hj₀]; exact ⟨kv + kw + 2, by omega⟩) h1 h2
  · exact key (4 + j₀) (by omega) (by rw [hj₀]; exact ⟨kv + kw + 3, by omega⟩) h1 h2

lemma bit_helper {Q c e : ℤ} (hQ : Odd Q) (hc : c ≡ e * Q [ZMOD 4]) : Q * c ≡ e [ZMOD 4] := by
  obtain ⟨k, rfl⟩ := hQ
  exact (hc.mul_left (2 * k + 1)).trans (Int.modEq_iff_dvd.2 ⟨-(e * k * (k + 1)), by ring⟩)

/-- **Sufficiency of Theorem 6.1** (general form): no condition `gcd(m − Rn, g) = 1`; the departure `Z`
is chosen with the bit that makes `ZB̄²` carry the bit `e`. -/
theorem pair_of_split {σ S R e f g m n : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : 0 < S) (hsq : Squarefree S)
    (h8 : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ S → p % 8 = 1 ∨ p % 8 = 7) (h7 : σ * S % 8 = 7)
    (hR : S ∣ R ^ 2 - 2) (he : Odd e) (hfg : S = g * f) (hf : 0 < f) (hgf : IsCoprime g f)
    (hm : Odd m) (hmn : IsCoprime m n) (hn0 : n ≠ 0) (hfm : f ∣ m - R * n)
    (h5 : σ * S % 5 = 1 ∨ σ * S % 5 = 4 → (5 : ℤ) ∣ m * n) :
    ∃ c₁ d₁ u₁ c₂ d₂ u₂ : ℤ, IsDeparture σ S c₁ d₁ u₁ ∧ IsDeparture σ S c₂ d₂ u₂ ∧
      (c₁, d₁) ≠ (c₂, d₂) ∧ S ∣ c₁ - R * d₁ ∧ c₁ * u₁ ≡ e [ZMOD 4] ∧
      σ * (c₁ * c₂ - 2 * d₁ * d₂) = g * (m ^ 2 + 2 * n ^ 2) ∧
      σ * (d₁ * c₂ - d₂ * c₁) = 2 * g * m * n ∧ S * u₁ * u₂ = g * |m ^ 2 - 2 * n ^ 2| := by
  have hgS : g ∣ S := hfg ▸ dvd_mul_right g f
  have hSodd : IsCoprime S 2 := by
    have : Odd S := by
      rcases hσ with rfl | rfl
      · exact Int.odd_iff.2 (by omega)
      · exact Int.odd_iff.2 (by omega)
    exact this.isCoprime_two
  have hg0 : g ≠ 0 := by rintro rfl; rw [hfg, zero_mul] at hS; exact lt_irrefl _ hS
  obtain ⟨b₁, b₂, u₁, u₂, hm', hn', hB, hU, hB'⟩ :=
    split_W hgS hSodd hR h8 _ m (-n) rfl hmn.neg_right
  have hNo : Odd (b₁ ^ 2 - 2 * b₂ ^ 2) := by
    have e1 : m ^ 2 - 2 * (-n) ^ 2 = (b₁ ^ 2 - 2 * b₂ ^ 2) * (u₁ ^ 2 - 2 * u₂ ^ 2) := by
      rw [hm', hn']; ring
    have : Odd (m ^ 2 - 2 * (-n) ^ 2) := hm.pow.sub_even ⟨(-n) ^ 2, by ring⟩
    rw [e1] at this
    exact (Int.odd_mul.1 this).1
  set Nb := b₁ ^ 2 - 2 * b₂ ^ 2 with hNb
  set Q := (b₁ ^ 2 + 2 * b₂ ^ 2) * |Nb| with hQ
  have hQo : Odd Q := by
    have h1 : Odd (b₁ ^ 2 + 2 * b₂ ^ 2) := by
      have := hNo.add_even (⟨2 * b₂ ^ 2, by ring⟩ : Even (4 * b₂ ^ 2))
      rwa [show b₁ ^ 2 - 2 * b₂ ^ 2 + 4 * b₂ ^ 2 = b₁ ^ 2 + 2 * b₂ ^ 2 by ring] at this
    exact h1.mul (odd_abs.2 hNo)
  obtain ⟨σ', c, d, hσ', hdep', hor, hbit⟩ := label_exists hS hsq h8 hR (he.mul hQo)
  have hσσ : σ' = σ := by
    have := trace_mod_eight hdep'
    rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl <;> omega
  subst hσσ
  have hdep := hdep'
  obtain ⟨v₁, v₂, c', d', t, hv1, ev0, copv, posv0, orv, -, ew0, hto, copw, posw0, hdot0, hcr0,
    hc', hd', hk0, -⟩ := pair_BU_alg hσ hdep hor hR hfg hf hgf hm' hn' hm hmn hfm hB hU hB'
  have bitv : v₁ * |Nb| ≡ e [ZMOD 4] := by
    have h1 : v₁ * |Nb| ≡ Q * c [ZMOD 4] :=
      Int.modEq_iff_dvd.2 ⟨b₁ * b₂ * d * |Nb|, by rw [hv1, hQ]; ring⟩
    exact h1.trans (bit_helper hQo hbit)
  have h5S : ¬ (5 : ℤ) ∣ S := fun h => by
    have := h8 5 Nat.prime_five (by exact_mod_cast h)
    norm_num at this
  have h5N : ¬ (5 : ℤ) ∣ Nb := fun h => h5S ((hB 5 Nat.prime_five (by exact_mod_cast h)).trans hgS)
  obtain ⟨c₁, d₁, c₂, d₂, u₂', h1, h2, h3, h4, h5', h6, h7', h8'⟩ :=
    pair_of_vw hσ h7 hR hNo h5N h5S ev0 copv posv0 orv bitv ew0 hto copw posw0 hdot0 hcr0
      hc' hd' hk0 hg0 hm
      (fun h => (Int.prime_ofNat_iff.2 Nat.prime_five).not_isUnit (hmn.isUnit_of_dvd' h.1 h.2)) hn0 h5
  exact ⟨c₁, d₁, |Nb|, c₂, d₂, u₂', h1, h2, h3, h4, h5', h6, h7', h8'⟩

/-- **`K_min(X, Y) ≤ 5S` for every pair of labels** `(e, R)`, `(e', R')` of a squarefree trace `S`
(Corollary 6.2), including labels whose roots agree at some primes of `S` and disagree at others:
`g = gcd(S, R' − R)`, `f = S/g`, and the pair of `pair_of_split`. -/
theorem Kmin_le_five_all {S R R' e e' : ℤ} (hS : 1 < S) (hsq : Squarefree S)
    (h8 : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ S → p % 8 = 1 ∨ p % 8 = 7)
    (hR : S ∣ R ^ 2 - 2) (hR' : S ∣ R' ^ 2 - 2) (he : Odd e) (he' : Odd e') :
    ∃ σ c₁ d₁ u₁ c₂ d₂ u₂ : ℤ, (σ = 1 ∨ σ = -1) ∧ IsDeparture σ S c₁ d₁ u₁ ∧
      IsDeparture σ S c₂ d₂ u₂ ∧ (c₁, d₁) ≠ (c₂, d₂) ∧ S ∣ c₁ - R * d₁ ∧ S ∣ c₂ - R' * d₂ ∧
      c₁ * u₁ ≡ e [ZMOD 4] ∧ c₂ * u₂ ≡ e' [ZMOD 4] ∧ K1 (c₁, d₁, u₁) (c₂, d₂, u₂) ≤ 5 * S := by
  by_cases hpure : S ∣ R' - R
  · exact Kmin_le_five hS hsq h8 hR he he' (Or.inl hpure)
  have hS0 : 0 < S := by omega
  set g : ℤ := ((S.gcd (R' - R) : ℕ) : ℤ) with hg
  have hgS : g ∣ S := Int.gcd_dvd_left _ _
  have hgR : g ∣ R' - R := Int.gcd_dvd_right _ _
  have hg0 : 0 < g := by
    have := Int.gcd_pos_of_ne_zero_left (R' - R) hS0.ne'
    simp only [hg]; exact_mod_cast this
  set f : ℤ := S / g with hf
  have hfg : S = g * f := (Int.mul_ediv_cancel' hgS).symm
  have hf0 : 0 < f := by
    rcases lt_trichotomy f 0 with h | h | h
    · have : g * f < 0 := mul_neg_of_pos_of_neg hg0 h
      omega
    · rw [h, mul_zero] at hfg; omega
    · exact h
  have hf1 : 1 < f := by
    by_contra h
    have h1 : f = 1 := by omega
    rw [h1, mul_one] at hfg
    exact hpure (hfg ▸ hgR)
  have hgf : IsCoprime g f := by
    apply isCoprime_of_nat_prime
    intro ℓ hℓ h1 h2
    have : (ℓ : ℤ) * ℓ ∣ S := hfg ▸ mul_dvd_mul h1 h2
    exact (Nat.prime_iff_prime_int.mp hℓ).not_isUnit (hsq _ this)
  have hfS : f ∣ S := hfg ▸ dvd_mul_left f g
  have hRf : f ∣ R ^ 2 - 2 := hfS.trans hR
  have hfR : f ∣ R' + R := by
    obtain ⟨F, hF⟩ : ∃ F : ℕ, f = F := ⟨f.toNat, (Int.toNat_of_nonneg hf0.le).symm⟩
    rw [hF]
    apply dvd_of_forall_prime F
      (Int.squarefree_natCast.1 (by rw [← hF]; exact hsq.squarefree_of_dvd hfS))
    intro p hp hpF
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hpf : (p : ℤ) ∣ f := by rw [hF]; exact_mod_cast hpF
    have hprod : (p : ℤ) ∣ (R' - R) * (R' + R) := by
      have e1 : (R' - R) * (R' + R) = (R' ^ 2 - 2) - (R ^ 2 - 2) := by ring
      rw [e1]; exact (hpf.trans hfS).trans (dvd_sub hR' hR)
    rcases hpZ.dvd_or_dvd hprod with h | h
    · exfalso
      have hpg : (p : ℤ) ∣ g := by
        have := Int.dvd_gcd (hpf.trans hfS) h
        simp only [hg]; exact_mod_cast this
      exact hpZ.not_isUnit (hgf.isUnit_of_dvd' hpg hpf)
    · exact h
  obtain ⟨σ, c0, d0, hσ, hdep0, -, -⟩ := label_exists hS0 hsq h8 hR he
  have h7 := trace_mod_eight hdep0
  have hSodd : Odd S := by
    rcases hσ with rfl | rfl
    · exact Int.odd_iff.2 (by omega)
    · exact Int.odd_iff.2 (by omega)
  have hfodd : Odd f := by
    rcases Int.even_or_odd f with ⟨k, hk⟩ | h
    · exfalso
      have : Odd (g * f) := hfg ▸ hSodd
      rw [hk] at this
      exact (Int.not_odd_iff_even.2 ⟨g * k, by ring⟩) this
    · exact h
  -- `λ ∈ {1, 5}` and an inverse of `λ` modulo `S`
  have hlam : ∃ lam α : ℤ, (lam = 1 ∨ lam = 5) ∧ S ∣ lam * α - 1 ∧
      (σ * S % 5 = 1 ∨ σ * S % 5 = 4 → lam = 5) := by
    by_cases hsq5 : σ * S % 5 = 1 ∨ σ * S % 5 = 4
    · have h5S : IsCoprime (5 : ℤ) S := by
        rw [Prime.coprime_iff_not_dvd (Int.prime_ofNat_iff.2 Nat.prime_five)]
        intro h5
        rcases hσ with rfl | rfl <;> omega
      obtain ⟨α, β, hab⟩ := h5S
      exact ⟨5, α, Or.inr rfl, ⟨-β, by linear_combination hab⟩, fun _ => rfl⟩
    · exact ⟨1, 1, Or.inl rfl, ⟨0, by ring⟩, fun h => absurd h hsq5⟩
  obtain ⟨lam, α, hlam1, hlamα, hlam5⟩ := hlam
  have hlamf : f ∣ lam * α - 1 := hfS.trans hlamα
  have hlam0 : 0 < lam := by rcases hlam1 with rfl | rfl <;> norm_num
  have hlamodd : Odd lam := by rcases hlam1 with rfl | rfl <;> decide
  have hcase : ∀ m n : ℤ, Odd m → IsCoprime m n → n ≠ 0 → f ∣ m - R * n →
      (σ * S % 5 = 1 ∨ σ * S % 5 = 4 → (5 : ℤ) ∣ m * n) → |m * n| ≤ 5 * f →
      (2 * n ^ 2 < m ^ 2 ↔ e ≡ e' [ZMOD 4]) →
      ∃ σ c₁ d₁ u₁ c₂ d₂ u₂ : ℤ, (σ = 1 ∨ σ = -1) ∧ IsDeparture σ S c₁ d₁ u₁ ∧
        IsDeparture σ S c₂ d₂ u₂ ∧ (c₁, d₁) ≠ (c₂, d₂) ∧ S ∣ c₁ - R * d₁ ∧ S ∣ c₂ - R' * d₂ ∧
        c₁ * u₁ ≡ e [ZMOD 4] ∧ c₂ * u₂ ≡ e' [ZMOD 4] ∧ K1 (c₁, d₁, u₁) (c₂, d₂, u₂) ≤ 5 * S := by
    intro m n hm hmn hn0 hfm h5 hK hbits
    obtain ⟨c₁, d₁, u₁, c₂, d₂, u₂, dep1, dep2, hne, or1, bit1, hdot, hcr, hk⟩ :=
      pair_of_split hσ hS0 hsq h8 h7 hR he hfg hf0 hgf hm hmn hn0 hfm h5
    refine ⟨σ, c₁, d₁, u₁, c₂, d₂, u₂, hσ, dep1, dep2, hne, or1, ?_, bit1, ?_, ?_⟩
    · obtain ⟨N, hN⟩ : ∃ N : ℕ, S = N := ⟨S.toNat, (Int.toNat_of_nonneg hS0.le).symm⟩
      rw [hN]
      apply dvd_of_forall_prime N (Int.squarefree_natCast.1 (by rw [← hN]; exact hsq))
      intro p hp hpN
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hpS : (p : ℤ) ∣ S := by rw [hN]; exact_mod_cast hpN
      have hp2 : ¬ (p : ℤ) ∣ 2 := fun h2 => hpZ.not_isUnit
        (hSodd.isCoprime_two.isUnit_of_dvd' hpS h2)
      have hprod : (p : ℤ) ∣ (c₂ - R * d₂) * (c₂ + R * d₂) := by
        have e : (c₂ - R * d₂) * (c₂ + R * d₂) = σ * S * u₂ ^ 2 - d₂ ^ 2 * (R ^ 2 - 2) := by
          rw [← dep2.trace]; ring
        rw [e]
        exact dvd_sub (Dvd.dvd.mul_right (Dvd.dvd.mul_left hpS _) _)
          (Dvd.dvd.mul_left (hpS.trans hR) _)
      have loc := pair_local hσ dep1 dep2 hpZ hp2 hpS (hpS.trans hR) (hpS.trans or1) hm hmn
        hdot hcr
      by_cases hpg : (p : ℤ) ∣ g
      · rcases hpZ.dvd_or_dvd hprod with h | h
        · have e1 : c₂ - R' * d₂ = (c₂ - R * d₂) - (R' - R) * d₂ := by ring
          rw [e1]; exact dvd_sub h (Dvd.dvd.mul_right (hpg.trans hgR) _)
        · exact absurd hpg (loc.2 h).1
      · have hpf : (p : ℤ) ∣ f := by
          rw [hfg] at hpS
          rcases hpZ.dvd_or_dvd hpS with h | h
          · exact absurd h hpg
          · exact h
        rcases hpZ.dvd_or_dvd hprod with h | h
        · exact absurd (loc.1 h) hpg
        · have e1 : c₂ - R' * d₂ = (c₂ + R * d₂) - (R' + R) * d₂ := by ring
          rw [e1]; exact dvd_sub h (Dvd.dvd.mul_right (hpf.trans hfR) _)
    · have hc2 := pair_mod_four hσ dep1 dep2 hm hdot hk
      by_cases hee : e ≡ e' [ZMOD 4]
      · have h' : c₁ * u₁ ≡ c₂ * u₂ [ZMOD 4] := hc2.1 (hbits.2 hee)
        exact (h'.symm.trans bit1).trans hee
      · have hn : ¬ c₁ * u₁ ≡ c₂ * u₂ [ZMOD 4] := fun h => hee (hbits.1 (hc2.2 h))
        exact bits_of (odd_u dep2) he he' (fun h => hn (bit1.trans h.symm)) hee
    · rw [K1_pair hσ hg0 hcr]
      have : g * |m * n| ≤ 5 * S := by
        calc g * |m * n| ≤ g * (5 * f) := mul_le_mul_of_nonneg_left hK hg0.le
          _ = 5 * S := by rw [hfg]; ring
      exact_mod_cast this
  by_cases hee : e ≡ e' [ZMOD 4]
  · -- `n = 1`, `m ≡ R mod f`, `λ ∣ m`, `|m| ≤ λf`
    set k := α * R % f with hk
    have hk0 : 0 ≤ k := Int.emod_nonneg _ hf0.ne'
    have hkf : k < f := Int.emod_lt_of_pos _ hf0
    have hfk : f ∣ lam * k - R := by
      have e1 : lam * k - R = (lam * α - 1) * R - lam * (α * R - k) := by ring
      rw [e1]
      exact dvd_sub (Dvd.dvd.mul_right hlamf _)
        (Dvd.dvd.mul_left ⟨α * R / f, by rw [hk, Int.emod_def]; ring⟩ _)
    have hodd_or : ∃ m : ℤ, Odd m ∧ f ∣ m - R * 1 ∧ lam ∣ m ∧ |m| ≤ lam * f := by
      rcases Int.even_or_odd (lam * k) with hev | hod
      · refine ⟨lam * k - lam * f, ?_, ?_, ⟨k - f, by ring⟩, ?_⟩
        · exact hev.sub_odd (hlamodd.mul hfodd)
        · rw [show lam * k - lam * f - R * 1 = (lam * k - R) - lam * f by ring]
          exact dvd_sub hfk (dvd_mul_left f lam)
        · rw [abs_le]; constructor <;> nlinarith
      · refine ⟨lam * k, hod, by simpa using hfk, ⟨k, rfl⟩, ?_⟩
        rw [abs_le]; constructor <;> nlinarith
    obtain ⟨m, hm, hfm, hlm, hmf⟩ := hodd_or
    have hm3 : 3 ≤ |m| := by
      by_contra hlt
      have hm1 : |m| = 1 := by
        obtain ⟨j, hj⟩ := odd_abs.2 hm
        have := abs_nonneg m
        omega
      rcases hlam1 with rfl | rfl
      · have hm2 : m ^ 2 = 1 := by rw [← sq_abs, hm1]; norm_num
        have : f ∣ 1 := by
          have e1 : (1 : ℤ) = -((m - R * 1) * (m + R)) - (R ^ 2 - 2) := by linear_combination hm2
          rw [e1]; exact dvd_sub (dvd_neg.2 (Dvd.dvd.mul_right hfm _)) hRf
        have := Int.le_of_dvd one_pos this
        omega
      · obtain ⟨t, ht⟩ := hlm
        rw [ht, abs_mul] at hm1
        have : |(5 : ℤ)| * |t| ≥ 5 := by
          have ht0 : t ≠ 0 := by rintro rfl; simp at hm1
          have := Int.one_le_abs ht0
          norm_num; linarith
        omega
    apply hcase m 1 hm isCoprime_one_right one_ne_zero hfm
    · intro h; rw [mul_one]; rw [hlam5 h] at hlm; exact hlm
    · rw [mul_one]
      have : lam * f ≤ 5 * f := by rcases hlam1 with rfl | rfl <;> nlinarith
      linarith
    · constructor
      · intro _; exact hee
      · intro _
        have : (3 : ℤ) ^ 2 ≤ m ^ 2 := by rw [← sq_abs m]; nlinarith
        nlinarith
  · -- `m = 1`, `n ≡ R⁻¹ mod f`, `λ ∣ n`, `1 ≤ n ≤ λf`
    obtain ⟨h2, hh⟩ : ∃ h2 : ℤ, f + 1 = 2 * h2 := by
      obtain ⟨j, hj⟩ := hfodd; exact ⟨j + 1, by omega⟩
    set ι := R * h2 with hι
    have hRι : f ∣ R * ι - 1 := ⟨(R ^ 2 - 2) / f * h2 + 1, by
      obtain ⟨q, hq⟩ := hRf
      have : (R ^ 2 - 2) / f = q := by rw [hq]; exact Int.mul_ediv_cancel_left q hf0.ne'
      rw [this, hι]
      linear_combination h2 * hq - hh⟩
    set k := α * ι % f with hk
    have hk0 : 0 ≤ k := Int.emod_nonneg _ hf0.ne'
    have hkf : k < f := Int.emod_lt_of_pos _ hf0
    have hfk : f ∣ 1 - R * (lam * k) := by
      have e1 : 1 - R * (lam * k) = -(R * ι - 1) - R * ι * (lam * α - 1) + R * lam * (α * ι - k) := by
        ring
      rw [e1]
      exact dvd_add (dvd_sub (dvd_neg.2 hRι) (Dvd.dvd.mul_left hlamf _))
        (Dvd.dvd.mul_left ⟨α * ι / f, by rw [hk, Int.emod_def]; ring⟩ _)
    have hk1 : k ≠ 0 := by
      intro h0
      rw [h0, mul_zero, mul_zero, sub_zero] at hfk
      have := Int.le_of_dvd one_pos hfk
      omega
    apply hcase 1 (lam * k) odd_one isCoprime_one_left
      (mul_ne_zero hlam0.ne' hk1) hfk
    · intro h; rw [hlam5 h]; exact ⟨k, by ring⟩
    · rw [one_mul, abs_of_pos (mul_pos hlam0 (lt_of_le_of_ne hk0 (Ne.symm hk1)))]
      rcases hlam1 with rfl | rfl <;> nlinarith
    · constructor
      · intro h
        exfalso
        have : 1 ≤ k := by omega
        have : (1 : ℤ) ≤ lam * k := by nlinarith
        nlinarith
      · intro h; exact absurd h hee

end ConicFarey
