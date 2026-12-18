import ConicFarey.LabelPairs

/-!
# Brick Q37: §6, splitting `W` in `ℤ[√2]` at the primes of `g`

`split_W`: an element `W = x + y√2` with coprime coefficients factors as `W = B·U` where every prime
factor of `Nm B` divides `g`, `U` does not vanish under `√2 ↦ R` modulo any prime of `g`, and `B` does not
vanish under `√2 ↦ −R` modulo any prime of `S`. The factor `B` is a product of elements of norm `−p`
(`exists_norm_neg_prime`), peeled off one at a time (descent on `|Nm W|`). This is the factor `W₁` of the
proof of Theorem 6.1, obtained without unique factorisation.
-/

namespace ConicFarey

/-- An element of norm `−p` vanishing under `√2 ↦ R` modulo `p`, and not under `√2 ↦ −R`. -/
lemma exists_oriented_prime {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 1 ∨ p % 8 = 7) {R : ℤ}
    (hR : (p : ℤ) ∣ R ^ 2 - 2) :
    ∃ a b : ℤ, a ^ 2 - 2 * b ^ 2 = -(p : ℤ) ∧ (p : ℤ) ∣ a + b * R ∧ ¬ (p : ℤ) ∣ a - b * R := by
  obtain ⟨a, b, hab⟩ := exists_norm_neg_prime hp h8
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp2 : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have : p ∣ 2 := by exact_mod_cast h
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this
    subst this; norm_num at h8
  have hprod : (p : ℤ) ∣ (a + b * R) * (a - b * R) := by
    have e : (a + b * R) * (a - b * R) = (a ^ 2 - 2 * b ^ 2) - b ^ 2 * (R ^ 2 - 2) := by ring
    rw [e, hab]
    exact dvd_sub (dvd_neg.2 dvd_rfl) (Dvd.dvd.mul_left hR _)
  have hnot : ¬ ((p : ℤ) ∣ a + b * R ∧ (p : ℤ) ∣ a - b * R) := by
    rintro ⟨h1, h2⟩
    have ha : (p : ℤ) ∣ a := by
      have := dvd_add h1 h2
      rw [show a + b * R + (a - b * R) = 2 * a by ring] at this
      exact (hpZ.dvd_or_dvd this).resolve_left hp2
    have hbR : (p : ℤ) ∣ b * R := by
      have := dvd_sub h1 h2
      rw [show a + b * R - (a - b * R) = 2 * (b * R) by ring] at this
      exact (hpZ.dvd_or_dvd this).resolve_left hp2
    have hR' : ¬ (p : ℤ) ∣ R := fun h => hp2 (by
      have := dvd_sub (dvd_pow h two_ne_zero) hR
      rwa [show R ^ 2 - (R ^ 2 - 2) = 2 by ring] at this)
    have hb : (p : ℤ) ∣ b := (hpZ.dvd_or_dvd hbR).resolve_right hR'
    have hp2' : (p : ℤ) * p ∣ a ^ 2 - 2 * b ^ 2 := by
      obtain ⟨a', rfl⟩ := ha
      obtain ⟨b', rfl⟩ := hb
      exact ⟨a' ^ 2 - 2 * b' ^ 2, by ring⟩
    rw [hab] at hp2'
    have : (p : ℤ) ∣ 1 := by
      obtain ⟨k, hk⟩ := hp2'
      exact ⟨-k, by
        have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
        apply mul_left_cancel₀ hp0
        linear_combination -hk⟩
    exact hpZ.not_isUnit (isUnit_of_dvd_one this)
  rcases hpZ.dvd_or_dvd hprod with h | h
  · exact ⟨a, b, hab, h, fun h' => hnot ⟨h, h'⟩⟩
  · refine ⟨a, -b, by rw [← hab]; ring, by rwa [show a + -b * R = a - b * R by ring], ?_⟩
    intro h'
    rw [show a - -b * R = a + b * R by ring] at h'
    exact hnot ⟨h', h⟩

/-- **Splitting `W` at the primes of `g`.** -/
lemma split_W {S g R : ℤ} (hgS : g ∣ S) (hSodd : IsCoprime S 2) (hR : S ∣ R ^ 2 - 2)
    (h8 : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ S → p % 8 = 1 ∨ p % 8 = 7) :
    ∀ (k : ℕ) (x y : ℤ), (x ^ 2 - 2 * y ^ 2).natAbs = k → IsCoprime x y →
      ∃ b₁ b₂ u₁ u₂ : ℤ, x = b₁ * u₁ + 2 * b₂ * u₂ ∧ y = b₂ * u₁ + b₁ * u₂ ∧
        (∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ b₁ ^ 2 - 2 * b₂ ^ 2 → (ℓ : ℤ) ∣ g) ∧
        (∀ p : ℕ, p.Prime → (p : ℤ) ∣ g → ¬ (p : ℤ) ∣ u₁ + u₂ * R) ∧
        (∀ p : ℕ, p.Prime → (p : ℤ) ∣ S → ¬ (p : ℤ) ∣ b₁ - b₂ * R) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x y hk hxy
    by_cases hbad : ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ g ∧ (p : ℤ) ∣ x + y * R
    · obtain ⟨p, hp, hpg, hpx⟩ := hbad
      have hpS : (p : ℤ) ∣ S := hpg.trans hgS
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hp2 : ¬ (p : ℤ) ∣ 2 := fun h => hpZ.not_isUnit (hSodd.isUnit_of_dvd' hpS h)
      have hpR : ¬ (p : ℤ) ∣ R := fun h => hp2 (by
        have := dvd_sub (dvd_pow h two_ne_zero) (hpS.trans hR)
        rwa [show R ^ 2 - (R ^ 2 - 2) = 2 by ring] at this)
      obtain ⟨a, b, hab, hpa, hpa'⟩ := exists_oriented_prime hp (h8 p hp hpS) (hpS.trans hR)
      -- `W π̄ ≡ 0 mod p`
      have hP1 : (p : ℤ) ∣ a * x - 2 * b * y := by
        have e1 : 2 * (a * x - 2 * b * y) = (x + y * R) * (a - b * R) + (x - y * R) * (a + b * R) +
            2 * b * y * (R ^ 2 - 2) := by ring
        have : (p : ℤ) ∣ 2 * (a * x - 2 * b * y) := by
          rw [e1]
          exact dvd_add (dvd_add (Dvd.dvd.mul_right hpx _) (Dvd.dvd.mul_left hpa _))
            (Dvd.dvd.mul_left (hpS.trans hR) _)
        exact (hpZ.dvd_or_dvd this).resolve_left hp2
      have hP2 : (p : ℤ) ∣ a * y - b * x := by
        have e1 : 2 * R * (a * y - b * x) = (x + y * R) * (a - b * R) - (x - y * R) * (a + b * R) := by
          ring
        have : (p : ℤ) ∣ 2 * R * (a * y - b * x) := by
          rw [e1]
          exact dvd_sub (Dvd.dvd.mul_right hpx _) (Dvd.dvd.mul_left hpa _)
        rcases hpZ.dvd_or_dvd this with h | h
        · rcases hpZ.dvd_or_dvd h with h' | h'
          · exact absurd h' hp2
          · exact absurd h' hpR
        · exact h
      obtain ⟨x', hx'⟩ := hP1
      obtain ⟨y', hy'⟩ := hP2
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      -- `W = π · (−x', −y')`
      have ex : x = a * (-x') + 2 * b * (-y') := by
        apply mul_left_cancel₀ hp0
        linear_combination -a * hx' - 2 * b * hy' + x * hab
      have ey : y = b * (-x') + a * (-y') := by
        apply mul_left_cancel₀ hp0
        linear_combination -b * hx' - a * hy' + y * hab
      have hnorm : x ^ 2 - 2 * y ^ 2 = -(p : ℤ) * ((-x') ^ 2 - 2 * (-y') ^ 2) := by
        rw [ex, ey, ← hab]; ring
      have hN0 : x ^ 2 - 2 * y ^ 2 ≠ 0 := by
        intro h0
        have hx0 : x = 0 := eq_zero_of_sq_eq_two_mul_sq _ x y rfl (by linarith)
        have hy0 : y = 0 := by
          have : y ^ 2 = 0 := by rw [hx0] at h0; linarith
          exact pow_eq_zero_iff (two_ne_zero) |>.1 this
        rw [hx0, hy0] at hxy
        exact not_isCoprime_zero_zero hxy
      have hlt : ((-x') ^ 2 - 2 * (-y') ^ 2).natAbs < k := by
        rw [← hk, hnorm, Int.natAbs_mul]
        have hN' : ((-x') ^ 2 - 2 * (-y') ^ 2) ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hnorm; exact hN0 hnorm
        have : 1 < (-(p : ℤ)).natAbs := by simpa using hp.one_lt
        have h0' : 0 < ((-x') ^ 2 - 2 * (-y') ^ 2).natAbs := Int.natAbs_pos.2 hN'
        nlinarith
      have hcop' : IsCoprime (-x') (-y') := by
        apply isCoprime_of_nat_prime
        intro ℓ hℓ h1 h2
        have hℓZ : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
        have hx : (ℓ : ℤ) ∣ x := by
          rw [ex]; exact dvd_add (Dvd.dvd.mul_left h1 _) (Dvd.dvd.mul_left h2 _)
        have hy : (ℓ : ℤ) ∣ y := by
          rw [ey]; exact dvd_add (Dvd.dvd.mul_left h1 _) (Dvd.dvd.mul_left h2 _)
        exact hℓZ.not_isUnit (hxy.isUnit_of_dvd' hx hy)
      obtain ⟨b₁, b₂, u₁, u₂, e1, e2, hB, hU, hB'⟩ := ih _ hlt (-x') (-y') rfl hcop'
      refine ⟨a * b₁ + 2 * b * b₂, b * b₁ + a * b₂, u₁, u₂, ?_, ?_, ?_, hU, ?_⟩
      · rw [ex, e1, e2]; ring
      · rw [ey, e1, e2]; ring
      · intro ℓ hℓ hdiv
        have hℓZ : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
        have e3 : (a * b₁ + 2 * b * b₂) ^ 2 - 2 * (b * b₁ + a * b₂) ^ 2 =
            -(p : ℤ) * (b₁ ^ 2 - 2 * b₂ ^ 2) := by rw [← hab]; ring
        rw [e3] at hdiv
        rcases hℓZ.dvd_or_dvd hdiv with h | h
        · have : ℓ ∣ p := by
            have := dvd_neg.1 h
            exact_mod_cast this
          have := (Nat.prime_dvd_prime_iff_eq hℓ hp).1 this
          subst this; exact hpg
        · exact hB ℓ hℓ h
      · intro q hq hqS hdiv
        have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
        have e3 : (a * b₁ + 2 * b * b₂) - (b * b₁ + a * b₂) * R =
            (a - b * R) * (b₁ - b₂ * R) - b * b₂ * (R ^ 2 - 2) := by ring
        rw [e3] at hdiv
        have h4 : (q : ℤ) ∣ (a - b * R) * (b₁ - b₂ * R) :=
          (dvd_sub_right (Dvd.dvd.mul_left (hqS.trans hR) _)).1 (by
            rw [show (a - b * R) * (b₁ - b₂ * R) - b * b₂ * (R ^ 2 - 2) =
              -(b * b₂ * (R ^ 2 - 2) - (a - b * R) * (b₁ - b₂ * R)) by ring] at hdiv
            exact dvd_neg.1 hdiv)
        rcases hqZ.dvd_or_dvd h4 with h | h
        · -- `q ∣ π(−R)`: then `q = p`
          by_cases hqp : q = p
          · subst hqp; exact hpa' h
          · have : (q : ℤ) ∣ (a + b * R) * (a - b * R) := Dvd.dvd.mul_left h _
            have e4 : (a + b * R) * (a - b * R) = -(p : ℤ) - b ^ 2 * (R ^ 2 - 2) := by
              rw [← hab]; ring
            rw [e4] at this
            have h5 : (q : ℤ) ∣ (p : ℤ) := by
              have := dvd_add this (Dvd.dvd.mul_left (hqS.trans hR) (b ^ 2))
              rw [show -(p : ℤ) - b ^ 2 * (R ^ 2 - 2) + b ^ 2 * (R ^ 2 - 2) = -(p : ℤ) by ring] at this
              exact dvd_neg.1 this
            have : q ∣ p := by exact_mod_cast h5
            exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).1 this)
        · exact hB' q hq hqS h
    · push_neg at hbad
      refine ⟨1, 0, x, y, by ring, by ring, ?_, ?_, ?_⟩
      · intro ℓ hℓ h
        norm_num at h
        have : ℓ ∣ 1 := by exact_mod_cast h
        exact absurd (Nat.dvd_one.1 this) hℓ.one_lt.ne'
      · intro p hp hpg; exact hbad p hp hpg
      · intro p hp _ h
        norm_num at h
        have : p ∣ 1 := by exact_mod_cast h
        exact absurd (Nat.dvd_one.1 this) hp.one_lt.ne'

/-- The pair `v = Z B̄²`, `w = Z U²/f` attached to a split `W̄ = B U` (proof of Theorem 6.1). -/
lemma pair_BU_alg {σ S R c d f g b₁ b₂ u₁ u₂ m n : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hdep : IsDeparture σ S c d 1) (hor : S ∣ c - R * d) (hR : S ∣ R ^ 2 - 2)
    (hfg : S = g * f) (hf : 0 < f) (hgf : IsCoprime g f)
    (hm : m = b₁ * u₁ + 2 * b₂ * u₂) (hn : -n = b₂ * u₁ + b₁ * u₂)
    (hmo : Odd m) (hmn : IsCoprime m n) (hfm : f ∣ m - R * n)
    (hB : ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ b₁ ^ 2 - 2 * b₂ ^ 2 → (ℓ : ℤ) ∣ g)
    (hU : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ g → ¬ (p : ℤ) ∣ u₁ + u₂ * R)
    (hB' : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ S → ¬ (p : ℤ) ∣ b₁ - b₂ * R) :
    ∃ v₁ v₂ c' d' t : ℤ,
      v₁ = (b₁ ^ 2 + 2 * b₂ ^ 2) * c + 2 * (-2 * b₁ * b₂) * d ∧
      v₁ ^ 2 - 2 * v₂ ^ 2 = σ * S * (b₁ ^ 2 - 2 * b₂ ^ 2) ^ 2 ∧ IsCoprime v₁ v₂ ∧
      0 < (v₁ : ℝ) + v₂ * √2 ∧ S ∣ v₁ - R * v₂ ∧ Odd (b₁ ^ 2 - 2 * b₂ ^ 2) ∧
      c' ^ 2 - 2 * d' ^ 2 = σ * S * t ^ 2 ∧ Odd t ∧ IsCoprime c' d' ∧ 0 < (c' : ℝ) + d' * √2 ∧
      σ * (v₁ * c' - 2 * v₂ * d') = g * (m ^ 2 + 2 * n ^ 2) ∧
      σ * (v₂ * c' - d' * v₁) = 2 * g * m * n ∧
      f * (b₁ ^ 2 - 2 * b₂ ^ 2) ^ 2 * c' = (m ^ 2 + 2 * n ^ 2) * v₁ + 2 * (-2 * m * n) * v₂ ∧
      f * (b₁ ^ 2 - 2 * b₂ ^ 2) ^ 2 * d' = (-2 * m * n) * v₁ + (m ^ 2 + 2 * n ^ 2) * v₂ ∧
      S * |b₁ ^ 2 - 2 * b₂ ^ 2| * |t| = g * |m ^ 2 - 2 * n ^ 2| ∧
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ g → ¬ (p : ℤ) ∣ c' + d' * R) := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hf0 : f ≠ 0 := hf.ne'
  have hfS : f ∣ S := hfg ▸ dvd_mul_left f g
  have hgS : g ∣ S := hfg ▸ dvd_mul_right g f
  have h7 := trace_mod_eight hdep
  have hSodd : IsCoprime S 2 := by
    have : Odd S := by
      rcases hσ with rfl | rfl
      · exact Int.odd_iff.2 (by omega)
      · exact Int.odd_iff.2 (by omega)
    exact this.isCoprime_two
  have hn' : n = -(b₂ * u₁ + b₁ * u₂) := by linarith
  -- norms
  have hNW : m ^ 2 - 2 * n ^ 2 = (b₁ ^ 2 - 2 * b₂ ^ 2) * (u₁ ^ 2 - 2 * u₂ ^ 2) := by
    rw [hm, hn']; ring
  have hNWodd : Odd (m ^ 2 - 2 * n ^ 2) := (hmo.pow).sub_even ⟨n ^ 2, by ring⟩
  have hNBodd : Odd (b₁ ^ 2 - 2 * b₂ ^ 2) := by
    rw [hNW] at hNWodd; exact (Int.odd_mul.1 hNWodd).1
  have hNB0 : b₁ ^ 2 - 2 * b₂ ^ 2 ≠ 0 := by
    rintro h0; rw [h0] at hNBodd; exact (Int.not_odd_iff_even.2 ⟨0, by norm_num⟩) hNBodd
  have hcopBf : IsCoprime (b₁ ^ 2 - 2 * b₂ ^ 2) f := by
    apply isCoprime_of_nat_prime
    intro ℓ hℓ h1 h2
    exact (Nat.prime_iff_prime_int.mp hℓ).not_isUnit (hgf.isUnit_of_dvd' (hB ℓ hℓ h1) h2)
  have hz : f ∣ R ^ 2 - 2 := hfS.trans hR
  have hx : f ∣ c - R * d := hfS.trans hor
  -- `f ∣ Z W̄²`
  have hA : f ∣ (m ^ 2 + 2 * n ^ 2) * c + 2 * (-2 * m * n) * d := by
    have e : (m ^ 2 + 2 * n ^ 2) * c + 2 * (-2 * m * n) * d = (c - R * d) * (m ^ 2 + 2 * n ^ 2) +
        (m - R * n) * (R * d * (m + R * n) - 4 * n * d) + (R ^ 2 - 2) * (R * d * n ^ 2) := by ring
    rw [e]
    exact dvd_add (dvd_add (Dvd.dvd.mul_right hx _) (Dvd.dvd.mul_right hfm _))
      (Dvd.dvd.mul_right hz _)
  have hB2 : f ∣ (-2 * m * n) * c + (m ^ 2 + 2 * n ^ 2) * d := by
    have e : (-2 * m * n) * c + (m ^ 2 + 2 * n ^ 2) * d = (c - R * d) * (-2 * m * n) +
        (m - R * n) * (d * (m - R * n)) - (R ^ 2 - 2) * (d * n ^ 2) := by ring
    rw [e]
    exact dvd_sub (dvd_add (Dvd.dvd.mul_right hx _) (Dvd.dvd.mul_right hfm _))
      (Dvd.dvd.mul_right hz _)
  -- `f ∣ Z U²`, through `N(B)² Z U² = Z W̄² B̄²`
  have hA1 : f ∣ (u₁ ^ 2 + 2 * u₂ ^ 2) * c + 2 * (2 * u₁ * u₂) * d := by
    apply (hcopBf.pow_left (m := 2)).symm.dvd_of_dvd_mul_left
    have e : (b₁ ^ 2 - 2 * b₂ ^ 2) ^ 2 * ((u₁ ^ 2 + 2 * u₂ ^ 2) * c + 2 * (2 * u₁ * u₂) * d) =
        ((m ^ 2 + 2 * n ^ 2) * c + 2 * (-2 * m * n) * d) * (b₁ ^ 2 + 2 * b₂ ^ 2) +
        2 * ((-2 * m * n) * c + (m ^ 2 + 2 * n ^ 2) * d) * (-2 * b₁ * b₂) := by
      rw [hm, hn']; ring
    rw [e]
    exact dvd_add (Dvd.dvd.mul_right hA _) (Dvd.dvd.mul_right (Dvd.dvd.mul_left hB2 _) _)
  have hA2 : f ∣ (2 * u₁ * u₂) * c + (u₁ ^ 2 + 2 * u₂ ^ 2) * d := by
    apply (hcopBf.pow_left (m := 2)).symm.dvd_of_dvd_mul_left
    have e : (b₁ ^ 2 - 2 * b₂ ^ 2) ^ 2 * ((2 * u₁ * u₂) * c + (u₁ ^ 2 + 2 * u₂ ^ 2) * d) =
        ((m ^ 2 + 2 * n ^ 2) * c + 2 * (-2 * m * n) * d) * (-2 * b₁ * b₂) +
        ((-2 * m * n) * c + (m ^ 2 + 2 * n ^ 2) * d) * (b₁ ^ 2 + 2 * b₂ ^ 2) := by
      rw [hm, hn']; ring
    rw [e]
    exact dvd_add (Dvd.dvd.mul_right hA _) (Dvd.dvd.mul_right hB2 _)
  have hT : f ∣ u₁ ^ 2 - 2 * u₂ ^ 2 := by
    apply hcopBf.symm.dvd_of_dvd_mul_left
    have hfN : f ∣ m ^ 2 - 2 * n ^ 2 := by
      have e : m ^ 2 - 2 * n ^ 2 = (m - R * n) * (m + R * n) + n ^ 2 * (R ^ 2 - 2) := by ring
      rw [e]; exact dvd_add (Dvd.dvd.mul_right hfm _) (Dvd.dvd.mul_left hz _)
    rw [hNW] at hfN
    exact hfN
  obtain ⟨c', hc'⟩ := hA1
  obtain ⟨d', hd'⟩ := hA2
  obtain ⟨t, ht⟩ := hT
  have hodd_t : Odd t := by
    have : Odd (u₁ ^ 2 - 2 * u₂ ^ 2) := by
      rw [hNW] at hNWodd; exact (Int.odd_mul.1 hNWodd).2
    rw [ht] at this; exact (Int.odd_mul.1 this).2
  have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hdot : σ * (((b₁ ^ 2 + 2 * b₂ ^ 2) * c + 2 * (-2 * b₁ * b₂) * d) * c' -
      2 * ((-2 * b₁ * b₂) * c + (b₁ ^ 2 + 2 * b₂ ^ 2) * d) * d') = g * (m ^ 2 + 2 * n ^ 2) := by
    apply mul_left_cancel₀ hf0
    have e : f * (σ * (((b₁ ^ 2 + 2 * b₂ ^ 2) * c + 2 * (-2 * b₁ * b₂) * d) * c' -
        2 * ((-2 * b₁ * b₂) * c + (b₁ ^ 2 + 2 * b₂ ^ 2) * d) * d')) =
        σ * (((b₁ ^ 2 + 2 * b₂ ^ 2) * c + 2 * (-2 * b₁ * b₂) * d) * (f * c') -
        2 * ((-2 * b₁ * b₂) * c + (b₁ ^ 2 + 2 * b₂ ^ 2) * d) * (f * d')) := by ring
    rw [e, ← hc', ← hd']
    have e2 : ((b₁ ^ 2 + 2 * b₂ ^ 2) * c + 2 * (-2 * b₁ * b₂) * d) *
        ((u₁ ^ 2 + 2 * u₂ ^ 2) * c + 2 * (2 * u₁ * u₂) * d) -
        2 * ((-2 * b₁ * b₂) * c + (b₁ ^ 2 + 2 * b₂ ^ 2) * d) *
        ((2 * u₁ * u₂) * c + (u₁ ^ 2 + 2 * u₂ ^ 2) * d) = (c ^ 2 - 2 * d ^ 2) * (m ^ 2 + 2 * n ^ 2) := by
      rw [hm, hn']; ring
    rw [e2, hdep.trace, hfg]
    linear_combination (g * f * (m ^ 2 + 2 * n ^ 2)) * hσ2
  have hcr : σ * (((-2 * b₁ * b₂) * c + (b₁ ^ 2 + 2 * b₂ ^ 2) * d) * c' -
      d' * ((b₁ ^ 2 + 2 * b₂ ^ 2) * c + 2 * (-2 * b₁ * b₂) * d)) = 2 * g * m * n := by
    apply mul_left_cancel₀ hf0
    have e : f * (σ * (((-2 * b₁ * b₂) * c + (b₁ ^ 2 + 2 * b₂ ^ 2) * d) * c' -
        d' * ((b₁ ^ 2 + 2 * b₂ ^ 2) * c + 2 * (-2 * b₁ * b₂) * d))) =
        σ * (((-2 * b₁ * b₂) * c + (b₁ ^ 2 + 2 * b₂ ^ 2) * d) * (f * c') -
        (f * d') * ((b₁ ^ 2 + 2 * b₂ ^ 2) * c + 2 * (-2 * b₁ * b₂) * d)) := by ring
    rw [e, ← hc', ← hd']
    have e2 : ((-2 * b₁ * b₂) * c + (b₁ ^ 2 + 2 * b₂ ^ 2) * d) *
        ((u₁ ^ 2 + 2 * u₂ ^ 2) * c + 2 * (2 * u₁ * u₂) * d) -
        ((2 * u₁ * u₂) * c + (u₁ ^ 2 + 2 * u₂ ^ 2) * d) *
        ((b₁ ^ 2 + 2 * b₂ ^ 2) * c + 2 * (-2 * b₁ * b₂) * d) = (c ^ 2 - 2 * d ^ 2) * (2 * m * n) := by
      rw [hm, hn']; ring
    rw [e2, hdep.trace, hfg]
    linear_combination (2 * g * f * m * n) * hσ2
  refine ⟨(b₁ ^ 2 + 2 * b₂ ^ 2) * c + 2 * (-2 * b₁ * b₂) * d,
    (-2 * b₁ * b₂) * c + (b₁ ^ 2 + 2 * b₂ ^ 2) * d, c', d', t, rfl, ?_, ?_, ?_, ?_, hNBodd,
    ?_, hodd_t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- norm of `v`
    have e : ((b₁ ^ 2 + 2 * b₂ ^ 2) * c + 2 * (-2 * b₁ * b₂) * d) ^ 2 -
        2 * ((-2 * b₁ * b₂) * c + (b₁ ^ 2 + 2 * b₂ ^ 2) * d) ^ 2 =
        (c ^ 2 - 2 * d ^ 2) * (b₁ ^ 2 - 2 * b₂ ^ 2) ^ 2 := by ring
    rw [e, hdep.trace]; ring
  · -- `v` primitive
    apply isCoprime_of_nat_prime
    intro ℓ hℓ h1 h2
    have hℓZ : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
    have hℓS : (ℓ : ℤ) ∣ S := by
      have hsq : (ℓ : ℤ) ∣ σ * S * (b₁ ^ 2 - 2 * b₂ ^ 2) ^ 2 := by
        have e : σ * S * (b₁ ^ 2 - 2 * b₂ ^ 2) ^ 2 =
            ((b₁ ^ 2 + 2 * b₂ ^ 2) * c + 2 * (-2 * b₁ * b₂) * d) ^ 2 -
            2 * ((-2 * b₁ * b₂) * c + (b₁ ^ 2 + 2 * b₂ ^ 2) * d) ^ 2 := by
          linear_combination (-(b₁ ^ 2 - 2 * b₂ ^ 2) ^ 2) * hdep.trace
        rw [e]
        exact dvd_sub (dvd_pow h1 two_ne_zero) (Dvd.dvd.mul_left (dvd_pow h2 two_ne_zero) _)
      rcases hℓZ.dvd_or_dvd hsq with h | h
      · rcases hℓZ.dvd_or_dvd h with h' | h'
        · exfalso
          have : IsUnit σ := by rcases hσ with rfl | rfl <;> simp
          exact hℓZ.not_isUnit (isUnit_of_dvd_unit h' this)
        · exact h'
      · exact (hB ℓ hℓ (hℓZ.dvd_of_dvd_pow h)).trans hgS
    have hev : (ℓ : ℤ) ∣ 2 * d * R * (b₁ - b₂ * R) ^ 2 := by
      have e : 2 * d * R * (b₁ - b₂ * R) ^ 2 =
          ((b₁ ^ 2 + 2 * b₂ ^ 2) * c + 2 * (-2 * b₁ * b₂) * d) +
          ((-2 * b₁ * b₂) * c + (b₁ ^ 2 + 2 * b₂ ^ 2) * d) * R -
          (c - R * d) * (b₁ - b₂ * R) ^ 2 -
          (R ^ 2 - 2) * (b₂ * (-R * b₂ * d + 2 * b₁ * d - b₂ * c)) := by ring
      rw [e]
      exact dvd_sub (dvd_sub (dvd_add h1 (Dvd.dvd.mul_right h2 _))
        (Dvd.dvd.mul_right (hℓS.trans hor) _)) (Dvd.dvd.mul_right (hℓS.trans hR) _)
    have hnu := hℓZ.not_isUnit
    rcases hℓZ.dvd_or_dvd hev with h | h
    · rcases hℓZ.dvd_or_dvd h with h' | h'
      · rcases hℓZ.dvd_or_dvd h' with h'' | h''
        · exact hnu (hSodd.isUnit_of_dvd' hℓS h'')
        · have hc2 : (ℓ : ℤ) ∣ c ^ 2 := by
            have : c ^ 2 = 2 * d ^ 2 + σ * S * 1 ^ 2 := by linear_combination hdep.trace
            rw [this]
            exact dvd_add (Dvd.dvd.mul_left (dvd_pow h'' two_ne_zero) _)
              (Dvd.dvd.mul_right (Dvd.dvd.mul_left hℓS _) _)
          exact hnu (hdep.cop.isUnit_of_dvd' (hℓZ.dvd_of_dvd_pow hc2) h'')
      · have : (ℓ : ℤ) ∣ 2 := by
          have := dvd_sub (dvd_pow h' two_ne_zero) (hℓS.trans hR)
          rwa [show R ^ 2 - (R ^ 2 - 2) = 2 by ring] at this
        exact hnu (hSodd.isUnit_of_dvd' hℓS this)
    · exact hB' ℓ hℓ hℓS (hℓZ.dvd_of_dvd_pow h)
  · -- `v > 0`
    have hZ : (0 : ℝ) < (c : ℝ) + d * √2 := by
      have := hdep.pos_d; have := hdep.pos_d.trans hdep.lt_c; positivity
    have hne : (b₁ : ℝ) - b₂ * √2 ≠ 0 := by
      intro h0
      have e : ((b₁ ^ 2 - 2 * b₂ ^ 2 : ℤ) : ℝ) = ((b₁ : ℝ) - b₂ * √2) * ((b₁ : ℝ) + b₂ * √2) := by
        push_cast; linear_combination (b₂ : ℝ) ^ 2 * hsq2
      rw [h0, zero_mul] at e
      exact hNB0 (by exact_mod_cast e)
    have hW : (0 : ℝ) < ((b₁ : ℝ) - b₂ * √2) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))
    have e : ((((b₁ ^ 2 + 2 * b₂ ^ 2) * c + 2 * (-2 * b₁ * b₂) * d : ℤ)) : ℝ) +
        (((-2 * b₁ * b₂) * c + (b₁ ^ 2 + 2 * b₂ ^ 2) * d : ℤ) : ℝ) * √2 =
        ((b₁ : ℝ) - b₂ * √2) ^ 2 * ((c : ℝ) + d * √2) := by
      push_cast
      linear_combination (-((b₂ : ℝ) ^ 2 * c + (b₂ : ℝ) ^ 2 * d * √2 - 2 * b₁ * b₂ * d)) * hsq2
    rw [e]; exact mul_pos hW hZ
  · -- root of `v`
    have e : (b₁ ^ 2 + 2 * b₂ ^ 2) * c + 2 * (-2 * b₁ * b₂) * d -
        R * ((-2 * b₁ * b₂) * c + (b₁ ^ 2 + 2 * b₂ ^ 2) * d) =
        (c - R * d) * (b₁ + b₂ * R) ^ 2 + (R ^ 2 - 2) * (b₂ * (R * b₂ * d + 2 * b₁ * d - b₂ * c)) := by
      ring
    rw [e]
    exact dvd_add (Dvd.dvd.mul_right hor _) (Dvd.dvd.mul_right hR _)
  · -- norm of `w`
    apply mul_left_cancel₀ (pow_ne_zero 2 hf0)
    have e1 : f ^ 2 * (c' ^ 2 - 2 * d' ^ 2) = (f * c') ^ 2 - 2 * (f * d') ^ 2 := by ring
    rw [e1, ← hc', ← hd']
    have e2 : ((u₁ ^ 2 + 2 * u₂ ^ 2) * c + 2 * (2 * u₁ * u₂) * d) ^ 2 -
        2 * ((2 * u₁ * u₂) * c + (u₁ ^ 2 + 2 * u₂ ^ 2) * d) ^ 2 =
        (u₁ ^ 2 - 2 * u₂ ^ 2) ^ 2 * (c ^ 2 - 2 * d ^ 2) := by ring
    rw [e2, hdep.trace, ht]
    ring
  · -- `w` primitive
    apply isCoprime_of_nat_prime
    intro ℓ hℓ h1 h2
    have hℓZ : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
    have hℓg : (ℓ : ℤ) ∣ g := by
      obtain ⟨α, β, hab⟩ := isCoprime_sum_prod hmo hmn
      have hP : (ℓ : ℤ) ∣ σ * (((b₁ ^ 2 + 2 * b₂ ^ 2) * c + 2 * (-2 * b₁ * b₂) * d) * c' -
          2 * ((-2 * b₁ * b₂) * c + (b₁ ^ 2 + 2 * b₂ ^ 2) * d) * d') :=
        Dvd.dvd.mul_left (dvd_sub (Dvd.dvd.mul_left h1 _) (Dvd.dvd.mul_left h2 _)) _
      have hQ : (ℓ : ℤ) ∣ σ * (((-2 * b₁ * b₂) * c + (b₁ ^ 2 + 2 * b₂ ^ 2) * d) * c' -
          d' * ((b₁ ^ 2 + 2 * b₂ ^ 2) * c + 2 * (-2 * b₁ * b₂) * d)) :=
        Dvd.dvd.mul_left (dvd_sub (Dvd.dvd.mul_left h1 _) (Dvd.dvd.mul_right h2 _)) _
      rw [hdot] at hP
      rw [hcr] at hQ
      have : g = α * (g * (m ^ 2 + 2 * n ^ 2)) + β * (2 * g * m * n) := by
        linear_combination -g * hab
      rw [this]
      exact dvd_add (Dvd.dvd.mul_left hP _) (Dvd.dvd.mul_left hQ _)
    have hℓS : (ℓ : ℤ) ∣ S := hℓg.trans hgS
    have hkey : (ℓ : ℤ) ∣ 2 * R * d * (u₁ + u₂ * R) ^ 2 := by
      have hA' : (ℓ : ℤ) ∣ f * c' := Dvd.dvd.mul_left h1 _
      have hB'' : (ℓ : ℤ) ∣ f * d' := Dvd.dvd.mul_left h2 _
      rw [← hc'] at hA'
      rw [← hd'] at hB''
      have e : 2 * R * d * (u₁ + u₂ * R) ^ 2 =
          ((u₁ ^ 2 + 2 * u₂ ^ 2) * c + 2 * (2 * u₁ * u₂) * d) +
          ((2 * u₁ * u₂) * c + (u₁ ^ 2 + 2 * u₂ ^ 2) * d) * R -
          (c - R * d) * (u₁ + u₂ * R) ^ 2 +
          (R ^ 2 - 2) * (u₂ * (R * d * u₂ + c * u₂ + 2 * d * u₁)) := by ring
      rw [e]
      exact dvd_add (dvd_sub (dvd_add hA' (Dvd.dvd.mul_right hB'' _))
        (Dvd.dvd.mul_right (hℓS.trans hor) _)) (Dvd.dvd.mul_right (hℓS.trans hR) _)
    have hnu := hℓZ.not_isUnit
    rcases hℓZ.dvd_or_dvd hkey with h3 | h3
    · rcases hℓZ.dvd_or_dvd h3 with h4 | h4
      · rcases hℓZ.dvd_or_dvd h4 with h5 | h5
        · exact hnu (hSodd.isUnit_of_dvd' hℓS h5)
        · have : (ℓ : ℤ) ∣ 2 := by
            have := dvd_sub (dvd_pow h5 two_ne_zero) (hℓS.trans hR)
            rwa [show R ^ 2 - (R ^ 2 - 2) = 2 by ring] at this
          exact hnu (hSodd.isUnit_of_dvd' hℓS this)
      · have hc2 : (ℓ : ℤ) ∣ c ^ 2 := by
          have : c ^ 2 = 2 * d ^ 2 + σ * S * 1 ^ 2 := by linear_combination hdep.trace
          rw [this]
          exact dvd_add (Dvd.dvd.mul_left (dvd_pow h4 two_ne_zero) _)
            (Dvd.dvd.mul_right (Dvd.dvd.mul_left hℓS _) _)
        exact hnu (hdep.cop.isUnit_of_dvd' (hℓZ.dvd_of_dvd_pow hc2) h4)
    · exact hU ℓ hℓ hℓg (hℓZ.dvd_of_dvd_pow h3)
  · -- `w > 0`
    have hfR : (0 : ℝ) < f := by exact_mod_cast hf
    have hZ : (0 : ℝ) < (c : ℝ) + d * √2 := by
      have := hdep.pos_d; have := hdep.pos_d.trans hdep.lt_c; positivity
    have hne : (u₁ : ℝ) + u₂ * √2 ≠ 0 := by
      intro h0
      have e : ((u₁ ^ 2 - 2 * u₂ ^ 2 : ℤ) : ℝ) = ((u₁ : ℝ) + u₂ * √2) * ((u₁ : ℝ) - u₂ * √2) := by
        push_cast; linear_combination (u₂ : ℝ) ^ 2 * hsq2
      rw [h0, zero_mul, ht] at e
      have : f * t = 0 := by exact_mod_cast e
      rcases mul_eq_zero.1 this with h | h
      · exact hf0 h
      · rw [h] at hodd_t; exact (Int.not_odd_iff_even.2 ⟨0, by norm_num⟩) hodd_t
    have hW : (0 : ℝ) < ((u₁ : ℝ) + u₂ * √2) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))
    have e : (f : ℝ) * ((c' : ℝ) + d' * √2) = ((u₁ : ℝ) + u₂ * √2) ^ 2 * ((c : ℝ) + d * √2) := by
      rw [show (f : ℝ) * ((c' : ℝ) + d' * √2) = ((f * c' : ℤ) : ℝ) + ((f * d' : ℤ) : ℝ) * √2 by
        push_cast; ring, ← hc', ← hd']
      push_cast
      linear_combination (-((u₂ : ℝ) ^ 2 * c + (u₂ : ℝ) ^ 2 * d * √2 + 2 * u₁ * u₂ * d)) * hsq2
    have hprod := mul_pos hW hZ
    rw [← e] at hprod
    by_contra hx
    have : (f : ℝ) * ((c' : ℝ) + d' * √2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hfR.le (not_lt.1 hx)
    linarith
  · exact hdot
  · exact hcr
  · rw [show f * (b₁ ^ 2 - 2 * b₂ ^ 2) ^ 2 * c' = (b₁ ^ 2 - 2 * b₂ ^ 2) ^ 2 * (f * c') by ring, ← hc',
      hm, hn']
    ring
  · rw [show f * (b₁ ^ 2 - 2 * b₂ ^ 2) ^ 2 * d' = (b₁ ^ 2 - 2 * b₂ ^ 2) ^ 2 * (f * d') by ring, ← hd',
      hm, hn']
    ring
  · rw [hNW, ht, hfg, abs_mul, abs_mul, abs_of_pos hf]; ring
  · -- `w` keeps the orientation of `Z` at the primes of `g`
    intro p hp hpg h
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hpS : (p : ℤ) ∣ S := hpg.trans hgS
    have hp2 : ¬ (p : ℤ) ∣ 2 := fun h2 => hpZ.not_isUnit (hSodd.isUnit_of_dvd' hpS h2)
    have hkey : (p : ℤ) ∣ (c + d * R) * (u₁ + u₂ * R) ^ 2 := by
      have e : (c + d * R) * (u₁ + u₂ * R) ^ 2 = f * (c' + d' * R) +
          (R ^ 2 - 2) * (d * (2 * u₁ * u₂) + (c + d * R) * u₂ ^ 2) := by
        linear_combination hc' + R * hd'
      rw [e]
      exact dvd_add (Dvd.dvd.mul_left h f) (Dvd.dvd.mul_right (hpS.trans hR) _)
    rcases hpZ.dvd_or_dvd hkey with h1 | h1
    · have h2c : (p : ℤ) ∣ 2 * c := by
        have := dvd_add h1 (hpS.trans hor)
        rwa [show c + d * R + (c - R * d) = 2 * c by ring] at this
      have hpc := (hpZ.dvd_or_dvd h2c).resolve_left hp2
      have hpdR : (p : ℤ) ∣ d * R := by
        have := dvd_sub h1 hpc
        rwa [show c + d * R - c = d * R by ring] at this
      have hpR : ¬ (p : ℤ) ∣ R := fun hR' => hp2 (by
        have := dvd_sub (dvd_pow hR' two_ne_zero) (hpS.trans hR)
        rwa [show R ^ 2 - (R ^ 2 - 2) = 2 by ring] at this)
      have hpd := (hpZ.dvd_or_dvd hpdR).resolve_right hpR
      exact hpZ.not_isUnit (hdep.cop.isUnit_of_dvd' hpc hpd)
    · exact hU p hp hpg (hpZ.dvd_of_dvd_pow h1)

end ConicFarey
