import ConicFarey.GcdPairs

/-!
# Brick Q40: §6, necessity half of Theorem 6.1: `q = g r²`

For two departures of the same trace, `pair_square` gives `σZZ̄' = q(m + n√2)²` with `gcd(m, n) = 1`.
**`classes_necessity`**: `q = g r²` with `g = gcd(S, q)` (the primes of `S` where the orientations
agree, by `pair_local`), `r` prime to `f = S/g` and with prime factors `≡ ±1 mod 8`, so that
`σZZ̄' = g(rm + rn√2)²` as in the paper (condition (4)). Elementary proof: `q₁ = q/g` divides `u²`
and `u'²`, and no prime divides `q₁`, `u²/q₁` and `u'²/q₁` at once (evaluation at a square root of
`2` modulo that prime, `nec_contra`), so `q₁` is a square (`sq_of_three`).
-/

namespace ConicFarey

lemma sq_of_three {q y y' u u' : ℤ} (hq : 0 < q) (hy : q * y = u ^ 2) (hy' : q * y' = u' ^ 2)
    (H : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ q → (p : ℤ) ∣ y → (p : ℤ) ∣ y' → False) :
    ∃ r : ℤ, 0 < r ∧ q = r ^ 2 := by
  have hG0 : 0 < q.gcd y := Int.gcd_pos_of_ne_zero_left y hq.ne'
  obtain ⟨h, hh⟩ : ∃ h : ℤ, h = ((q.gcd y : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨q₂, hq₂⟩ : h ∣ q := hh ▸ Int.gcd_dvd_left q y
  obtain ⟨y₂, hy₂⟩ : h ∣ y := hh ▸ Int.gcd_dvd_right q y
  have hh0 : 0 < h := by rw [hh]; exact_mod_cast hG0
  have hcop : IsCoprime q₂ y₂ := by
    apply isCoprime_of_nat_prime
    intro ℓ hℓ h1 h2
    have d1 : (ℓ : ℤ) * h ∣ q := by rw [hq₂, mul_comm h q₂]; exact mul_dvd_mul_right h1 h
    have d2 : (ℓ : ℤ) * h ∣ y := by rw [hy₂, mul_comm h y₂]; exact mul_dvd_mul_right h2 h
    have := Nat.le_of_dvd hG0 (Int.dvd_gcd (c := ℓ * q.gcd y)
      (by rw [Nat.cast_mul, ← hh]; exact d1) (by rw [Nat.cast_mul, ← hh]; exact d2))
    have := hℓ.two_le
    nlinarith
  have hq₂0 : 0 < q₂ := by
    rw [hq₂] at hq
    exact pos_of_mul_pos_right hq hh0.le
  have hhu : h ∣ u := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero, ← hy, hq₂, hy₂]
    exact ⟨q₂ * y₂, by ring⟩
  obtain ⟨u₂, hu₂⟩ := hhu
  have e1 : q₂ * y₂ = u₂ ^ 2 := by
    have : h ^ 2 * (q₂ * y₂) = h ^ 2 * u₂ ^ 2 := by
      rw [hq₂, hy₂, hu₂] at hy; linear_combination hy
    exact mul_left_cancel₀ (pow_ne_zero 2 hh0.ne') this
  obtain ⟨s, hs⟩ := Int.sq_of_isCoprime hcop e1
  have hq₂s : q₂ = s ^ 2 := by
    rcases hs with hs | hs
    · exact hs
    · exfalso; have := sq_nonneg s; linarith
  have hs0 : s ≠ 0 := by rintro rfl; rw [hq₂s] at hq₂0; norm_num at hq₂0
  have hcop2 : IsCoprime h y' := by
    apply isCoprime_of_nat_prime
    intro ℓ hℓ h1 h2
    exact H ℓ hℓ (h1.trans ⟨q₂, hq₂⟩) (h1.trans ⟨y₂, hy₂⟩) h2
  have hsu : s ∣ u' := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero, ← hy', hq₂, hq₂s]
    exact ⟨h * y', by ring⟩
  obtain ⟨w, hw⟩ := hsu
  have e2 : h * y' = w ^ 2 := by
    have : s ^ 2 * (h * y') = s ^ 2 * w ^ 2 := by
      rw [hw, hq₂, hq₂s] at hy'; linear_combination hy'
    exact mul_left_cancel₀ (pow_ne_zero 2 hs0) this
  obtain ⟨t, ht⟩ := Int.sq_of_isCoprime hcop2 e2
  have hht : h = t ^ 2 := by
    rcases ht with ht | ht
    · exact ht
    · exfalso; have := sq_nonneg t; linarith
  have ht0 : t ≠ 0 := by rintro rfl; rw [hht] at hh0; norm_num at hh0
  refine ⟨|t * s|, abs_pos.2 (mul_ne_zero ht0 hs0), ?_⟩
  rw [sq_abs, hq₂, hht, hq₂s]; ring

/-- The local contradiction at a prime dividing `q`, `u²/q₁` and `u'²/q₁`. -/
lemma nec_contra {σ q c d c' d' m n p ρ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hp : Prime p) (hp2 : ¬ p ∣ 2)
    (hρ : p ∣ ρ ^ 2 - 2) (hW : ¬ p ∣ m + n * ρ) (hcd : IsCoprime c d) (hcd' : IsCoprime c' d')
    (hq : p ∣ q) (hdot : σ * (c * c' - 2 * d * d') = q * (m ^ 2 + 2 * n ^ 2))
    (hcr : σ * (d * c' - d' * c) = 2 * q * m * n)
    (h1 : p ∣ (m ^ 2 + 2 * n ^ 2) * c' + 4 * m * n * d')
    (h2 : p ∣ 2 * m * n * c' + (m ^ 2 + 2 * n ^ 2) * d')
    (h3 : p ∣ (m ^ 2 + 2 * n ^ 2) * c - 4 * m * n * d)
    (h4 : p ∣ -2 * m * n * c + (m ^ 2 + 2 * n ^ 2) * d) : False := by
  have hpρ : ¬ p ∣ ρ := fun h => hp2 (by
    have := dvd_sub (dvd_pow h two_ne_zero) hρ
    rwa [show ρ ^ 2 - (ρ ^ 2 - 2) = 2 by ring] at this)
  have prim : ∀ x y : ℤ, IsCoprime x y → p ∣ x + y * ρ → p ∣ x - y * ρ → False := by
    intro x y hxy hp1 hm1
    have h2x : p ∣ 2 * x := by
      have := dvd_add hp1 hm1; rwa [show x + y * ρ + (x - y * ρ) = 2 * x by ring] at this
    have h2y : p ∣ 2 * (y * ρ) := by
      have := dvd_sub hp1 hm1; rwa [show x + y * ρ - (x - y * ρ) = 2 * (y * ρ) by ring] at this
    have hx := (hp.dvd_or_dvd h2x).resolve_left hp2
    have hy := (hp.dvd_or_dvd ((hp.dvd_or_dvd h2y).resolve_left hp2)).resolve_right hpρ
    exact hp.not_isUnit (hxy.isUnit_of_dvd' hx hy)
  -- `Z'(ρ) ≡ 0`
  have hZ'ρ : p ∣ c' + d' * ρ := by
    have e : (m + n * ρ) ^ 2 * (c' + d' * ρ) = ((m ^ 2 + 2 * n ^ 2) * c' + 4 * m * n * d') +
        (2 * m * n * c' + (m ^ 2 + 2 * n ^ 2) * d') * ρ +
        (ρ ^ 2 - 2) * (2 * m * n * d' + n ^ 2 * (c' + d' * ρ)) := by ring
    have : p ∣ (m + n * ρ) ^ 2 * (c' + d' * ρ) := by
      rw [e]; exact dvd_add (dvd_add h1 (Dvd.dvd.mul_right h2 _)) (Dvd.dvd.mul_right hρ _)
    rcases hp.dvd_or_dvd this with h | h
    · exact absurd (hp.dvd_of_dvd_pow h) hW
    · exact h
  -- `Z(−ρ) ≡ 0`
  have hZρ : p ∣ c - d * ρ := by
    have e : (m + n * ρ) ^ 2 * (c - d * ρ) = ((m ^ 2 + 2 * n ^ 2) * c - 4 * m * n * d) -
        (-2 * m * n * c + (m ^ 2 + 2 * n ^ 2) * d) * ρ +
        (ρ ^ 2 - 2) * (n ^ 2 * (c - d * ρ) - 2 * m * n * d) := by ring
    have : p ∣ (m + n * ρ) ^ 2 * (c - d * ρ) := by
      rw [e]; exact dvd_add (dvd_sub h3 (Dvd.dvd.mul_right h4 _)) (Dvd.dvd.mul_right hρ _)
    rcases hp.dvd_or_dvd this with h | h
    · exact absurd (hp.dvd_of_dvd_pow h) hW
    · exact h
  -- `Z(ρ) Z'(−ρ) ≡ σ q W(ρ)² ≡ 0`
  have hprod : p ∣ σ * ((c + d * ρ) * (c' - d' * ρ)) := by
    have e : σ * ((c + d * ρ) * (c' - d' * ρ)) = σ * (c * c' - 2 * d * d') +
        σ * (d * c' - d' * c) * ρ - σ * d * d' * (ρ ^ 2 - 2) := by ring
    rw [e, hdot, hcr]
    exact dvd_sub (dvd_add (Dvd.dvd.mul_right hq _)
      (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left hq 2) _) _) _))
      (Dvd.dvd.mul_left hρ _)
  have hprod' : p ∣ (c + d * ρ) * (c' - d' * ρ) := by
    rcases hσ with rfl | rfl
    · simpa using hprod
    · simpa using hprod
  rcases hp.dvd_or_dvd hprod' with h | h
  · exact prim c d hcd h hZρ
  · exact prim c' d' hcd' hZ'ρ h

lemma dvd_of_dvd_mul_coprime {k X c d : ℤ} (hcd : IsCoprime c d) (h1 : k ∣ X * c) (h2 : k ∣ X * d) :
    k ∣ X := by
  obtain ⟨α, β, hab⟩ := hcd
  have e : X = α * (X * c) + β * (X * d) := by linear_combination -X * hab
  rw [e]; exact dvd_add (Dvd.dvd.mul_left h1 _) (Dvd.dvd.mul_left h2 _)

/-- **Necessity half of Theorem 6.1, `q = g r²`**: for two departures of a squarefree trace `S`,
`σZZ̄' = g(rm + rn√2)²` with `g = gcd(S, q)`, `gcd(m, n) = 1`, `r > 0` prime to `f = S/g` and with
all prime factors `≡ ±1 mod 8`. -/
theorem classes_necessity {σ S c d u c' d' u' : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : 0 < S)
    (hsq : Squarefree S) (h : IsDeparture σ S c d u) (h' : IsDeparture σ S c' d' u') :
    ∃ q m n g f r : ℤ, 0 < q ∧ Odd m ∧ IsCoprime m n ∧ g = ((S.gcd q : ℕ) : ℤ) ∧ S = g * f ∧
      0 < r ∧ q = g * r ^ 2 ∧ IsCoprime r f ∧
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ r → p % 8 = 1 ∨ p % 8 = 7) ∧
      σ * (c * c' - 2 * d * d') = g * ((r * m) ^ 2 + 2 * (r * n) ^ 2) ∧
      σ * (d * c' - d' * c) = 2 * g * (r * m) * (r * n) ∧
      S * u * u' = g * |(r * m) ^ 2 - 2 * (r * n) ^ 2| := by
  obtain ⟨q, m, n, hq, hm, hmn, hdot, hcr, hk⟩ := pair_square hσ hS h h'
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hG0 : 0 < S.gcd q := Int.gcd_pos_of_ne_zero_left q hS.ne'
  obtain ⟨g, hg⟩ : ∃ g : ℤ, g = ((S.gcd q : ℕ) : ℤ) := ⟨_, rfl⟩
  have hg0 : 0 < g := by rw [hg]; exact_mod_cast hG0
  obtain ⟨f, hfg⟩ : g ∣ S := hg ▸ Int.gcd_dvd_left S q
  obtain ⟨q₁, hq₁⟩ : g ∣ q := hg ▸ Int.gcd_dvd_right S q
  have hf0 : 0 < f := by
    rw [hfg] at hS; exact pos_of_mul_pos_right hS hg0.le
  have hq₁0 : 0 < q₁ := by
    rw [hq₁] at hq; exact pos_of_mul_pos_right hq hg0.le
  have hgf : IsCoprime g f := by
    apply isCoprime_of_nat_prime
    intro ℓ hℓ h1 h2
    have : (ℓ : ℤ) * ℓ ∣ S := hfg ▸ mul_dvd_mul h1 h2
    exact (Nat.prime_iff_prime_int.mp hℓ).not_isUnit (hsq _ this)
  have hq₁f : IsCoprime q₁ f := by
    apply isCoprime_of_nat_prime
    intro ℓ hℓ h1 h2
    have hℓZ := Nat.prime_iff_prime_int.mp hℓ
    have hℓg : (ℓ : ℤ) ∣ g := by
      have := Int.dvd_gcd (a := S) (b := q) (c := ℓ) (by rw [hfg]; exact Dvd.dvd.mul_left h2 _)
        (by rw [hq₁]; exact Dvd.dvd.mul_left h1 _)
      rw [hg]; exact_mod_cast this
    exact hℓZ.not_isUnit (hgf.isUnit_of_dvd' hℓg h2)
  -- `S u'² Z = q W² Z'` and `S u² Z' = q W̄² Z`
  have E1 : S * u' ^ 2 * c = q * ((m ^ 2 + 2 * n ^ 2) * c' + 4 * m * n * d') := by
    linear_combination c' * hdot + 2 * d' * hcr - σ * c * h'.trace - S * u' ^ 2 * c * hσ2
  have E2 : S * u' ^ 2 * d = q * (2 * m * n * c' + (m ^ 2 + 2 * n ^ 2) * d') := by
    linear_combination d' * hdot + c' * hcr - σ * d * h'.trace - S * u' ^ 2 * d * hσ2
  have E3 : S * u ^ 2 * c' = q * ((m ^ 2 + 2 * n ^ 2) * c - 4 * m * n * d) := by
    linear_combination c * hdot - 2 * d * hcr - σ * c' * h.trace - S * u ^ 2 * c' * hσ2
  have E4 : S * u ^ 2 * d' = q * (-2 * m * n * c + (m ^ 2 + 2 * n ^ 2) * d) := by
    linear_combination d * hdot - c * hcr - σ * d' * h.trace - S * u ^ 2 * d' * hσ2
  have hgq0 : g * q₁ ≠ 0 := (mul_pos hg0 hq₁0).ne'
  have hq₁u' : q₁ ∣ u' ^ 2 := by
    have : q ∣ S * u' ^ 2 := dvd_of_dvd_mul_coprime h.cop ⟨_, E1⟩ ⟨_, E2⟩
    rw [hq₁, hfg, mul_assoc] at this
    exact hq₁f.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left hg0.ne').1 this)
  have hq₁u : q₁ ∣ u ^ 2 := by
    have : q ∣ S * u ^ 2 := dvd_of_dvd_mul_coprime h'.cop ⟨_, E3⟩ ⟨_, E4⟩
    rw [hq₁, hfg, mul_assoc] at this
    exact hq₁f.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left hg0.ne').1 this)
  obtain ⟨y', hy'⟩ := hq₁u'
  obtain ⟨y, hy⟩ := hq₁u
  have F1 : f * y' * c = (m ^ 2 + 2 * n ^ 2) * c' + 4 * m * n * d' := by
    apply mul_left_cancel₀ hgq0
    rw [hfg, hy', hq₁] at E1; linear_combination E1
  have F2 : f * y' * d = 2 * m * n * c' + (m ^ 2 + 2 * n ^ 2) * d' := by
    apply mul_left_cancel₀ hgq0
    rw [hfg, hy', hq₁] at E2; linear_combination E2
  have F3 : f * y * c' = (m ^ 2 + 2 * n ^ 2) * c - 4 * m * n * d := by
    apply mul_left_cancel₀ hgq0
    rw [hfg, hy, hq₁] at E3; linear_combination E3
  have F4 : f * y * d' = -2 * m * n * c + (m ^ 2 + 2 * n ^ 2) * d := by
    apply mul_left_cancel₀ hgq0
    rw [hfg, hy, hq₁] at E4; linear_combination E4
  -- no prime divides `q₁`, `y` and `y'`
  have hp8 : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ q → p % 8 = 1 ∨ p % 8 = 7 := by
    intro p hp hpq
    by_cases hpS : (p : ℤ) ∣ S
    · exact trace_prime_mod_eight h hp hpS
    · exact pair_prime_outside hσ h h' hdot hk hp hpq hpS
  obtain ⟨r, hr0, hr⟩ := sq_of_three hq₁0 hy.symm hy'.symm (by
    intro p hp hpq₁ hpy hpy'
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hpq : (p : ℤ) ∣ q := by rw [hq₁]; exact Dvd.dvd.mul_left hpq₁ _
    have h8p := hp8 p hp hpq
    have hp2 : ¬ (p : ℤ) ∣ 2 := by
      intro h2
      have : p ∣ 2 := by exact_mod_cast h2
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this
      subst this; norm_num at h8p
    obtain ⟨ρ, hρ⟩ := exists_root_two hp h8p
    have h1 : (p : ℤ) ∣ (m ^ 2 + 2 * n ^ 2) * c' + 4 * m * n * d' := by
      rw [← F1]; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left hpy' _) _
    have h2 : (p : ℤ) ∣ 2 * m * n * c' + (m ^ 2 + 2 * n ^ 2) * d' := by
      rw [← F2]; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left hpy' _) _
    have h3 : (p : ℤ) ∣ (m ^ 2 + 2 * n ^ 2) * c - 4 * m * n * d := by
      rw [← F3]; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left hpy _) _
    have h4 : (p : ℤ) ∣ -2 * m * n * c + (m ^ 2 + 2 * n ^ 2) * d := by
      rw [← F4]; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left hpy _) _
    by_cases hW : (p : ℤ) ∣ m + n * ρ
    · -- then `W(−ρ) ≢ 0`; use the root `−ρ`
      have hW' : ¬ (p : ℤ) ∣ m + n * -ρ := by
        intro hW'
        have h2m : (p : ℤ) ∣ 2 * m := by
          have := dvd_add hW hW'; rwa [show m + n * ρ + (m + n * -ρ) = 2 * m by ring] at this
        have h2n : (p : ℤ) ∣ 2 * (n * ρ) := by
          have := dvd_sub hW hW'; rwa [show m + n * ρ - (m + n * -ρ) = 2 * (n * ρ) by ring] at this
        have hpρ : ¬ (p : ℤ) ∣ ρ := fun hh => hp2 (by
          have := dvd_sub (dvd_pow hh two_ne_zero) hρ
          rwa [show ρ ^ 2 - (ρ ^ 2 - 2) = 2 by ring] at this)
        exact hpZ.not_isUnit (hmn.isUnit_of_dvd' ((hpZ.dvd_or_dvd h2m).resolve_left hp2)
          ((hpZ.dvd_or_dvd ((hpZ.dvd_or_dvd h2n).resolve_left hp2)).resolve_right hpρ))
      exact nec_contra hσ hpZ hp2 (by rw [neg_sq]; exact hρ) hW' h.cop h'.cop hpq hdot hcr h1 h2 h3 h4
    · exact nec_contra hσ hpZ hp2 hρ hW h.cop h'.cop hpq hdot hcr h1 h2 h3 h4)
  have hqr : q = g * r ^ 2 := by rw [hq₁, hr]
  refine ⟨q, m, n, g, f, r, hq, hm, hmn, hg, hfg, hr0, hqr, ?_, ?_, ?_, ?_, ?_⟩
  · apply isCoprime_of_nat_prime
    intro ℓ hℓ h1 h2
    have : (ℓ : ℤ) ∣ q₁ := by rw [hr]; exact dvd_pow h1 two_ne_zero
    exact (Nat.prime_iff_prime_int.mp hℓ).not_isUnit (hq₁f.isUnit_of_dvd' this h2)
  · intro p hp hpr
    exact hp8 p hp (by rw [hqr]; exact Dvd.dvd.mul_left (dvd_pow hpr two_ne_zero) _)
  · rw [hdot, hqr]; ring
  · rw [hcr, hqr]; ring
  · rw [hk, hqr, show (r * m) ^ 2 - 2 * (r * n) ^ 2 = r ^ 2 * (m ^ 2 - 2 * n ^ 2) by ring, abs_mul,
      abs_of_pos (pow_pos hr0 2)]
    ring

/-- Two departures with `dc' = d'c` are equal. -/
lemma eq_of_cross_zero {σ S c d u c' d' u' : ℤ} (h : IsDeparture σ S c d u)
    (h' : IsDeparture σ S c' d' u') (h0 : d * c' - d' * c = 0) : (c, d) = (c', d') := by
  have e : d * c' = d' * c := by linarith
  have hc : c ∣ c' := h.cop.dvd_of_dvd_mul_left ⟨d', by rw [mul_comm c d']; exact e⟩
  have hc' : c' ∣ c := h'.cop.dvd_of_dvd_mul_left ⟨d, by rw [mul_comm c' d]; linarith⟩
  have hc0 := h.pos_d.trans h.lt_c
  have hc0' := h'.pos_d.trans h'.lt_c
  have hcc : c = c' := Int.dvd_antisymm hc0.le hc0'.le hc hc'
  subst hcc
  have : d = d' := mul_right_cancel₀ hc0.ne' (by linarith)
  rw [this]

/-- **Necessity half of Theorem 6.1 with labels**: two distinct departures with labels `(e, R)` and
`(e', R')` satisfy conditions (1)–(5) with `g = gcd(S, R' − R)`, `m = r m₀`, `n = r n₀`. -/
theorem classes_necessity_labels {σ S c d u c' d' u' R R' e e' : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hS : 0 < S) (hsq : Squarefree S) (h : IsDeparture σ S c d u) (h' : IsDeparture σ S c' d' u')
    (hne : (c, d) ≠ (c', d')) (hR : S ∣ R ^ 2 - 2) (hor : S ∣ c - R * d) (hor' : S ∣ c' - R' * d')
    (hb : c * u ≡ e [ZMOD 4]) (hb' : c' * u' ≡ e' [ZMOD 4]) :
    ∃ g f m₀ n₀ r : ℤ, g = ((S.gcd (R' - R) : ℕ) : ℤ) ∧ S = g * f ∧ 0 < r ∧ Odd (r * m₀) ∧
      IsCoprime m₀ n₀ ∧ n₀ ≠ 0 ∧
      K1 (c, d, u) (c', d', u') = ((g * |(r * m₀) * (r * n₀)| : ℤ) : ℝ) ∧
      (2 * (r * n₀) ^ 2 < (r * m₀) ^ 2 ↔ e ≡ e' [ZMOD 4]) ∧
      f ∣ r * m₀ - R * (r * n₀) ∧
      IsCoprime r f ∧ (∀ p : ℕ, p.Prime → (p : ℤ) ∣ r → p % 8 = 1 ∨ p % 8 = 7) ∧
      (S % 5 = 1 ∨ S % 5 = 4 → (5 : ℤ) ∣ (r * m₀) * (r * n₀)) ∧
      σ * (c * c' - 2 * d * d') = g * ((r * m₀) ^ 2 + 2 * (r * n₀) ^ 2) ∧
      S * u * u' = g * |(r * m₀) ^ 2 - 2 * (r * n₀) ^ 2| := by
  obtain ⟨q, m, n, g₀, f₀, r, hq, hm, hmn, hg₀, hfg₀, hr0, hqr, hrf, hr8, hdot, hcr, hk⟩ :=
    classes_necessity hσ hS hsq h h'
  have h7 := trace_mod_eight h
  have hSodd : Odd S := by
    rcases hσ with rfl | rfl
    · exact Int.odd_iff.2 (by omega)
    · exact Int.odd_iff.2 (by omega)
  have hg₀0 : 0 < g₀ := by
    rw [hg₀]; exact_mod_cast Int.gcd_pos_of_ne_zero_left q hS.ne'
  have hdot' : σ * (c * c' - 2 * d * d') = (g₀ * r ^ 2) * (m ^ 2 + 2 * n ^ 2) := by
    rw [hdot]; ring
  have hcr' : σ * (d * c' - d' * c) = 2 * (g₀ * r ^ 2) * m * n := by rw [hcr]; ring
  have hq' : q = g₀ * r ^ 2 := hqr
  -- local behaviour at the primes of `S`
  have loc : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ S →
      ((p : ℤ) ∣ R' - R ↔ (p : ℤ) ∣ q) ∧ (¬ (p : ℤ) ∣ q → (p : ℤ) ∣ m - R * n) := by
    intro p hp hpS
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hp2 : ¬ (p : ℤ) ∣ 2 := fun h2 => hpZ.not_isUnit
      (hSodd.isCoprime_two.isUnit_of_dvd' hpS h2)
    have hl := pair_local (q := q) hσ h h' hpZ hp2 hpS (hpS.trans hR) (hpS.trans hor) hm hmn
      (by rw [hq']; exact hdot') (by rw [hq']; exact hcr')
    have hd' : ¬ (p : ℤ) ∣ d' := by
      intro hd
      have hc2 : (p : ℤ) ∣ c' ^ 2 := by
        have : c' ^ 2 = 2 * d' ^ 2 + σ * S * u' ^ 2 := by linear_combination h'.trace
        rw [this]
        exact dvd_add (Dvd.dvd.mul_left (dvd_pow hd two_ne_zero) _)
          (Dvd.dvd.mul_right (Dvd.dvd.mul_left hpS _) _)
      exact hpZ.not_isUnit (h'.cop.isUnit_of_dvd' (hpZ.dvd_of_dvd_pow hc2) hd)
    have hprod : (p : ℤ) ∣ (c' - R * d') * (c' + R * d') := by
      have e1 : (c' - R * d') * (c' + R * d') = σ * S * u' ^ 2 - d' ^ 2 * (R ^ 2 - 2) := by
        rw [← h'.trace]; ring
      rw [e1]
      exact dvd_sub (Dvd.dvd.mul_right (Dvd.dvd.mul_left hpS _) _)
        (Dvd.dvd.mul_left (hpS.trans hR) _)
    have hR'R : (p : ℤ) ∣ R' - R ↔ (p : ℤ) ∣ c' - R * d' := by
      constructor
      · intro hRR
        have e1 : c' - R * d' = (c' - R' * d') + (R' - R) * d' := by ring
        rw [e1]; exact dvd_add (hpS.trans hor') (Dvd.dvd.mul_right hRR _)
      · intro hc
        have e1 : (R' - R) * d' = (c' - R * d') - (c' - R' * d') := by ring
        have : (p : ℤ) ∣ (R' - R) * d' := by rw [e1]; exact dvd_sub hc (hpS.trans hor')
        exact (hpZ.dvd_or_dvd this).resolve_right hd'
    refine ⟨⟨fun hRR => hl.1 (hR'R.1 hRR), fun hpq => ?_⟩, fun hpq => ?_⟩
    · rcases hpZ.dvd_or_dvd hprod with hh | hh
      · exact hR'R.2 hh
      · exact absurd hpq (hl.2 hh).1
    · rcases hpZ.dvd_or_dvd hprod with hh | hh
      · exact absurd (hl.1 hh) hpq
      · exact (hl.2 hh).2
  -- `g₀ = gcd(S, R' − R)`
  have hgg : g₀ = ((S.gcd (R' - R) : ℕ) : ℤ) := by
    have hG0 : 0 < S.gcd (R' - R) := Int.gcd_pos_of_ne_zero_left (R' - R) hS.ne'
    have hsqg : ∀ x : ℤ, 0 < x → x ∣ S → ∃ N : ℕ, x = N ∧ Squarefree N := by
      intro x hx hxS
      refine ⟨x.toNat, (Int.toNat_of_nonneg hx.le).symm, Int.squarefree_natCast.1 ?_⟩
      rw [Int.toNat_of_nonneg hx.le]; exact hsq.squarefree_of_dvd hxS
    have hg₀S : g₀ ∣ S := hg₀ ▸ Int.gcd_dvd_left S q
    obtain ⟨N₁, hN₁, hsq₁⟩ := hsqg g₀ hg₀0 hg₀S
    obtain ⟨N₂, hN₂, hsq₂⟩ := hsqg _ (by exact_mod_cast hG0) (Int.gcd_dvd_left S (R' - R))
    apply Int.dvd_antisymm hg₀0.le (by positivity)
    · rw [hN₁]
      apply dvd_of_forall_prime N₁ hsq₁
      intro p hp hpN
      have hpg : (p : ℤ) ∣ g₀ := by rw [hN₁]; exact_mod_cast hpN
      have hpS : (p : ℤ) ∣ S := hpg.trans hg₀S
      have hpq : (p : ℤ) ∣ q := hpg.trans (hg₀ ▸ Int.gcd_dvd_right S q)
      have := Int.dvd_gcd (a := S) (b := R' - R) (c := p) hpS ((loc p hp hpS).1.2 hpq)
      exact_mod_cast this
    · rw [hN₂]
      apply dvd_of_forall_prime N₂ hsq₂
      intro p hp hpN
      have hpG : (p : ℤ) ∣ ((S.gcd (R' - R) : ℕ) : ℤ) := by rw [hN₂]; exact_mod_cast hpN
      have hpS : (p : ℤ) ∣ S := hpG.trans (Int.gcd_dvd_left _ _)
      have hpR : (p : ℤ) ∣ R' - R := hpG.trans (Int.gcd_dvd_right _ _)
      have := Int.dvd_gcd (a := S) (b := q) (c := p) hpS ((loc p hp hpS).1.1 hpR)
      rw [hg₀]; exact_mod_cast this
  have hn0 : n ≠ 0 := by
    rintro rfl
    apply hne
    apply eq_of_cross_zero h h'
    have : σ * (d * c' - d' * c) = 0 := by rw [hcr]; ring
    rcases hσ with rfl | rfl <;> linarith
  refine ⟨g₀, f₀, m, n, r, hgg, hfg₀, hr0, (Int.odd_mul.2 ⟨?_, hm⟩), hmn, hn0, ?_, ?_, ?_, hrf, hr8,
    ?_, hdot, hk⟩
  · -- `r` is odd: `q` is odd
    have hqo : Odd q := by
      have hσo : Odd σ := by rcases hσ with rfl | rfl <;> decide
      have : Odd (σ * (c * c' - 2 * d * d')) :=
        hσo.mul ((h.odd_c.mul h'.odd_c).sub_even ((even_two_mul d).mul_right d'))
      rw [hdot', ← hq'] at this
      exact (Int.odd_mul.1 this).1
    rw [hq'] at hqo
    exact (Int.odd_pow' two_ne_zero).1 (Int.odd_mul.1 hqo).2
  · rw [K1_pair hσ hg₀0 hcr]
  · have hc2 := pair_mod_four hσ h h' (q := g₀) (m := r * m) (n := r * n) (Int.odd_mul.2 ⟨?_, hm⟩) hdot hk
    · constructor
      · intro hlt
        exact ((hb.symm.trans (hc2.1 hlt)).trans hb')
      · intro hee
        exact hc2.2 ((hb.trans hee).trans hb'.symm)
    · have hqo : Odd q := by
        have hσo : Odd σ := by rcases hσ with rfl | rfl <;> decide
        have : Odd (σ * (c * c' - 2 * d * d')) :=
          hσo.mul ((h.odd_c.mul h'.odd_c).sub_even ((even_two_mul d).mul_right d'))
        rw [hdot', ← hq'] at this
        exact (Int.odd_mul.1 this).1
      rw [hq'] at hqo
      exact (Int.odd_pow' two_ne_zero).1 (Int.odd_mul.1 hqo).2
  · -- condition (3)
    have hf0 : 0 < f₀ := by rw [hfg₀] at hS; exact pos_of_mul_pos_right hS hg₀0.le
    obtain ⟨F, hF⟩ : ∃ F : ℕ, f₀ = F := ⟨f₀.toNat, (Int.toNat_of_nonneg hf0.le).symm⟩
    have hfS : f₀ ∣ S := hfg₀ ▸ dvd_mul_left f₀ g₀
    rw [hF]
    apply dvd_of_forall_prime F
      (Int.squarefree_natCast.1 (by rw [← hF]; exact hsq.squarefree_of_dvd hfS))
    intro p hp hpF
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hpf : (p : ℤ) ∣ f₀ := by rw [hF]; exact_mod_cast hpF
    have hpS : (p : ℤ) ∣ S := hpf.trans hfS
    have hpq : ¬ (p : ℤ) ∣ q := by
      intro hpq
      have hpg : (p : ℤ) ∣ g₀ := by
        have := Int.dvd_gcd (a := S) (b := q) (c := p) hpS hpq
        rw [hg₀]; exact_mod_cast this
      have : (p : ℤ) * p ∣ S := hfg₀ ▸ mul_dvd_mul hpg hpf
      exact hpZ.not_isUnit (hsq _ this)
    have := (loc p hp hpS).2 hpq
    rw [show r * m - R * (r * n) = r * (m - R * n) by ring]
    exact Dvd.dvd.mul_left this _
  · -- condition (5)
    intro h5
    have h5' : σ * S % 5 = 1 ∨ σ * S % 5 = 4 := by rcases hσ with rfl | rfl <;> omega
    have := pair_five hσ h h' h5' hdot' hcr'
    rw [show r * m * (r * n) = r ^ 2 * (m * n) by ring]
    exact Dvd.dvd.mul_left this _

/-- **Theorem 6.1 (exact criterion), as stated in the paper.** Let `S` be a squarefree trace, `(e, R)`
and `(e', R')` two labels, `g = gcd(S, R' − R)` (the primes where the roots agree), `f = S/g`, and
`K` real. There are two distinct departures with these labels and `K₁ = K` iff `K = g|mn|` for some
`m = r m₀` odd, `n = r n₀ ≠ 0`, `gcd(m₀, n₀) = 1`, `r = gcd(m, n) > 0`, with (2) `m² > 2n²` iff the
bits agree, (3) `f ∣ m − Rn`, (4) `r` prime to `f` with prime factors `≡ ±1 mod 8`, (5) `5 ∣ mn` if
`S ≡ ±1 mod 5`. -/
theorem classes_iff {S R R' e e' g f : ℤ} (hS : 0 < S) (hsq : Squarefree S)
    (h8 : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ S → p % 8 = 1 ∨ p % 8 = 7)
    (hR : S ∣ R ^ 2 - 2) (hR' : S ∣ R' ^ 2 - 2) (he : Odd e) (he' : Odd e')
    (hg : g = ((S.gcd (R' - R) : ℕ) : ℤ)) (hfg : S = g * f) (K : ℝ) :
    (∃ σ c d u c' d' u' : ℤ, (σ = 1 ∨ σ = -1) ∧ IsDeparture σ S c d u ∧
      IsDeparture σ S c' d' u' ∧ (c, d) ≠ (c', d') ∧ S ∣ c - R * d ∧ S ∣ c' - R' * d' ∧
      c * u ≡ e [ZMOD 4] ∧ c' * u' ≡ e' [ZMOD 4] ∧ K1 (c, d, u) (c', d', u') = K) ↔
    (∃ m₀ n₀ r : ℤ, 0 < r ∧ Odd (r * m₀) ∧ IsCoprime m₀ n₀ ∧ n₀ ≠ 0 ∧
      K = ((g * |(r * m₀) * (r * n₀)| : ℤ) : ℝ) ∧
      (2 * (r * n₀) ^ 2 < (r * m₀) ^ 2 ↔ e ≡ e' [ZMOD 4]) ∧
      f ∣ r * m₀ - R * (r * n₀) ∧
      IsCoprime r f ∧ (∀ p : ℕ, p.Prime → (p : ℤ) ∣ r → p % 8 = 1 ∨ p % 8 = 7) ∧
      (S % 5 = 1 ∨ S % 5 = 4 → (5 : ℤ) ∣ (r * m₀) * (r * n₀))) := by
  constructor
  · rintro ⟨σ, c, d, u, c', d', u', hσ, h, h', hne, hor, hor', hb, hb', hK⟩
    obtain ⟨g₀, f₀, m₀, n₀, r, hg₀, hfg₀, hr0, hmo, hmn, hn0, hK1, h2, h3, h4, h4', h5, -, -⟩ :=
      classes_necessity_labels hσ hS hsq h h' hne hR hor hor' hb hb'
    have hgg : g₀ = g := hg₀.trans hg.symm
    subst hgg
    have hg0 : g₀ ≠ 0 := by rintro h0; rw [h0, zero_mul] at hfg; omega
    have hff : f₀ = f := mul_left_cancel₀ hg0 (hfg₀.symm.trans hfg)
    subst hff
    exact ⟨m₀, n₀, r, hr0, hmo, hmn, hn0, hK.symm.trans hK1, h2, h3, h4, h4', h5⟩
  · rintro ⟨m₀, n₀, r, hr0, hmo, hmn, hn0, hK, h2, h3, h4, h4', h5⟩
    obtain ⟨σ, c₁, d₁, u₁, c₂, d₂, u₂, hσ, dep1, dep2, hne, or1, or2, b1, b2, hK1, -, -⟩ :=
      classes_sufficiency hS hsq h8 hR hR' he he' hg hfg hmo hmn hn0 hr0 h2 h3 h4 h4' h5
    exact ⟨σ, c₁, d₁, u₁, c₂, d₂, u₂, hσ, dep1, dep2, hne, or1, or2, b1, b2, hK1.trans hK.symm⟩

end ConicFarey
