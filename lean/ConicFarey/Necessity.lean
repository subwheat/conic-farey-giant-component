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

end ConicFarey
