import ConicFarey.EqualLabels

/-!
# Brick Q32: §6, Theorem 6.1 at the primes (conditions (3) and part of (4))

For two departures of trace `S` and the form `σZZ̄' = q(m + n√2)²` of `pair_square`:

* `pair_local`: at a prime `p ∣ S` with `c ≡ ρd mod p` (`ρ² ≡ 2`): if `c' ≡ ρd'` (equal
  orientations, `p ∣ g`) then `p ∣ q`; if `c' ≡ −ρd'` (opposite orientations, `p ∣ f`) then `p ∤ q`
  and `m ≡ ρn mod p`, which is condition (3);
* `pair_prime_outside`: every prime factor of `q` outside `S` is `≡ ±1 mod 8` (part of condition (4)).

So `q = g t` with `t` prime to `f` and the prime factors of `t` outside `S` all `≡ ±1 mod 8`; that
`t` is a square (`q = g r²`) is the part of Theorem 6.1 that uses the arithmetic of `ℤ[√2]`.
-/

namespace ConicFarey

/-- `2` is a square modulo an odd prime dividing `c² − 2d²` with `c, d` coprime. -/
lemma mod_eight_of_dvd_norm {c d : ℤ} (hcop : IsCoprime c d) {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hdiv : (p : ℤ) ∣ c ^ 2 - 2 * d ^ 2) : p % 8 = 1 ∨ p % 8 = 7 := by
  have := Fact.mk hp
  rw [← ZMod.exists_sq_eq_two_iff hp2]
  have htr : (c : ZMod p) ^ 2 = 2 * (d : ZMod p) ^ 2 := by
    have : ((c ^ 2 - 2 * d ^ 2 : ℤ) : ZMod p) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hdiv
    push_cast at this
    linear_combination this
  have hd : (d : ZMod p) ≠ 0 := by
    intro hd0
    rw [hd0] at htr
    have hc0 : (c : ZMod p) = 0 := by simpa using htr
    have hpc := (ZMod.intCast_zmod_eq_zero_iff_dvd c p).1 hc0
    have hpd := (ZMod.intCast_zmod_eq_zero_iff_dvd d p).1 hd0
    have hu := hcop.isUnit_of_dvd' hpc hpd
    exact hp.one_lt.ne' (by simpa using Int.isUnit_iff_natAbs_eq.1 hu)
  exact ⟨(c : ZMod p) / d, by
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hd hd)]
    linear_combination -htr⟩

/-- **Theorem 6.1 at a prime `p ∣ S`**: equal orientations put `p` into `q`; opposite orientations
keep `p` out of `q` and give condition (3), `m ≡ ρn mod p`. -/
theorem pair_local {σ S c d u c' d' u' q m n p ρ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (h : IsDeparture σ S c d u) (h' : IsDeparture σ S c' d' u') (hp : Prime p) (hp2 : ¬ p ∣ 2)
    (hpS : p ∣ S) (hρ2 : p ∣ ρ ^ 2 - 2) (hρ : p ∣ c - ρ * d) (hm : Odd m) (hmn : IsCoprime m n)
    (ha : σ * (c * c' - 2 * d * d') = q * (m ^ 2 + 2 * n ^ 2))
    (hb : σ * (d * c' - d' * c) = 2 * q * m * n) :
    (p ∣ c' - ρ * d' → p ∣ q) ∧ (p ∣ c' + ρ * d' → ¬ p ∣ q ∧ p ∣ m - ρ * n) := by
  have nd : ∀ x y z : ℤ, IsDeparture σ S x y z → ¬ p ∣ y := fun x y z hx hy => by
    have hx2 : p ∣ x ^ 2 := by
      have : x ^ 2 = 2 * y ^ 2 + σ * S * z ^ 2 := by linear_combination hx.trace
      rw [this]
      exact dvd_add (Dvd.dvd.mul_left (dvd_pow hy two_ne_zero) 2)
        (Dvd.dvd.mul_right (Dvd.dvd.mul_left hpS σ) _)
    exact hp.not_isUnit (hx.cop.isUnit_of_dvd' (hp.dvd_of_dvd_pow hx2) hy)
  have hpd := nd c d u h
  have hpd' := nd c' d' u' h'
  have hpρ : ¬ p ∣ ρ := fun hr => hp2 (by
    have := dvd_sub (dvd_pow hr two_ne_zero) hρ2
    rwa [show ρ ^ 2 - (ρ ^ 2 - 2) = 2 by ring] at this)
  have hq_of : p ∣ σ * (c * c' - 2 * d * d') → p ∣ σ * (d * c' - d' * c) → p ∣ q := by
    intro hA hB
    obtain ⟨α, β, hab⟩ := isCoprime_sum_prod hm hmn
    rw [ha] at hA
    rw [hb] at hB
    have : q = α * (q * (m ^ 2 + 2 * n ^ 2)) + β * (2 * q * m * n) := by
      linear_combination -q * hab
    rw [this]
    exact dvd_add (Dvd.dvd.mul_left hA _) (Dvd.dvd.mul_left hB _)
  constructor
  · intro hρ'
    apply hq_of
    · apply Dvd.dvd.mul_left
      have e : c * c' - 2 * d * d' = c * (c' - ρ * d') + d' * ρ * (c - ρ * d) + d' * d * (ρ ^ 2 - 2) := by
        ring
      rw [e]
      exact dvd_add (dvd_add (Dvd.dvd.mul_left hρ' _) (Dvd.dvd.mul_left hρ _))
        (Dvd.dvd.mul_left hρ2 _)
    · apply Dvd.dvd.mul_left
      have e : d * c' - d' * c = d * (c' - ρ * d') - d' * (c - ρ * d) := by ring
      rw [e]
      exact dvd_sub (Dvd.dvd.mul_left hρ' _) (Dvd.dvd.mul_left hρ _)
  · intro hρ'
    have hnq : ¬ p ∣ q := by
      intro hq
      have hB : p ∣ σ * (d * c' - d' * c) := by rw [hb]; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left hq 2) _ |>.mul_right _
      have hB' : p ∣ 2 * ρ * d * d' := by
        have e : 2 * ρ * d * d' = d * (c' + ρ * d') - d' * (c - ρ * d) - (d * c' - d' * c) := by ring
        rw [e]
        have hB1 : p ∣ d * c' - d' * c := by
          rcases hσ with rfl | rfl
          · simpa using hB
          · rwa [neg_one_mul, dvd_neg] at hB
        exact dvd_sub (dvd_sub (Dvd.dvd.mul_left hρ' _) (Dvd.dvd.mul_left hρ _)) hB1
      rcases hp.dvd_or_dvd hB' with h1 | h1
      · rcases hp.dvd_or_dvd h1 with h2 | h2
        · rcases hp.dvd_or_dvd h2 with h3 | h3
          · exact hp2 h3
          · exact hpρ h3
        · exact hpd h2
      · exact hpd' h1
    refine ⟨hnq, ?_⟩
    have hdiv : p ∣ q * (m - ρ * n) ^ 2 := by
      have e : q * (m - ρ * n) ^ 2 = σ * (c * c' - 2 * d * d') - ρ * (σ * (d * c' - d' * c)) +
          q * (ρ ^ 2 - 2) * n ^ 2 := by
        rw [ha, hb]; ring
      have e2 : σ * (c * c' - 2 * d * d') - ρ * (σ * (d * c' - d' * c)) =
          σ * ((c' + ρ * d') * (c - ρ * d) + (ρ ^ 2 - 2) * d * d') := by ring
      rw [e, e2]
      exact dvd_add (Dvd.dvd.mul_left (dvd_add (Dvd.dvd.mul_left hρ _)
        (Dvd.dvd.mul_right (Dvd.dvd.mul_right hρ2 _) _)) _)
        (Dvd.dvd.mul_right (Dvd.dvd.mul_left hρ2 _) _)
    rcases hp.dvd_or_dvd hdiv with h1 | h1
    · exact absurd h1 hnq
    · exact hp.dvd_of_dvd_pow h1

/-- **Condition (4), outside `S`**: every prime factor of `q` that does not divide `S` is
`≡ ±1 mod 8`. -/
theorem pair_prime_outside {σ S c d u c' d' u' q m n : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (h : IsDeparture σ S c d u) (h' : IsDeparture σ S c' d' u')
    (ha : σ * (c * c' - 2 * d * d') = q * (m ^ 2 + 2 * n ^ 2))
    (hk : S * u * u' = q * |m ^ 2 - 2 * n ^ 2|) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓq : (ℓ : ℤ) ∣ q)
    (hℓS : ¬ (ℓ : ℤ) ∣ S) : ℓ % 8 = 1 ∨ ℓ % 8 = 7 := by
  have hℓZ : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  have hqodd : Odd q := by
    have hσo : Odd σ := by rcases hσ with rfl | rfl <;> decide
    have : Odd (σ * (c * c' - 2 * d * d')) :=
      hσo.mul ((h.odd_c.mul h'.odd_c).sub_even ((even_two_mul d).mul_right d'))
    rw [ha] at this
    exact (Int.odd_mul.1 this).1
  have hℓ2 : ℓ ≠ 2 := by
    rintro rfl
    exact (Int.not_even_iff_odd.2 hqodd) (even_iff_two_dvd.2 (by exact_mod_cast hℓq))
  have hℓuu : (ℓ : ℤ) ∣ S * u * u' := by
    rw [hk]; exact Dvd.dvd.mul_right hℓq _
  rcases hℓZ.dvd_or_dvd hℓuu with h1 | h1
  · rcases hℓZ.dvd_or_dvd h1 with h2 | h2
    · exact absurd h2 hℓS
    · exact mod_eight_of_dvd_norm h.cop hℓ hℓ2 (by
        rw [h.trace]; exact Dvd.dvd.mul_left (dvd_pow h2 two_ne_zero) _)
  · exact mod_eight_of_dvd_norm h'.cop hℓ hℓ2 (by
      rw [h'.trace]; exact Dvd.dvd.mul_left (dvd_pow h1 two_ne_zero) _)

end ConicFarey
