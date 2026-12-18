import ConicFarey.SplitPairs

/-!
# Brick Q39: §6, sufficiency of Theorem 6.1 when `r = gcd(m, n) > 1`

For `m = r m₀`, `n = r n₀` with `gcd(m₀, n₀) = 1`, `r` prime to `f` and every prime factor of `r`
`≡ ±1 mod 8` (condition (4)), an element `Π` of norm `±r` (`exists_avoiding_norm`, one prime element
per prime factor, all on the same side as `Z` at the primes of `S`) turns the pair `v`, `w` of
`pair_BU_alg` into `vΠ²`, `wΠ²`, still primitive (`isCoprime_mul_of_avoid`), with
`σ(vΠ²)(w̄Π̄²) = g(m + n√2)²`: this is the move of the primes of `r` into `W₁` in the paper.
-/

namespace ConicFarey

lemma exists_root_two {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 1 ∨ p % 8 = 7) :
    ∃ ρ : ℤ, (p : ℤ) ∣ ρ ^ 2 - 2 := by
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at h8
  obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_two_iff hp2).2 h8
  refine ⟨(r.val : ℤ), ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val, sq, ← hr]
  ring

lemma not_dvd_eval_of_not_dvd_norm {ℓ ρ x y : ℤ} (hρ : ℓ ∣ ρ ^ 2 - 2)
    (h : ¬ ℓ ∣ x ^ 2 - 2 * y ^ 2) : ¬ ℓ ∣ x + y * ρ := by
  intro h1
  apply h
  have e : x ^ 2 - 2 * y ^ 2 = (x + y * ρ) * (x - y * ρ) + y ^ 2 * (ρ ^ 2 - 2) := by ring
  rw [e]; exact dvd_add (Dvd.dvd.mul_right h1 _) (Dvd.dvd.mul_left hρ _)

lemma eval_mul_not_dvd {ℓ ρ x y z w : ℤ} (hℓ : Prime ℓ) (hρ : ℓ ∣ ρ ^ 2 - 2)
    (h1 : ¬ ℓ ∣ x + y * ρ) (h2 : ¬ ℓ ∣ z + w * ρ) :
    ¬ ℓ ∣ (x * z + 2 * y * w) + (x * w + y * z) * ρ := by
  intro h
  have e : (x + y * ρ) * (z + w * ρ) =
      (x * z + 2 * y * w) + (x * w + y * z) * ρ + y * w * (ρ ^ 2 - 2) := by ring
  have h3 : ℓ ∣ (x + y * ρ) * (z + w * ρ) := by
    rw [e]; exact dvd_add h (Dvd.dvd.mul_left hρ _)
  rcases hℓ.dvd_or_dvd h3 with h4 | h4
  · exact h1 h4
  · exact h2 h4

/-- An element of norm `±n` that does not vanish under `√2 ↦ ρ_p` modulo any prime `p ∣ n`. -/
lemma exists_avoiding_norm (ρ : ℕ → ℤ) : ∀ n : ℕ, n ≠ 0 →
    (∀ p : ℕ, p.Prime → p ∣ n → (p % 8 = 1 ∨ p % 8 = 7) ∧ (p : ℤ) ∣ ρ p ^ 2 - 2) →
    ∃ a b s : ℤ, (s = 1 ∨ s = -1) ∧ a ^ 2 - 2 * b ^ 2 = s * n ∧
      ∀ p : ℕ, p.Prime → p ∣ n → ¬ (p : ℤ) ∣ a + b * ρ p := by
  intro n
  induction n using induction_on_primes with
  | zero => intro h; exact absurd rfl h
  | one =>
    intro _ _
    exact ⟨1, 0, 1, Or.inl rfl, by norm_num, fun p hp h => absurd (Nat.dvd_one.1 h) hp.one_lt.ne'⟩
  | prime_mul p k hp ih =>
    intro hn H
    have hk0 : k ≠ 0 := by rintro rfl; simp at hn
    obtain ⟨a, b, s, hs, hab, hav⟩ := ih hk0 (fun q hq hqk => H q hq (Dvd.dvd.mul_left hqk p))
    obtain ⟨h8, hρp⟩ := H p hp (dvd_mul_right p k)
    obtain ⟨x, y, hxy, -, hx⟩ := exists_oriented_prime hp h8 (R := -ρ p) (by rw [neg_sq]; exact hρp)
    refine ⟨x * a + 2 * y * b, x * b + y * a, -s, ?_, ?_, ?_⟩
    · rcases hs with rfl | rfl <;> norm_num
    · push_cast
      linear_combination (a ^ 2 - 2 * b ^ 2) * hxy - (p : ℤ) * hab
    · intro q hq hqn
      have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
      have hρq := (H q hq hqn).2
      have hx' : ¬ (q : ℤ) ∣ x + y * ρ q := by
        by_cases hqp : q = p
        · subst hqp
          rwa [show x - y * -ρ q = x + y * ρ q by ring] at hx
        · apply not_dvd_eval_of_not_dvd_norm hρq
          rw [hxy]
          intro h
          have : q ∣ p := by
            have := dvd_neg.1 h
            exact_mod_cast this
          exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).1 this)
      have ha' : ¬ (q : ℤ) ∣ a + b * ρ q := by
        by_cases hqk : q ∣ k
        · exact hav q hq hqk
        · apply not_dvd_eval_of_not_dvd_norm hρq
          rw [hab]
          intro h
          apply hqk
          rcases hs with rfl | rfl
          · rw [one_mul] at h; exact_mod_cast h
          · have := dvd_neg.1 (show (q : ℤ) ∣ -(k : ℤ) by rw [← neg_one_mul]; exact h)
            exact_mod_cast this
      exact eval_mul_not_dvd hqZ hρq hx' ha'

/-- A product is primitive when, at every prime of its norm, both factors avoid a common root. -/
lemma isCoprime_mul_of_avoid {x y z w : ℤ}
    (H : ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ (x ^ 2 - 2 * y ^ 2) * (z ^ 2 - 2 * w ^ 2) →
      ∃ ρ : ℤ, (ℓ : ℤ) ∣ ρ ^ 2 - 2 ∧ ¬ (ℓ : ℤ) ∣ x + y * ρ ∧ ¬ (ℓ : ℤ) ∣ z + w * ρ) :
    IsCoprime (x * z + 2 * y * w) (x * w + y * z) := by
  apply isCoprime_of_nat_prime
  intro ℓ hℓ h1 h2
  have hℓZ := Nat.prime_iff_prime_int.mp hℓ
  have hN : (ℓ : ℤ) ∣ (x ^ 2 - 2 * y ^ 2) * (z ^ 2 - 2 * w ^ 2) := by
    have e : (x ^ 2 - 2 * y ^ 2) * (z ^ 2 - 2 * w ^ 2) =
        (x * z + 2 * y * w) ^ 2 - 2 * (x * w + y * z) ^ 2 := by ring
    rw [e]; exact dvd_sub (dvd_pow h1 two_ne_zero) (Dvd.dvd.mul_left (dvd_pow h2 two_ne_zero) _)
  obtain ⟨ρ, hρ, hx, hz⟩ := H ℓ hℓ hN
  exact eval_mul_not_dvd hℓZ hρ hx hz (dvd_add h1 (Dvd.dvd.mul_right h2 _))

lemma avoid_sq {ℓ ρ a b : ℤ} (hℓ : Prime ℓ) (hρ : ℓ ∣ ρ ^ 2 - 2) (h : ¬ ℓ ∣ a + b * ρ) :
    ¬ ℓ ∣ (a ^ 2 + 2 * b ^ 2) + (2 * a * b) * ρ := by
  have := eval_mul_not_dvd hℓ hρ h h
  rwa [show a * a + 2 * b * b + (a * b + b * a) * ρ = (a ^ 2 + 2 * b ^ 2) + (2 * a * b) * ρ by ring]
    at this

/-- `XY` is primitive when `X` is, and at every prime of `Nm Y` both avoid a common root. -/
lemma isCoprime_mul' {x y z w : ℤ} (hxy : IsCoprime x y)
    (H : ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ z ^ 2 - 2 * w ^ 2 →
      ∃ ρ : ℤ, (ℓ : ℤ) ∣ ρ ^ 2 - 2 ∧ ¬ (ℓ : ℤ) ∣ x + y * ρ ∧ ¬ (ℓ : ℤ) ∣ z + w * ρ) :
    IsCoprime (x * z + 2 * y * w) (x * w + y * z) := by
  apply isCoprime_of_nat_prime
  intro ℓ hℓ h1 h2
  have hℓZ := Nat.prime_iff_prime_int.mp hℓ
  by_cases hN : (ℓ : ℤ) ∣ z ^ 2 - 2 * w ^ 2
  · obtain ⟨ρ, hρ, hx, hz⟩ := H ℓ hℓ hN
    exact eval_mul_not_dvd hℓZ hρ hx hz (dvd_add h1 (Dvd.dvd.mul_right h2 _))
  · have e1 : (x * z + 2 * y * w) * z - 2 * (x * w + y * z) * w = x * (z ^ 2 - 2 * w ^ 2) := by ring
    have e2 : (x * w + y * z) * z - (x * z + 2 * y * w) * w = y * (z ^ 2 - 2 * w ^ 2) := by ring
    have hx : (ℓ : ℤ) ∣ x * (z ^ 2 - 2 * w ^ 2) := by
      rw [← e1]
      exact dvd_sub (Dvd.dvd.mul_right h1 _) (Dvd.dvd.mul_right (Dvd.dvd.mul_left h2 _) _)
    have hy : (ℓ : ℤ) ∣ y * (z ^ 2 - 2 * w ^ 2) := by
      rw [← e2]
      exact dvd_sub (Dvd.dvd.mul_right h2 _) (Dvd.dvd.mul_right h1 _)
    exact hℓZ.not_isUnit (hxy.isUnit_of_dvd' ((hℓZ.dvd_or_dvd hx).resolve_right hN)
      ((hℓZ.dvd_or_dvd hy).resolve_right hN))

/-- **Sufficiency of Theorem 6.1, general `r = gcd(m, n)`**: `m = r m₀`, `n = r n₀`, `gcd(m₀, n₀) = 1`,
`r` prime to `f` with prime factors `≡ ±1 mod 8` (condition (4)), `f ∣ m − Rn` (condition (3)). -/
theorem pair_of_split_gcd {σ S R e f g m₀ n₀ r : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : 0 < S)
    (hsq : Squarefree S)
    (h8 : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ S → p % 8 = 1 ∨ p % 8 = 7) (h7 : σ * S % 8 = 7)
    (hR : S ∣ R ^ 2 - 2) (he : Odd e) (hfg : S = g * f) (hf : 0 < f) (hgf : IsCoprime g f)
    (hr : 0 < r) (hr8 : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ r → p % 8 = 1 ∨ p % 8 = 7)
    (hrf : IsCoprime r f) (hm : Odd (r * m₀)) (hmn : IsCoprime m₀ n₀) (hn0 : n₀ ≠ 0)
    (hfm : f ∣ r * m₀ - R * (r * n₀))
    (h5 : σ * S % 5 = 1 ∨ σ * S % 5 = 4 → (5 : ℤ) ∣ (r * m₀) * (r * n₀)) :
    ∃ c₁ d₁ u₁ c₂ d₂ u₂ : ℤ, IsDeparture σ S c₁ d₁ u₁ ∧ IsDeparture σ S c₂ d₂ u₂ ∧
      (c₁, d₁) ≠ (c₂, d₂) ∧ S ∣ c₁ - R * d₁ ∧ c₁ * u₁ ≡ e [ZMOD 4] ∧
      σ * (c₁ * c₂ - 2 * d₁ * d₂) = g * ((r * m₀) ^ 2 + 2 * (r * n₀) ^ 2) ∧
      σ * (d₁ * c₂ - d₂ * c₁) = 2 * g * (r * m₀) * (r * n₀) ∧
      S * u₁ * u₂ = g * |(r * m₀) ^ 2 - 2 * (r * n₀) ^ 2| := by
  have hgS : g ∣ S := hfg ▸ dvd_mul_right g f
  have hSo : Odd S := by
    rcases hσ with rfl | rfl
    · exact Int.odd_iff.2 (by omega)
    · exact Int.odd_iff.2 (by omega)
  have hSodd : IsCoprime S 2 := hSo.isCoprime_two
  have hg0 : g ≠ 0 := by rintro rfl; rw [hfg, zero_mul] at hS; exact lt_irrefl _ hS
  have hm₀ : Odd m₀ := (Int.odd_mul.1 hm).2
  have hro : Odd r := (Int.odd_mul.1 hm).1
  have hfm₀ : f ∣ m₀ - R * n₀ := by
    apply hrf.symm.dvd_of_dvd_mul_left
    rw [show r * (m₀ - R * n₀) = r * m₀ - R * (r * n₀) by ring]; exact hfm
  have hp5 : Prime (5 : ℤ) := Int.prime_ofNat_iff.2 Nat.prime_five
  have h5S : ¬ (5 : ℤ) ∣ S := fun h => by
    have := h8 5 Nat.prime_five (by exact_mod_cast h)
    norm_num at this
  have h5r : ¬ (5 : ℤ) ∣ r := fun h => by
    have := hr8 5 Nat.prime_five (by exact_mod_cast h)
    norm_num at this
  have hmn5 : ¬ ((5 : ℤ) ∣ r * m₀ ∧ (5 : ℤ) ∣ r * n₀) := by
    rintro ⟨h1, h2⟩
    exact hp5.not_isUnit (hmn.isUnit_of_dvd' ((hp5.dvd_or_dvd h1).resolve_left h5r)
      ((hp5.dvd_or_dvd h2).resolve_left h5r))
  -- split `W₀ = m₀ − n₀√2` at the primes of `g`
  obtain ⟨b₁, b₂, u₁, u₂, hm', hn', hB, hU, hB'⟩ :=
    split_W hgS hSodd hR h8 _ m₀ (-n₀) rfl hmn.neg_right
  have hNo : Odd (b₁ ^ 2 - 2 * b₂ ^ 2) := by
    have e1 : m₀ ^ 2 - 2 * (-n₀) ^ 2 = (b₁ ^ 2 - 2 * b₂ ^ 2) * (u₁ ^ 2 - 2 * u₂ ^ 2) := by
      rw [hm', hn']; ring
    have : Odd (m₀ ^ 2 - 2 * (-n₀) ^ 2) := hm₀.pow.sub_even ⟨(-n₀) ^ 2, by ring⟩
    rw [e1] at this
    exact (Int.odd_mul.1 this).1
  have h5N : ¬ (5 : ℤ) ∣ b₁ ^ 2 - 2 * b₂ ^ 2 :=
    fun h => h5S ((hB 5 Nat.prime_five (by exact_mod_cast h)).trans hgS)
  -- roots for the primes of `r`
  obtain ⟨rn, hrn⟩ : ∃ rn : ℕ, r = rn := ⟨r.toNat, (Int.toNat_of_nonneg hr.le).symm⟩
  have hex : ∀ p : ℕ, ∃ ρ : ℤ, p.Prime → p ∣ rn → (p : ℤ) ∣ ρ ^ 2 - 2 ∧
      ((p : ℤ) ∣ S → ρ = R) ∧ (¬ (p : ℤ) ∣ S → ¬ (p : ℤ) ∣ m₀ + (-n₀) * ρ) := by
    intro p
    by_cases hpS : (p : ℤ) ∣ S
    · exact ⟨R, fun _ _ => ⟨hpS.trans hR, fun _ => rfl, fun h => absurd hpS h⟩⟩
    · by_cases hp : p.Prime ∧ p ∣ rn
      · have hpr : (p : ℤ) ∣ r := by rw [hrn]; exact_mod_cast hp.2
        obtain ⟨ρ₀, hρ₀⟩ := exists_root_two hp.1 (hr8 p hp.1 hpr)
        have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.1
        have hp2 : ¬ (p : ℤ) ∣ 2 := fun h2 => by
          have := hpZ.not_isUnit (Odd.isCoprime_two hro |>.isUnit_of_dvd' hpr h2)
          exact this
        have hpρ : ¬ (p : ℤ) ∣ ρ₀ := fun h => hp2 (by
          have := dvd_sub (dvd_pow h two_ne_zero) hρ₀
          rwa [show ρ₀ ^ 2 - (ρ₀ ^ 2 - 2) = 2 by ring] at this)
        by_cases hw : (p : ℤ) ∣ m₀ + (-n₀) * ρ₀
        · refine ⟨-ρ₀, fun _ _ => ⟨by rw [neg_sq]; exact hρ₀, fun h => absurd h hpS, fun _ h' => ?_⟩⟩
          have h2m : (p : ℤ) ∣ 2 * m₀ := by
            have := dvd_add hw h'
            rwa [show m₀ + -n₀ * ρ₀ + (m₀ + -n₀ * -ρ₀) = 2 * m₀ by ring] at this
          have h2n : (p : ℤ) ∣ 2 * (n₀ * ρ₀) := by
            have := dvd_sub h' hw
            rwa [show m₀ + -n₀ * -ρ₀ - (m₀ + -n₀ * ρ₀) = 2 * (n₀ * ρ₀) by ring] at this
          have hpm := (hpZ.dvd_or_dvd h2m).resolve_left hp2
          have hpn := ((hpZ.dvd_or_dvd ((hpZ.dvd_or_dvd h2n).resolve_left hp2)).resolve_right hpρ)
          exact hpZ.not_isUnit (hmn.isUnit_of_dvd' hpm hpn)
        · exact ⟨ρ₀, fun _ _ => ⟨hρ₀, fun h => absurd h hpS, fun _ => hw⟩⟩
      · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hp⟩
  choose ρ hρ using hex
  obtain ⟨a, b, s, hs, hab, hav⟩ := exists_avoiding_norm ρ rn
    (by rintro rfl; rw [hrn] at hr; norm_num at hr)
    (fun p hp hpr => ⟨hr8 p hp (by rw [hrn]; exact_mod_cast hpr), (hρ p hp hpr).1⟩)
  have hNP2 : (a ^ 2 - 2 * b ^ 2) ^ 2 = r ^ 2 := by
    rw [hab, hrn]; rcases hs with rfl | rfl <;> ring
  have hNPabs : |a ^ 2 - 2 * b ^ 2| = r := by
    rw [hab, hrn, abs_mul]; rcases hs with rfl | rfl <;> simp
  have hNPodd : Odd (a ^ 2 - 2 * b ^ 2) := by rw [← odd_abs, hNPabs]; exact hro
  have h5P : ¬ (5 : ℤ) ∣ a ^ 2 - 2 * b ^ 2 := fun h => h5r (by rw [← hNPabs]; exact (dvd_abs _ _).2 h)
  have hNP0 : a ^ 2 - 2 * b ^ 2 ≠ 0 := by
    intro h0; rw [h0] at hNPodd; exact (Int.not_odd_iff_even.2 ⟨0, by norm_num⟩) hNPodd
  -- the bit of `Z`
  have hQo : Odd ((b₁ ^ 2 + 2 * b₂ ^ 2) * |b₁ ^ 2 - 2 * b₂ ^ 2|) := by
    have h1 : Odd (b₁ ^ 2 + 2 * b₂ ^ 2) := by
      have := hNo.add_even (⟨2 * b₂ ^ 2, by ring⟩ : Even (4 * b₂ ^ 2))
      rwa [show b₁ ^ 2 - 2 * b₂ ^ 2 + 4 * b₂ ^ 2 = b₁ ^ 2 + 2 * b₂ ^ 2 by ring] at this
    exact h1.mul (odd_abs.2 hNo)
  have hQ'o : Odd ((a ^ 2 + 2 * b ^ 2) * |a ^ 2 - 2 * b ^ 2|) := by
    have h1 : Odd (a ^ 2 + 2 * b ^ 2) := by
      have := hNPodd.add_even (⟨2 * b ^ 2, by ring⟩ : Even (4 * b ^ 2))
      rwa [show a ^ 2 - 2 * b ^ 2 + 4 * b ^ 2 = a ^ 2 + 2 * b ^ 2 by ring] at this
    exact h1.mul (odd_abs.2 hNPodd)
  obtain ⟨σ', c, d, hσ', hdep, hor, hbit⟩ := label_exists hS hsq h8 hR (he.mul (hQo.mul hQ'o))
  have hσσ : σ' = σ := by
    have := trace_mod_eight hdep
    rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl <;> omega
  subst hσσ
  obtain ⟨v₁, v₂, c', d', t, hv1, ev0, copv, posv0, orv, -, ew0, hto, copw, posw0, hdot0, hcr0,
    hc', hd', hk0, hwg⟩ := pair_BU_alg hσ hdep hor hR hfg hf hgf hm' hn' hm₀ hmn hfm₀ hB hU hB'
  -- avoidance at the primes of `r`
  have hvR : ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ S → ¬ (ℓ : ℤ) ∣ v₁ + v₂ * R := by
    intro ℓ hℓ hℓS h
    have hℓZ := Nat.prime_iff_prime_int.mp hℓ
    have hℓ2 : ¬ (ℓ : ℤ) ∣ 2 := fun h2 => hℓZ.not_isUnit (hSodd.isUnit_of_dvd' hℓS h2)
    have h2v : (ℓ : ℤ) ∣ 2 * v₁ := by
      have := dvd_add h (hℓS.trans orv)
      rwa [show v₁ + v₂ * R + (v₁ - R * v₂) = 2 * v₁ by ring] at this
    have hv1' := (hℓZ.dvd_or_dvd h2v).resolve_left hℓ2
    have hvR' : (ℓ : ℤ) ∣ v₂ * R := by
      have := dvd_sub h hv1'
      rwa [show v₁ + v₂ * R - v₁ = v₂ * R by ring] at this
    have hℓR : ¬ (ℓ : ℤ) ∣ R := fun hR' => hℓ2 (by
      have := dvd_sub (dvd_pow hR' two_ne_zero) (hℓS.trans hR)
      rwa [show R ^ 2 - (R ^ 2 - 2) = 2 by ring] at this)
    exact hℓZ.not_isUnit (copv.isUnit_of_dvd' hv1' ((hℓZ.dvd_or_dvd hvR').resolve_right hℓR))
  have hrn_of : ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ (a ^ 2 + 2 * b ^ 2) ^ 2 - 2 * (2 * a * b) ^ 2 → ℓ ∣ rn := by
    intro ℓ hℓ h
    have hℓZ := Nat.prime_iff_prime_int.mp hℓ
    rw [show (a ^ 2 + 2 * b ^ 2) ^ 2 - 2 * (2 * a * b) ^ 2 = (a ^ 2 - 2 * b ^ 2) ^ 2 by ring, hNP2,
      hrn] at h
    have := hℓZ.dvd_of_dvd_pow h
    exact_mod_cast this
  have hgℓ : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ rn → (ℓ : ℤ) ∣ S → (ℓ : ℤ) ∣ g := by
    intro ℓ hℓ hℓr hℓS
    have hℓZ := Nat.prime_iff_prime_int.mp hℓ
    rw [hfg] at hℓS
    rcases hℓZ.dvd_or_dvd hℓS with h | h
    · exact h
    · exact absurd (hrf.isUnit_of_dvd' (by rw [hrn]; exact_mod_cast hℓr) h) hℓZ.not_isUnit
  have hNv : ∀ ℓ : ℕ, ℓ.Prime → ¬ (ℓ : ℤ) ∣ S → ¬ (ℓ : ℤ) ∣ v₁ ^ 2 - 2 * v₂ ^ 2 := by
    intro ℓ hℓ hℓS h
    have hℓZ := Nat.prime_iff_prime_int.mp hℓ
    rw [ev0] at h
    rcases hℓZ.dvd_or_dvd h with h1 | h1
    · rcases hℓZ.dvd_or_dvd h1 with h2 | h2
      · exact hℓZ.not_isUnit (isUnit_of_dvd_unit h2 (by rcases hσ with rfl | rfl <;> simp))
      · exact hℓS h2
    · exact hℓS ((hB ℓ hℓ (hℓZ.dvd_of_dvd_pow h1)).trans hgS)
  have copv' := isCoprime_mul' (z := a ^ 2 + 2 * b ^ 2) (w := 2 * a * b) copv (by
    intro ℓ hℓ hN
    have hℓZ := Nat.prime_iff_prime_int.mp hℓ
    have hℓr := hrn_of ℓ hℓ hN
    obtain ⟨hρ2, hρS, -⟩ := hρ ℓ hℓ hℓr
    refine ⟨ρ ℓ, hρ2, ?_, avoid_sq hℓZ hρ2 (hav ℓ hℓ hℓr)⟩
    by_cases hℓS : (ℓ : ℤ) ∣ S
    · rw [hρS hℓS]; exact hvR ℓ hℓ hℓS
    · exact not_dvd_eval_of_not_dvd_norm hρ2 (hNv ℓ hℓ hℓS))
  have copw' := isCoprime_mul' (z := a ^ 2 + 2 * b ^ 2) (w := 2 * a * b) copw (by
    intro ℓ hℓ hN
    have hℓZ := Nat.prime_iff_prime_int.mp hℓ
    have hℓr := hrn_of ℓ hℓ hN
    obtain ⟨hρ2, hρS, hρW⟩ := hρ ℓ hℓ hℓr
    refine ⟨ρ ℓ, hρ2, ?_, avoid_sq hℓZ hρ2 (hav ℓ hℓ hℓr)⟩
    by_cases hℓS : (ℓ : ℤ) ∣ S
    · rw [hρS hℓS]; exact hwg ℓ hℓ (hgℓ ℓ hℓ hℓr hℓS)
    · intro h
      have hW := avoid_sq hℓZ hρ2 (hρW hℓS)
      have hv := not_dvd_eval_of_not_dvd_norm hρ2 (hNv ℓ hℓ hℓS)
      apply eval_mul_not_dvd hℓZ hρ2 hW hv
      have e : (m₀ ^ 2 + 2 * (-n₀) ^ 2) * v₁ + 2 * (2 * m₀ * -n₀) * v₂ +
          ((m₀ ^ 2 + 2 * (-n₀) ^ 2) * v₂ + 2 * m₀ * -n₀ * v₁) * ρ ℓ =
          f * (b₁ ^ 2 - 2 * b₂ ^ 2) ^ 2 * (c' + d' * ρ ℓ) := by
        linear_combination -hc' - ρ ℓ * hd'
      rw [e]
      exact Dvd.dvd.mul_left h _)
  -- `vΠ²`, `wΠ²`
  have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hP0 : (a : ℝ) + b * √2 ≠ 0 := by
    intro h0
    have e : ((a ^ 2 - 2 * b ^ 2 : ℤ) : ℝ) = ((a : ℝ) + b * √2) * ((a : ℝ) - b * √2) := by
      push_cast; linear_combination (b : ℝ) ^ 2 * hsq2
    rw [h0, zero_mul] at e
    exact hNP0 (by exact_mod_cast e)
  have hPpos : (0 : ℝ) < ((a : ℝ) + b * √2) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hP0))
  have posv' : 0 < ((v₁ * (a ^ 2 + 2 * b ^ 2) + 2 * v₂ * (2 * a * b) : ℤ) : ℝ) +
      ((v₁ * (2 * a * b) + v₂ * (a ^ 2 + 2 * b ^ 2) : ℤ) : ℝ) * √2 := by
    have e : ((v₁ * (a ^ 2 + 2 * b ^ 2) + 2 * v₂ * (2 * a * b) : ℤ) : ℝ) +
        ((v₁ * (2 * a * b) + v₂ * (a ^ 2 + 2 * b ^ 2) : ℤ) : ℝ) * √2 =
        ((v₁ : ℝ) + v₂ * √2) * ((a : ℝ) + b * √2) ^ 2 := by
      push_cast
      linear_combination (-((v₁ : ℝ) * b ^ 2 + 2 * v₂ * a * b + v₂ * b ^ 2 * √2)) * hsq2
    rw [e]; exact mul_pos posv0 hPpos
  have posw' : 0 < ((c' * (a ^ 2 + 2 * b ^ 2) + 2 * d' * (2 * a * b) : ℤ) : ℝ) +
      ((c' * (2 * a * b) + d' * (a ^ 2 + 2 * b ^ 2) : ℤ) : ℝ) * √2 := by
    have e : ((c' * (a ^ 2 + 2 * b ^ 2) + 2 * d' * (2 * a * b) : ℤ) : ℝ) +
        ((c' * (2 * a * b) + d' * (a ^ 2 + 2 * b ^ 2) : ℤ) : ℝ) * √2 =
        ((c' : ℝ) + d' * √2) * ((a : ℝ) + b * √2) ^ 2 := by
      push_cast
      linear_combination (-((c' : ℝ) * b ^ 2 + 2 * d' * a * b + d' * b ^ 2 * √2)) * hsq2
    rw [e]; exact mul_pos posw0 hPpos
  have bitv' : (v₁ * (a ^ 2 + 2 * b ^ 2) + 2 * v₂ * (2 * a * b)) *
      |(b₁ ^ 2 - 2 * b₂ ^ 2) * (a ^ 2 - 2 * b ^ 2)| ≡ e [ZMOD 4] := by
    have h1 : (v₁ * (a ^ 2 + 2 * b ^ 2) + 2 * v₂ * (2 * a * b)) *
        |(b₁ ^ 2 - 2 * b₂ ^ 2) * (a ^ 2 - 2 * b ^ 2)| ≡
        ((b₁ ^ 2 + 2 * b₂ ^ 2) * |b₁ ^ 2 - 2 * b₂ ^ 2| *
          ((a ^ 2 + 2 * b ^ 2) * |a ^ 2 - 2 * b ^ 2|)) * c [ZMOD 4] := by
      apply Int.modEq_iff_dvd.2
      refine ⟨(b₁ * b₂ * d * (a ^ 2 + 2 * b ^ 2) - a * b * v₂) * |b₁ ^ 2 - 2 * b₂ ^ 2| *
        |a ^ 2 - 2 * b ^ 2|, ?_⟩
      rw [abs_mul, hv1]; ring
    exact h1.trans (bit_helper (hQo.mul hQ'o) hbit)
  obtain ⟨c₁, d₁, c₂, d₂, u₂', h1, h2, h3, h4, h5', h6, h7', h8'⟩ :=
    pair_of_vw (f := f) (m := r * m₀) (n := r * n₀) (Nb := (b₁ ^ 2 - 2 * b₂ ^ 2) * (a ^ 2 - 2 * b ^ 2))
      (t := t * (a ^ 2 - 2 * b ^ 2)) hσ h7 hR (hNo.mul hNPodd)
      (fun h => (hp5.dvd_or_dvd h).elim h5N h5P) h5S
      (by linear_combination ((a ^ 2 + 2 * b ^ 2) ^ 2 - 2 * (2 * a * b) ^ 2) * ev0)
      copv' (by exact_mod_cast posv') (orient_mul orv hR) bitv'
      (by linear_combination ((a ^ 2 + 2 * b ^ 2) ^ 2 - 2 * (2 * a * b) ^ 2) * ew0)
      (hto.mul hNPodd) copw' (by exact_mod_cast posw')
      (by linear_combination (a ^ 2 - 2 * b ^ 2) ^ 2 * hdot0 + g * (m₀ ^ 2 + 2 * n₀ ^ 2) * hNP2)
      (by linear_combination (a ^ 2 - 2 * b ^ 2) ^ 2 * hcr0 + 2 * g * m₀ * n₀ * hNP2)
      (by linear_combination (a ^ 2 - 2 * b ^ 2) ^ 2 * (a ^ 2 + 2 * b ^ 2) * hc' +
        (a ^ 2 - 2 * b ^ 2) ^ 2 * 2 * (2 * a * b) * hd' +
        ((m₀ ^ 2 + 2 * n₀ ^ 2) * (v₁ * (a ^ 2 + 2 * b ^ 2) + 2 * v₂ * (2 * a * b)) +
          2 * (-2 * m₀ * n₀) * (v₁ * (2 * a * b) + v₂ * (a ^ 2 + 2 * b ^ 2))) * hNP2)
      (by linear_combination (a ^ 2 - 2 * b ^ 2) ^ 2 * (2 * a * b) * hc' +
        (a ^ 2 - 2 * b ^ 2) ^ 2 * (a ^ 2 + 2 * b ^ 2) * hd' +
        ((-2 * m₀ * n₀) * (v₁ * (a ^ 2 + 2 * b ^ 2) + 2 * v₂ * (2 * a * b)) +
          (m₀ ^ 2 + 2 * n₀ ^ 2) * (v₁ * (2 * a * b) + v₂ * (a ^ 2 + 2 * b ^ 2))) * hNP2)
      (by
        rw [abs_mul, abs_mul, hNPabs,
          show (r * m₀) ^ 2 - 2 * (r * n₀) ^ 2 = r ^ 2 * (m₀ ^ 2 - 2 * n₀ ^ 2) by ring, abs_mul,
          abs_of_pos (pow_pos hr 2)]
        linear_combination r ^ 2 * hk0)
      hg0 hm hmn5 (mul_ne_zero hr.ne' hn0) h5
  exact ⟨c₁, d₁, _, c₂, d₂, u₂', h1, h2, h3, h4, h5', h6, h7', h8'⟩

/-- **Sufficiency half of Theorem 6.1** (exact criterion), for two labels `(e, R)`, `(e', R')` of a
squarefree trace `S`: `g = gcd(S, R' − R)`, `f = S/g`, `m = r m₀` odd, `n = r n₀ ≠ 0`,
`gcd(m₀, n₀) = 1`, and conditions (2) bits, (3) `f ∣ m − Rn`, (4) `r` prime to `f` with prime factors
`≡ ±1 mod 8`, (5) `5 ∣ mn` if `S ≡ ±1 mod 5`. Then two distinct departures with these labels have
`K₁ = g|mn|`, `σ(cc' − 2dd') = g(m² + 2n²)` and `Suu' = g|m² − 2n²|`. -/
theorem classes_sufficiency {S R R' e e' g f m₀ n₀ r : ℤ} (hS : 0 < S) (hsq : Squarefree S)
    (h8 : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ S → p % 8 = 1 ∨ p % 8 = 7)
    (hR : S ∣ R ^ 2 - 2) (hR' : S ∣ R' ^ 2 - 2) (he : Odd e) (he' : Odd e')
    (hg : g = ((S.gcd (R' - R) : ℕ) : ℤ)) (hfg : S = g * f)
    (hm : Odd (r * m₀)) (hmn : IsCoprime m₀ n₀) (hn0 : n₀ ≠ 0) (hr : 0 < r)
    (h2 : 2 * (r * n₀) ^ 2 < (r * m₀) ^ 2 ↔ e ≡ e' [ZMOD 4])
    (h3 : f ∣ r * m₀ - R * (r * n₀))
    (h4 : IsCoprime r f) (h4' : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ r → p % 8 = 1 ∨ p % 8 = 7)
    (h5 : S % 5 = 1 ∨ S % 5 = 4 → (5 : ℤ) ∣ (r * m₀) * (r * n₀)) :
    ∃ σ c₁ d₁ u₁ c₂ d₂ u₂ : ℤ, (σ = 1 ∨ σ = -1) ∧ IsDeparture σ S c₁ d₁ u₁ ∧
      IsDeparture σ S c₂ d₂ u₂ ∧ (c₁, d₁) ≠ (c₂, d₂) ∧ S ∣ c₁ - R * d₁ ∧ S ∣ c₂ - R' * d₂ ∧
      c₁ * u₁ ≡ e [ZMOD 4] ∧ c₂ * u₂ ≡ e' [ZMOD 4] ∧
      K1 (c₁, d₁, u₁) (c₂, d₂, u₂) = ((g * |(r * m₀) * (r * n₀)| : ℤ) : ℝ) ∧
      σ * (c₁ * c₂ - 2 * d₁ * d₂) = g * ((r * m₀) ^ 2 + 2 * (r * n₀) ^ 2) ∧
      S * u₁ * u₂ = g * |(r * m₀) ^ 2 - 2 * (r * n₀) ^ 2| := by
  have hgS : g ∣ S := hg ▸ Int.gcd_dvd_left _ _
  have hgR : g ∣ R' - R := hg ▸ Int.gcd_dvd_right _ _
  have hg0 : 0 < g := by
    have := Int.gcd_pos_of_ne_zero_left (R' - R) hS.ne'
    rw [hg]; exact_mod_cast this
  have hf0 : 0 < f := by
    rcases lt_trichotomy f 0 with h | h | h
    · have : g * f < 0 := mul_neg_of_pos_of_neg hg0 h
      omega
    · rw [h, mul_zero] at hfg; omega
    · exact h
  have hgf : IsCoprime g f := by
    apply isCoprime_of_nat_prime
    intro ℓ hℓ h1 h2
    have : (ℓ : ℤ) * ℓ ∣ S := hfg ▸ mul_dvd_mul h1 h2
    exact (Nat.prime_iff_prime_int.mp hℓ).not_isUnit (hsq _ this)
  have hfS : f ∣ S := hfg ▸ dvd_mul_left f g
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
        rw [hg]; exact_mod_cast this
      exact hpZ.not_isUnit (hgf.isUnit_of_dvd' hpg hpf)
    · exact h
  obtain ⟨σ, c0, d0, hσ, hdep0, -, -⟩ := label_exists hS hsq h8 hR he
  have h7 := trace_mod_eight hdep0
  have hSodd : Odd S := by
    rcases hσ with rfl | rfl
    · exact Int.odd_iff.2 (by omega)
    · exact Int.odd_iff.2 (by omega)
  have h5' : σ * S % 5 = 1 ∨ σ * S % 5 = 4 → (5 : ℤ) ∣ (r * m₀) * (r * n₀) := by
    intro h; apply h5
    rcases hσ with rfl | rfl <;> omega
  obtain ⟨c₁, d₁, u₁, c₂, d₂, u₂, dep1, dep2, hne, or1, bit1, hdot, hcr, hk⟩ :=
    pair_of_split_gcd hσ hS hsq h8 h7 hR he hfg hf0 hgf hr h4' h4 hm hmn hn0 h3 h5'
  have hm₀ : Odd m₀ := (Int.odd_mul.1 hm).2
  have hdot' : σ * (c₁ * c₂ - 2 * d₁ * d₂) = (g * r ^ 2) * (m₀ ^ 2 + 2 * n₀ ^ 2) := by
    rw [hdot]; ring
  have hcr' : σ * (d₁ * c₂ - d₂ * c₁) = 2 * (g * r ^ 2) * m₀ * n₀ := by rw [hcr]; ring
  refine ⟨σ, c₁, d₁, u₁, c₂, d₂, u₂, hσ, dep1, dep2, hne, or1, ?_, bit1, ?_, K1_pair hσ hg0 hcr,
    hdot, hk⟩
  · obtain ⟨N, hN⟩ : ∃ N : ℕ, S = N := ⟨S.toNat, (Int.toNat_of_nonneg hS.le).symm⟩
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
    have loc := pair_local hσ dep1 dep2 hpZ hp2 hpS (hpS.trans hR) (hpS.trans or1) hm₀ hmn
      hdot' hcr'
    by_cases hpg : (p : ℤ) ∣ g
    · rcases hpZ.dvd_or_dvd hprod with h | h
      · have e1 : c₂ - R' * d₂ = (c₂ - R * d₂) - (R' - R) * d₂ := by ring
        rw [e1]; exact dvd_sub h (Dvd.dvd.mul_right (hpg.trans hgR) _)
      · exact absurd (Dvd.dvd.mul_right hpg _) (loc.2 h).1
    · have hpf : (p : ℤ) ∣ f := by
        rw [hfg] at hpS
        rcases hpZ.dvd_or_dvd hpS with h | h
        · exact absurd h hpg
        · exact h
      rcases hpZ.dvd_or_dvd hprod with h | h
      · exfalso
        rcases hpZ.dvd_or_dvd (loc.1 h) with h' | h'
        · exact hpg h'
        · exact hpZ.not_isUnit (h4.isUnit_of_dvd' (hpZ.dvd_of_dvd_pow h') hpf)
      · have e1 : c₂ - R' * d₂ = (c₂ + R * d₂) - (R' + R) * d₂ := by ring
        rw [e1]; exact dvd_sub h (Dvd.dvd.mul_right (hpf.trans hfR) _)
  · have hc2 := pair_mod_four hσ dep1 dep2 hm hdot hk
    by_cases hee : e ≡ e' [ZMOD 4]
    · have h' : c₁ * u₁ ≡ c₂ * u₂ [ZMOD 4] := hc2.1 (h2.2 hee)
      exact (h'.symm.trans bit1).trans hee
    · have hn : ¬ c₁ * u₁ ≡ c₂ * u₂ [ZMOD 4] := fun h => hee (h2.1 (hc2.2 h))
      exact bits_of (odd_u dep2) he he' (fun h => hn (bit1.trans h.symm)) hee

end ConicFarey
