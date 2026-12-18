import ConicFarey.KminInfinite

/-!
# Brick Q36: §6, sufficiency of Theorem 6.1 for a fixed departure, and `K_min(X, Y) ≤ 5S`

`pair_of_mn`: let `Z = c + d√2` be a departure of depth `1` with root `R` (`S ∣ c − Rd`), `S = g f`,
and `m, n` with `m` odd, `gcd(m, n) = 1`, `n ≠ 0`, `f ∣ m − Rn`, `gcd(m − Rn, g) = 1`, and `5 ∣ mn` when
`σS` is a square modulo `5`. Then `Z' = Z (m − n√2)² / f` is integral and primitive, and after a common
even power of `P = 3 + 2√2` both are departures with `σZZ̄' = g (m + n√2)²`; the labels of `Z'` and the
value `K₁ = g|mn|` then follow from `pair_local`, `pair_mod_four` and `K1_pair`.
-/

namespace ConicFarey

lemma stepP_dot : ∀ (k : ℕ) (v w : ℤ × ℤ),
    (stepP^[k] v).1 * (stepP^[k] w).1 - 2 * (stepP^[k] v).2 * (stepP^[k] w).2 =
      v.1 * w.1 - 2 * v.2 * w.2 := by
  intro k
  induction k with
  | zero => intro v w; rfl
  | succ k ih =>
    intro v w
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih v w]
    simp only [stepP]
    ring

lemma zmod5_pair : ∀ v : ZMod 5 × ZMod 5, ∀ m n : ZMod 5,
    v.1 ^ 2 - 2 * v.2 ^ 2 ≠ 0 → ¬ (m = 0 ∧ n = 0) →
    ((v.1 ^ 2 - 2 * v.2 ^ 2 = 1 ∨ v.1 ^ 2 - 2 * v.2 ^ 2 = 4) → m * n = 0) →
    (adm5 v ∧ adm5 (mul5 (m ^ 2 + 2 * n ^ 2) (-2 * m * n) v)) ∨
      (adm5 (step5^[2] v) ∧ adm5 (mul5 (m ^ 2 + 2 * n ^ 2) (-2 * m * n) (step5^[2] v))) ∨
      (adm5 (step5^[4] v) ∧ adm5 (mul5 (m ^ 2 + 2 * n ^ 2) (-2 * m * n) (step5^[4] v))) := by
  decide

lemma zmod5_norm_zero : ∀ x y : ZMod 5, x ^ 2 - 2 * y ^ 2 = 0 → x = 0 := by decide

lemma isCoprime_of_nat_prime {x y : ℤ}
    (H : ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ x → (ℓ : ℤ) ∣ y → False) : IsCoprime x y := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  exact Nat.coprime_of_dvd fun k hk h1 h2 =>
    H k hk (Int.ofNat_dvd_left.2 h1) (Int.ofNat_dvd_left.2 h2)

/-- `Z' = Z (m − n√2)² / f` is integral, primitive, of norm `σ S t²` (`f t = m² − 2n²`), positive,
with `ZZ̄' = σ g (m + n√2)²`. -/
lemma pair_mn_alg {σ S R c d f g m n : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hdep : IsDeparture σ S c d 1) (hor : S ∣ c - R * d)
    (hR : S ∣ R ^ 2 - 2) (hfg : S = g * f) (hf : 0 < f)
    (hm : Odd m) (hmn : IsCoprime m n) (hfm : f ∣ m - R * n)
    (hg : IsCoprime (m - R * n) g) :
    ∃ c' d' t : ℤ, f * c' = (m ^ 2 + 2 * n ^ 2) * c + 2 * (-2 * m * n) * d ∧
      f * d' = (-2 * m * n) * c + (m ^ 2 + 2 * n ^ 2) * d ∧ m ^ 2 - 2 * n ^ 2 = f * t ∧ Odd t ∧
      c' ^ 2 - 2 * d' ^ 2 = σ * S * t ^ 2 ∧ IsCoprime c' d' ∧ 0 < (c' : ℝ) + d' * √2 ∧
      d * c' - d' * c = 2 * σ * g * m * n ∧ c * c' - 2 * d * d' = σ * g * (m ^ 2 + 2 * n ^ 2) := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hfS : f ∣ S := hfg ▸ dvd_mul_left f g
  have hgS : g ∣ S := hfg ▸ dvd_mul_right g f
  have hx := hfS.trans hor
  have hz := hfS.trans hR
  have hA : f ∣ (m ^ 2 + 2 * n ^ 2) * c + 2 * (-2 * m * n) * d := by
    have e : (m ^ 2 + 2 * n ^ 2) * c + 2 * (-2 * m * n) * d = (c - R * d) * (m ^ 2 + 2 * n ^ 2) +
        (m - R * n) * (R * d * (m + R * n) - 4 * n * d) + (R ^ 2 - 2) * (R * d * n ^ 2) := by ring
    rw [e]
    exact dvd_add (dvd_add (Dvd.dvd.mul_right hx _) (Dvd.dvd.mul_right hfm _))
      (Dvd.dvd.mul_right hz _)
  have hB : f ∣ (-2 * m * n) * c + (m ^ 2 + 2 * n ^ 2) * d := by
    have e : (-2 * m * n) * c + (m ^ 2 + 2 * n ^ 2) * d = (c - R * d) * (-2 * m * n) +
        (m - R * n) * (d * (m - R * n)) - (R ^ 2 - 2) * (d * n ^ 2) := by ring
    rw [e]
    exact dvd_sub (dvd_add (Dvd.dvd.mul_right hx _) (Dvd.dvd.mul_right hfm _))
      (Dvd.dvd.mul_right hz _)
  have hT : f ∣ m ^ 2 - 2 * n ^ 2 := by
    have e : m ^ 2 - 2 * n ^ 2 = (m - R * n) * (m + R * n) + n ^ 2 * (R ^ 2 - 2) := by ring
    rw [e]
    exact dvd_add (Dvd.dvd.mul_right hfm _) (Dvd.dvd.mul_left hz _)
  obtain ⟨c', hc'⟩ := hA
  obtain ⟨d', hd'⟩ := hB
  obtain ⟨t, ht⟩ := hT
  have hf0 : f ≠ 0 := hf.ne'
  have hodd_t : Odd t := by
    have : Odd (m ^ 2 - 2 * n ^ 2) := (hm.pow).sub_even ⟨n ^ 2, by ring⟩
    rw [ht] at this
    exact (Int.odd_mul.1 this).2
  refine ⟨c', d', t, hc'.symm, hd'.symm, ht, hodd_t, ?_, ?_, ?_, ?_, ?_⟩
  · -- norm
    apply mul_left_cancel₀ (pow_ne_zero 2 hf0)
    have e1 : f ^ 2 * (c' ^ 2 - 2 * d' ^ 2) = (f * c') ^ 2 - 2 * (f * d') ^ 2 := by ring
    rw [e1, ← hc', ← hd']
    have e2 : ((m ^ 2 + 2 * n ^ 2) * c + 2 * (-2 * m * n) * d) ^ 2 -
        2 * ((-2 * m * n) * c + (m ^ 2 + 2 * n ^ 2) * d) ^ 2 =
        (m ^ 2 - 2 * n ^ 2) ^ 2 * (c ^ 2 - 2 * d ^ 2) := by ring
    rw [e2, hdep.trace, ht]
    ring
  · -- primitivity
    apply isCoprime_of_nat_prime
    intro ℓ hℓ h1 h2
    have hℓZ : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
    -- `ℓ ∣ g`
    have hdot : c * c' - 2 * d * d' = σ * g * (m ^ 2 + 2 * n ^ 2) := by
      apply mul_left_cancel₀ hf0
      have e : f * (c * c' - 2 * d * d') = c * (f * c') - 2 * d * (f * d') := by ring
      rw [e, ← hc', ← hd']
      have e2 : c * ((m ^ 2 + 2 * n ^ 2) * c + 2 * (-2 * m * n) * d) -
          2 * d * ((-2 * m * n) * c + (m ^ 2 + 2 * n ^ 2) * d) =
          (m ^ 2 + 2 * n ^ 2) * (c ^ 2 - 2 * d ^ 2) := by ring
      rw [e2, hdep.trace, hfg]
      ring
    have hcr : d * c' - d' * c = 2 * σ * g * m * n := by
      apply mul_left_cancel₀ hf0
      have e : f * (d * c' - d' * c) = d * (f * c') - c * (f * d') := by ring
      rw [e, ← hc', ← hd']
      have e2 : d * ((m ^ 2 + 2 * n ^ 2) * c + 2 * (-2 * m * n) * d) -
          c * ((-2 * m * n) * c + (m ^ 2 + 2 * n ^ 2) * d) = 2 * m * n * (c ^ 2 - 2 * d ^ 2) := by
        ring
      rw [e2, hdep.trace, hfg]
      ring
    have hℓg : (ℓ : ℤ) ∣ g := by
      obtain ⟨α, β, hab⟩ := isCoprime_sum_prod hm hmn
      have hP : (ℓ : ℤ) ∣ c * c' - 2 * d * d' :=
        dvd_sub (Dvd.dvd.mul_left h1 _) (Dvd.dvd.mul_left h2 _)
      have hQ : (ℓ : ℤ) ∣ d * c' - d' * c :=
        dvd_sub (Dvd.dvd.mul_left h1 _) (Dvd.dvd.mul_right h2 _)
      have e : g = σ * α * (c * c' - 2 * d * d') + σ * β * (d * c' - d' * c) := by
        rw [hdot, hcr]
        linear_combination (-g) * hab - g * (α * (m ^ 2 + 2 * n ^ 2) + β * (2 * m * n)) * hσ2
      rw [e]
      exact dvd_add (Dvd.dvd.mul_left hP _) (Dvd.dvd.mul_left hQ _)
    have hℓS : (ℓ : ℤ) ∣ S := hℓg.trans hgS
    have hSodd : IsCoprime S 2 := by
      have h7 := trace_mod_eight hdep
      have : Odd S := by
        rcases hσ with rfl | rfl
        · exact Int.odd_iff.2 (by omega)
        · exact Int.odd_iff.2 (by omega)
      exact this.isCoprime_two
    have hkey : (ℓ : ℤ) ∣ 2 * R * d * (m - R * n) ^ 2 := by
      have hA' : (ℓ : ℤ) ∣ f * c' := Dvd.dvd.mul_left h1 _
      have hB' : (ℓ : ℤ) ∣ f * d' := Dvd.dvd.mul_left h2 _
      rw [← hc'] at hA'
      rw [← hd'] at hB'
      have e : 2 * R * d * (m - R * n) ^ 2 =
          ((m ^ 2 + 2 * n ^ 2) * c + 2 * (-2 * m * n) * d) +
          ((-2 * m * n) * c + (m ^ 2 + 2 * n ^ 2) * d) * R -
          (c - R * d) * (m - R * n) ^ 2 +
          (R ^ 2 - 2) * (c * n ^ 2 - 2 * d * m * n + d * n ^ 2 * R) := by ring
      rw [e]
      exact dvd_add (dvd_sub (dvd_add hA' (Dvd.dvd.mul_right hB' _))
        (Dvd.dvd.mul_right (hℓS.trans hor) _)) (Dvd.dvd.mul_right (hℓS.trans hR) _)
    have hnu : ¬ IsUnit (ℓ : ℤ) := hℓZ.not_isUnit
    rcases hℓZ.dvd_or_dvd hkey with h3 | h3
    · rcases hℓZ.dvd_or_dvd h3 with h4 | h4
      · rcases hℓZ.dvd_or_dvd h4 with h5 | h5
        · exact hnu (hSodd.isUnit_of_dvd' hℓS h5)
        · -- `ℓ ∣ R` gives `ℓ ∣ 2`
          have : (ℓ : ℤ) ∣ 2 := by
            have := dvd_sub (dvd_pow h5 two_ne_zero) (hℓS.trans hR)
            rwa [show R ^ 2 - (R ^ 2 - 2) = 2 by ring] at this
          exact hnu (hSodd.isUnit_of_dvd' hℓS this)
      · -- `ℓ ∣ d` gives `ℓ ∣ c`
        have hc2 : (ℓ : ℤ) ∣ c ^ 2 := by
          have : c ^ 2 = 2 * d ^ 2 + σ * S * 1 ^ 2 := by linear_combination hdep.trace
          rw [this]
          exact dvd_add (Dvd.dvd.mul_left (dvd_pow h4 two_ne_zero) _)
            (Dvd.dvd.mul_right (Dvd.dvd.mul_left hℓS _) _)
        exact hnu (hdep.cop.isUnit_of_dvd' (hℓZ.dvd_of_dvd_pow hc2) h4)
    · exact hnu (hg.isUnit_of_dvd' (hℓZ.dvd_of_dvd_pow h3) hℓg)
  · -- positivity
    have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hfR : (0 : ℝ) < f := by exact_mod_cast hf
    have hne : (m : ℝ) - n * √2 ≠ 0 := by
      intro h0
      have e : ((m ^ 2 - 2 * n ^ 2 : ℤ) : ℝ) = ((m : ℝ) - n * √2) * ((m : ℝ) + n * √2) := by
        push_cast; linear_combination (n : ℝ) ^ 2 * hsq2
      rw [h0, zero_mul] at e
      have e' : m ^ 2 - 2 * n ^ 2 = 0 := by exact_mod_cast e
      have : Odd (m ^ 2 - 2 * n ^ 2) := (hm.pow).sub_even ⟨n ^ 2, by ring⟩
      rw [e'] at this
      exact (Int.not_odd_iff_even.2 ⟨0, by norm_num⟩) this
    have hW : (0 : ℝ) < ((m : ℝ) - n * √2) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))
    have hZ : (0 : ℝ) < (c : ℝ) + d * √2 := by
      have := hdep.pos_d; have := hdep.pos_d.trans hdep.lt_c; positivity
    have e : (f : ℝ) * ((c' : ℝ) + d' * √2) = ((m : ℝ) - n * √2) ^ 2 * ((c : ℝ) + d * √2) := by
      rw [show (f : ℝ) * ((c' : ℝ) + d' * √2) = ((f * c' : ℤ) : ℝ) + ((f * d' : ℤ) : ℝ) * √2 by
        push_cast; ring, ← hc', ← hd']
      push_cast
      linear_combination (-((n : ℝ) ^ 2 * c + (n : ℝ) ^ 2 * d * √2 - 2 * m * n * d)) * hsq2
    have hprod := mul_pos hW hZ
    rw [← e] at hprod
    by_contra hx
    have : (f : ℝ) * ((c' : ℝ) + d' * √2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hfR.le (not_lt.1 hx)
    linarith
  · apply mul_left_cancel₀ hf0
    have e : f * (d * c' - d' * c) = d * (f * c') - c * (f * d') := by ring
    rw [e, ← hc', ← hd']
    have e2 : d * ((m ^ 2 + 2 * n ^ 2) * c + 2 * (-2 * m * n) * d) -
        c * ((-2 * m * n) * c + (m ^ 2 + 2 * n ^ 2) * d) = 2 * m * n * (c ^ 2 - 2 * d ^ 2) := by
      ring
    rw [e2, hdep.trace, hfg]
    ring
  · apply mul_left_cancel₀ hf0
    have e : f * (c * c' - 2 * d * d') = c * (f * c') - 2 * d * (f * d') := by ring
    rw [e, ← hc', ← hd']
    have e2 : c * ((m ^ 2 + 2 * n ^ 2) * c + 2 * (-2 * m * n) * d) -
        2 * d * ((-2 * m * n) * c + (m ^ 2 + 2 * n ^ 2) * d) =
        (m ^ 2 + 2 * n ^ 2) * (c ^ 2 - 2 * d ^ 2) := by ring
    rw [e2, hdep.trace, hfg]
    ring

lemma mod5_of_cast {Q : ℤ} (h : (Q : ZMod 5) = 1 ∨ (Q : ZMod 5) = 4) : Q % 5 = 1 ∨ Q % 5 = 4 := by
  have h0 := Int.emod_nonneg Q (by norm_num : (5 : ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos Q (by norm_num : (0 : ℤ) < 5)
  rw [← ZMod.intCast_mod Q 5] at h
  generalize Q % 5 = r at *
  interval_cases r <;> revert h <;> decide

lemma stepP_ge : ∀ (j : ℕ) (v : ℤ × ℤ), 0 < v.1 → 0 < v.2 → v.1 + j ≤ (stepP^[j] v).1 := by
  intro j
  induction j with
  | zero => intro v _ _; simp
  | succ j ih =>
    intro v h1 h2
    have := ih v h1 h2
    obtain ⟨p1, p2⟩ := stepP_pos j v h1 h2
    rw [Function.iterate_succ_apply']
    simp only [stepP]
    push_cast
    linarith

/-- **Sufficiency of Theorem 6.1 for a fixed departure `Z`**: the pair `P^j Z`, `P^j Z(m − n√2)²/f`,
with `j` as large as we like (infinitely many pairs, of unbounded heights). -/
lemma pair_of_mn_unbounded {σ S R e c d f g m n : ℤ} (N : ℕ) (hσ : σ = 1 ∨ σ = -1) (hS : 0 < S)
    (hdep : IsDeparture σ S c d 1) (hor : S ∣ c - R * d) (hbit : c ≡ e [ZMOD 4])
    (hR : S ∣ R ^ 2 - 2) (hfg : S = g * f) (hf : 0 < f)
    (hm : Odd m) (hmn : IsCoprime m n) (hn0 : n ≠ 0) (hfm : f ∣ m - R * n)
    (hg : IsCoprime (m - R * n) g) (h5 : σ * S % 5 = 1 ∨ σ * S % 5 = 4 → (5 : ℤ) ∣ m * n) :
    ∃ c₁ d₁ c₂ d₂ u₂ : ℤ, IsDeparture σ S c₁ d₁ 1 ∧ IsDeparture σ S c₂ d₂ u₂ ∧
      (c₁, d₁) ≠ (c₂, d₂) ∧ S ∣ c₁ - R * d₁ ∧ c₁ ≡ e [ZMOD 4] ∧
      σ * (c₁ * c₂ - 2 * d₁ * d₂) = g * (m ^ 2 + 2 * n ^ 2) ∧
      σ * (d₁ * c₂ - d₂ * c₁) = 2 * g * m * n ∧ S * 1 * u₂ = g * |m ^ 2 - 2 * n ^ 2| ∧
      (N : ℤ) < c₁ := by
  obtain ⟨c', d', t, hc', hd', ht, hto, ew0, copw, posw0, hcr0, hdot0⟩ :=
    pair_mn_alg hσ hdep hor hR hfg hf hm hmn hfm hg
  have hc0 := hdep.pos_d.trans hdep.lt_c
  have h7 := trace_mod_eight hdep
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hg0 : g ≠ 0 := by rintro rfl; rw [hfg, zero_mul] at hS; exact lt_irrefl _ hS
  have hm0 : m ≠ 0 := by rintro rfl; exact (Int.not_odd_iff_even.2 ⟨0, by norm_num⟩) hm
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  set a : ℤ := m ^ 2 + 2 * n ^ 2 with ha
  set b : ℤ := -2 * m * n with hb
  set v : ℤ × ℤ := (c, d) with hv
  set w : ℤ × ℤ := (c', d') with hw
  have ev : v.1 ^ 2 - 2 * v.2 ^ 2 = σ * S := by simp only [hv]; rw [hdep.trace]; ring
  have ew : w.1 ^ 2 - 2 * w.2 ^ 2 = σ * S * t ^ 2 := ew0
  have posw : 0 < (w.1 : ℝ) + w.2 * √2 := posw0
  have hfw : mulW f 0 w = mulW a b v := by
    simp only [mulW, hw, hv, Prod.mk.injEq]
    constructor
    · linear_combination hc'
    · linear_combination hd'
  have ht8 : t ^ 2 % 8 = 1 := by
    obtain ⟨k, rfl⟩ := hto
    obtain ⟨j, hj⟩ := Int.even_mul_succ_self k
    have : (2 * k + 1) ^ 2 = 8 * j + 1 := by linear_combination 4 * hj
    omega
  have hS8 : σ * S * t ^ 2 % 8 = 7 := by rw [Int.mul_emod, h7, ht8]; norm_num
  have ht0 : t ≠ 0 := by rintro rfl; exact (Int.not_odd_iff_even.2 ⟨0, by norm_num⟩) hto
  have hc5 : ¬ (5 : ℤ) ∣ c := fun h => hdep.five (Dvd.dvd.mul_right (Dvd.dvd.mul_right h _) _)
  have hN5 : ((c : ZMod 5)) ^ 2 - 2 * ((d : ZMod 5)) ^ 2 = ((σ * S : ℤ) : ZMod 5) := by
    have : ((c ^ 2 - 2 * d ^ 2 : ℤ) : ZMod 5) = ((σ * S : ℤ) : ZMod 5) := by rw [hdep.trace]; ring
    push_cast at this ⊢
    exact this
  have hN5' : ((c : ZMod 5)) ^ 2 - 2 * ((d : ZMod 5)) ^ 2 ≠ 0 := fun h0 =>
    hc5 (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd c 5).1 (zmod5_norm_zero _ _ h0))
  obtain ⟨k, hk1, hk2⟩ := exists_iter_pos posw
  have key : ∀ j : ℕ, k + 1 ≤ j → N ≤ j → Even j →
      adm5 (step5^[j] ((c : ZMod 5), (d : ZMod 5))) →
      adm5 (mul5 (a : ZMod 5) (b : ZMod 5) (step5^[j] ((c : ZMod 5), (d : ZMod 5)))) →
      ∃ c₁ d₁ c₂ d₂ u₂ : ℤ, IsDeparture σ S c₁ d₁ 1 ∧ IsDeparture σ S c₂ d₂ u₂ ∧
        (c₁, d₁) ≠ (c₂, d₂) ∧ S ∣ c₁ - R * d₁ ∧ c₁ ≡ e [ZMOD 4] ∧
        σ * (c₁ * c₂ - 2 * d₁ * d₂) = g * (m ^ 2 + 2 * n ^ 2) ∧
        σ * (d₁ * c₂ - d₂ * c₁) = 2 * g * m * n ∧ S * 1 * u₂ = g * |m ^ 2 - 2 * n ^ 2| ∧
        (N : ℤ) < c₁ := by
    intro j hj hjN hje hadm1 hadm2
    obtain ⟨ev', ov'⟩ := stepP_props hR j v ev hor
    obtain ⟨ew', -⟩ := stepP_props (m := 1) (R := R) (one_dvd _) j w ew (one_dvd _)
    obtain ⟨pv1, pv2⟩ := stepP_pos j v hc0 hdep.pos_d
    have hjk : j = (j - (k + 1)) + 1 + k := by omega
    have posw' : 0 < (stepP^[j] w).1 ∧ 0 < (stepP^[j] w).2 ∧ (stepP^[j] w).2 < (stepP^[j] w).1 := by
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
    have ltv : (stepP^[j] v).2 < (stepP^[j] v).1 := by
      obtain ⟨m', hm'⟩ : ∃ m', j = m' + 1 := ⟨j - 1, by omega⟩
      rw [hm', Function.iterate_succ_apply']
      have := stepP_pos m' v hc0 hdep.pos_d
      simp only [stepP]
      omega
    obtain ⟨hvo1, hvo2⟩ := odd_odd_of_norm ev' h7
    obtain ⟨hwo1, hwo2⟩ := odd_odd_of_norm ew' hS8
    have five_of : ∀ x y : ℤ, adm5 ((x : ZMod 5), (y : ZMod 5)) →
        ¬ (5 : ℤ) ∣ x * (x - y) * (x + y) :=
      fun x y hxy hd => hxy (by
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd (x * (x - y) * (x + y)) 5).2 (by exact_mod_cast hd)
        push_cast at this
        exact this)
    have hm5v : ((stepP^[j] v).1 : ZMod 5) = (step5^[j] ((c : ZMod 5), (d : ZMod 5))).1 ∧
        ((stepP^[j] v).2 : ZMod 5) = (step5^[j] ((c : ZMod 5), (d : ZMod 5))).2 := by
      have := stepP_mod5 j v
      simp only [hv] at this ⊢
      rw [← this]; exact ⟨rfl, rfl⟩
    have hXY : mulW a b (stepP^[j] v) = (f * (stepP^[j] w).1, f * (stepP^[j] w).2) := by
      rw [← stepP_mulW, ← hfw, stepP_mulW]
      simp only [mulW]
      ext <;> ring
    have hm5w : (((mulW a b (stepP^[j] v)).1 : ZMod 5), ((mulW a b (stepP^[j] v)).2 : ZMod 5)) =
        mul5 (a : ZMod 5) (b : ZMod 5) (step5^[j] ((c : ZMod 5), (d : ZMod 5))) := by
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
      have e : f * (stepP^[j] w).1 * (f * (stepP^[j] w).1 - f * (stepP^[j] w).2) *
          (f * (stepP^[j] w).1 + f * (stepP^[j] w).2) = f ^ 3 * ((stepP^[j] w).1 *
          ((stepP^[j] w).1 - (stepP^[j] w).2) * ((stepP^[j] w).1 + (stepP^[j] w).2)) := by ring
      rw [e]
      exact Dvd.dvd.mul_left hdiv _
    have depv : IsDeparture σ S (stepP^[j] v).1 (stepP^[j] v).2 1 :=
      ⟨hvo1, hvo2, pv2, ltv, stepP_coprime j v hdep.cop, fv, one_pos, by rw [ev']; ring⟩
    have depw : IsDeparture σ S (stepP^[j] w).1 (stepP^[j] w).2 |t| :=
      ⟨hwo1, hwo2, posw'.2.1, posw'.2.2, stepP_coprime j w copw, fw, abs_pos.2 ht0,
        by rw [ew', sq_abs]⟩
    have hcr := stepP_cross j v w
    have hdt := stepP_dot j v w
    simp only [hv, hw] at hcr hdt
    rw [hcr0] at hcr
    rw [hdot0] at hdt
    refine ⟨_, _, _, _, _, depv, depw, ?_, ov', ?_, ?_, ?_, ?_, ?_⟩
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
    · apply (ZMod.intCast_eq_intCast_iff _ _ 4).1
      rw [stepP_mod4, hje.neg_one_pow, one_mul]
      exact (ZMod.intCast_eq_intCast_iff _ _ 4).2 hbit
    · rw [hdt]; linear_combination g * (m ^ 2 + 2 * n ^ 2) * hσ2
    · rw [hcr]; linear_combination 2 * g * m * n * hσ2
    · rw [hfg, ht, abs_mul, abs_of_pos hf]; ring
    · have := stepP_ge j v hc0 hdep.pos_d
      have hjN' : (N : ℤ) ≤ j := by exact_mod_cast hjN
      simp only [hv] at this
      linarith
  -- choose `j` among three consecutive even values
  set j₀ := 2 * (k + 1) + 2 * N with hj₀
  have hev0 : Even j₀ := ⟨k + 1 + N, by omega⟩
  have hn5 : ((step5^[j₀] ((c : ZMod 5), (d : ZMod 5))).1) ^ 2 -
      2 * ((step5^[j₀] ((c : ZMod 5), (d : ZMod 5))).2) ^ 2 =
      (c : ZMod 5) ^ 2 - 2 * (d : ZMod 5) ^ 2 := by
    rw [← stepP_mod5 j₀ v]
    have := (stepP_props hR j₀ v ev hor).1
    have h1 : (((stepP^[j₀] v).1 ^ 2 - 2 * (stepP^[j₀] v).2 ^ 2 : ℤ) : ZMod 5) =
        ((c ^ 2 - 2 * d ^ 2 : ℤ) : ZMod 5) := by
      rw [this, ← ev]
    push_cast at h1
    exact h1
  have hab5 : ((a : ℤ) : ZMod 5) = (m : ZMod 5) ^ 2 + 2 * (n : ZMod 5) ^ 2 ∧
      ((b : ℤ) : ZMod 5) = -2 * (m : ZMod 5) * (n : ZMod 5) := by
    simp only [ha, hb]; push_cast; exact ⟨rfl, rfl⟩
  have hvj := zmod5_pair (step5^[j₀] ((c : ZMod 5), (d : ZMod 5))) (m : ZMod 5) (n : ZMod 5)
    (by rw [hn5]; exact hN5')
    (by
      rintro ⟨h1, h2⟩
      have d1 : (5 : ℤ) ∣ m := by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd m 5).1 h1
      have d2 : (5 : ℤ) ∣ n := by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd n 5).1 h2
      exact Int.prime_ofNat_iff.2 Nat.prime_five |>.not_isUnit (hmn.isUnit_of_dvd' d1 d2))
    (by
      intro hsq
      rw [hn5, hN5] at hsq
      have := h5 (mod5_of_cast hsq)
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (m * n) 5).2 (by exact_mod_cast this)
      push_cast at this
      exact this)
  rw [← hab5.1, ← hab5.2] at hvj
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at hvj
  rcases hvj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key j₀ (by omega) (by omega) hev0 h1 h2
  · exact key (2 + j₀) (by omega) (by omega) (by rw [hj₀]; exact ⟨k + 2 + N, by omega⟩) h1 h2
  · exact key (4 + j₀) (by omega) (by omega) (by rw [hj₀]; exact ⟨k + 3 + N, by omega⟩) h1 h2

/-- **Sufficiency of Theorem 6.1 for a fixed departure `Z`**: the pair `P^j Z`, `P^j Z(m − n√2)²/f`. -/
lemma pair_of_mn {σ S R e c d f g m n : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : 0 < S)
    (hdep : IsDeparture σ S c d 1) (hor : S ∣ c - R * d) (hbit : c ≡ e [ZMOD 4])
    (hR : S ∣ R ^ 2 - 2) (hfg : S = g * f) (hf : 0 < f)
    (hm : Odd m) (hmn : IsCoprime m n) (hn0 : n ≠ 0) (hfm : f ∣ m - R * n)
    (hg : IsCoprime (m - R * n) g) (h5 : σ * S % 5 = 1 ∨ σ * S % 5 = 4 → (5 : ℤ) ∣ m * n) :
    ∃ c₁ d₁ c₂ d₂ u₂ : ℤ, IsDeparture σ S c₁ d₁ 1 ∧ IsDeparture σ S c₂ d₂ u₂ ∧
      (c₁, d₁) ≠ (c₂, d₂) ∧ S ∣ c₁ - R * d₁ ∧ c₁ ≡ e [ZMOD 4] ∧
      σ * (c₁ * c₂ - 2 * d₁ * d₂) = g * (m ^ 2 + 2 * n ^ 2) ∧
      σ * (d₁ * c₂ - d₂ * c₁) = 2 * g * m * n ∧ S * 1 * u₂ = g * |m ^ 2 - 2 * n ^ 2| := by
  obtain ⟨c₁, d₁, c₂, d₂, u₂, h1, h2, h3, h4, h5', h6, h7, h8, -⟩ :=
    pair_of_mn_unbounded 0 hσ hS hdep hor hbit hR hfg hf hm hmn hn0 hfm hg h5
  exact ⟨c₁, d₁, c₂, d₂, u₂, h1, h2, h3, h4, h5', h6, h7, h8⟩

lemma isCoprime_d_S {σ S c d u : ℤ} (h : IsDeparture σ S c d u) : IsCoprime S d := by
  obtain ⟨a, b, hab⟩ := h.cop.pow_left (m := 2)
  exact ⟨a * σ * u ^ 2, 2 * a * d + b, by linear_combination hab - a * h.trace⟩

lemma dvd_of_forall_prime (n : ℕ) (hsq : Squarefree n) (x : ℤ)
    (H : ∀ p : ℕ, p.Prime → p ∣ n → (p : ℤ) ∣ x) : (n : ℤ) ∣ x := by
  induction n using induction_on_primes with
  | zero => exact absurd hsq not_squarefree_zero
  | one => simp
  | prime_mul p a hp ih =>
    have hpa : ¬ p ∣ a := by
      intro hd
      have := hsq p (mul_dvd_mul_left p hd)
      exact hp.one_lt.ne' (Nat.isUnit_iff.1 this)
    have hcop : IsCoprime (p : ℤ) (a : ℤ) :=
      Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpa)
    push_cast
    exact hcop.mul_dvd (H p hp (dvd_mul_right p a))
      (ih (Squarefree.of_mul_right hsq) (fun q hq hqa => H q hq (Dvd.dvd.mul_left hqa p)))

lemma odd_u {σ S c d u : ℤ} (h : IsDeparture σ S c d u) : Odd (c * u) := by
  have h7 := trace_mod_eight h
  have hSo : Odd (σ * S * u ^ 2) := by
    rw [← h.trace]; exact (h.odd_c.pow).sub_even ⟨d ^ 2, by ring⟩
  have hu : Odd u := by
    have := (Int.odd_mul.1 hSo).2
    exact (Int.odd_pow' two_ne_zero).1 this
  exact h.odd_c.mul hu

lemma bits_of {x e e' : ℤ} (hx : Odd x) (he : Odd e) (he' : Odd e') (h1 : ¬ x ≡ e [ZMOD 4])
    (h2 : ¬ e ≡ e' [ZMOD 4]) : x ≡ e' [ZMOD 4] := by
  rw [Int.odd_iff] at hx he he'
  unfold Int.ModEq at *
  omega

lemma bits_of' {x e e' : ℤ} (h1 : x ≡ e [ZMOD 4]) (h2 : e ≡ e' [ZMOD 4]) : x ≡ e' [ZMOD 4] :=
  h1.trans h2

/-- **Same root, different bits**: `K_min(X, Y) ≤ 5S` (in fact `S` or `5S`). -/
theorem upper_same_root {S R e e' : ℤ} (hS : 0 < S) (hsq : Squarefree S)
    (h8 : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ S → p % 8 = 1 ∨ p % 8 = 7)
    (hR : S ∣ R ^ 2 - 2) (he : Odd e) (he' : Odd e') (hee : ¬ e ≡ e' [ZMOD 4]) :
    ∃ σ c₁ d₁ u₁ c₂ d₂ u₂ : ℤ, (σ = 1 ∨ σ = -1) ∧ IsDeparture σ S c₁ d₁ u₁ ∧
      IsDeparture σ S c₂ d₂ u₂ ∧ (c₁, d₁) ≠ (c₂, d₂) ∧ S ∣ c₁ - R * d₁ ∧ S ∣ c₂ - R * d₂ ∧
      c₁ * u₁ ≡ e [ZMOD 4] ∧ c₂ * u₂ ≡ e' [ZMOD 4] ∧
      K1 (c₁, d₁, u₁) (c₂, d₂, u₂) = (((if σ * S % 5 = 1 ∨ σ * S % 5 = 4 then 5 else 1) * S : ℤ) : ℝ) := by
  obtain ⟨σ, c, d, hσ, hdep, hor, hbit⟩ := label_exists hS hsq h8 hR he
  -- the choice of `(m, n)`
  have hchoice : ∃ m n : ℤ, (m = 1 ∨ m = -1) ∧ (n = 1 ∨ n = 5) ∧ IsCoprime (m - R * n) S ∧
      (σ * S % 5 = 1 ∨ σ * S % 5 = 4 → (5 : ℤ) ∣ m * n) ∧
      |m * n| = if σ * S % 5 = 1 ∨ σ * S % 5 = 4 then 5 else 1 := by
    by_cases hsq5 : σ * S % 5 = 1 ∨ σ * S % 5 = 4
    · by_cases h7 : (7 : ℤ) ∣ 1 - 5 * R
      · refine ⟨-1, 5, Or.inr rfl, Or.inr rfl, ?_, fun _ => ⟨-1, by ring⟩,
          by simp only [hsq5, ↓reduceIte]; norm_num⟩
        apply isCoprime_of_nat_prime
        intro ℓ hℓ h1 h2
        have h49 : (ℓ : ℤ) ∣ 49 := by
          have e : (49 : ℤ) = -((-1 - R * 5) * (-1 + R * 5)) - 25 * (R ^ 2 - 2) := by ring
          rw [e]
          exact dvd_sub (dvd_neg.2 (Dvd.dvd.mul_right h1 _)) (Dvd.dvd.mul_left (h2.trans hR) _)
        have hℓ7 : ℓ = 7 := by
          have : ℓ ∣ 7 ^ 2 := by exact_mod_cast h49
          exact (Nat.prime_dvd_prime_iff_eq hℓ (by decide)).1 (hℓ.dvd_of_dvd_pow this)
        subst hℓ7
        have : (7 : ℤ) ∣ 2 := by
          have := dvd_sub h7 (show ((7 : ℕ) : ℤ) ∣ -1 - R * 5 from h1)
          rwa [show 1 - 5 * R - (-1 - R * 5) = 2 by ring] at this
        norm_num at this
      · refine ⟨1, 5, Or.inl rfl, Or.inr rfl, ?_, fun _ => ⟨1, by ring⟩,
          by simp only [hsq5, ↓reduceIte]; norm_num⟩
        apply isCoprime_of_nat_prime
        intro ℓ hℓ h1 h2
        have h49 : (ℓ : ℤ) ∣ 49 := by
          have e : (49 : ℤ) = -((1 - R * 5) * (1 + R * 5)) - 25 * (R ^ 2 - 2) := by ring
          rw [e]
          exact dvd_sub (dvd_neg.2 (Dvd.dvd.mul_right h1 _)) (Dvd.dvd.mul_left (h2.trans hR) _)
        have hℓ7 : ℓ = 7 := by
          have : ℓ ∣ 7 ^ 2 := by exact_mod_cast h49
          exact (Nat.prime_dvd_prime_iff_eq hℓ (by decide)).1 (hℓ.dvd_of_dvd_pow this)
        subst hℓ7
        exact h7 (by rw [show 1 - 5 * R = 1 - R * 5 by ring]; exact_mod_cast h1)
    · refine ⟨1, 1, Or.inl rfl, Or.inl rfl, ?_, fun h => absurd h hsq5,
        by simp only [hsq5, ↓reduceIte]; norm_num⟩
      apply isCoprime_of_nat_prime
      intro ℓ hℓ h1 h2
      have h11 : (ℓ : ℤ) ∣ 1 := by
        have e : (1 : ℤ) = -((1 - R * 1) * (1 + R * 1)) - (R ^ 2 - 2) := by ring
        rw [e]
        exact dvd_sub (dvd_neg.2 (Dvd.dvd.mul_right h1 _)) (h2.trans hR)
      have : ℓ ∣ 1 := by exact_mod_cast h11
      exact hℓ.one_lt.ne' (Nat.dvd_one.1 this)
  obtain ⟨m, n, hm1, hn1, hcop, h5, habs⟩ := hchoice
  have hm : Odd m := by rcases hm1 with rfl | rfl <;> decide
  have hmn : IsCoprime m n := by
    rcases hm1 with rfl | rfl
    · exact isCoprime_one_left
    · exact isCoprime_one_left.neg_left
  have hn0 : n ≠ 0 := by rcases hn1 with rfl | rfl <;> norm_num
  obtain ⟨c₁, d₁, c₂, d₂, u₂, dep1, dep2, hne, or1, bit1, hdot, hcr, hk⟩ :=
    pair_of_mn hσ hS hdep hor hbit hR (g := S) (f := 1) (by ring) one_pos hm hmn hn0
      (one_dvd _) hcop h5
  refine ⟨σ, c₁, d₁, 1, c₂, d₂, u₂, hσ, dep1, dep2, hne, or1, ?_, by simpa using bit1, ?_, ?_⟩
  · -- the root of `Z₂`
    have h1 : S ∣ d₁ * c₂ - d₂ * c₁ := by
      have : d₁ * c₂ - d₂ * c₁ = σ * (σ * (d₁ * c₂ - d₂ * c₁)) := by
        rcases hσ with rfl | rfl <;> ring
      rw [this, hcr]
      exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_mul_left S 2) _) _) _
    have h2 : S ∣ (c₂ - R * d₂) * d₁ := by
      have e : (c₂ - R * d₂) * d₁ = (d₁ * c₂ - d₂ * c₁) + d₂ * (c₁ - R * d₁) := by ring
      rw [e]
      exact dvd_add h1 (Dvd.dvd.mul_left or1 _)
    exact (isCoprime_d_S dep1).dvd_of_dvd_mul_right h2
  · have hgt : ¬ 2 * n ^ 2 < m ^ 2 := by
      rcases hm1 with rfl | rfl <;> rcases hn1 with rfl | rfl <;> norm_num
    have := (pair_mod_four hσ dep1 dep2 hm hdot hk).not.1 hgt
    exact bits_of (odd_u dep2) he he' (fun h => this ((by simpa using bit1 : c₁ * 1 ≡ e [ZMOD 4]).trans h.symm)) hee
  · rw [K1_pair hσ hS hcr, habs, mul_comm]

/-- **Opposite roots** (`f = S`, `g = 1`): `K_min(X, Y) ≤ 5S`. -/
theorem upper_opposite_root {S R e e' : ℤ} (hS : 1 < S) (hsq : Squarefree S)
    (h8 : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ S → p % 8 = 1 ∨ p % 8 = 7)
    (hR : S ∣ R ^ 2 - 2) (he : Odd e) (he' : Odd e') :
    ∃ σ c₁ d₁ u₁ c₂ d₂ u₂ : ℤ, (σ = 1 ∨ σ = -1) ∧ IsDeparture σ S c₁ d₁ u₁ ∧
      IsDeparture σ S c₂ d₂ u₂ ∧ (c₁, d₁) ≠ (c₂, d₂) ∧ S ∣ c₁ - R * d₁ ∧ S ∣ c₂ + R * d₂ ∧
      c₁ * u₁ ≡ e [ZMOD 4] ∧ c₂ * u₂ ≡ e' [ZMOD 4] ∧ K1 (c₁, d₁, u₁) (c₂, d₂, u₂) ≤ 5 * S := by
  have hS0 : 0 < S := by omega
  obtain ⟨σ, c, d, hσ, hdep, hor, hbit⟩ := label_exists hS0 hsq h8 hR he
  have h7 := trace_mod_eight hdep
  have hSodd : Odd S := by
    rcases hσ with rfl | rfl
    · exact Int.odd_iff.2 (by omega)
    · exact Int.odd_iff.2 (by omega)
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
  have hlam0 : 0 < lam := by rcases hlam1 with rfl | rfl <;> norm_num
  have hlamodd : Odd lam := by rcases hlam1 with rfl | rfl <;> decide
  have hcase : ∀ m n : ℤ, Odd m → IsCoprime m n → n ≠ 0 → S ∣ m - R * n →
      (σ * S % 5 = 1 ∨ σ * S % 5 = 4 → (5 : ℤ) ∣ m * n) → |m * n| ≤ 5 * S →
      (2 * n ^ 2 < m ^ 2 ↔ e ≡ e' [ZMOD 4]) →
      ∃ σ c₁ d₁ u₁ c₂ d₂ u₂ : ℤ, (σ = 1 ∨ σ = -1) ∧ IsDeparture σ S c₁ d₁ u₁ ∧
        IsDeparture σ S c₂ d₂ u₂ ∧ (c₁, d₁) ≠ (c₂, d₂) ∧ S ∣ c₁ - R * d₁ ∧ S ∣ c₂ + R * d₂ ∧
        c₁ * u₁ ≡ e [ZMOD 4] ∧ c₂ * u₂ ≡ e' [ZMOD 4] ∧ K1 (c₁, d₁, u₁) (c₂, d₂, u₂) ≤ 5 * S := by
    intro m n hm hmn hn0 hSm h5 hK hbits
    obtain ⟨c₁, d₁, c₂, d₂, u₂, dep1, dep2, hne, or1, bit1, hdot, hcr, hk⟩ :=
      pair_of_mn hσ hS0 hdep hor hbit hR (g := 1) (f := S) (by ring) hS0 hm hmn hn0
        hSm isCoprime_one_right h5
    have bit1' : c₁ * 1 ≡ e [ZMOD 4] := by simpa using bit1
    refine ⟨σ, c₁, d₁, 1, c₂, d₂, u₂, hσ, dep1, dep2, hne, or1, ?_, bit1', ?_, ?_⟩
    · obtain ⟨N, rfl⟩ : ∃ N : ℕ, S = N := ⟨S.toNat, (Int.toNat_of_nonneg hS0.le).symm⟩
      apply dvd_of_forall_prime N (Int.squarefree_natCast.1 hsq)
      intro p hp hpN
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hpS : (p : ℤ) ∣ (N : ℤ) := by exact_mod_cast hpN
      have hp2 : ¬ (p : ℤ) ∣ 2 := fun h2 => hpZ.not_isUnit
        (hSodd.isCoprime_two.isUnit_of_dvd' hpS h2)
      have hprod : (p : ℤ) ∣ (c₂ - R * d₂) * (c₂ + R * d₂) := by
        have e : (c₂ - R * d₂) * (c₂ + R * d₂) = σ * N * u₂ ^ 2 - d₂ ^ 2 * (R ^ 2 - 2) := by
          rw [← dep2.trace]; ring
        rw [e]
        exact dvd_sub (Dvd.dvd.mul_right (Dvd.dvd.mul_left hpS _) _)
          (Dvd.dvd.mul_left (hpS.trans hR) _)
      rcases hpZ.dvd_or_dvd hprod with h | h
      · exfalso
        have := (pair_local hσ dep1 dep2 hpZ hp2 hpS (hpS.trans hR) (hpS.trans or1) hm hmn
          hdot hcr).1 h
        exact hpZ.not_isUnit (isUnit_of_dvd_one this)
      · exact h
    · have hc2 := pair_mod_four hσ dep1 dep2 hm hdot hk
      by_cases hee : e ≡ e' [ZMOD 4]
      · have h' : c₁ * 1 ≡ c₂ * u₂ [ZMOD 4] := hc2.1 (hbits.2 hee)
        exact (h'.symm.trans bit1').trans hee
      · have hn : ¬ c₁ * 1 ≡ c₂ * u₂ [ZMOD 4] := fun h => hee (hbits.1 (hc2.2 h))
        exact bits_of (odd_u dep2) he he' (fun h => hn (bit1'.trans h.symm)) hee
    · rw [K1_pair hσ one_pos hcr]
      have : 1 * |m * n| ≤ 5 * S := by linarith
      exact_mod_cast this
  by_cases hee : e ≡ e' [ZMOD 4]
  · -- `n = 1`, `m ≡ R mod S`, `λ ∣ m`, `|m| ≤ λS`
    set k := α * R % S with hk
    have hk0 : 0 ≤ k := Int.emod_nonneg _ hS0.ne'
    have hkS : k < S := Int.emod_lt_of_pos _ hS0
    have hSk : S ∣ lam * k - R := by
      have e1 : lam * k - R = (lam * α - 1) * R - lam * (α * R - k) := by ring
      rw [e1]
      exact dvd_sub (Dvd.dvd.mul_right hlamα _)
        (Dvd.dvd.mul_left ⟨α * R / S, by rw [hk, Int.emod_def]; ring⟩ _)
    have hodd_or : ∃ m : ℤ, Odd m ∧ S ∣ m - R * 1 ∧ lam ∣ m ∧ |m| ≤ lam * S := by
      rcases Int.even_or_odd (lam * k) with hev | hod
      · refine ⟨lam * k - lam * S, ?_, ?_, ⟨k - S, by ring⟩, ?_⟩
        · exact hev.sub_odd (hlamodd.mul hSodd)
        · rw [show lam * k - lam * S - R * 1 = (lam * k - R) - lam * S by ring]
          exact dvd_sub hSk (dvd_mul_left S lam)
        · rw [abs_le]; constructor <;> nlinarith
      · refine ⟨lam * k, hod, by simpa using hSk, ⟨k, rfl⟩, ?_⟩
        rw [abs_le]; constructor <;> nlinarith
    obtain ⟨m, hm, hSm, hlm, hmS⟩ := hodd_or
    have hm3 : 3 ≤ |m| := by
      by_contra hlt
      have hm1 : |m| = 1 := by
        obtain ⟨j, hj⟩ := odd_abs.2 hm
        have := abs_nonneg m
        omega
      rcases hlam1 with rfl | rfl
      · -- `S ∣ ±1 − R` and `S ∣ R² − 2` give `S ∣ 1`
        have hm2 : m ^ 2 = 1 := by rw [← sq_abs, hm1]; norm_num
        have : S ∣ 1 := by
          have e1 : (1 : ℤ) = -((m - R * 1) * (m + R)) - (R ^ 2 - 2) := by linear_combination hm2
          rw [e1]; exact dvd_sub (dvd_neg.2 (Dvd.dvd.mul_right hSm _)) hR
        have := Int.le_of_dvd one_pos this
        omega
      · obtain ⟨t, ht⟩ := hlm
        rw [ht, abs_mul] at hm1
        have : |(5 : ℤ)| * |t| ≥ 5 := by
          have ht0 : t ≠ 0 := by rintro rfl; simp at hm1
          have := Int.one_le_abs ht0
          norm_num; linarith
        omega
    apply hcase m 1 hm isCoprime_one_right one_ne_zero hSm
    · intro h; rw [mul_one]; rw [hlam5 h] at hlm; exact hlm
    · rw [mul_one]
      have : lam * S ≤ 5 * S := by rcases hlam1 with rfl | rfl <;> nlinarith
      linarith
    · constructor
      · intro _; exact hee
      · intro _
        have : (3 : ℤ) ^ 2 ≤ m ^ 2 := by rw [← sq_abs m]; nlinarith
        nlinarith
  · -- `m = 1`, `n ≡ R⁻¹ mod S`, `λ ∣ n`, `1 ≤ n ≤ λS`
    obtain ⟨h2, hh⟩ : ∃ h2 : ℤ, S + 1 = 2 * h2 := by
      obtain ⟨j, hj⟩ := hSodd; exact ⟨j + 1, by omega⟩
    set ι := R * h2 with hι
    have hRι : S ∣ R * ι - 1 := ⟨(R ^ 2 - 2) / S * h2 + 1, by
      obtain ⟨q, hq⟩ := hR
      have : (R ^ 2 - 2) / S = q := by rw [hq]; exact Int.mul_ediv_cancel_left q hS0.ne'
      rw [this, hι]
      linear_combination h2 * hq - hh⟩
    set k := α * ι % S with hk
    have hk0 : 0 ≤ k := Int.emod_nonneg _ hS0.ne'
    have hkS : k < S := Int.emod_lt_of_pos _ hS0
    have hSk : S ∣ 1 - R * (lam * k) := by
      have e1 : 1 - R * (lam * k) = -(R * ι - 1) - R * ι * (lam * α - 1) + R * lam * (α * ι - k) := by
        ring
      rw [e1]
      exact dvd_add (dvd_sub (dvd_neg.2 hRι) (Dvd.dvd.mul_left hlamα _))
        (Dvd.dvd.mul_left ⟨α * ι / S, by rw [hk, Int.emod_def]; ring⟩ _)
    have hk1 : k ≠ 0 := by
      intro h0
      rw [h0, mul_zero, mul_zero, sub_zero] at hSk
      have := Int.le_of_dvd one_pos hSk
      omega
    apply hcase 1 (lam * k) odd_one isCoprime_one_left
      (mul_ne_zero hlam0.ne' hk1) hSk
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

/-- **`K_min(X, Y) ≤ 5S`** (Corollary 6.2) for two labels `(e, R)`, `(e', R')` whose roots agree at every
prime of `S` or disagree at every prime of `S` (always the case when `S` is prime). -/
theorem Kmin_le_five {S R R' e e' : ℤ} (hS : 1 < S) (hsq : Squarefree S)
    (h8 : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ S → p % 8 = 1 ∨ p % 8 = 7)
    (hR : S ∣ R ^ 2 - 2) (he : Odd e) (he' : Odd e') (hpure : S ∣ R' - R ∨ S ∣ R' + R) :
    ∃ σ c₁ d₁ u₁ c₂ d₂ u₂ : ℤ, (σ = 1 ∨ σ = -1) ∧ IsDeparture σ S c₁ d₁ u₁ ∧
      IsDeparture σ S c₂ d₂ u₂ ∧ (c₁, d₁) ≠ (c₂, d₂) ∧ S ∣ c₁ - R * d₁ ∧ S ∣ c₂ - R' * d₂ ∧
      c₁ * u₁ ≡ e [ZMOD 4] ∧ c₂ * u₂ ≡ e' [ZMOD 4] ∧ K1 (c₁, d₁, u₁) (c₂, d₂, u₂) ≤ 5 * S := by
  have hS0 : 0 < S := by omega
  rcases hpure with hp | hp
  · have conv : ∀ c₂ d₂ : ℤ, S ∣ c₂ - R * d₂ → S ∣ c₂ - R' * d₂ := fun c₂ d₂ h => by
      have e1 : c₂ - R' * d₂ = (c₂ - R * d₂) - (R' - R) * d₂ := by ring
      rw [e1]; exact dvd_sub h (Dvd.dvd.mul_right hp _)
    by_cases hee : e ≡ e' [ZMOD 4]
    · obtain ⟨σ, hσ, ⟨c₁, d₁, u₁, c₂, d₂, u₂, dep1, dep2, hne, or1, or2, b1, b2, hK⟩, -⟩ :=
        Kmin_equal_labels hS0 hsq h8 hR he
      refine ⟨σ, c₁, d₁, u₁, c₂, d₂, u₂, hσ, dep1, dep2, hne, or1, conv _ _ or2, b1,
        b2.trans hee, ?_⟩
      rw [hK]
      have hS0R : (0 : ℝ) < S := by exact_mod_cast hS0
      split_ifs <;> push_cast <;> linarith
    · obtain ⟨σ, c₁, d₁, u₁, c₂, d₂, u₂, hσ, dep1, dep2, hne, or1, or2, b1, b2, hK⟩ :=
        upper_same_root hS0 hsq h8 hR he he' hee
      refine ⟨σ, c₁, d₁, u₁, c₂, d₂, u₂, hσ, dep1, dep2, hne, or1, conv _ _ or2, b1, b2, ?_⟩
      rw [hK]
      have hS0R : (0 : ℝ) < S := by exact_mod_cast hS0
      split_ifs <;> push_cast <;> linarith
  · obtain ⟨σ, c₁, d₁, u₁, c₂, d₂, u₂, hσ, dep1, dep2, hne, or1, or2, b1, b2, hK⟩ :=
      upper_opposite_root hS hsq h8 hR he he'
    refine ⟨σ, c₁, d₁, u₁, c₂, d₂, u₂, hσ, dep1, dep2, hne, or1, ?_, b1, b2, hK⟩
    have e1 : c₂ - R' * d₂ = (c₂ + R * d₂) - (R' + R) * d₂ := by ring
    rw [e1]; exact dvd_sub or2 (Dvd.dvd.mul_right hp _)

/-- **`K_min(X, Y) ≤ 5S` for all labels of a prime trace `S`.** -/
theorem Kmin_le_five_prime {S R R' e e' : ℤ} (hS : Prime S) (hS0 : 0 < S)
    (h8 : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ S → p % 8 = 1 ∨ p % 8 = 7)
    (hR : S ∣ R ^ 2 - 2) (hR' : S ∣ R' ^ 2 - 2) (he : Odd e) (he' : Odd e') :
    ∃ σ c₁ d₁ u₁ c₂ d₂ u₂ : ℤ, (σ = 1 ∨ σ = -1) ∧ IsDeparture σ S c₁ d₁ u₁ ∧
      IsDeparture σ S c₂ d₂ u₂ ∧ (c₁, d₁) ≠ (c₂, d₂) ∧ S ∣ c₁ - R * d₁ ∧ S ∣ c₂ - R' * d₂ ∧
      c₁ * u₁ ≡ e [ZMOD 4] ∧ c₂ * u₂ ≡ e' [ZMOD 4] ∧ K1 (c₁, d₁, u₁) (c₂, d₂, u₂) ≤ 5 * S := by
  have hS1 : 1 < S := by
    rcases lt_or_eq_of_le (show 1 ≤ S by omega) with h | h
    · exact h
    · exact absurd (h ▸ isUnit_one) hS.not_isUnit
  have hpure : S ∣ R' - R ∨ S ∣ R' + R := by
    have : S ∣ (R' - R) * (R' + R) := by
      have e1 : (R' - R) * (R' + R) = (R' ^ 2 - 2) - (R ^ 2 - 2) := by ring
      rw [e1]; exact dvd_sub hR' hR
    exact hS.dvd_or_dvd this
  exact Kmin_le_five hS1 hS.squarefree h8 hR he he' hpure

/-- **Corollary 6.2, last claims**: for infinitely many traces `S` (primes `≡ 1 mod 40`), every pair of
labels has `K_min ≤ 5S` and every equal pair has `K_min = 5S`, so `max_{X,Y} K_min(X, Y) = 5S`. -/
theorem Kmin_max_infinitely_often (N : ℕ) :
    ∃ S : ℕ, N < S ∧ S.Prime ∧ S % 40 = 1 ∧ (∃ R : ℤ, (S : ℤ) ∣ R ^ 2 - 2) ∧
      (∀ R R' e e' : ℤ, (S : ℤ) ∣ R ^ 2 - 2 → (S : ℤ) ∣ R' ^ 2 - 2 → Odd e → Odd e' →
        ∃ σ c₁ d₁ u₁ c₂ d₂ u₂ : ℤ, (σ = 1 ∨ σ = -1) ∧ IsDeparture σ S c₁ d₁ u₁ ∧
          IsDeparture σ S c₂ d₂ u₂ ∧ (c₁, d₁) ≠ (c₂, d₂) ∧ (S : ℤ) ∣ c₁ - R * d₁ ∧
          (S : ℤ) ∣ c₂ - R' * d₂ ∧ c₁ * u₁ ≡ e [ZMOD 4] ∧ c₂ * u₂ ≡ e' [ZMOD 4] ∧
          K1 (c₁, d₁, u₁) (c₂, d₂, u₂) ≤ 5 * S) ∧
      (∀ R e : ℤ, (S : ℤ) ∣ R ^ 2 - 2 → Odd e →
        ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
          (∃ c₁ d₁ u₁ c₂ d₂ u₂ : ℤ, IsDeparture σ S c₁ d₁ u₁ ∧ IsDeparture σ S c₂ d₂ u₂ ∧
            (c₁, d₁) ≠ (c₂, d₂) ∧ (S : ℤ) ∣ c₁ - R * d₁ ∧ (S : ℤ) ∣ c₂ - R * d₂ ∧
            c₁ * u₁ ≡ e [ZMOD 4] ∧ c₂ * u₂ ≡ e [ZMOD 4] ∧
            K1 (c₁, d₁, u₁) (c₂, d₂, u₂) = ((5 * S : ℤ) : ℝ)) ∧
          (∀ c₁ d₁ u₁ c₂ d₂ u₂ : ℤ, IsDeparture σ S c₁ d₁ u₁ → IsDeparture σ S c₂ d₂ u₂ →
            (c₁, d₁) ≠ (c₂, d₂) → (S : ℤ) ∣ c₁ - R * d₁ → (S : ℤ) ∣ c₂ - R * d₂ →
            c₁ * u₁ ≡ e [ZMOD 4] → c₂ * u₂ ≡ e [ZMOD 4] →
            ((5 * S : ℤ) : ℝ) ≤ K1 (c₁, d₁, u₁) (c₂, d₂, u₂))) := by
  obtain ⟨S, hNS, hS, h40, hex, hfive⟩ := Kmin_five_infinitely_often N
  refine ⟨S, hNS, hS, h40, hex, ?_, hfive⟩
  intro R R' e e' hR hR' he he'
  have h8 : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (S : ℤ) → p % 8 = 1 ∨ p % 8 = 7 := by
    intro p hp hpS
    have : p = S := (Nat.prime_dvd_prime_iff_eq hp hS).1 (by exact_mod_cast hpS)
    subst this
    left; omega
  exact Kmin_le_five_prime (Nat.prime_iff_prime_int.mp hS) (by exact_mod_cast hS.pos) h8 hR hR' he he'

/-- Same root (`S ∣ cd' − c'd`): `K₁ ≥ S`, and `K₁ ≥ 5S` when `σS ≡ ±1 mod 5`. -/
theorem same_root_lower_five {σ S c d u c' d' u' : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : 0 < S)
    (h : IsDeparture σ S c d u) (h' : IsDeparture σ S c' d' u')
    (hne : (c, d) ≠ (c', d')) (hρ : S ∣ c * d' - c' * d) :
    ((((if σ * S % 5 = 1 ∨ σ * S % 5 = 4 then 5 else 1) * S : ℤ)) : ℝ) ≤
      K1 (c, d, u) (c', d', u') := by
  obtain ⟨q, m, n, hq, hm, hmn, ha, hb, hk⟩ := pair_square hσ hS h h'
  rw [K1_pair hσ hq hb]
  have hn0 := pair_n_ne_zero hσ h h' hne hb
  have hm0 : m ≠ 0 := by rintro rfl; exact (Int.not_odd_iff_even.2 ⟨0, by norm_num⟩) hm
  have hSq' : S ≤ q := by
    -- `S ∣ q`, as in `same_root_lower`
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
    exact Int.le_of_dvd hq hSq
  have hmn1 : 1 ≤ |m * n| := Int.one_le_abs (mul_ne_zero hm0 hn0)
  split_ifs with h5
  · have h5d := pair_five hσ h h' h5 ha hb
    have : (5 : ℤ) ≤ |m * n| := Int.le_of_dvd (abs_pos.2 (mul_ne_zero hm0 hn0)) ((dvd_abs _ _).2 h5d)
    have : 5 * S ≤ q * |m * n| := by nlinarith
    exact_mod_cast this
  · have : 1 * S ≤ q * |m * n| := by nlinarith
    exact_mod_cast this

/-- **Same root, different bits**: `K_min(X, Y) = 5S` if `σS ≡ ±1 mod 5`, `S` otherwise. -/
theorem Kmin_same_root {S R e e' : ℤ} (hS : 0 < S) (hsq : Squarefree S)
    (h8 : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ S → p % 8 = 1 ∨ p % 8 = 7)
    (hR : S ∣ R ^ 2 - 2) (he : Odd e) (he' : Odd e') (hee : ¬ e ≡ e' [ZMOD 4]) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      (∃ c₁ d₁ u₁ c₂ d₂ u₂ : ℤ, IsDeparture σ S c₁ d₁ u₁ ∧ IsDeparture σ S c₂ d₂ u₂ ∧
        (c₁, d₁) ≠ (c₂, d₂) ∧ S ∣ c₁ - R * d₁ ∧ S ∣ c₂ - R * d₂ ∧ c₁ * u₁ ≡ e [ZMOD 4] ∧
        c₂ * u₂ ≡ e' [ZMOD 4] ∧ K1 (c₁, d₁, u₁) (c₂, d₂, u₂) =
          (((if σ * S % 5 = 1 ∨ σ * S % 5 = 4 then 5 else 1) * S : ℤ) : ℝ)) ∧
      (∀ c₁ d₁ u₁ c₂ d₂ u₂ : ℤ, IsDeparture σ S c₁ d₁ u₁ → IsDeparture σ S c₂ d₂ u₂ →
        (c₁, d₁) ≠ (c₂, d₂) → S ∣ c₁ - R * d₁ → S ∣ c₂ - R * d₂ →
        (((if σ * S % 5 = 1 ∨ σ * S % 5 = 4 then 5 else 1) * S : ℤ) : ℝ) ≤
          K1 (c₁, d₁, u₁) (c₂, d₂, u₂)) := by
  obtain ⟨σ, c₁, d₁, u₁, c₂, d₂, u₂, hσ, dep1, dep2, hne, or1, or2, b1, b2, hK⟩ :=
    upper_same_root hS hsq h8 hR he he' hee
  refine ⟨σ, hσ, ⟨c₁, d₁, u₁, c₂, d₂, u₂, dep1, dep2, hne, or1, or2, b1, b2, hK⟩, ?_⟩
  intro x₁ y₁ v₁ x₂ y₂ v₂ h1 h2 hne' o1 o2
  apply same_root_lower_five hσ hS h1 h2 hne'
  have e1 : x₁ * y₂ - x₂ * y₁ = (x₁ - R * y₁) * y₂ - (x₂ - R * y₂) * y₁ := by ring
  rw [e1]; exact dvd_sub (Dvd.dvd.mul_right o1 _) (Dvd.dvd.mul_right o2 _)

end ConicFarey
