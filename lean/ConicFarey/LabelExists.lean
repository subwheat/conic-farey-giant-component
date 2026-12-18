import ConicFarey.TraceExists

/-!
# Brick Q30: §6, every label occurs (Corollary 6.2, first claim)

A label of trace `S` is `(e, ρ)` with `e = cu mod 4` and `ρ_p = c/d mod p` (`p ∣ S`); by the Chinese
remainder theorem `ρ` is a root `R` of `R² ≡ 2 mod S`, and `ρ_p = ρ'_p` for all `p ∣ S` means
`S ∣ c − Rd` (with `c ≡ ρ_p d`).

`label_exists`: for a squarefree `S > 0` whose prime factors are `≡ ±1 mod 8`, every root `R` of
`R² ≡ 2 mod S` and every odd `e`, there is a departure `(c, d, 1)` of trace `S` with `S ∣ c − Rd`
and `c ≡ e mod 4`.

Proof: orientations multiply (`orient_mul`), a prime `p ≡ ±1 mod 8` has a representation of either
orientation (a conjugate swaps them), so the product over `p ∣ S` has orientation `R`; the units
`1 + √2`, `−1` and `P = 3 + 2√2` keep it; `P^k` makes both coordinates positive (`exists_iter_pos`,
via the two real embeddings); `P` flips `c mod 4`, and the condition at `5` has period `3` along
the orbit (`zmod5_parity`), so one of six consecutive steps has the right bit and passes at `5`.
-/

open Real

namespace ConicFarey

/-- One step of `P = 3 + 2√2`. -/
def stepP (v : ℤ × ℤ) : ℤ × ℤ := (3 * v.1 + 4 * v.2, 2 * v.1 + 3 * v.2)

lemma orient_mul {m R x y z w : ℤ} (h1 : m ∣ x - R * y) (h2 : m ∣ R ^ 2 - 2) :
    m ∣ (x * z + 2 * y * w) - R * (x * w + y * z) := by
  obtain ⟨k, hk⟩ := h1
  obtain ⟨l, hl⟩ := h2
  exact ⟨k * z - R * k * w - y * w * l, by linear_combination (z - R * w) * hk - (y * w) * hl⟩

lemma stepP_props {m R σn : ℤ} (hR : m ∣ R ^ 2 - 2) : ∀ (k : ℕ) (v : ℤ × ℤ),
    v.1 ^ 2 - 2 * v.2 ^ 2 = σn → m ∣ v.1 - R * v.2 →
    (stepP^[k] v).1 ^ 2 - 2 * (stepP^[k] v).2 ^ 2 = σn ∧ m ∣ (stepP^[k] v).1 - R * (stepP^[k] v).2 := by
  intro k
  induction k with
  | zero => intro v h1 h2; exact ⟨h1, h2⟩
  | succ k ih =>
    intro v h1 h2
    rw [Function.iterate_succ_apply']
    obtain ⟨e1, e2⟩ := ih v h1 h2
    constructor
    · simp only [stepP]; rw [← e1]; ring
    · have := orient_mul (z := 3) (w := 2) e2 hR
      simp only [stepP]
      rw [show 3 * (stepP^[k] v).1 + 4 * (stepP^[k] v).2 - R * (2 * (stepP^[k] v).1 + 3 * (stepP^[k] v).2)
        = (stepP^[k] v).1 * 3 + 2 * (stepP^[k] v).2 * 2 - R * ((stepP^[k] v).1 * 2 + (stepP^[k] v).2 * 3)
        by ring]
      exact this

lemma stepP_pos : ∀ (k : ℕ) (v : ℤ × ℤ), 0 < v.1 → 0 < v.2 →
    0 < (stepP^[k] v).1 ∧ 0 < (stepP^[k] v).2 := by
  intro k
  induction k with
  | zero => intro v h1 h2; exact ⟨h1, h2⟩
  | succ k ih =>
    intro v h1 h2
    rw [Function.iterate_succ_apply']
    obtain ⟨e1, e2⟩ := ih v h1 h2
    simp only [stepP]
    constructor <;> omega

lemma stepP_mod4 : ∀ (k : ℕ) (v : ℤ × ℤ), ((stepP^[k] v).1 : ZMod 4) = (-1) ^ k * (v.1 : ZMod 4) := by
  intro k
  induction k with
  | zero => intro v; simp
  | succ k ih =>
    intro v
    rw [Function.iterate_succ_apply', pow_succ]
    simp only [stepP]
    push_cast
    rw [show (-1 : ZMod 4) ^ k * -1 * (v.1 : ZMod 4) = -((-1) ^ k * (v.1 : ZMod 4)) by ring, ← ih v]
    have h4 : (4 : ZMod 4) = 0 := rfl
    rw [h4]
    generalize ((stepP^[k] v).1 : ZMod 4) = a
    generalize ((stepP^[k] v).2 : ZMod 4) = b
    revert a b
    decide

/-- The step modulo `5`. -/
def step5 (v : ZMod 5 × ZMod 5) : ZMod 5 × ZMod 5 := (3 * v.1 + 4 * v.2, 2 * v.1 + 3 * v.2)

lemma stepP_mod5 : ∀ (k : ℕ) (v : ℤ × ℤ),
    (((stepP^[k] v).1 : ZMod 5), ((stepP^[k] v).2 : ZMod 5)) = step5^[k] ((v.1 : ZMod 5), (v.2 : ZMod 5)) := by
  intro k
  induction k with
  | zero => intro v; simp
  | succ k ih =>
    intro v
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih v]
    simp only [stepP, step5]
    push_cast
    rfl

/-- Admissibility at `5` modulo `5`. -/
def adm5 (v : ZMod 5 × ZMod 5) : Prop := v.1 * (v.1 - v.2) * (v.1 + v.2) ≠ 0

instance : DecidablePred adm5 := fun v => by unfold adm5; infer_instance

lemma zmod5_parity : ∀ v : ZMod 5 × ZMod 5, v.1 ^ 2 - 2 * v.2 ^ 2 ≠ 0 →
    (adm5 v ∨ adm5 (step5^[2] v) ∨ adm5 (step5^[4] v)) ∧
    (adm5 (step5^[1] v) ∨ adm5 (step5^[3] v) ∨ adm5 (step5^[5] v)) := by
  decide

lemma iter_real (v : ℤ × ℤ) (k : ℕ) :
    ((stepP^[k] v).1 : ℝ) + (stepP^[k] v).2 * √2 = (3 + 2 * √2) ^ k * (v.1 + v.2 * √2) ∧
    ((stepP^[k] v).1 : ℝ) - (stepP^[k] v).2 * √2 = (3 - 2 * √2) ^ k * (v.1 - v.2 * √2) := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨ih1, ih2⟩ := ih
    simp only [stepP]
    push_cast
    constructor
    · linear_combination (3 + 2 * √2) * ih1 - 2 * ((stepP^[k] v).2 : ℝ) * h2
    · linear_combination (3 - 2 * √2) * ih2 - 2 * ((stepP^[k] v).2 : ℝ) * h2

/-- Some power of `P` makes both coordinates of a positive element positive. -/
lemma exists_iter_pos {v : ℤ × ℤ} (hv : 0 < (v.1 : ℝ) + v.2 * √2) :
    ∃ k : ℕ, 0 < (stepP^[k] v).1 ∧ 0 < (stepP^[k] v).2 := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hs1 : 1 < √2 := by nlinarith
  have hs2 : √2 < 3 / 2 := by nlinarith
  have hμ0 : 0 < 3 - 2 * √2 := by linarith
  have hμ1 : 3 - 2 * √2 ≤ 1 := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (|(v.1 : ℝ) - v.2 * √2| / ((v.1 : ℝ) + v.2 * √2))
  refine ⟨k, ?_⟩
  obtain ⟨e1, e2⟩ := iter_real v k
  have hlam : (k : ℝ) + 1 ≤ (3 + 2 * √2) ^ k := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 2 + 2 * √2 by linarith) k
    rw [show (1 : ℝ) + (2 + 2 * √2) = 3 + 2 * √2 by ring] at this
    nlinarith
  have hkV : |(v.1 : ℝ) - v.2 * √2| < k * ((v.1 : ℝ) + v.2 * √2) := by
    rwa [div_lt_iff₀ hv] at hk
  have hbig : |(v.1 : ℝ) - v.2 * √2| < (3 + 2 * √2) ^ k * ((v.1 : ℝ) + v.2 * √2) := by
    nlinarith
  have hsmall : |(3 - 2 * √2) ^ k * ((v.1 : ℝ) - v.2 * √2)| ≤ |(v.1 : ℝ) - v.2 * √2| := by
    rw [abs_mul, abs_of_pos (pow_pos hμ0 k)]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hμ0.le hμ1)
  have hab := abs_le.1 (hsmall.trans hbig.le)
  constructor
  · have : (0 : ℝ) < (stepP^[k] v).1 := by
      have := abs_lt.1 (lt_of_le_of_lt hsmall hbig)
      linarith
    exact_mod_cast this
  · have : (0 : ℝ) < (stepP^[k] v).2 * √2 := by
      have := abs_lt.1 (lt_of_le_of_lt hsmall hbig)
      linarith
    have : (0 : ℝ) < (stepP^[k] v).2 := by
      by_contra hc
      have hc' := not_lt.1 hc
      nlinarith
    exact_mod_cast this

/-- A representation of `±n` with prescribed orientation `R`. -/
lemma exists_oriented_norm : ∀ n : ℕ, n ≠ 0 → Squarefree (n : ℤ) →
    (∀ p : ℕ, p.Prime → p ∣ n → p % 8 = 1 ∨ p % 8 = 7) → ∀ R : ℤ, (n : ℤ) ∣ R ^ 2 - 2 →
    ∃ x y s : ℤ, (s = 1 ∨ s = -1) ∧ x ^ 2 - 2 * y ^ 2 = s * n ∧ (n : ℤ) ∣ x - R * y := by
  intro n
  induction n using induction_on_primes with
  | zero => intro h; exact absurd rfl h
  | one => intro _ _ _ R _; exact ⟨1, 0, 1, Or.inl rfl, by norm_num, by norm_num⟩
  | prime_mul p a hp ih =>
    intro hn hsq h R hR
    have ha : a ≠ 0 := by rintro rfl; simp at hn
    have hsqa : Squarefree (a : ℤ) := by push_cast at hsq; exact hsq.of_mul_right
    have hRa : (a : ℤ) ∣ R ^ 2 - 2 := dvd_trans (by push_cast; exact dvd_mul_left _ _) hR
    have hRp : (p : ℤ) ∣ R ^ 2 - 2 := dvd_trans (by push_cast; exact dvd_mul_right _ _) hR
    obtain ⟨x, y, s, hs, ex, ox⟩ :=
      ih ha hsqa (fun q hq hqa => h q hq (dvd_mul_of_dvd_right hqa p)) R hRa
    obtain ⟨z, w, ez⟩ := exists_norm_neg_prime hp (h p hp (dvd_mul_right p a))
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    obtain ⟨z', w', ez', oz⟩ : ∃ z' w' : ℤ, z' ^ 2 - 2 * w' ^ 2 = -(p : ℤ) ∧ (p : ℤ) ∣ z' - R * w' := by
      have hprod : (p : ℤ) ∣ (z - R * w) * (z + R * w) := by
        obtain ⟨l, hl⟩ := hRp
        exact ⟨-1 - l * w ^ 2, by linear_combination ez - w ^ 2 * hl⟩
      rcases hpZ.dvd_or_dvd hprod with h1 | h1
      · exact ⟨z, w, ez, h1⟩
      · exact ⟨z, -w, by rw [← ez]; ring, by rw [show z - R * -w = z + R * w by ring]; exact h1⟩
    have hpa : ¬ p ∣ a := by
      intro hpa
      have : (p : ℤ) * p ∣ ((p * a : ℕ) : ℤ) := by
        push_cast; exact mul_dvd_mul_left _ (by exact_mod_cast hpa)
      have hu := hsq _ this
      rw [Int.isUnit_iff] at hu
      have := hp.two_le
      omega
    have hcop : IsCoprime (p : ℤ) (a : ℤ) :=
      Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpa)
    refine ⟨z' * x + 2 * w' * y, z' * y + w' * x, -s, by rcases hs with rfl | rfl <;> simp, ?_, ?_⟩
    · push_cast
      linear_combination (z' ^ 2 - 2 * w' ^ 2) * ex + s * (a : ℤ) * ez'
    · push_cast
      apply hcop.mul_dvd
      · exact orient_mul (z := x) (w := y) oz hRp
      · have := orient_mul (z := z') (w := w') ox hRa
        rw [show z' * x + 2 * w' * y - R * (z' * y + w' * x)
          = x * z' + 2 * y * w' - R * (x * w' + y * z') by ring]
        exact this

/-- **Corollary 6.2, every label occurs**, with a departure of depth `u = 1`. -/
theorem label_exists {S R e : ℤ} (hS : 0 < S) (hsq : Squarefree S)
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ S → p % 8 = 1 ∨ p % 8 = 7)
    (hR : S ∣ R ^ 2 - 2) (he : Odd e) :
    ∃ σ c d : ℤ, (σ = 1 ∨ σ = -1) ∧ IsDeparture σ S c d 1 ∧ S ∣ c - R * d ∧
      c ≡ e [ZMOD 4] := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, S = n := ⟨S.toNat, (Int.toNat_of_nonneg hS.le).symm⟩
  have hn0 : n ≠ 0 := by rintro rfl; simp at hS
  have hpr : ∀ p : ℕ, p.Prime → p ∣ n → p % 8 = 1 ∨ p % 8 = 7 :=
    fun p hp hpn => h p hp (by exact_mod_cast hpn)
  obtain ⟨x, y, s, hs, ex, ox⟩ := exists_oriented_norm n hn0 hsq hpr R hR
  have hodd : Odd (n : ℤ) := by
    rcases Int.even_or_odd (n : ℤ) with he' | ho
    · exfalso
      have := h 2 Nat.prime_two (by exact_mod_cast even_iff_two_dvd.1 he')
      norm_num at this
    · exact ho
  have h5 : ¬ (5 : ℤ) ∣ n := fun h5 => by
    have := h 5 Nat.prime_five (by exact_mod_cast h5)
    norm_num at this
  have hsodd : Odd (s * n) := by
    rcases hs with rfl | rfl
    · simpa using hodd
    · simpa using hodd.neg
  -- the sign: `σ n ≡ 7 mod 8`
  obtain ⟨σ, c₀, d₀, hσ, e0, h7, o0⟩ : ∃ σ c₀ d₀ : ℤ, (σ = 1 ∨ σ = -1) ∧
      c₀ ^ 2 - 2 * d₀ ^ 2 = σ * n ∧ σ * n % 8 = 7 ∧ (n : ℤ) ∣ c₀ - R * d₀ := by
    rcases norm_mod_eight ex hsodd with h1 | h1
    · refine ⟨-s, x + 2 * y, x + y, by rcases hs with rfl | rfl <;> simp, by linear_combination -ex,
        by rw [show -s * (n : ℤ) = -(s * n) by ring]; omega, ?_⟩
      have := orient_mul (z := 1) (w := 1) ox hR
      rw [show x + 2 * y - R * (x + y) = x * 1 + 2 * y * 1 - R * (x * 1 + y * 1) by ring]
      exact this
    · exact ⟨s, x, y, hs, ex, h1, ox⟩
  -- a positive element
  have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  obtain ⟨c₁, d₁, e1, o1, hpos1⟩ : ∃ c₁ d₁ : ℤ, c₁ ^ 2 - 2 * d₁ ^ 2 = σ * n ∧
      (n : ℤ) ∣ c₁ - R * d₁ ∧ 0 < (c₁ : ℝ) + d₁ * √2 := by
    have hne : (c₀ : ℝ) + d₀ * √2 ≠ 0 := by
      intro h0
      have : ((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ) = 0 := by
        push_cast
        have : (c₀ : ℝ) = -(d₀ * √2) := by linarith
        rw [this]; linear_combination (d₀ : ℝ) ^ 2 * hsq2
      rw [e0] at this
      have : σ * (n : ℤ) = 0 := by exact_mod_cast this
      rcases hσ with rfl | rfl <;> omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨-c₀, -d₀, by rw [← e0]; ring, ?_, by push_cast; linarith⟩
      rw [show -c₀ - R * -d₀ = -(c₀ - R * d₀) by ring]
      exact o0.neg_right
    · exact ⟨c₀, d₀, e0, o0, hgt⟩
  obtain ⟨k, hk1, hk2⟩ := exists_iter_pos (v := (c₁, d₁)) hpos1
  obtain ⟨ek, ok⟩ := stepP_props hR k (c₁, d₁) e1 o1
  -- one more step gives `d < c`
  set v₂ := stepP (stepP^[k] (c₁, d₁)) with hv₂
  have e2 : v₂.1 ^ 2 - 2 * v₂.2 ^ 2 = σ * n := (stepP_props hR 1 _ ek ok).1
  have o2 : (n : ℤ) ∣ v₂.1 - R * v₂.2 := (stepP_props hR 1 _ ek ok).2
  have p2 : 0 < v₂.1 ∧ 0 < v₂.2 := stepP_pos 1 _ hk1 hk2
  have lt2 : v₂.2 < v₂.1 := by simp only [hv₂, stepP]; omega
  -- the final choice among six steps
  have final : ∀ j : ℕ, adm5 (step5^[j] ((v₂.1 : ZMod 5), (v₂.2 : ZMod 5))) →
      (stepP^[j] v₂).1 ≡ e [ZMOD 4] →
      ∃ σ c d : ℤ, (σ = 1 ∨ σ = -1) ∧ IsDeparture σ n c d 1 ∧ (n : ℤ) ∣ c - R * d ∧
        c ≡ e [ZMOD 4] := by
    intro j hadm hbit
    obtain ⟨ej, oj⟩ := stepP_props hR j v₂ e2 o2
    obtain ⟨pj1, pj2⟩ := stepP_pos j v₂ p2.1 p2.2
    have ltj : (stepP^[j] v₂).2 < (stepP^[j] v₂).1 := by
      rcases j with _ | j
      · exact lt2
      · rw [Function.iterate_succ_apply']
        have := stepP_pos j v₂ p2.1 p2.2
        simp only [stepP]
        omega
    obtain ⟨hco, hdo⟩ := odd_odd_of_norm ej h7
    set c := (stepP^[j] v₂).1
    set d := (stepP^[j] v₂).2
    have hcop : IsCoprime c d := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hg1 : (Int.gcd c d : ℤ) ∣ c := Int.gcd_dvd_left _ _
      have hg2 : (Int.gcd c d : ℤ) ∣ d := Int.gcd_dvd_right _ _
      have hgg : (Int.gcd c d : ℤ) * (Int.gcd c d : ℤ) ∣ (n : ℤ) := by
        have : (Int.gcd c d : ℤ) * (Int.gcd c d : ℤ) ∣ c ^ 2 - 2 * d ^ 2 := by
          rw [sq, sq]
          exact dvd_sub (mul_dvd_mul hg1 hg1) (Dvd.dvd.mul_left (mul_dvd_mul hg2 hg2) 2)
        rw [ej] at this
        rcases hσ with rfl | rfl
        · simpa using this
        · rwa [neg_one_mul, dvd_neg] at this
      have hu := hsq _ hgg
      rw [Int.isUnit_iff] at hu
      omega
    have hfive : ¬ (5 : ℤ) ∣ c * (c - d) * (c + d) := by
      intro hd
      apply hadm
      rw [← stepP_mod5 j v₂]
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (c * (c - d) * (c + d)) 5).2 (by exact_mod_cast hd)
      push_cast at this
      exact this
    exact ⟨σ, c, d, hσ, ⟨hco, hdo, pj2, ltj, hcop, hfive, one_pos, by rw [ej]; ring⟩, oj, hbit⟩
  have hne5 : ((v₂.1 : ZMod 5), (v₂.2 : ZMod 5)).1 ^ 2 - 2 * ((v₂.1 : ZMod 5), (v₂.2 : ZMod 5)).2 ^ 2
      ≠ 0 := by
    intro h0
    apply h5
    have : ((v₂.1 ^ 2 - 2 * v₂.2 ^ 2 : ℤ) : ZMod 5) = 0 := by push_cast; exact h0
    rw [e2, ZMod.intCast_zmod_eq_zero_iff_dvd] at this
    have : (5 : ℤ) ∣ σ * n := by exact_mod_cast this
    rcases hσ with rfl | rfl
    · simpa using this
    · rwa [neg_one_mul, dvd_neg] at this
  obtain ⟨hev, hod⟩ := zmod5_parity _ hne5
  -- the bit of `v₂`
  have hbit : ∀ j : ℕ, ((stepP^[j] v₂).1 : ZMod 4) = (-1) ^ j * (v₂.1 : ZMod 4) := fun j =>
    stepP_mod4 j v₂
  have hv2o : Odd v₂.1 := (odd_odd_of_norm e2 h7).1
  have hc4 := odd_cast4 hv2o
  have he4 := odd_cast4 he
  have toMod : ∀ j : ℕ, ((stepP^[j] v₂).1 : ZMod 4) = (e : ZMod 4) →
      (stepP^[j] v₂).1 ≡ e [ZMOD 4] := fun j hj => (ZMod.intCast_eq_intCast_iff _ _ 4).1 hj
  by_cases hsame : (v₂.1 : ZMod 4) = (e : ZMod 4)
  · have even_ok : ∀ j : ℕ, Even j → (stepP^[j] v₂).1 ≡ e [ZMOD 4] := fun j hj =>
      toMod j (by rw [hbit j, hj.neg_one_pow, one_mul, hsame])
    rcases hev with h0 | h0 | h0
    · exact final 0 h0 (even_ok 0 (by decide))
    · exact final 2 h0 (even_ok 2 (by decide))
    · exact final 4 h0 (even_ok 4 (by decide))
  · have hopp : (v₂.1 : ZMod 4) = -(e : ZMod 4) := by
      revert hsame
      rcases hc4 with h1 | h1 <;> rcases he4 with h2 | h2 <;> rw [h1, h2] <;> decide
    have odd_ok : ∀ j : ℕ, Odd j → (stepP^[j] v₂).1 ≡ e [ZMOD 4] := fun j hj =>
      toMod j (by rw [hbit j, hj.neg_one_pow, hopp]; ring)
    rcases hod with h0 | h0 | h0
    · exact final 1 h0 (odd_ok 1 (by decide))
    · exact final 3 h0 (odd_ok 3 (by decide))
    · exact final 5 h0 (odd_ok 5 (by decide))

end ConicFarey
