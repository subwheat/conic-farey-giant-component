import ConicFarey.Frontier30Loc
import Mathlib.Data.Nat.Prime.Int

/-!
# Brick Q26: §6, two departures of the same trace (elementary part of Theorem 6.1)

For two departures `Z = c + d√2`, `Z' = c' + d'√2` of the same trace `(σ, S)`, put
`A = cc' − 2dd'`, `B = dc' − d'c` (so `ZZ̄' = A + B√2`) and `k = Suu'`.  Then `(σA)² − 2B² = k²` and
`σA > 0`, and the rational parametrisation of this conic gives, without any arithmetic of `ℤ[√2]`,
integers `q > 0`, `m` odd, `n` coprime to `m` with

  `σ(cc' − 2dd') = q(m² + 2n²)`, `σ(dc' − d'c) = 2qmn`, `Suu' = q|m² − 2n²|`  (`pair_square`),

that is `σZZ̄' = q(m + n√2)²`: this is (6.1) with `q = g r²` in place of `g` (the identification of
`q` with `g` times a square is the part of Theorem 6.1 that uses the arithmetic of `ℤ[√2]`).
Consequences:
* `K₁(x, x') = q|mn|` (`K1_pair`, condition (1));
* `m² > 2n²` iff `cu ≡ c'u' mod 4`, i.e. iff the bits `e, e'` agree (`pair_mod_four`, condition (2));
* if `σS ≡ ±1 mod 5` then `5 ∣ mn` (`pair_five`, condition (5));
* for two distinct departures with equal labels (`S ∣ cd' − c'd` and `e = e'`): `S ∣ q`, and
  `K₁ ≥ 3S`, and `K₁ ≥ 5S` if `σS ≡ ±1 mod 5` (`equal_labels_lower`): the lower bounds of
  Corollary 6.2 for equal labels;
* every prime factor of a trace is `≡ ±1 mod 8`, and `σS ≡ 7 mod 8` (`trace_prime_mod_eight`,
  `trace_mod_eight`).
-/

namespace ConicFarey

lemma isCoprime_add_mul {x y z : ℤ} (h : IsCoprime x y) : IsCoprime x (y + x * z) := by
  obtain ⟨α, β, hab⟩ := h
  exact ⟨α - β * z, β, by linear_combination hab⟩

lemma trace_odd {σ S c d u : ℤ} (h : IsDeparture σ S c d u) : Odd (σ * S) ∧ Odd u := by
  have hodd : Odd (c ^ 2 - 2 * d ^ 2) := (h.odd_c.pow).sub_even (even_two_mul _)
  rw [h.trace] at hodd
  obtain ⟨h1, h2⟩ := Int.odd_mul.1 hodd
  exact ⟨h1, (Int.odd_mul.1 (by rwa [sq] at h2)).1⟩

/-- `σS ≡ 7 mod 8` (from `c, d, u` odd). -/
theorem trace_mod_eight {σ S c d u : ℤ} (h : IsDeparture σ S c d u) : σ * S % 8 = 7 := by
  obtain ⟨i, hi⟩ := h.odd_c
  obtain ⟨j, hj⟩ := h.odd_d
  obtain ⟨l, hl⟩ := (trace_odd h).2
  obtain ⟨I, hI⟩ := Int.even_mul_succ_self i
  obtain ⟨J, hJ⟩ := Int.even_mul_succ_self j
  obtain ⟨L, hL⟩ := Int.even_mul_succ_self l
  have ht := h.trace
  rw [hi, hj, hl] at ht
  have e : σ * S = 8 * (I - 2 * J - σ * S * L) - 1 := by
    linear_combination (-1 : ℤ) * ht + 4 * hI - 8 * hJ - 4 * σ * S * hL
  generalize σ * S * L = P at e
  generalize σ * S = Q at e ⊢
  omega

lemma pair_A_pos {σ S c d u c' d' u' : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : 0 < S)
    (h : IsDeparture σ S c d u) (h' : IsDeparture σ S c' d' u') :
    0 < σ * (c * c' - 2 * d * d') := by
  have hd := h.pos_d
  have hc : 0 < c := hd.trans h.lt_c
  have hd' := h'.pos_d
  have hc' : 0 < c' := hd'.trans h'.lt_c
  have hu := h.pos_u
  have hu' := h'.pos_u
  have hk : 0 < S * u ^ 2 := by positivity
  have hk' : 0 < S * u' ^ 2 := by positivity
  have t1 := h.trace
  have t2 := h'.trace
  rcases hσ with rfl | rfl
  · have h1 : 2 * d ^ 2 < c ^ 2 := by nlinarith
    have h2 : 2 * d' ^ 2 < c' ^ 2 := by nlinarith
    have h3 : 4 * (d * d') ^ 2 < (c * c') ^ 2 := by
      nlinarith [mul_pos (sub_pos.2 h1) (pow_pos hc' 2), mul_pos (pow_pos hd 2) (sub_pos.2 h2)]
    nlinarith [mul_pos hc hc', mul_pos hd hd']
  · have h1 : c ^ 2 < 2 * d ^ 2 := by nlinarith
    have h2 : c' ^ 2 < 2 * d' ^ 2 := by nlinarith
    have h3 : (c * c') ^ 2 < 4 * (d * d') ^ 2 := by
      nlinarith [mul_pos (sub_pos.2 h1) (pow_pos hd' 2), mul_pos (pow_pos hc 2) (sub_pos.2 h2)]
    nlinarith [mul_pos hc hc', mul_pos hd hd']

/-- The rational parametrisation of `a² − 2b² = k²`: `a + b√2 = q(m + n√2)²`. -/
lemma square_form {a b k : ℤ} (ha : 0 < a) (hk : 0 < k) (hn : a ^ 2 - 2 * b ^ 2 = k ^ 2) :
    ∃ q m n : ℤ, 0 < q ∧ Odd m ∧ IsCoprime m n ∧ a = q * (m ^ 2 + 2 * n ^ 2) ∧
      b = 2 * q * m * n ∧ k = q * |m ^ 2 - 2 * n ^ 2| := by
  have hT : 0 < a + k := by linarith
  have hT2 : (a + k) ^ 2 + 2 * b ^ 2 = 2 * (a + k) * a := by linear_combination -hn
  have hg : 0 < Int.gcd (a + k) b := Int.gcd_pos_of_ne_zero_left _ hT.ne'
  obtain ⟨g, t, s, hg0, hts, ht, hs⟩ := Int.exists_gcd_one' hg
  have hcop : IsCoprime t s := Int.isCoprime_iff_gcd_eq_one.2 hts
  have hg0' : (0 : ℤ) < g := by exact_mod_cast hg0
  have htpos : 0 < t := by
    have : 0 < t * g := ht ▸ hT
    exact pos_of_mul_pos_left this hg0'.le
  have hkey : (g : ℤ) * (t ^ 2 + 2 * s ^ 2) = 2 * t * a := by
    have e : (t * g) ^ 2 + 2 * (s * g) ^ 2 = 2 * (t * g) * a := by rw [← ht, ← hs]; exact hT2
    have : (g : ℤ) * ((g : ℤ) * (t ^ 2 + 2 * s ^ 2) - 2 * t * a) = 0 := by linear_combination e
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hg0'.ne'
    · linarith
  have finish : ∀ q m n : ℤ, 0 < q → a = q * (m ^ 2 + 2 * n ^ 2) → b = 2 * q * m * n →
      k = q * |m ^ 2 - 2 * n ^ 2| := by
    intro q m n hq ha' hb'
    have : k ^ 2 = (q * (m ^ 2 - 2 * n ^ 2)) ^ 2 := by rw [← hn, ha', hb']; ring
    rw [← abs_of_pos hk, ← abs_of_pos hq, ← abs_mul]
    exact (sq_eq_sq_iff_abs_eq_abs _ _).1 this
  rcases Int.even_or_odd t with ⟨t', ht'⟩ | hto
  · have ht2 : t = 2 * t' := by omega
    rw [ht2] at hcop
    have hso : Odd s := by
      rcases Int.even_or_odd s with ⟨s', hs'⟩ | hso
      · exfalso
        have := hcop.isUnit_of_dvd' (⟨t', rfl⟩ : (2 : ℤ) ∣ 2 * t') ⟨s', by omega⟩
        rcases Int.isUnit_iff.1 this with h0 | h0 <;> norm_num at h0
      · exact hso
    have hc1 : IsCoprime t' s := hcop.of_mul_left_right
    have hX : IsCoprime (2 * t') (s ^ 2 + 2 * t' ^ 2) := by
      have h2 : IsCoprime 2 (s ^ 2 + 2 * t' ^ 2) :=
        ((hso.pow).add_even (even_two_mul _)).isCoprime_two.symm
      have h3 : IsCoprime t' (s ^ 2 + 2 * t' ^ 2) := by
        have := isCoprime_add_mul (hc1.pow_right (n := 2)) (z := 2 * t')
        rwa [show s ^ 2 + t' * (2 * t') = s ^ 2 + 2 * t' ^ 2 by ring] at this
      exact h2.mul_left h3
    have hkey' : (g : ℤ) * (s ^ 2 + 2 * t' ^ 2) = 2 * t' * a := by
      have ht'pos : 0 < t' := by omega
      rw [ht2] at hkey
      have : (2 : ℤ) * ((g : ℤ) * (s ^ 2 + 2 * t' ^ 2) - 2 * t' * a) = 0 := by
        linear_combination hkey
      rcases mul_eq_zero.1 this with h0 | h0
      · norm_num at h0
      · linarith
    obtain ⟨q, hq⟩ := hX.dvd_of_dvd_mul_right (⟨a, hkey'⟩ : 2 * t' ∣ (g : ℤ) * (s ^ 2 + 2 * t' ^ 2))
    have ht'pos : 0 < t' := by omega
    have hq0 : 0 < q := by
      have : 0 < 2 * t' * q := hq ▸ hg0'
      exact pos_of_mul_pos_right this (by positivity)
    have ha' : a = q * (s ^ 2 + 2 * t' ^ 2) := by
      rw [hq] at hkey'
      have : (2 * t') * (a - q * (s ^ 2 + 2 * t' ^ 2)) = 0 := by linear_combination -hkey'
      rcases mul_eq_zero.1 this with h0 | h0
      · omega
      · linarith
    have hb' : b = 2 * q * s * t' := by rw [hs, hq]; ring
    exact ⟨q, s, t', hq0, hso, hc1.symm, ha', hb', finish q s t' hq0 ha' hb'⟩
  · have hX : IsCoprime (2 * t) (t ^ 2 + 2 * s ^ 2) := by
      have h2 : IsCoprime 2 (t ^ 2 + 2 * s ^ 2) :=
        ((hto.pow).add_even (even_two_mul _)).isCoprime_two.symm
      have h3 : IsCoprime t (t ^ 2 + 2 * s ^ 2) := by
        have h4 : IsCoprime t (2 * s ^ 2) :=
          hto.isCoprime_two.mul_right (hcop.pow_right (n := 2))
        have := isCoprime_add_mul h4 (z := t)
        rwa [show 2 * s ^ 2 + t * t = t ^ 2 + 2 * s ^ 2 by ring] at this
      exact h2.mul_left h3
    obtain ⟨q, hq⟩ := hX.dvd_of_dvd_mul_right (⟨a, hkey⟩ : 2 * t ∣ (g : ℤ) * (t ^ 2 + 2 * s ^ 2))
    have hq0 : 0 < q := by
      have : 0 < 2 * t * q := hq ▸ hg0'
      exact pos_of_mul_pos_right this (by positivity)
    have ha' : a = q * (t ^ 2 + 2 * s ^ 2) := by
      rw [hq] at hkey
      have : (2 * t) * (a - q * (t ^ 2 + 2 * s ^ 2)) = 0 := by linear_combination -hkey
      rcases mul_eq_zero.1 this with h0 | h0
      · omega
      · linarith
    have hb' : b = 2 * q * t * s := by rw [hs, hq]; ring
    exact ⟨q, t, s, hq0, hto, hcop, ha', hb', finish q t s hq0 ha' hb'⟩

/-- **(6.1) without the arithmetic of `ℤ[√2]`**: for two departures of the same trace,
`σZZ̄' = q(m + n√2)²` with `q > 0`, `m` odd and `gcd(m, n) = 1`. -/
theorem pair_square {σ S c d u c' d' u' : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : 0 < S)
    (h : IsDeparture σ S c d u) (h' : IsDeparture σ S c' d' u') :
    ∃ q m n : ℤ, 0 < q ∧ Odd m ∧ IsCoprime m n ∧
      σ * (c * c' - 2 * d * d') = q * (m ^ 2 + 2 * n ^ 2) ∧
      σ * (d * c' - d' * c) = 2 * q * m * n ∧
      S * u * u' = q * |m ^ 2 - 2 * n ^ 2| := by
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have ha := pair_A_pos hσ hS h h'
  have hk : 0 < S * u * u' := by have := h.pos_u; have := h'.pos_u; positivity
  have hnorm : (σ * (c * c' - 2 * d * d')) ^ 2 - 2 * (σ * (d * c' - d' * c)) ^ 2 =
      (S * u * u') ^ 2 := by
    linear_combination σ ^ 2 * (c ^ 2 - 2 * d ^ 2) * h'.trace +
      σ ^ 2 * (σ * S * u' ^ 2) * h.trace + (σ ^ 2 + 1) * S ^ 2 * u ^ 2 * u' ^ 2 * hσ2
  exact square_form ha hk hnorm

/-- Condition (1): `K₁ = q|mn|`. -/
lemma K1_pair {σ c d u c' d' u' q m n : ℤ} (hσ : σ = 1 ∨ σ = -1) (hq : 0 < q)
    (hb : σ * (d * c' - d' * c) = 2 * q * m * n) :
    K1 (c, d, u) (c', d', u') = ((q * |m * n| : ℤ) : ℝ) := by
  unfold K1
  dsimp only
  have : |d * c' - d' * c| = 2 * (q * |m * n|) := by
    have e : |σ * (d * c' - d' * c)| = |d * c' - d' * c| := by
      rw [abs_mul]; rcases hσ with rfl | rfl <;> simp
    rw [← e, hb, show 2 * q * m * n = (2 * q) * (m * n) by ring, abs_mul,
      abs_of_pos (by positivity : (0 : ℤ) < 2 * q)]
    ring
  rw [← Int.cast_abs, this]
  push_cast
  ring

lemma odd_cast4 {x : ℤ} (hx : Odd x) : (x : ZMod 4) = 1 ∨ (x : ZMod 4) = 3 := by
  obtain ⟨i, rfl⟩ := hx
  push_cast
  generalize (i : ZMod 4) = j
  revert j
  decide

lemma zmod4_key : ∀ c c' u u' : ZMod 4, (c = 1 ∨ c = 3) → (c' = 1 ∨ c' = 3) →
    (u = 1 ∨ u = 3) → (u' = 1 ∨ u' = 3) → (c * c' - 2 - 3 * u * u' = 0 ↔ c * u = c' * u') := by
  decide

/-- Condition (2): `m² > 2n²` iff `cu ≡ c'u' mod 4` (equal bits `e = e'`). -/
theorem pair_mod_four {σ S c d u c' d' u' q m n : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (h : IsDeparture σ S c d u) (h' : IsDeparture σ S c' d' u') (hm : Odd m)
    (ha : σ * (c * c' - 2 * d * d') = q * (m ^ 2 + 2 * n ^ 2))
    (hk : S * u * u' = q * |m ^ 2 - 2 * n ^ 2|) :
    2 * n ^ 2 < m ^ 2 ↔ c * u ≡ c' * u' [ZMOD 4] := by
  have hqodd : Odd q := by
    have hσo : Odd σ := by rcases hσ with rfl | rfl <;> decide
    have : Odd (σ * (c * c' - 2 * d * d')) :=
      hσo.mul ((h.odd_c.mul h'.odd_c).sub_even ((even_two_mul d).mul_right d'))
    rw [ha] at this
    exact (Int.odd_mul.1 this).1
  have hne : m ^ 2 ≠ 2 * n ^ 2 := fun e => by
    have := hm.pow (n := 2)
    rw [e] at this
    exact (Int.not_even_iff_odd.2 this) (even_two_mul _)
  have key : (4 : ℤ) ∣ σ * (c * c' - 2 * d * d') - S * u * u' ↔ 2 * n ^ 2 < m ^ 2 := by
    rw [ha, hk]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [abs_of_neg (by linarith)]
      have : q * (m ^ 2 + 2 * n ^ 2) - q * (-(m ^ 2 - 2 * n ^ 2)) = 2 * (q * m ^ 2) := by ring
      rw [this]
      obtain ⟨j, hj⟩ := hqodd.mul (hm.pow (n := 2))
      rw [hj]
      constructor
      · intro hd; omega
      · intro h'; linarith
    · rw [abs_of_pos (by linarith)]
      have : q * (m ^ 2 + 2 * n ^ 2) - q * (m ^ 2 - 2 * n ^ 2) = 4 * (q * n ^ 2) := by ring
      rw [this]
      exact ⟨fun _ => hgt, fun _ => dvd_mul_right _ _⟩
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have e : σ * (σ * (c * c' - 2 * d * d') - S * u * u') =
      c * c' - 2 * d * d' - σ * S * u * u' := by
    linear_combination (c * c' - 2 * d * d') * hσ2
  have hdvdσ : (4 : ℤ) ∣ σ * (c * c' - 2 * d * d') - S * u * u' ↔
      (4 : ℤ) ∣ σ * (σ * (c * c' - 2 * d * d') - S * u * u') := by
    rcases hσ with rfl | rfl
    · simp
    · simp only [neg_one_mul, dvd_neg]
  rw [← key, hdvdσ, e]
  have h8 := trace_mod_eight h
  have hu := (trace_odd h).2
  have hu' := (trace_odd h').2
  generalize σ * S = P at h8 ⊢
  have e1 : (4 : ℤ) ∣ c * c' - 2 * d * d' - P * u * u' ↔
      ((c * c' - 2 * d * d' - P * u * u' : ℤ) : ZMod 4) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).symm
  have e2 : c * u ≡ c' * u' [ZMOD 4] ↔ ((c * u : ℤ) : ZMod 4) = ((c' * u' : ℤ) : ZMod 4) :=
    (ZMod.intCast_eq_intCast_iff _ _ 4).symm
  rw [e1, e2]
  push_cast
  have hP : (P : ZMod 4) = 3 := by
    have : P = 4 * (2 * (P / 8) + 1) + 3 := by omega
    rw [this]
    push_cast
    generalize ((P / 8 : ℤ) : ZMod 4) = y
    revert y
    decide
  have hdd : (2 : ZMod 4) * d * d' = 2 := by
    obtain ⟨i, hi⟩ := h.odd_d
    obtain ⟨j, hj⟩ := h'.odd_d
    rw [hi, hj]
    push_cast
    generalize (i : ZMod 4) = x
    generalize (j : ZMod 4) = y
    revert x y
    decide
  rw [hdd, hP]
  exact zmod4_key _ _ _ _ (odd_cast4 h.odd_c) (odd_cast4 h'.odd_c) (odd_cast4 hu) (odd_cast4 hu')

lemma zmod5_key : ∀ c d u P : ZMod 5, (P = 1 ∨ P = 4) → c * (c - d) * (c + d) ≠ 0 →
    c ^ 2 - 2 * d ^ 2 = P * u ^ 2 → d = 0 := by
  decide

/-- If `σS ≡ ±1 mod 5` then `5 ∣ d` (the slope `d/c` is `0` modulo `5`). -/
lemma five_dvd_d {σ S c d u : ℤ} (h : IsDeparture σ S c d u)
    (h5 : σ * S % 5 = 1 ∨ σ * S % 5 = 4) : (5 : ℤ) ∣ d := by
  have htr := h.trace
  have hfive := h.five
  generalize σ * S = P at htr h5
  have hP : (P : ZMod 5) = 1 ∨ (P : ZMod 5) = 4 := by
    rcases h5 with h5 | h5
    · left
      have : P = 5 * (P / 5) + 1 := by omega
      rw [this]
      push_cast
      generalize ((P / 5 : ℤ) : ZMod 5) = y
      revert y
      decide
    · right
      have : P = 5 * (P / 5) + 4 := by omega
      rw [this]
      push_cast
      generalize ((P / 5 : ℤ) : ZMod 5) = y
      revert y
      decide
  have hc : (c : ZMod 5) * (c - d) * (c + d) ≠ 0 := by
    intro h0
    apply hfive
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (c * (c - d) * (c + d)) 5).1 (by push_cast; exact h0)
    exact_mod_cast this
  have ht5 : (c : ZMod 5) ^ 2 - 2 * (d : ZMod 5) ^ 2 = (P : ZMod 5) * (u : ZMod 5) ^ 2 := by
    have := congrArg (Int.cast : ℤ → ZMod 5) htr
    push_cast at this
    exact this
  have := zmod5_key _ _ _ _ hP hc ht5
  have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd d 5).1 this
  exact_mod_cast h'

/-- Condition (5): if `σS ≡ ±1 mod 5`, then `5 ∣ mn`. -/
theorem pair_five {σ S c d u c' d' u' q m n : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (h : IsDeparture σ S c d u) (h' : IsDeparture σ S c' d' u')
    (h5 : σ * S % 5 = 1 ∨ σ * S % 5 = 4)
    (ha : σ * (c * c' - 2 * d * d') = q * (m ^ 2 + 2 * n ^ 2))
    (hb : σ * (d * c' - d' * c) = 2 * q * m * n) : (5 : ℤ) ∣ m * n := by
  have hp5 : Prime (5 : ℤ) := Int.prime_ofNat_iff.2 Nat.prime_five
  have hd := five_dvd_d h h5
  have hd' := five_dvd_d h' h5
  have h5c : ¬ (5 : ℤ) ∣ c := fun hc => h.five (Dvd.dvd.mul_right (Dvd.dvd.mul_right hc _) _)
  have h5c' : ¬ (5 : ℤ) ∣ c' := fun hc => h'.five (Dvd.dvd.mul_right (Dvd.dvd.mul_right hc _) _)
  have hB : (5 : ℤ) ∣ 2 * q * (m * n) := by
    rw [show 2 * q * (m * n) = 2 * q * m * n by ring, ← hb]
    exact Dvd.dvd.mul_left (dvd_sub (Dvd.dvd.mul_right hd _) (Dvd.dvd.mul_right hd' _)) _
  have hq : ¬ (5 : ℤ) ∣ q := by
    intro hq
    have h1 : (5 : ℤ) ∣ σ * (c * c' - 2 * d * d') := by
      rw [ha]; exact Dvd.dvd.mul_right hq _
    have h2 : (5 : ℤ) ∣ c * c' - 2 * d * d' := by
      rcases hσ with rfl | rfl
      · simpa using h1
      · rwa [neg_one_mul, dvd_neg] at h1
    have h3 : (5 : ℤ) ∣ c * c' := by
      have := dvd_add h2 (Dvd.dvd.mul_right (Dvd.dvd.mul_left hd 2) d')
      rwa [show c * c' - 2 * d * d' + 2 * d * d' = c * c' by ring] at this
    rcases hp5.dvd_or_dvd h3 with h4 | h4
    · exact h5c h4
    · exact h5c' h4
  rcases hp5.dvd_or_dvd hB with h4 | h4
  · rcases hp5.dvd_or_dvd h4 with h6 | h6
    · norm_num at h6
    · exact absurd h6 hq
  · exact h4

lemma isCoprime_sum_prod {m n : ℤ} (hm : Odd m) (hmn : IsCoprime m n) :
    IsCoprime (m ^ 2 + 2 * n ^ 2) (2 * m * n) := by
  have h2 : IsCoprime (m ^ 2 + 2 * n ^ 2) 2 :=
    ((hm.pow).add_even (even_two_mul _)).isCoprime_two
  have hm' : IsCoprime (m ^ 2 + 2 * n ^ 2) m := by
    have h4 : IsCoprime m (2 * n ^ 2) :=
      hm.isCoprime_two.mul_right (hmn.pow_right (n := 2))
    have := isCoprime_add_mul h4 (z := m)
    rw [show 2 * n ^ 2 + m * m = m ^ 2 + 2 * n ^ 2 by ring] at this
    exact this.symm
  have hn' : IsCoprime (m ^ 2 + 2 * n ^ 2) n := by
    have := isCoprime_add_mul (hmn.symm.pow_right (n := 2)) (z := 2 * n)
    rw [show m ^ 2 + n * (2 * n) = m ^ 2 + 2 * n ^ 2 by ring] at this
    exact this.symm
  exact (h2.mul_right hm').mul_right hn'

/-- **Corollary 6.2, lower bounds for equal labels**: two distinct departures of trace `S` with the
same label (`S ∣ cd' − c'd`, i.e. `ρ_p = ρ'_p` for every `p ∣ S`, and `cu ≡ c'u' mod 4`) have
`K₁ ≥ 3S`, and `K₁ ≥ 5S` when `σS ≡ ±1 mod 5`. -/
theorem equal_labels_lower {σ S c d u c' d' u' : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : 0 < S)
    (h : IsDeparture σ S c d u) (h' : IsDeparture σ S c' d' u')
    (hne : (c, d) ≠ (c', d')) (hρ : S ∣ c * d' - c' * d) (he : c * u ≡ c' * u' [ZMOD 4]) :
    3 * (S : ℝ) ≤ K1 (c, d, u) (c', d', u') ∧
      (σ * S % 5 = 1 ∨ σ * S % 5 = 4 → 5 * (S : ℝ) ≤ K1 (c, d, u) (c', d', u')) := by
  obtain ⟨q, m, n, hq, hm, hmn, ha, hb, hk⟩ := pair_square hσ hS h h'
  rw [K1_pair hσ hq hb]
  have hgt : 2 * n ^ 2 < m ^ 2 := (pair_mod_four hσ h h' hm ha hk).2 he
  have hn0 : n ≠ 0 := by
    rintro rfl
    have hb0 : σ * (d * c' - d' * c) = 0 := by rw [hb]; ring
    have hb1 : d * c' - c * d' = 0 := by
      rcases hσ with rfl | rfl
      · linarith
      · linarith
    have hc := h.pos_d.trans h.lt_c
    have hc' := h'.pos_d.trans h'.lt_c
    obtain ⟨e1, e2⟩ := eq_of_cross_eq_zero hc hc' h.cop h'.cop hb1
    exact hne (by rw [e1, e2])
  -- `S ∣ q`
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
  have hSq' : S ≤ q := Int.le_of_dvd hq hSq
  have hn1 : 1 ≤ |n| := Int.one_le_abs hn0
  have hm3 : 3 ≤ |m| := by
    obtain ⟨j, hj⟩ := odd_abs.2 hm
    have hm0 := abs_nonneg m
    by_contra hlt
    have h1 : |m| = 1 := by omega
    have : m ^ 2 = 1 := by rw [← sq_abs, h1]; norm_num
    have : 1 ≤ n ^ 2 := by rw [← sq_abs]; nlinarith
    linarith
  have hmn3 : 3 ≤ |m * n| := by
    rw [abs_mul]; nlinarith
  constructor
  · have : 3 * S ≤ q * |m * n| := by nlinarith
    exact_mod_cast this
  · intro h5
    have h5mn := pair_five hσ h h' h5 ha hb
    have hpos : 0 < |m * n| := by positivity
    have : 5 ≤ |m * n| := Int.le_of_dvd hpos ((dvd_abs _ _).2 h5mn)
    have : 5 * S ≤ q * |m * n| := by nlinarith
    exact_mod_cast this

end ConicFarey
