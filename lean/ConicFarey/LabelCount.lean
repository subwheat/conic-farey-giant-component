import ConicFarey.PairLocal
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Set.Card

/-!
# Brick Q33: §6, Corollary 6.2: the labels and their number

For a trace `S = n` (squarefree, prime factors `≡ ±1 mod 8`):

* `label_of_departure`: every departure `(c, d)` of trace `S` has a label: `d` is invertible
  modulo `S` and `c ≡ x d` for a unique square root `x` of `2` modulo `S`;
* `card_sqrt_two`: there are exactly `2^{ω(S)}` square roots of `2` modulo `S`
  (two modulo each prime, Chinese remainder theorem);
* `card_labels`: there are exactly `2^{1+ω(S)}` labels `(e mod 4, x)`, `e` odd;
* `labels_occur`: every label occurs, with depth `u = 1` (from `label_exists`).
-/

namespace ConicFarey

/-- Two square roots of `2` modulo an odd prime `p ≡ ±1 mod 8`. -/
lemma card_sqrt_two_prime {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 1 ∨ p % 8 = 7) :
    Nat.card {x : ZMod p // x ^ 2 = 2} = 2 := by
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at h8
  obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_two_iff hp2).2 h8
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
  have hr0 : r ≠ 0 := by rintro rfl; exact h2 (by simpa using hr)
  have hne : r ≠ -r := by
    intro h
    have : (2 : ZMod p) * r = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h' | h'
    · exact h2 h'
    · exact hr0 h'
  have hset : {x : ZMod p | x ^ 2 = 2} = {r, -r} := by
    ext x
    show x ^ 2 = 2 ↔ x = r ∨ x = -r
    rw [hr, ← sq, sq_eq_sq_iff_eq_or_eq_neg]
  rw [show Nat.card {x : ZMod p // x ^ 2 = 2} = Nat.card ({x : ZMod p | x ^ 2 = 2} : Set (ZMod p))
    from rfl, Nat.card_coe_set_eq, hset, Set.ncard_pair hne]

/-- Square roots of `2` modulo a coprime product. -/
lemma card_sqrt_two_mul {m n : ℕ} (h : m.Coprime n) :
    Nat.card {x : ZMod (m * n) // x ^ 2 = 2} =
      Nat.card {x : ZMod m // x ^ 2 = 2} * Nat.card {x : ZMod n // x ^ 2 = 2} := by
  let e := ZMod.chineseRemainder h
  have e1 : {x : ZMod (m * n) // x ^ 2 = 2} ≃ {y : ZMod m × ZMod n // y ^ 2 = 2} :=
    e.toEquiv.subtypeEquiv fun x => by
      show x ^ 2 = 2 ↔ e x ^ 2 = 2
      rw [← map_pow, ← map_ofNat e 2, e.injective.eq_iff]
  have e2 : {y : ZMod m × ZMod n // y ^ 2 = 2} ≃
      {y : ZMod m × ZMod n // y.1 ^ 2 = 2 ∧ y.2 ^ 2 = 2} :=
    Equiv.subtypeEquivRight fun y => by
      rw [Prod.ext_iff, Prod.pow_fst, Prod.pow_snd, Prod.fst_ofNat, Prod.snd_ofNat]
  rw [Nat.card_congr (e1.trans (e2.trans (Equiv.subtypeProdEquivProd
    (p := fun a : ZMod m => a ^ 2 = 2) (q := fun b : ZMod n => b ^ 2 = 2)))), Nat.card_prod]

/-- **There are `2^{ω(S)}` square roots of `2` modulo a trace `S`.** -/
theorem card_sqrt_two (n : ℕ) (hsq : Squarefree n)
    (h8 : ∀ p : ℕ, p.Prime → p ∣ n → p % 8 = 1 ∨ p % 8 = 7) :
    Nat.card {x : ZMod n // x ^ 2 = 2} = 2 ^ n.primeFactors.card := by
  induction n using induction_on_primes with
  | zero => exact absurd hsq not_squarefree_zero
  | one =>
    rw [Nat.primeFactors_one, Finset.card_empty, pow_zero, Nat.card_eq_one_iff_exists]
    exact ⟨⟨0, Subsingleton.elim _ _⟩, fun y => Subtype.ext (Subsingleton.elim _ _)⟩
  | prime_mul p a hp ih =>
    have hpa : ¬ p ∣ a := by
      intro hd
      have := hsq p (mul_dvd_mul_left p hd)
      exact hp.one_lt.ne' (Nat.isUnit_iff.1 this)
    have hcop : p.Coprime a := (Nat.Prime.coprime_iff_not_dvd hp).2 hpa
    have ha0 : a ≠ 0 := by rintro rfl; exact hpa (dvd_zero p)
    rw [card_sqrt_two_mul hcop, card_sqrt_two_prime hp (h8 p hp (dvd_mul_right p a)),
      ih (Squarefree.of_mul_right hsq) (fun q hq hqa => h8 q hq (Dvd.dvd.mul_left hqa p)),
      hcop.primeFactors_mul, Finset.card_union_of_disjoint hcop.disjoint_primeFactors,
      hp.primeFactors, Finset.card_singleton, pow_add, pow_one]

/-- **There are `2^{1+ω(S)}` labels**: a bit `e ∈ {1, 3} mod 4` and a square root of `2` mod `S`. -/
theorem card_labels (n : ℕ) (hsq : Squarefree n)
    (h8 : ∀ p : ℕ, p.Prime → p ∣ n → p % 8 = 1 ∨ p % 8 = 7) :
    Nat.card ({e : ZMod 4 // e = 1 ∨ e = 3} × {x : ZMod n // x ^ 2 = 2}) =
      2 ^ (1 + n.primeFactors.card) := by
  rw [Nat.card_prod, card_sqrt_two n hsq h8, pow_add, pow_one, Nat.card_eq_fintype_card]
  rfl

/-- **Every departure has a label**: `c ≡ x d mod S` with `x² = 2` in `ZMod S`. -/
theorem label_of_departure {σ c d u : ℤ} {n : ℕ} (h : IsDeparture σ n c d u) :
    ∃ x : ZMod n, x ^ 2 = 2 ∧ (c : ZMod n) = x * d := by
  obtain ⟨a, b, hab⟩ := h.cop.pow_left (m := 2)
  have hw : (d : ZMod n) * (2 * (a : ZMod n) * d + b) = 1 := by
    have e : ((a * σ * u ^ 2 * n + (2 * a * d + b) * d : ℤ) : ZMod n) = 1 := by
      rw [show a * σ * u ^ 2 * n + (2 * a * d + b) * d = 1 by
        linear_combination hab - a * h.trace]
      simp
    push_cast at e
    rw [ZMod.natCast_self] at e
    linear_combination e
  have hc2 : (c : ZMod n) ^ 2 = 2 * (d : ZMod n) ^ 2 := by
    have e : ((c ^ 2 : ℤ) : ZMod n) = ((2 * d ^ 2 + σ * n * u ^ 2 : ℤ) : ZMod n) := by
      rw [show c ^ 2 = 2 * d ^ 2 + σ * n * u ^ 2 by linear_combination h.trace]
    push_cast at e
    rw [ZMod.natCast_self] at e
    linear_combination e
  refine ⟨c * (2 * (a : ZMod n) * d + b), ?_, ?_⟩
  · rw [mul_pow, hc2]
    linear_combination (2 * (d : ZMod n) * (2 * (a : ZMod n) * d + b) + 2) * hw
  · linear_combination -(c : ZMod n) * hw

/-- **Every label occurs** (Corollary 6.2), with depth `u = 1`. -/
theorem labels_occur (n : ℕ) (hn : 0 < n) (hsq : Squarefree n)
    (h8 : ∀ p : ℕ, p.Prime → p ∣ n → p % 8 = 1 ∨ p % 8 = 7) {e : ℤ} (he : Odd e)
    (x : ZMod n) (hx : x ^ 2 = 2) :
    ∃ σ c d : ℤ, (σ = 1 ∨ σ = -1) ∧ IsDeparture σ n c d 1 ∧ (c : ZMod n) = x * d ∧
      c ≡ e [ZMOD 4] := by
  have : NeZero n := ⟨hn.ne'⟩
  have hsqZ : Squarefree (n : ℤ) := Int.squarefree_natCast.2 hsq
  have hR : (n : ℤ) ∣ (x.val : ℤ) ^ 2 - 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, hx, sub_self]
  obtain ⟨σ, c, d, hσ, hdep, hcR, hce⟩ := label_exists (by exact_mod_cast hn) hsqZ
    (fun p hp hpn => h8 p hp (by exact_mod_cast hpn)) hR he
  refine ⟨σ, c, d, hσ, hdep, ?_, hce⟩
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).2 hcR
  push_cast at this
  rw [ZMod.natCast_zmod_val] at this
  linear_combination this

end ConicFarey
