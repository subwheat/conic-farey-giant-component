import ConicFarey.KminExamples
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Brick Q28: §6, the prime factors of a trace

`trace_prime_mod_eight`: every prime factor `p` of a trace `S` satisfies `p ≡ ±1 mod 8`, since `S`
is odd and `c² ≡ 2d² mod p` with `p ∤ d`, so `2` is a square modulo `p` (second supplementary law,
`ZMod.exists_sq_eq_two_iff`).  This is the "only if" half of the last sentence of Corollary 6.2.
-/

namespace ConicFarey

/-- Every prime factor of a trace is `≡ ±1 mod 8` (`2` is a square modulo `p`). -/
theorem trace_prime_mod_eight {σ S c d u : ℤ} (h : IsDeparture σ S c d u)
    {p : ℕ} (hp : p.Prime) (hpS : (p : ℤ) ∣ S) : p % 8 = 1 ∨ p % 8 = 7 := by
  haveI := Fact.mk hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Int.not_even_iff_odd.2 (trace_odd h).1)
      (even_iff_two_dvd.2 (dvd_mul_of_dvd_right (by exact_mod_cast hpS) σ))
  rw [← ZMod.exists_sq_eq_two_iff hp2]
  have htr : (c : ZMod p) ^ 2 = 2 * (d : ZMod p) ^ 2 := by
    have : ((c ^ 2 - 2 * d ^ 2 : ℤ) : ZMod p) = 0 := by
      rw [h.trace, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Dvd.dvd.mul_right (dvd_mul_of_dvd_right hpS σ) _
    push_cast at this
    linear_combination this
  have hd : (d : ZMod p) ≠ 0 := by
    intro hd0
    rw [hd0] at htr
    have hc0 : (c : ZMod p) = 0 := by simpa using htr
    have hpc := (ZMod.intCast_zmod_eq_zero_iff_dvd c p).1 hc0
    have hpd := (ZMod.intCast_zmod_eq_zero_iff_dvd d p).1 hd0
    have hu := h.cop.isUnit_of_dvd' hpc hpd
    exact hp.one_lt.ne' (by simpa using Int.isUnit_iff_natAbs_eq.1 hu)
  exact ⟨(c : ZMod p) / d, by
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hd hd)]
    linear_combination -htr⟩

end ConicFarey
