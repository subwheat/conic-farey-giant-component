/-
Step 2b: primitive vectors by Möbius inversion.

For any finite set `A` of pairs `(Q, P)` with `1 ≤ Q ≤ D`, the number of primitive pairs
(`gcd(|P|, Q) = 1`) in `A` is `∑_{d ≤ D} μ(d) · #{x ∈ A : d ∣ Q, d ∣ P}`. Combined with the
lattice count of `Lattice.lean` (applied to the region dilated by `1/d`) this gives the
density `6/π²` of primitive vectors used in Steps 2 and 4.
-/
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Zeta

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ConicFarey

/-- `∑_{d ≤ D} μ(d) [d ∣ g] = [g = 1]` for `1 ≤ g ≤ D`. -/
lemma sum_moebius_dvd {g D : ℕ} (hg : 0 < g) (hgD : g ≤ D) :
    (∑ d ∈ Icc 1 D, if d ∣ g then (μ d : ℤ) else 0) = if g = 1 then 1 else 0 := by
  have hdiv : (∑ d ∈ Icc 1 D, if d ∣ g then (μ d : ℤ) else 0) = ∑ d ∈ g.divisors, (μ d : ℤ) := by
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨-, h⟩; exact ⟨h, hg.ne'⟩
    · rintro ⟨h, -⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h hg, (Nat.le_of_dvd hg h).trans hgD⟩, h⟩
  rw [hdiv]
  have := congrArg (fun f : ArithmeticFunction ℤ => f g) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply, ArithmeticFunction.one_apply] at this
  exact this

/-- **Möbius count of primitive pairs.** -/
theorem card_primitive_eq (A : Finset (ℕ × ℤ)) {D : ℕ}
    (hA : ∀ x ∈ A, 0 < x.1 ∧ x.1 ≤ D) :
    ((A.filter fun x => Nat.gcd x.2.natAbs x.1 = 1).card : ℤ) =
      ∑ d ∈ Icc 1 D, (μ d : ℤ) * (A.filter fun x => d ∣ x.1 ∧ (d : ℤ) ∣ x.2).card := by
  rw [card_filter]
  push_cast
  have hpt : ∀ x ∈ A, (if Nat.gcd x.2.natAbs x.1 = 1 then (1 : ℤ) else 0) =
      ∑ d ∈ Icc 1 D, if d ∣ x.1 ∧ (d : ℤ) ∣ x.2 then (μ d : ℤ) else 0 := by
    intro x hx
    obtain ⟨h0, hD⟩ := hA x hx
    have hg : 0 < Nat.gcd x.2.natAbs x.1 := Nat.gcd_pos_of_pos_right _ h0
    have hgD : Nat.gcd x.2.natAbs x.1 ≤ D := (Nat.gcd_le_right _ h0).trans hD
    rw [← sum_moebius_dvd hg hgD]
    refine sum_congr rfl fun d _ => ?_
    have : d ∣ Nat.gcd x.2.natAbs x.1 ↔ d ∣ x.1 ∧ (d : ℤ) ∣ x.2 := by
      rw [Nat.dvd_gcd_iff, Int.natCast_dvd]; tauto
    simp only [this]
  rw [sum_congr rfl hpt, sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [card_filter]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

end ConicFarey
