/-
`∑ μ(d)/d² = 6/π²`, from `L(ζ, 2) L(μ, 2) = 1` and `ζ(2) = π²/6` (Mathlib).
-/
import ConicFarey.Density
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

open scoped LSeries.notation ArithmeticFunction.Moebius
open Real

namespace ConicFarey

theorem cMoeb_eq : cMoeb = 6 / π ^ 2 := by
  have h := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius (s := 2) (by norm_num)
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta (by norm_num), riemannZeta_two] at h
  have hL : ((cMoeb : ℝ) : ℂ) = L ↗μ 2 := by
    unfold cMoeb LSeries
    rw [Complex.ofReal_tsum]
    congr 1
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn.ne']
      have : ((n : ℂ) ^ (2 : ℂ)) = (n : ℂ) ^ (2 : ℕ) := by
        rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
      rw [this]; push_cast; rfl
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hc : ((cMoeb : ℝ) : ℂ) = ((6 / π ^ 2 : ℝ) : ℂ) := by
    rw [hL]
    push_cast
    field_simp at h ⊢
    linear_combination h
  exact_mod_cast hc

/-- **Density 6/π².** -/
theorem tendsto_primitive_sector_six {α β : ℝ} (hαβ : α ≤ β) :
    Filter.Tendsto (fun n : ℕ =>
      (((sector α β n).filter fun x => Nat.gcd x.2.natAbs x.1 = 1).card : ℝ) / (n : ℝ) ^ 2)
      Filter.atTop (nhds ((β - α) / 2 * (6 / π ^ 2))) := by
  rw [← cMoeb_eq]; exact tendsto_primitive_sector hαβ

end ConicFarey
