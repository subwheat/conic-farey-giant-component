/-
Brick B of the weighted Poisson lemma (Lemma 3.1, Step 1 of the paper):
separation of contacts.

A contact of `θ` is a fraction `P/Q` (with `Q ≥ 1`) different from `θ` with
`|θ - P/Q| ≤ c / Q^2`; in the paper `c = a * w(Q,P) / L ≤ a * w̄ / L`.
We prove: two distinct contacts with `Q₁ ≤ Q₂` satisfy `Q₁ ≤ 2 c Q₂`; a contact of
`θ = p/q` satisfies `Q ≤ c q`; and for `c < 1/4` two distinct contacts never lie in
the same dyadic block `[2^j, 2^(j+1))`, i.e. `Nat.log 2 Q` is injective on contacts.
-/
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace ConicFarey

/-- Two distinct fractions with positive denominators are at distance at least
`1 / (Q₁ Q₂)`. -/
lemma one_div_le_abs_sub {P₁ P₂ : ℤ} {Q₁ Q₂ : ℕ} (h₁ : 0 < Q₁) (h₂ : 0 < Q₂)
    (hne : (P₁ : ℝ) / Q₁ ≠ (P₂ : ℝ) / Q₂) :
    1 / ((Q₁ : ℝ) * Q₂) ≤ |(P₁ : ℝ) / Q₁ - (P₂ : ℝ) / Q₂| := by
  have hQ₁ : (0 : ℝ) < Q₁ := by exact_mod_cast h₁
  have hQ₂ : (0 : ℝ) < Q₂ := by exact_mod_cast h₂
  have hdiff : (P₁ : ℝ) / Q₁ - (P₂ : ℝ) / Q₂ = ((P₁ * Q₂ - P₂ * Q₁ : ℤ) : ℝ) / (Q₁ * Q₂) := by
    push_cast; field_simp
  have hint : (P₁ * Q₂ - P₂ * Q₁ : ℤ) ≠ 0 := by
    intro h
    apply hne
    have : (P₁ : ℝ) * Q₂ = P₂ * Q₁ := by exact_mod_cast sub_eq_zero.mp h
    field_simp; linarith
  have h1 : (1 : ℝ) ≤ |((P₁ * Q₂ - P₂ * Q₁ : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hint
  rw [hdiff, abs_div, abs_of_pos (mul_pos hQ₁ hQ₂)]
  exact div_le_div_of_nonneg_right h1 (mul_pos hQ₁ hQ₂).le

/-- **Separation.** Two distinct contacts `s₁ = P₁/Q₁`, `s₂ = P₂/Q₂` of `θ` with
`Q₁ ≤ Q₂` and parameter `c` satisfy `Q₁ ≤ 2 c Q₂`. -/
theorem contact_sep {θ c : ℝ} {P₁ P₂ : ℤ} {Q₁ Q₂ : ℕ} (h₁ : 0 < Q₁) (h₂ : 0 < Q₂)
    (hle : Q₁ ≤ Q₂) (hne : (P₁ : ℝ) / Q₁ ≠ (P₂ : ℝ) / Q₂)
    (hc₁ : |θ - (P₁ : ℝ) / Q₁| ≤ c / (Q₁ : ℝ) ^ 2)
    (hc₂ : |θ - (P₂ : ℝ) / Q₂| ≤ c / (Q₂ : ℝ) ^ 2) :
    (Q₁ : ℝ) ≤ 2 * c * Q₂ := by
  have hQ₁ : (0 : ℝ) < Q₁ := by exact_mod_cast h₁
  have hQ₂ : (0 : ℝ) < Q₂ := by exact_mod_cast h₂
  have hle' : (Q₁ : ℝ) ≤ Q₂ := by exact_mod_cast hle
  have hlow := one_div_le_abs_sub h₁ h₂ hne
  have htri : |(P₁ : ℝ) / Q₁ - (P₂ : ℝ) / Q₂| ≤ c / (Q₁ : ℝ) ^ 2 + c / (Q₂ : ℝ) ^ 2 := by
    calc |(P₁ : ℝ) / Q₁ - (P₂ : ℝ) / Q₂|
        = |(θ - (P₂ : ℝ) / Q₂) - (θ - (P₁ : ℝ) / Q₁)| := by ring_nf
      _ ≤ |θ - (P₂ : ℝ) / Q₂| + |θ - (P₁ : ℝ) / Q₁| := abs_sub _ _
      _ ≤ c / (Q₁ : ℝ) ^ 2 + c / (Q₂ : ℝ) ^ 2 := by linarith
  have hc0 : 0 ≤ c := by
    have := (abs_nonneg _).trans hc₁
    exact (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => by nlinarith [h.2, sq_pos_of_pos hQ₁])
  have hcQ : c / (Q₂ : ℝ) ^ 2 ≤ c / (Q₁ : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left hc0 (by positivity) (by nlinarith)
  have h2c : 2 * c / (Q₁ : ℝ) ^ 2 = c / (Q₁ : ℝ) ^ 2 + c / (Q₁ : ℝ) ^ 2 := by ring
  have key : 1 / ((Q₁ : ℝ) * Q₂) ≤ 2 * c / (Q₁ : ℝ) ^ 2 := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at key
  -- key : 1 * Q₁^2 ≤ 2 c * (Q₁ * Q₂)
  nlinarith

/-- A contact of `θ = p/q` (in lowest terms or not, `θ ≠ P/Q`) has `Q ≤ c q`. -/
theorem contact_height {c : ℝ} {p P : ℤ} {q Q : ℕ} (hq : 0 < q) (hQ : 0 < Q)
    (hne : (p : ℝ) / q ≠ (P : ℝ) / Q)
    (hc : |(p : ℝ) / q - (P : ℝ) / Q| ≤ c / (Q : ℝ) ^ 2) :
    (Q : ℝ) ≤ c * q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hlow := one_div_le_abs_sub hq hQ hne
  have key : 1 / ((q : ℝ) * Q) ≤ c / (Q : ℝ) ^ 2 := hlow.trans hc
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at key
  nlinarith

/-- **Dyadic blocks.** For `c < 1/4`, two distinct contacts lie in distinct dyadic
blocks: `Nat.log 2 Q₁ ≠ Nat.log 2 Q₂`. -/
theorem contact_blocks_ne {θ c : ℝ} (hc : c < 1 / 4) {P₁ P₂ : ℤ} {Q₁ Q₂ : ℕ}
    (h₁ : 0 < Q₁) (h₂ : 0 < Q₂) (hne : (P₁ : ℝ) / Q₁ ≠ (P₂ : ℝ) / Q₂)
    (hc₁ : |θ - (P₁ : ℝ) / Q₁| ≤ c / (Q₁ : ℝ) ^ 2)
    (hc₂ : |θ - (P₂ : ℝ) / Q₂| ≤ c / (Q₂ : ℝ) ^ 2) :
    Nat.log 2 Q₁ ≠ Nat.log 2 Q₂ := by
  -- reduce to `Q₁ ≤ Q₂`
  wlog hle : Q₁ ≤ Q₂ generalizing P₁ P₂ Q₁ Q₂
  · exact fun h => this h₂ h₁ (Ne.symm hne) hc₂ hc₁ (by omega) h.symm
  intro hlog
  have hsep := contact_sep h₁ h₂ hle hne hc₁ hc₂
  have hQ₂ : (0 : ℝ) < Q₂ := by exact_mod_cast h₂
  -- from the separation, 2 Q₁ ≤ Q₂ (indeed Q₁ ≤ 2c Q₂ < Q₂ / 2)
  have h2 : 2 * Q₁ < Q₂ := by
    have : (2 * Q₁ : ℝ) < Q₂ := by nlinarith
    exact_mod_cast this
  -- but in one dyadic block Q₂ < 2^(j+1) ≤ 2 Q₁
  have hb₁ : 2 ^ Nat.log 2 Q₁ ≤ Q₁ := Nat.pow_log_le_self 2 (by omega)
  have hb₂ : Q₂ < 2 ^ (Nat.log 2 Q₂ + 1) := Nat.lt_pow_succ_log_self (by norm_num) Q₂
  rw [← hlog, pow_succ] at hb₂
  omega

end ConicFarey
