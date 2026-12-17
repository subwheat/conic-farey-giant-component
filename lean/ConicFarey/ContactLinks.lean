/-
Glue, part 2b (iii-e): the contacts of `θ` are linked.

Contacts are taken with radius `≤ κ/(L Q²)` (in the paper `κ = a w̄`). With `H = 2^{log₂ Q}`:

* `contact_mem_linkSet`: two distinct contacts `x, y` (`Q_x ≤ Q_y`) give `y ∈ linkSet H_x H_y δ x` with
  `δ = 2κ/(L H_x²)`;
* `contact_mem_targetSet`: the target `(q,p)` of `θ = p/q` is in `targetSet H_x a b δ x`;
* `contact_ratio`: `(L/(4κ)) H_x < H_y` (separation), and `contact_ratio_last`: `(L/(4κ)) H_x ≤ q`.

So the blocks of an occupied `k`-set are `L/(4κ)`-separated, and every `θ` occupying them ends a chain.
-/
import ConicFarey.LastLink
import ConicFarey.Contacts

open Finset

namespace ConicFarey

/-- `ℕ × ℤ → ℤ × ℤ`. -/
def toZ (x : ℕ × ℤ) : ℤ × ℤ := ((x.1 : ℤ), x.2)

lemma toZ_injective : Function.Injective toZ := by
  intro x y h
  simp only [toZ, Prod.mk.injEq, Nat.cast_inj] at h
  exact Prod.ext h.1 h.2

lemma isCoprime_of_coprime {x : ℕ × ℤ} (h : Nat.Coprime x.2.natAbs x.1) :
    IsCoprime (x.1 : ℤ) x.2 := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  show Nat.gcd (x.1 : ℤ).natAbs x.2.natAbs = 1
  rw [Int.natAbs_natCast]
  exact h.symm

lemma cross_ne_zero {Q Q' : ℕ} {P P' : ℤ} (hQ : 0 < Q) (hQ' : 0 < Q')
    (hne : (P : ℝ) / Q ≠ (P' : ℝ) / Q') : P' * (Q : ℤ) - P * (Q' : ℤ) ≠ 0 := by
  intro h
  apply hne
  have hQR : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hQ'R : (Q' : ℝ) ≠ 0 := by exact_mod_cast hQ'.ne'
  have : (P' : ℝ) * Q = P * Q' := by exact_mod_cast sub_eq_zero.1 h
  field_simp; linarith

lemma block_bounds {Q : ℕ} (hQ : 0 < Q) :
    ((2 : ℤ) ^ Nat.log 2 Q ≤ Q) ∧ ((Q : ℤ) < 2 * 2 ^ Nat.log 2 Q) := by
  have h1 : 2 ^ Nat.log 2 Q ≤ Q := Nat.pow_log_le_self 2 hQ.ne'
  have h2 : Q < 2 ^ (Nat.log 2 Q + 1) := Nat.lt_pow_succ_log_self (by norm_num) Q
  rw [pow_succ] at h2
  constructor
  · exact_mod_cast h1
  · have : Q < 2 * 2 ^ Nat.log 2 Q := by omega
    exact_mod_cast this

lemma block_pos (Q : ℕ) : (0 : ℤ) < 2 ^ Nat.log 2 Q := by positivity

/-- Two contacts are linked. -/
theorem contact_mem_linkSet {θ κ L : ℝ} (hκ : 0 ≤ κ) (hL : 0 < L) {x y : ℕ × ℤ}
    (hx0 : 0 < x.1) (hy0 : 0 < y.1) (hcop : Nat.Coprime x.2.natAbs x.1) (hle : x.1 ≤ y.1)
    (hne : (x.2 : ℝ) / x.1 ≠ (y.2 : ℝ) / y.1)
    (hx : |θ - (x.2 : ℝ) / x.1| ≤ κ / (L * (x.1 : ℝ) ^ 2))
    (hy : |θ - (y.2 : ℝ) / y.1| ≤ κ / (L * (y.1 : ℝ) ^ 2)) :
    toZ y ∈ linkSet (2 ^ Nat.log 2 x.1) (2 ^ Nat.log 2 y.1)
      (2 * κ / (L * ((2 : ℤ) ^ Nat.log 2 x.1 : ℤ) ^ 2)) (toZ x) := by
  obtain ⟨bx1, bx2⟩ := block_bounds hx0
  obtain ⟨by1, by2⟩ := block_bounds hy0
  have hQx : (0 : ℝ) < x.1 := by exact_mod_cast hx0
  have hle' : (x.1 : ℝ) ≤ y.1 := by exact_mod_cast hle
  have hH : (0 : ℝ) < ((2 : ℤ) ^ Nat.log 2 x.1 : ℤ) := by exact_mod_cast block_pos x.1
  have hHQ : (((2 : ℤ) ^ Nat.log 2 x.1 : ℤ) : ℝ) ≤ x.1 := by exact_mod_cast bx1
  refine mem_linkSet (x := toZ x) (y := toZ y) (block_pos _) bx1 bx2 (isCoprime_of_coprime hcop) by1 by2
    (show (0 : ℤ) < (toZ y).1 by simp only [toZ]; exact_mod_cast hy0) (cross_ne_zero hx0 hy0 hne) ?_
  simp only [toZ, Int.cast_natCast]
  have hstep := contact_step_le hx hy
  have h1 : κ / (L * (y.1 : ℝ) ^ 2) ≤ κ / (L * (x.1 : ℝ) ^ 2) :=
    div_le_div_of_nonneg_left hκ (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hQx.le hle' 2) hL.le)
  have h2 : κ / (L * (x.1 : ℝ) ^ 2) ≤ κ / (L * (((2 : ℤ) ^ Nat.log 2 x.1 : ℤ) : ℝ) ^ 2) :=
    div_le_div_of_nonneg_left hκ (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH.le hHQ 2) hL.le)
  calc |(y.2 : ℝ) / y.1 - x.2 / x.1| ≤ κ / (L * (x.1 : ℝ) ^ 2) + κ / (L * (y.1 : ℝ) ^ 2) := hstep
    _ ≤ 2 * κ / (L * (((2 : ℤ) ^ Nat.log 2 x.1 : ℤ) : ℝ) ^ 2) := by
        rw [show 2 * κ / (L * (((2 : ℤ) ^ Nat.log 2 x.1 : ℤ) : ℝ) ^ 2) =
          κ / (L * (((2 : ℤ) ^ Nat.log 2 x.1 : ℤ) : ℝ) ^ 2) +
            κ / (L * (((2 : ℤ) ^ Nat.log 2 x.1 : ℤ) : ℝ) ^ 2) by ring]
        linarith

/-- The target is linked to the last contact. -/
theorem contact_mem_targetSet {κ L : ℝ} (hκ : 0 ≤ κ) (hL : 0 < L) {x t : ℕ × ℤ} {a b : ℤ}
    (hx0 : 0 < x.1) (ht0 : 0 < t.1) (hcop : Nat.Coprime x.2.natAbs x.1)
    (ha : a ≤ (t.1 : ℤ)) (hb : (t.1 : ℤ) < b) (hne : (x.2 : ℝ) / x.1 ≠ (t.2 : ℝ) / t.1)
    (hx : |(t.2 : ℝ) / t.1 - (x.2 : ℝ) / x.1| ≤ κ / (L * (x.1 : ℝ) ^ 2)) :
    toZ t ∈ targetSet (2 ^ Nat.log 2 x.1) a b
      (2 * κ / (L * ((2 : ℤ) ^ Nat.log 2 x.1 : ℤ) ^ 2)) (toZ x) := by
  obtain ⟨bx1, bx2⟩ := block_bounds hx0
  have hQx : (0 : ℝ) < x.1 := by exact_mod_cast hx0
  have hHQ : (((2 : ℤ) ^ Nat.log 2 x.1 : ℤ) : ℝ) ≤ x.1 := by exact_mod_cast bx1
  have hH : (0 : ℝ) < ((2 : ℤ) ^ Nat.log 2 x.1 : ℤ) := by exact_mod_cast block_pos x.1
  refine mem_targetSet (x := toZ x) (y := toZ t) (block_pos _) bx1 bx2 (isCoprime_of_coprime hcop) ha hb
    (show (0 : ℤ) < (toZ t).1 by simp only [toZ]; exact_mod_cast ht0) (cross_ne_zero hx0 ht0 hne) ?_
  simp only [toZ, Int.cast_natCast]
  have h2 : κ / (L * (x.1 : ℝ) ^ 2) ≤ κ / (L * (((2 : ℤ) ^ Nat.log 2 x.1 : ℤ) : ℝ) ^ 2) :=
    div_le_div_of_nonneg_left hκ (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH.le hHQ 2) hL.le)
  have : κ / (L * (((2 : ℤ) ^ Nat.log 2 x.1 : ℤ) : ℝ) ^ 2) ≤
      2 * κ / (L * (((2 : ℤ) ^ Nat.log 2 x.1 : ℤ) : ℝ) ^ 2) := by
    apply div_le_div_of_nonneg_right _ (by positivity); linarith
  linarith

/-- **Separation of blocks**: `(L/(4κ)) H_x < H_y`. -/
theorem contact_ratio {θ κ L : ℝ} (hκ : 0 < κ) (hL : 0 < L) {x y : ℕ × ℤ}
    (hx0 : 0 < x.1) (hy0 : 0 < y.1) (hle : x.1 ≤ y.1)
    (hne : (x.2 : ℝ) / x.1 ≠ (y.2 : ℝ) / y.1)
    (hx : |θ - (x.2 : ℝ) / x.1| ≤ κ / (L * (x.1 : ℝ) ^ 2))
    (hy : |θ - (y.2 : ℝ) / y.1| ≤ κ / (L * (y.1 : ℝ) ^ 2)) :
    L / (4 * κ) * (((2 : ℤ) ^ Nat.log 2 x.1 : ℤ) : ℝ) < (((2 : ℤ) ^ Nat.log 2 y.1 : ℤ) : ℝ) := by
  obtain ⟨bx1, -⟩ := block_bounds hx0
  obtain ⟨-, by2⟩ := block_bounds hy0
  have e : ∀ Q : ℕ, κ / (L * (Q : ℝ) ^ 2) = (κ / L) / (Q : ℝ) ^ 2 := fun Q => by ring
  rw [e] at hx hy
  have hsep := contact_sep hx0 hy0 hle hne hx hy
  have bx1R : (((2 : ℤ) ^ Nat.log 2 x.1 : ℤ) : ℝ) ≤ x.1 := by exact_mod_cast bx1
  have by2R : (y.1 : ℝ) < 2 * (((2 : ℤ) ^ Nat.log 2 y.1 : ℤ) : ℝ) := by exact_mod_cast by2
  have hk : 0 < L / (4 * κ) := by positivity
  calc L / (4 * κ) * (((2 : ℤ) ^ Nat.log 2 x.1 : ℤ) : ℝ) ≤ L / (4 * κ) * x.1 :=
        mul_le_mul_of_nonneg_left bx1R hk.le
    _ ≤ L / (4 * κ) * (2 * (κ / L) * y.1) := mul_le_mul_of_nonneg_left hsep hk.le
    _ = y.1 / 2 := by field_simp; ring
    _ < _ := by linarith

/-- **Last ratio**: `(L/(4κ)) H_x ≤ q`. -/
theorem contact_ratio_last {κ L : ℝ} (hκ : 0 < κ) (hL : 0 < L) {x t : ℕ × ℤ}
    (hx0 : 0 < x.1) (ht0 : 0 < t.1) (hne : (t.2 : ℝ) / t.1 ≠ (x.2 : ℝ) / x.1)
    (hx : |(t.2 : ℝ) / t.1 - (x.2 : ℝ) / x.1| ≤ κ / (L * (x.1 : ℝ) ^ 2)) :
    L / (4 * κ) * (((2 : ℤ) ^ Nat.log 2 x.1 : ℤ) : ℝ) ≤ t.1 := by
  obtain ⟨bx1, -⟩ := block_bounds hx0
  rw [show κ / (L * (x.1 : ℝ) ^ 2) = (κ / L) / (x.1 : ℝ) ^ 2 by ring] at hx
  have hh := contact_height ht0 hx0 hne hx
  have bx1R : (((2 : ℤ) ^ Nat.log 2 x.1 : ℤ) : ℝ) ≤ x.1 := by exact_mod_cast bx1
  have hk : 0 < L / (4 * κ) := by positivity
  have ht : (0 : ℝ) ≤ t.1 := Nat.cast_nonneg _
  calc L / (4 * κ) * (((2 : ℤ) ^ Nat.log 2 x.1 : ℤ) : ℝ) ≤ L / (4 * κ) * x.1 :=
        mul_le_mul_of_nonneg_left bx1R hk.le
    _ ≤ L / (4 * κ) * (κ / L * t.1) := mul_le_mul_of_nonneg_left hh hk.le
    _ = t.1 / 4 := by field_simp
    _ ≤ t.1 := by linarith

end ConicFarey
