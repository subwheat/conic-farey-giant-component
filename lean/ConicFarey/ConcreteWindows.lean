import ConicFarey.Lemma31

/-!
# Brick 4d-i: the true windows are nested and have one contact per block

The candidates of the dyadic block `b` are `candBlock (2^b) u v` (primitive `(q', p')` with
`2^b ≤ q' < 2^{b+1}` and slope in `[u, v]`); the radius of `y` is `a w(class y)/q'²`.
* `cand_unique`: if `a w ≤ c < 1/4`, two candidates of the same block whose windows contain
  `θ` are equal (Step 1, `block_unique`): this is `huniq` of `SandwichData`;
* `cand_rad_dec`: if the next block is `g` blocks further and `4(w₁/w₀)/4^g ≤ η`, the radius
  drops by `η` (`rad_ratio_le`): this is `hdec` of `SandwichData` (and the decrease along
  the chains of `hchain`).
The decrease is now asked only on the windows actually reached (`theta_hlow_on`), so it holds
for the true radii.
-/

open Finset

namespace ConicFarey

/-- Membership in `candBlock (2^b)` read in `ℕ × ℤ`. -/
lemma cand_nat {b : ℕ} {u v : ℝ} {y : ℤ × ℤ} (hy : y ∈ candBlock ((2 : ℤ) ^ b) u v) :
    0 < y.1 ∧ 0 < y.1.natAbs ∧ Nat.Coprime y.2.natAbs y.1.natAbs ∧
      Nat.log 2 y.1.natAbs = b := by
  have hH : (0 : ℤ) < 2 ^ b := by positivity
  obtain ⟨⟨⟨h1, h2⟩, -, -⟩, hg⟩ := (mem_candBlock hH).1 hy
  have hy0 : 0 < y.1 := lt_of_lt_of_le hH h1
  have hn : ((y.1.natAbs : ℕ) : ℤ) = y.1 := Int.natAbs_of_nonneg hy0.le
  refine ⟨hy0, by omega, ?_, ?_⟩
  · unfold Nat.Coprime
    rw [Nat.gcd_comm]
    exact hg
  · apply Nat.log_eq_of_pow_le_of_lt_pow
    · have : ((2 ^ b : ℕ) : ℤ) ≤ ((y.1.natAbs : ℕ) : ℤ) := by rw [hn]; push_cast; exact h1
      exact_mod_cast this
    · have : ((y.1.natAbs : ℕ) : ℤ) < ((2 ^ (b + 1) : ℕ) : ℤ) := by
        rw [hn]; push_cast; rw [pow_succ]; linarith
      exact_mod_cast this

/-- **One contact per block for the true windows** (`huniq`). -/
theorem cand_unique {b : ℕ} {u v θ c : ℝ} (hc : c < 1 / 4) {y y' : ℤ × ℤ}
    (hy : y ∈ candBlock ((2 : ℤ) ^ b) u v) (hy' : y' ∈ candBlock ((2 : ℤ) ^ b) u v)
    (h1 : |θ - (y.2 : ℝ) / y.1| ≤ c / (y.1 : ℝ) ^ 2)
    (h2 : |θ - (y'.2 : ℝ) / y'.1| ≤ c / (y'.1 : ℝ) ^ 2) : y = y' := by
  obtain ⟨hy0, hn0, hco, hlog⟩ := cand_nat hy
  obtain ⟨hy0', hn0', hco', hlog'⟩ := cand_nat hy'
  have hc1 : ((y.1.natAbs : ℕ) : ℝ) = (y.1 : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hy0.le]
  have hc2 : ((y'.1.natAbs : ℕ) : ℝ) = (y'.1 : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hy0'.le]
  have h := block_unique (x := (y.1.natAbs, y.2)) (y := (y'.1.natAbs, y'.2)) hc hn0 hn0' hco hco'
    (by simp only; rw [hlog, hlog']) (by simp only; rw [hc1]; exact h1)
    (by simp only; rw [hc2]; exact h2)
  simp only [Prod.mk.injEq] at h
  have e1 : y.1 = y'.1 := by
    have := congrArg (fun n : ℕ => (n : ℤ)) h.1
    rwa [Int.natAbs_of_nonneg hy0.le, Int.natAbs_of_nonneg hy0'.le] at this
  exact Prod.ext e1 h.2

/-- **The radius drops by `η` from a block to a block `g` further** (`hdec`). -/
theorem cand_rad_dec {b b' g : ℕ} (hbb : b + g ≤ b') {u v u' v' : ℝ} {x y : ℤ × ℤ}
    (hx : x ∈ candBlock ((2 : ℤ) ^ b) u v) (hy : y ∈ candBlock ((2 : ℤ) ^ b') u' v')
    {a w₀ w₁ wx wy η : ℝ} (ha : 0 ≤ a) (hw₀ : 0 < w₀) (hwx : w₀ ≤ wx) (hwy0 : 0 ≤ wy)
    (hwy : wy ≤ w₁) (hη : 4 * (w₁ / w₀) / ((2 : ℝ) ^ g) ^ 2 ≤ η) :
    a * wy / (y.1 : ℝ) ^ 2 ≤ η * (a * wx / (x.1 : ℝ) ^ 2) := by
  have hH : (0 : ℤ) < 2 ^ b := by positivity
  have hH' : (0 : ℤ) < 2 ^ b' := by positivity
  obtain ⟨⟨⟨hx1, hx2⟩, -, -⟩, -⟩ := (mem_candBlock hH).1 hx
  obtain ⟨⟨⟨hy1, -⟩, -, -⟩, -⟩ := (mem_candBlock hH').1 hy
  have hx1' : (2 : ℝ) ^ b ≤ (x.1 : ℝ) := by exact_mod_cast hx1
  have hx2' : (x.1 : ℝ) < 2 * 2 ^ b := by exact_mod_cast hx2
  have hy1' : (2 : ℝ) ^ b' ≤ (y.1 : ℝ) := by exact_mod_cast hy1
  have hG : (2 : ℝ) ^ g * 2 ^ b ≤ 2 ^ b' := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  exact rad_ratio_le ha hw₀ hwx hwy0 hwy (by positivity) (by linarith [pow_pos (two_pos (α := ℝ)) b])
    hx2' (by positivity) hG hy1' hη

end ConicFarey
