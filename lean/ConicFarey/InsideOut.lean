import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Step 5, counting from the inside out

Abstract form of the induction of Step 5: the count `G i x` of the configurations above a contact
`x` at level `i` is bounded by the sum over its successors, and Step 4 says that the weights `w`
(the radii `2 r_s`) of the successors of `x` sum to `(1 ± ε) ρ w x`.  Then
`G i x = (1 ± ε)^{k-i+1} ρ^{k-i} w x`.
-/

open Finset

namespace ConicFarey

variable {α : Type*}

/-- **Inside-out induction, upper bound.** -/
theorem inside_out_upper (succ : ℕ → α → Finset α) (G : ℕ → α → ℝ) (w : α → ℝ) {k : ℕ}
    {ε ρ : ℝ} (hε : 0 ≤ ε) (hρ : 0 ≤ ρ) (hw : ∀ x, 0 ≤ w x)
    (hbase : ∀ x, G k x ≤ (1 + ε) * w x)
    (hstep : ∀ i < k, ∀ x, G i x ≤ ∑ y ∈ succ i x, G (i + 1) y)
    (hsum : ∀ i < k, ∀ x, ∑ y ∈ succ i x, w y ≤ (1 + ε) * ρ * w x) :
    ∀ i ≤ k, ∀ x, G i x ≤ (1 + ε) ^ (k - i + 1) * ρ ^ (k - i) * w x := by
  have key : ∀ d i, i + d = k → ∀ x, G i x ≤ (1 + ε) ^ (d + 1) * ρ ^ d * w x := by
    intro d
    induction d with
    | zero => intro i h x; simp at h; subst h; simpa using hbase x
    | succ d ih =>
      intro i h x
      have hc : 0 ≤ (1 + ε) ^ (d + 1) * ρ ^ d := by positivity
      calc G i x ≤ ∑ y ∈ succ i x, G (i + 1) y := hstep i (by omega) x
        _ ≤ ∑ y ∈ succ i x, (1 + ε) ^ (d + 1) * ρ ^ d * w y :=
            sum_le_sum (fun y _ => ih (i + 1) (by omega) y)
        _ = (1 + ε) ^ (d + 1) * ρ ^ d * ∑ y ∈ succ i x, w y := by rw [mul_sum]
        _ ≤ (1 + ε) ^ (d + 1) * ρ ^ d * ((1 + ε) * ρ * w x) :=
            mul_le_mul_of_nonneg_left (hsum i (by omega) x) hc
        _ = (1 + ε) ^ (d + 1 + 1) * ρ ^ (d + 1) * w x := by ring
  intro i hi x
  have := key (k - i) i (by omega) x
  exact this

/-- **Inside-out induction, lower bound.** -/
theorem inside_out_lower (succ : ℕ → α → Finset α) (G : ℕ → α → ℝ) (w : α → ℝ) {k : ℕ}
    {ε ρ : ℝ} (hε1 : ε ≤ 1) (hρ : 0 ≤ ρ) (hw : ∀ x, 0 ≤ w x)
    (hbase : ∀ x, (1 - ε) * w x ≤ G k x)
    (hstep : ∀ i < k, ∀ x, ∑ y ∈ succ i x, G (i + 1) y ≤ G i x)
    (hsum : ∀ i < k, ∀ x, (1 - ε) * ρ * w x ≤ ∑ y ∈ succ i x, w y) :
    ∀ i ≤ k, ∀ x, (1 - ε) ^ (k - i + 1) * ρ ^ (k - i) * w x ≤ G i x := by
  have hε' : 0 ≤ 1 - ε := by linarith
  have key : ∀ d i, i + d = k → ∀ x, (1 - ε) ^ (d + 1) * ρ ^ d * w x ≤ G i x := by
    intro d
    induction d with
    | zero => intro i h x; simp at h; subst h; simpa using hbase x
    | succ d ih =>
      intro i h x
      have hc : 0 ≤ (1 - ε) ^ (d + 1) * ρ ^ d := by positivity
      calc (1 - ε) ^ (d + 1 + 1) * ρ ^ (d + 1) * w x
            = (1 - ε) ^ (d + 1) * ρ ^ d * ((1 - ε) * ρ * w x) := by ring
        _ ≤ (1 - ε) ^ (d + 1) * ρ ^ d * ∑ y ∈ succ i x, w y :=
            mul_le_mul_of_nonneg_left (hsum i (by omega) x) hc
        _ = ∑ y ∈ succ i x, (1 - ε) ^ (d + 1) * ρ ^ d * w y := by rw [mul_sum]
        _ ≤ ∑ y ∈ succ i x, G (i + 1) y :=
            sum_le_sum (fun y _ => ih (i + 1) (by omega) y)
        _ ≤ G i x := hstep i (by omega) x
  intro i hi x
  exact key (k - i) i (by omega) x

/-- Bernoulli on both sides: `1 - (1 - ε)^n ≤ (1 + ε)^n - 1`. -/
lemma one_sub_pow_le {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (n : ℕ) :
    1 - (1 - ε) ^ n ≤ (1 + ε) ^ n - 1 := by
  have h1 : 1 + (n : ℝ) * (-ε) ≤ (1 + -ε) ^ n := one_add_mul_le_pow (by linarith) n
  have h2 : 1 + (n : ℝ) * ε ≤ (1 + ε) ^ n := one_add_mul_le_pow (by linarith) n
  have : (1 + -ε) = 1 - ε := by ring
  rw [this] at h1
  linarith

/-- **Two-sided form**: a quantity squeezed between the lower count (with the shrunk windows
`U⁻`) and the upper count (with `U⁺`) is `ρ^m w` up to the relative error `(1+ε)^{m+1} - 1`. -/
theorem squeeze_rel {G Gm Gp ρm wx ε : ℝ} {m : ℕ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hρw : 0 ≤ ρm * wx)
    (hlo : (1 - ε) ^ (m + 1) * ρm * wx ≤ Gm) (hGm : Gm ≤ G) (hGp : G ≤ Gp)
    (hhi : Gp ≤ (1 + ε) ^ (m + 1) * ρm * wx) :
    |G - ρm * wx| ≤ ((1 + ε) ^ (m + 1) - 1) * (ρm * wx) := by
  have hb := one_sub_pow_le hε hε1 (m + 1)
  rw [abs_le]
  constructor
  · have : (1 - (1 - ε) ^ (m + 1)) * (ρm * wx) ≤ ((1 + ε) ^ (m + 1) - 1) * (ρm * wx) :=
      mul_le_mul_of_nonneg_right hb hρw
    nlinarith
  · nlinarith

/-- The relative error `(1+ε)^{m+1} - 1` tends to `0` with `ε`. -/
lemma tendsto_rel_err {ι : Type*} {F : Filter ι} {ε : ι → ℝ}
    (hε : Filter.Tendsto ε F (nhds 0)) (m : ℕ) :
    Filter.Tendsto (fun n => (1 + ε n) ^ (m + 1) - 1) F (nhds 0) := by
  have : Filter.Tendsto (fun n => (1 + ε n) ^ (m + 1) - 1) F (nhds ((1 + 0) ^ (m + 1) - 1)) :=
    ((tendsto_const_nhds.add hε).pow (m + 1)).sub tendsto_const_nhds
  simpa using this

end ConicFarey
