/-
Glue, part 2b (iii-d): the last link of Step 2, from the last contact to the targets.

`targetSet H a b δ x`: if `x = (Q,P)` is primitive with `H ≤ Q < 2H`, the pairs `(q,p)` with `a ≤ q < b`,
`p/q ≠ P/Q` and `|p/q - P/Q| ≤ δ`; otherwise empty.

* `mem_targetSet`: every such target belongs to it.
* `card_targetSet_le`: with `δ = 2c/(LH²)`, `0 ≤ a ≤ b` and `LH ≤ b`, `#targetSet ≤ 4(4c+1)(b/H)²/L`
  (the factor `(R/H_k)²/L` of (eq:apriori)).
-/
import ConicFarey.Links

open Finset

namespace ConicFarey

/-- Targets near `x`. -/
noncomputable def targetSet (H a b : ℤ) (δ : ℝ) (x : ℤ × ℤ) : Finset (ℤ × ℤ) := by
  classical
  exact if H ≤ x.1 ∧ x.1 < 2 * H ∧ IsCoprime x.1 x.2 then
    (nbr x.1 x.2 ⌈δ * x.1 * b⌉ a b).filter (fun y => |(y.2 : ℝ) / y.1 - x.2 / x.1| ≤ δ)
  else ∅

lemma mem_targetSet {H a b : ℤ} {δ : ℝ} {x y : ℤ × ℤ} (hH : 0 < H) (hx1 : H ≤ x.1)
    (hx2 : x.1 < 2 * H) (hcop : IsCoprime x.1 x.2) (hy1 : a ≤ y.1) (hy2 : y.1 < b)
    (hy0 : 0 < y.1) (hne : y.2 * x.1 - x.2 * y.1 ≠ 0)
    (hδ : |(y.2 : ℝ) / y.1 - x.2 / x.1| ≤ δ) : y ∈ targetSet H a b δ x := by
  classical
  have hQ : 0 < x.1 := lt_of_lt_of_le hH hx1
  unfold targetSet
  simp only [hx1, hx2, hcop, and_self, ite_true]
  rw [mem_filter, mem_nbr hQ.ne']
  refine ⟨⟨⟨hy1, hy2⟩, hne, ?_⟩, hδ⟩
  have hc := abs_cross_le hQ hy0 hδ
  have hy2R : (y.1 : ℝ) ≤ b := by exact_mod_cast hy2.le
  have hQR : (0 : ℝ) ≤ x.1 := by exact_mod_cast hQ.le
  have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) hδ
  have : (|y.2 * x.1 - x.2 * y.1| : ℝ) ≤ ⌈δ * x.1 * b⌉ := by
    calc (|y.2 * x.1 - x.2 * y.1| : ℝ) ≤ δ * x.1 * y.1 := by exact_mod_cast hc
      _ ≤ δ * x.1 * b := mul_le_mul_of_nonneg_left hy2R (by positivity)
      _ ≤ _ := Int.le_ceil _
  exact_mod_cast this

/-- **Last link**: `#targetSet ≤ 4(4c+1)(b/H)²/L`. -/
theorem card_targetSet_le {H a b : ℤ} {c L : ℝ} (hc : 0 ≤ c) (hL : 1 ≤ L) (hH : 0 < H)
    (ha : 0 ≤ a) (hab : a ≤ b) (hr : L * H ≤ b) (x : ℤ × ℤ) :
    ((targetSet H a b (2 * c / (L * H ^ 2)) x).card : ℝ) ≤
      4 * (4 * c + 1) * ((b : ℝ) / H) ^ 2 / L := by
  classical
  have hHR : (0 : ℝ) < H := by exact_mod_cast hH
  have hL0 : 0 < L := by linarith
  have hbR : L * H ≤ (b : ℝ) := hr
  have hb0 : (0 : ℝ) < b := by nlinarith
  have haR : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  unfold targetSet
  split_ifs with hx
  · obtain ⟨hx1, hx2, hcop⟩ := hx
    have hQ : 0 < x.1 := lt_of_lt_of_le hH hx1
    have hQR : (0 : ℝ) < x.1 := by exact_mod_cast hQ
    have hQ1 : (H : ℝ) ≤ x.1 := by exact_mod_cast hx1
    have hQ2 : (x.1 : ℝ) < 2 * H := by exact_mod_cast hx2
    set δ := 2 * c / (L * H ^ 2)
    set E := ⌈δ * x.1 * b⌉
    have hδ0 : 0 ≤ δ := by positivity
    have hE0 : 0 ≤ E := Int.ceil_nonneg (by positivity)
    have h1 : ((filter (fun y => |(y.2 : ℝ) / y.1 - x.2 / x.1| ≤ δ)
        (nbr x.1 x.2 E a b)).card : ℝ) ≤ (nbr x.1 x.2 E a b).card := by
      exact_mod_cast card_filter_le _ _
    have h2 := card_nbr_le hQ hcop hab hE0
    -- E ≤ (4c+1) b/(LH)
    set r := (b : ℝ) / H
    have hr1 : L ≤ r := by rw [le_div_iff₀ hHR]; exact hbR
    have hEle : (E : ℝ) ≤ (4 * c + 1) * r / L := by
      have hE1 := Int.ceil_lt_add_one (δ * x.1 * b)
      have : δ * x.1 * b ≤ 4 * c * r / L := by
        have e : δ * x.1 * b = 2 * c * x.1 * b / (L * H ^ 2) := by
          simp only [δ]; ring
        rw [e, div_le_div_iff₀ (by positivity) hL0]
        have : 2 * c * x.1 * b * L ≤ 2 * c * (2 * H) * b * L := by
          have : 0 ≤ 2 * c * b * L := by positivity
          nlinarith
        calc 2 * c * x.1 * b * L ≤ 2 * c * (2 * H) * b * L := this
          _ = 4 * c * r * (L * H ^ 2) := by simp only [r]; field_simp; ring
      have : 1 ≤ r / L := by rw [le_div_iff₀ hL0]; linarith
      have : (4 * c + 1) * r / L = 4 * c * r / L + r / L := by ring
      linarith
    have hq : ((b : ℝ) - a) / x.1 + 1 ≤ 2 * r := by
      have : ((b : ℝ) - a) / x.1 ≤ r := by
        simp only [r]
        calc ((b : ℝ) - a) / x.1 ≤ b / x.1 := div_le_div_of_nonneg_right (by linarith) hQR.le
          _ ≤ b / H := div_le_div_of_nonneg_left hb0.le hHR hQ1
      have : 1 ≤ r := le_trans hL hr1
      linarith
    calc _ ≤ ((nbr x.1 x.2 E a b).card : ℝ) := h1
      _ ≤ 2 * E * ((b - a) / x.1 + 1) := h2
      _ ≤ 2 * ((4 * c + 1) * r / L) * (2 * r) := by
          apply mul_le_mul (by linarith) hq (by positivity) (by positivity)
      _ = 4 * (4 * c + 1) * r ^ 2 / L := by ring
  · simp only [card_empty, Nat.cast_zero]
    positivity

end ConicFarey
