/-
Glue, part 2b (iii-c): the successor sets of Step 2 as finite sets.

`linkSet H H' δ x`: if `x = (Q,P)` is primitive with `H ≤ Q < 2H`, the pairs `y = (Q',P')` with
`H' ≤ Q' < 2H'`, `P'/Q' ≠ P/Q` and `|P'/Q' - P/Q| ≤ δ`; otherwise empty.

* `mem_linkSet`: every such `y` belongs to it (so the next contact of `θ` is a successor).
* `card_linkSet_le`: with `δ = 2c/(LH²)` and `H' ≥ LH`, `#linkSet ≤ 4(8c+1)(H'/H)²/L` for every `x`,
  the hypothesis `hB` of `avg_occupied_le`.
-/
import ConicFarey.FirstBlock

open Finset

namespace ConicFarey

/-- Successors of `x` in the next block. -/
noncomputable def linkSet (H H' : ℤ) (δ : ℝ) (x : ℤ × ℤ) : Finset (ℤ × ℤ) := by
  classical
  exact if H ≤ x.1 ∧ x.1 < 2 * H ∧ IsCoprime x.1 x.2 then
    (nbr x.1 x.2 ⌈δ * x.1 * (2 * H')⌉ H' (2 * H')).filter
      (fun y => |(y.2 : ℝ) / y.1 - x.2 / x.1| ≤ δ)
  else ∅

lemma mem_linkSet {H H' : ℤ} {δ : ℝ} {x y : ℤ × ℤ} (hH : 0 < H) (hx1 : H ≤ x.1)
    (hx2 : x.1 < 2 * H) (hcop : IsCoprime x.1 x.2) (hy1 : H' ≤ y.1) (hy2 : y.1 < 2 * H')
    (hy0 : 0 < y.1) (hne : y.2 * x.1 - x.2 * y.1 ≠ 0)
    (hδ : |(y.2 : ℝ) / y.1 - x.2 / x.1| ≤ δ) : y ∈ linkSet H H' δ x := by
  classical
  have hQ : 0 < x.1 := lt_of_lt_of_le hH hx1
  unfold linkSet
  simp only [hx1, hx2, hcop, and_self, ite_true]
  rw [mem_filter, mem_nbr hQ.ne']
  refine ⟨⟨⟨hy1, hy2⟩, hne, ?_⟩, hδ⟩
  have hc := abs_cross_le hQ hy0 hδ
  have hy2R : (y.1 : ℝ) ≤ 2 * H' := by exact_mod_cast hy2.le
  have hQR : (0 : ℝ) ≤ x.1 := by exact_mod_cast hQ.le
  have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) hδ
  have : (|y.2 * x.1 - x.2 * y.1| : ℝ) ≤ ⌈δ * x.1 * (2 * H')⌉ := by
    calc (|y.2 * x.1 - x.2 * y.1| : ℝ) ≤ δ * x.1 * y.1 := by exact_mod_cast hc
      _ ≤ δ * x.1 * (2 * H') := mul_le_mul_of_nonneg_left hy2R (by positivity)
      _ ≤ _ := Int.le_ceil _
  exact_mod_cast this

/-- **Successor count**: `#linkSet ≤ 4(8c+1)(H'/H)²/L`. -/
theorem card_linkSet_le {H H' : ℤ} {c L : ℝ} (hc : 0 ≤ c) (hL : 1 ≤ L) (hH : 0 < H)
    (hr : L * H ≤ H') (x : ℤ × ℤ) :
    ((linkSet H H' (2 * c / (L * H ^ 2)) x).card : ℝ) ≤ 4 * (8 * c + 1) * ((H' : ℝ) / H) ^ 2 / L := by
  classical
  have hHR : (0 : ℝ) < H := by exact_mod_cast hH
  have hL0 : 0 < L := by linarith
  unfold linkSet
  split_ifs with hx
  · obtain ⟨hx1, hx2, hcop⟩ := hx
    apply card_link_le hc hL hH hx1 hx2 hcop hr
    intro y hy
    rw [mem_filter, mem_nbr (lt_of_lt_of_le hH hx1).ne'] at hy
    exact ⟨hy.1.1, hy.1.2.1, hy.2⟩
  · simp only [card_empty, Nat.cast_zero]
    positivity

end ConicFarey
