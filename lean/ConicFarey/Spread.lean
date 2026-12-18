/-
Step 3: non-spread sequences contribute `O(g/L)`.

Sequences of blocks are chains (`Chain.lean`). A non-spread sequence has one gap confined to at most
`g` values (`g = O(log L)`), so it is a chain in which one link has at most `g` choices while every other
link has at most `N` choices (`N ≍ L` blocks): `card_chains_one_short` bounds them by `#S₀ · g · N^{n-1}`.
With `k + 1` possible places for the short gap and the a priori bound `E ≤ C L^{-k}` for each sequence,
the total is at most `(k+1) C g N^{k-1} / L^k ≤ (k+1) C g / L` (`nonspread_total_le`).
-/
import ConicFarey.Apriori

open Finset

namespace ConicFarey

variable {α : Type*} [DecidableEq α]

/-- **One short link**: `#chains ≤ #S₀ · g · N^{n-1}`. -/
theorem card_chains_one_short (S₀ : Finset α) (succ : ℕ → α → Finset α) {N g : ℝ}
    (hN0 : 0 ≤ N) (hg0 : 0 ≤ g) (hN : ∀ i x, ((succ i x).card : ℝ) ≤ N) (i₀ : ℕ)
    (hg : ∀ x, ((succ i₀ x).card : ℝ) ≤ g) {n : ℕ} (hi : i₀ < n) :
    ((chains S₀ succ n).card : ℝ) ≤ S₀.card * (g * N ^ (n - 1)) := by
  have h := card_chains_le S₀ succ (fun i => if i = i₀ then g else N)
    (fun i => by split_ifs <;> assumption)
    (fun i x => by split_ifs with h; · subst h; exact hg x
                   · exact hN i x) n
  have hp : ∏ i ∈ range n, (if i = i₀ then g else N) = g * N ^ (n - 1) := by
    rw [← mul_prod_erase _ _ (mem_range.2 hi), ite_eq_left rfl]
    congr 1
    rw [prod_congr rfl (g := fun _ => N), prod_const, card_erase_of_mem (mem_range.2 hi),
      card_range]
    intro i hi'
    exact ite_eq_right (ne_of_mem_erase hi')
  rwa [hp] at h

/-- **Step 3**: the non-spread sequences contribute at most `(k+1) C g N^{k-1} / L^k`, which is
`≤ (k+1) C g / L` when `N ≤ L`. Here `count ≤ (k+1) g N^{k-1}` is the number of non-spread
sequences and each contributes at most `C / L^k` (eq:apriori). -/
theorem nonspread_total_le {k : ℕ} (hk : 1 ≤ k) {count C g N L : ℝ} (hC : 0 ≤ C) (hg : 0 ≤ g)
    (hN : 0 ≤ N) (hNL : N ≤ L) (hcount : count ≤ (k + 1) * g * N ^ (k - 1)) :
    count * (C / L ^ k) ≤ (k + 1) * C * g / L := by
  rcases eq_or_lt_of_le (hN.trans hNL) with hL | hL
  · subst hL; simp [zero_pow (by omega : k ≠ 0)]
  have hLk : L ^ k = L ^ (k - 1) * L := by
    rw [← pow_succ]; congr 1; omega
  have hNk : N ^ (k - 1) ≤ L ^ (k - 1) := pow_le_pow_left₀ hN hNL _
  have hL1 : 0 < L ^ (k - 1) := by positivity
  calc count * (C / L ^ k) ≤ (k + 1) * g * N ^ (k - 1) * (C / L ^ k) :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
    _ ≤ (k + 1) * g * L ^ (k - 1) * (C / L ^ k) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hNk (by positivity)
    _ = (k + 1) * C * g / L := by rw [hLk]; field_simp

end ConicFarey
