import ConicFarey.Sandwich
import ConicFarey.Reduction

/-!
# `hunif` from Step 5, abstract form

`sandwich_count` gives `#{t ∈ S : E t} = ρ^k w(r)` up to the relative error
`(1+ε)^{k+1} - 1`.  If moreover the normalisation `ρ^k w(r)/#S` is `(c/L)^k` up to a relative
error `e'` (the root sum and the target proportion of Step 4), then the probability of `E`
under the uniform law on `S` is `(c/L)^k` up to `e + e' + e e'` (`hunif_of_sandwich`), which is
the hypothesis `hunif` of `poisson_law` once `avg` over the subtype `↥S` is unfolded
(`avg_coe`).
-/

open Finset

namespace ConicFarey

/-- Relative errors compose. -/
lemma abs_sub_le_rel_comp {x A B e e' : ℝ} (hB : 0 ≤ B) (he : 0 ≤ e)
    (h1 : |x - A| ≤ e * A) (h2 : |A - B| ≤ e' * B) :
    |x - B| ≤ (e + e' + e * e') * B := by
  have hA : A ≤ (1 + e') * B := by have := (abs_le.1 h2).2; linarith
  have h1' : |x - A| ≤ e * ((1 + e') * B) := h1.trans (mul_le_mul_of_nonneg_left hA he)
  calc |x - B| = |(x - A) + (A - B)| := by ring_nf
    _ ≤ |x - A| + |A - B| := abs_add_le _ _
    _ ≤ e * ((1 + e') * B) + e' * B := add_le_add h1' h2
    _ = (e + e' + e * e') * B := by ring

/-- `avg` over the subtype of a finite sample space is the plain average. -/
lemma avg_coe {β : Type*} (S : ℕ → Finset β) [∀ n, Nonempty (S n)] (f : ℕ → β → ℝ) (n : ℕ) :
    avg (Ω := fun n => {x // x ∈ S n}) n (fun ω => f n ω.1) = (∑ t ∈ S n, f n t) / (S n).card := by
  unfold avg
  congr 1
  · exact sum_coe_sort (S n) (f n)
  · simp

/-- **`hunif` from Step 5.** -/
theorem hunif_of_sandwich {α β : Type*} (S : Finset β) (E : β → Prop) [DecidablePred E]
    (succP succM : ℕ → α → Finset α) (InP InM : ℕ → α → β → Prop)
    [∀ i x t, Decidable (InP i x t)] [∀ i x t, Decidable (InM i x t)]
    (w : α → ℝ) (r : α) {k : ℕ} {ε ρ e' Bk : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hρ : 0 ≤ ρ)
    (hw : ∀ x, 0 ≤ w x) (hS : 0 < S.card) (hBk : 0 ≤ Bk)
    (hup : ∀ t ∈ S, E t → 1 ≤ phi succP InP k 0 r t)
    (hlow : ∀ t ∈ S, phi succM InM k 0 r t ≤ if E t then 1 else 0)
    (hbaseP : ∀ x, ((S.filter (fun t => InP k x t)).card : ℝ) ≤ (1 + ε) * w x)
    (hbaseM : ∀ x, (1 - ε) * w x ≤ ((S.filter (fun t => InM k x t)).card : ℝ))
    (hsumP : ∀ i < k, ∀ x, ∑ y ∈ succP i x, w y ≤ (1 + ε) * ρ * w x)
    (hsumM : ∀ i < k, ∀ x, (1 - ε) * ρ * w x ≤ ∑ y ∈ succM i x, w y)
    (hnorm : |ρ ^ k * w r / S.card - Bk| ≤ e' * Bk) :
    |((S.filter E).card : ℝ) / S.card - Bk| ≤
      (((1 + ε) ^ (k + 1) - 1) + e' + ((1 + ε) ^ (k + 1) - 1) * e') * Bk := by
  have h := sandwich_count S E succP succM InP InM w r hε hε1 hρ hw hup hlow hbaseP hbaseM
    hsumP hsumM
  have hSR : (0 : ℝ) < S.card := by exact_mod_cast hS
  have he : 0 ≤ (1 + ε) ^ (k + 1) - 1 := by
    have : (1 : ℝ) ≤ (1 + ε) ^ (k + 1) := one_le_pow₀ (by linarith)
    linarith
  have h' : |((S.filter E).card : ℝ) / S.card - ρ ^ k * w r / S.card| ≤
      ((1 + ε) ^ (k + 1) - 1) * (ρ ^ k * w r / S.card) := by
    rw [← sub_div, abs_div, abs_of_pos hSR, mul_div_assoc']
    exact div_le_div_of_nonneg_right h hSR.le
  exact abs_sub_le_rel_comp hBk he h' hnorm

end ConicFarey
