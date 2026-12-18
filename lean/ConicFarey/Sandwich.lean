import ConicFarey.InsideOut
import ConicFarey.PathCount

/-!
# Step 5, assembled in abstract form

Two systems of windows: `U⁺` (`succP`, `InP`) and `U⁻` (`succM`, `InM`), both rooted at `r`
(level `0`, the interval `J^±`).  If
* every target with the event `E` (a contact in each block) is counted by the `U⁺` paths,
* the `U⁻` path count of a target is at most the indicator of `E`,
* the proportion of targets in a last window is `(1 ± ε) w`, and
* (Step 4) the weights of the successors of `x` sum to `(1 ± ε) ρ w x`,
then `#{t : E t} = ρ^k w r` up to the relative error `(1 + ε)^{k+1} - 1`.
-/

open Finset

namespace ConicFarey

variable {α β : Type*}

/-- The count above `x` at level `i`, `k` levels in all. -/
noncomputable def Gcount (succ : ℕ → α → Finset α) (In : ℕ → α → β → Prop) (S : Finset β)
    (k i : ℕ) (x : α) : ℝ :=
  ∑ t ∈ S, phi succ In (k - i) i x t

lemma Gcount_step (succ : ℕ → α → Finset α) (In : ℕ → α → β → Prop) (S : Finset β)
    {k i : ℕ} (hi : i < k) (x : α) :
    Gcount succ In S k i x = ∑ y ∈ succ i x, Gcount succ In S k (i + 1) y := by
  unfold Gcount
  rw [show k - i = (k - (i + 1)) + 1 by omega, sum_phi_succ]

lemma Gcount_top (succ : ℕ → α → Finset α) (In : ℕ → α → β → Prop)
    [∀ i x t, Decidable (In i x t)] (S : Finset β) (k : ℕ) (x : α) :
    Gcount succ In S k k x = ((S.filter (fun t => In k x t)).card : ℝ) := by
  unfold Gcount
  simp only [Nat.sub_self, phi_zero]
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]

/-- **Step 5 in abstract form.** -/
theorem sandwich_count (S : Finset β) (E : β → Prop) [DecidablePred E]
    (succP succM : ℕ → α → Finset α) (InP InM : ℕ → α → β → Prop)
    [∀ i x t, Decidable (InP i x t)] [∀ i x t, Decidable (InM i x t)]
    (w : α → ℝ) (r : α) {k : ℕ} {ε ρ : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hρ : 0 ≤ ρ)
    (hw : ∀ x, 0 ≤ w x)
    (hup : ∀ t ∈ S, E t → 1 ≤ phi succP InP k 0 r t)
    (hlow : ∀ t ∈ S, phi succM InM k 0 r t ≤ if E t then 1 else 0)
    (hbaseP : ∀ x, ((S.filter (fun t => InP k x t)).card : ℝ) ≤ (1 + ε) * w x)
    (hbaseM : ∀ x, (1 - ε) * w x ≤ ((S.filter (fun t => InM k x t)).card : ℝ))
    (hsumP : ∀ i < k, ∀ x, ∑ y ∈ succP i x, w y ≤ (1 + ε) * ρ * w x)
    (hsumM : ∀ i < k, ∀ x, (1 - ε) * ρ * w x ≤ ∑ y ∈ succM i x, w y) :
    |((S.filter E).card : ℝ) - ρ ^ k * w r| ≤ ((1 + ε) ^ (k + 1) - 1) * (ρ ^ k * w r) := by
  have hU := inside_out_upper succP (Gcount succP InP S k) w hε hρ hw
    (fun x => by rw [Gcount_top]; exact hbaseP x)
    (fun i hi x => (Gcount_step succP InP S hi x).le) hsumP 0 (Nat.zero_le _) r
  have hL := inside_out_lower succM (Gcount succM InM S k) w hε1 hρ hw
    (fun x => by rw [Gcount_top]; exact hbaseM x)
    (fun i hi x => (Gcount_step succM InM S hi x).ge) hsumM 0 (Nat.zero_le _) r
  simp only [Nat.sub_zero] at hU hL
  have hcard : ((S.filter E).card : ℝ) = ∑ t ∈ S, if E t then (1 : ℝ) else 0 := by
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
  have hGp : ((S.filter E).card : ℝ) ≤ Gcount succP InP S k 0 r := by
    rw [hcard]
    unfold Gcount
    simp only [Nat.sub_zero]
    apply sum_le_sum
    intro t ht
    split_ifs with h
    · exact hup t ht h
    · exact phi_nonneg succP InP k 0 r t
  have hGm : Gcount succM InM S k 0 r ≤ ((S.filter E).card : ℝ) := by
    rw [hcard]
    unfold Gcount
    simp only [Nat.sub_zero]
    exact sum_le_sum (fun t ht => hlow t ht)
  have hρw : 0 ≤ ρ ^ k * w r := mul_nonneg (pow_nonneg hρ k) (hw r)
  refine squeeze_rel (m := k) hε hε1 hρw ?_ hGm hGp ?_
  · calc (1 - ε) ^ (k + 1) * ρ ^ k * w r = (1 - ε) ^ (k + 1) * ρ ^ k * w r := rfl
      _ ≤ _ := hL
  · exact hU

end ConicFarey
