/-
Step 2, the chain.

`chains S₀ succ n`: sequences `x₀ ∈ S₀`, `x_{i+1} ∈ succ i x_i`, stored as (last element, history).
`card_chains_le`: their number is at most `#S₀ · ∏_{i<n} B_i` when every `succ i x` has at most `B_i`
elements; `mem_chains`: every such sequence is counted.

`card_link_le`: one link of (eq:apriori). If `H ≤ Q < 2H`, `H' ≥ LH` and `δ = 2c/(LH²)`
(`c = a w̄`), the fractions `p'/q' ≠ P/Q` with `H' ≤ q' < 2H'` and `|p'/q' - P/Q| ≤ δ` number at
most `4(8c+1)(H'/H)²/L`. Multiplied along the chain this gives `E(H_1,…,H_k) ≪ L^{-k}`.
-/
import ConicFarey.Neighbour

open Finset

namespace ConicFarey

variable {α : Type*} [DecidableEq α]

/-- Chains of length `n + 1`, as (last element, earlier elements in reverse order). -/
def chains (S₀ : Finset α) (succ : ℕ → α → Finset α) : ℕ → Finset (α × List α)
  | 0 => S₀.image (fun x => (x, []))
  | n + 1 => (chains S₀ succ n).biUnion (fun p => (succ n p.1).image (fun y => (y, p.1 :: p.2)))

/-- The history `[f (n-1), …, f 0]`. -/
def hist (f : ℕ → α) : ℕ → List α
  | 0 => []
  | n + 1 => f n :: hist f n

lemma mem_chains (S₀ : Finset α) (succ : ℕ → α → Finset α) (f : ℕ → α) (h0 : f 0 ∈ S₀) :
    ∀ n, (∀ i < n, f (i + 1) ∈ succ i (f i)) → (f n, hist f n) ∈ chains S₀ succ n
  | 0, _ => by simp [chains, hist, h0]
  | n + 1, h => by
    simp only [chains, mem_biUnion, mem_image, Prod.mk.injEq]
    refine ⟨(f n, hist f n), mem_chains S₀ succ f h0 n (fun i hi => h i (by omega)),
      f (n + 1), h n (by omega), rfl, rfl⟩

omit [DecidableEq α] in
lemma hist_injective {f g : ℕ → α} {n : ℕ} (h : (f n, hist f n) = (g n, hist g n)) :
    ∀ i ≤ n, f i = g i := by
  induction n with
  | zero => intro i hi; simp at hi; subst hi; exact (Prod.mk.inj h).1
  | succ n ih =>
    intro i hi
    have h2 := (Prod.mk.inj h).2
    simp only [hist, List.cons.injEq] at h2
    rcases Nat.lt_or_ge i (n + 1) with hi' | hi'
    · exact ih (Prod.ext h2.1 h2.2) i (by omega)
    · have : i = n + 1 := by omega
      subst this; exact (Prod.mk.inj h).1

/-- **Counting chains**: `#chains ≤ #S₀ · ∏ B_i`. -/
theorem card_chains_le (S₀ : Finset α) (succ : ℕ → α → Finset α) (B : ℕ → ℝ)
    (hB0 : ∀ i, 0 ≤ B i) (hB : ∀ i x, ((succ i x).card : ℝ) ≤ B i) :
    ∀ n, ((chains S₀ succ n).card : ℝ) ≤ S₀.card * ∏ i ∈ range n, B i
  | 0 => by
    simp only [chains, range_zero, prod_empty, mul_one]
    exact_mod_cast card_image_le
  | n + 1 => by
    have ih := card_chains_le S₀ succ B hB0 hB n
    have h1 : (chains S₀ succ (n + 1)).card ≤
        ∑ p ∈ chains S₀ succ n, ((succ n p.1).image (fun y => (y, p.1 :: p.2))).card :=
      card_biUnion_le
    have h2 : ∀ p ∈ chains S₀ succ n,
        (((succ n p.1).image (fun y => (y, p.1 :: p.2))).card : ℝ) ≤ B n := fun p _ =>
      le_trans (by exact_mod_cast card_image_le) (hB n p.1)
    calc ((chains S₀ succ (n + 1)).card : ℝ)
        ≤ ∑ p ∈ chains S₀ succ n, (((succ n p.1).image (fun y => (y, p.1 :: p.2))).card : ℝ) := by
          exact_mod_cast h1
      _ ≤ ∑ p ∈ chains S₀ succ n, B n := sum_le_sum h2
      _ = (chains S₀ succ n).card * B n := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (S₀.card * ∏ i ∈ range n, B i) * B n := mul_le_mul_of_nonneg_right ih (hB0 n)
      _ = S₀.card * ∏ i ∈ range (n + 1), B i := by rw [prod_range_succ]; ring

/-- **One link of (eq:apriori)**: at most `4(8c+1)(H'/H)²/L` neighbours. -/
theorem card_link_le {Q P H H' : ℤ} {c L : ℝ} (hc : 0 ≤ c) (hL : 1 ≤ L) (hH : 0 < H)
    (hQ1 : H ≤ Q) (hQ2 : Q < 2 * H) (hcop : IsCoprime Q P) (hr : L * H ≤ H')
    (S : Finset (ℤ × ℤ))
    (hS : ∀ x ∈ S, (H' ≤ x.1 ∧ x.1 < 2 * H') ∧ x.2 * Q - P * x.1 ≠ 0 ∧
      |(x.2 : ℝ) / x.1 - P / Q| ≤ 2 * c / (L * H ^ 2)) :
    (S.card : ℝ) ≤ 4 * (8 * c + 1) * ((H' : ℝ) / H) ^ 2 / L := by
  have hHR : (0 : ℝ) < H := by exact_mod_cast hH
  have hQ0 : 0 < Q := lt_of_lt_of_le hH hQ1
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ0
  have hQ1R : (H : ℝ) ≤ Q := by exact_mod_cast hQ1
  have hQ2R : (Q : ℝ) < 2 * H := by exact_mod_cast hQ2
  have hL0 : 0 < L := by linarith
  have hH'R : L * H ≤ (H' : ℝ) := hr
  have hH'0 : (0 : ℝ) < H' := by nlinarith
  have hH'Z : 0 < H' := by exact_mod_cast hH'0
  set δ := 2 * c / (L * H ^ 2) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  set E := ⌈δ * Q * (2 * H')⌉ with hEdef
  have hE1 : δ * Q * (2 * H') ≤ E := Int.le_ceil _
  have hE2 : (E : ℝ) < δ * Q * (2 * H') + 1 := Int.ceil_lt_add_one _
  have h := card_close_le hQ0 hcop hH'Z hδ0 hE1 S hS
  set r := (H' : ℝ) / H with hrdef
  have hrH : (H' : ℝ) = r * H := by rw [hrdef]; field_simp
  have hrL : L ≤ r := by rw [hrdef, le_div_iff₀ hHR]; exact hH'R
  have hr1 : 1 ≤ r := le_trans hL hrL
  have hdQ : δ * Q * (2 * H') ≤ 8 * c * r / L := by
    rw [hrH, hδ]
    have : 2 * c / (L * H ^ 2) * Q * (2 * (r * H)) = 4 * c * r * Q / (L * H) := by
      field_simp; ring
    rw [this, div_le_div_iff₀ (by positivity) hL0]
    have : 4 * c * r * Q * L ≤ 4 * c * r * (2 * H) * L := by
      have : 0 ≤ 4 * c * r * L := by positivity
      nlinarith
    nlinarith
  have hE0 : (0 : ℝ) ≤ E := le_trans (by positivity) hE1
  have hEb : (E : ℝ) ≤ (8 * c + 1) * r / L := by
    have : 1 ≤ r / L := by rw [le_div_iff₀ hL0]; linarith
    have : (8 * c + 1) * r / L = 8 * c * r / L + r / L := by ring
    linarith
  have hq : (H' : ℝ) / Q + 1 ≤ 2 * r := by
    have : (H' : ℝ) / Q ≤ r := by
      rw [hrdef]; exact div_le_div_of_nonneg_left hH'0.le hHR hQ1R
    linarith
  calc (S.card : ℝ) ≤ 2 * E * (H' / Q + 1) := h
    _ ≤ 2 * ((8 * c + 1) * r / L) * (2 * r) := by
        apply mul_le_mul (by linarith) hq (by positivity) (by positivity)
    _ = 4 * (8 * c + 1) * r ^ 2 / L := by ring

end ConicFarey
