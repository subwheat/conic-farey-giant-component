import ConicFarey.Normalize
import ConicFarey.Reduction
import ConicFarey.InsideOut

/-!
# Brick 4a: the Poisson law from Step 5 sandwiches on a finite sample space

The sample space is the finite set `S n` of targets with the uniform law.  If
* the a priori bound holds for every `k`-set of blocks (`hapriori`, Step 2), and
* every spread `k`-set of blocks has its probability squeezed between the two Step 5 sandwiches
  with level error `δ k n → 0` and exact normalisation (`hsand`, Steps 4–5 and `Normalize`),

then `#{t ∈ S n : Z(t) = j}/#S n → e^{-λc}(λc)^j/j!` (`poisson_law_of_sandwich`).
`sandwich_rel` packages `hunif_of_sandwich` with `e' = 0`.
-/

open Finset Filter Topology

namespace ConicFarey

/-- `hunif_of_sandwich` with exact normalisation (`e' = 0`). -/
theorem sandwich_rel {α β : Type*} (S : Finset β) (E : β → Prop) [DecidablePred E]
    (succP succM : ℕ → α → Finset α) (InP InM : ℕ → α → β → Prop)
    [∀ i x t, Decidable (InP i x t)] [∀ i x t, Decidable (InM i x t)]
    (w : α → ℝ) (r : α) {k : ℕ} {ε ρ Bk : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hρ : 0 ≤ ρ)
    (hw : ∀ x, 0 ≤ w x) (hS : 0 < S.card) (hBk : 0 ≤ Bk)
    (hup : ∀ t ∈ S, E t → 1 ≤ phi succP InP k 0 r t)
    (hlow : ∀ t ∈ S, phi succM InM k 0 r t ≤ if E t then 1 else 0)
    (hbaseP : ∀ x, ((S.filter (fun t => InP k x t)).card : ℝ) ≤ (1 + ε) * w x)
    (hbaseM : ∀ x, (1 - ε) * w x ≤ ((S.filter (fun t => InM k x t)).card : ℝ))
    (hsumP : ∀ i < k, ∀ x, ∑ y ∈ succP i x, w y ≤ (1 + ε) * ρ * w x)
    (hsumM : ∀ i < k, ∀ x, (1 - ε) * ρ * w x ≤ ∑ y ∈ succM i x, w y)
    (hnorm : ρ ^ k * w r / S.card = Bk) :
    |((S.filter E).card : ℝ) / S.card - Bk| ≤ ((1 + ε) ^ (k + 1) - 1) * Bk := by
  have h := hunif_of_sandwich (e' := 0) S E succP succM InP InM w r hε hε1 hρ hw hS hBk hup hlow
    hbaseP hbaseM hsumP hsumM (by rw [hnorm, sub_self, abs_zero, zero_mul])
  simpa using h

/-- The uniform average of an indicator over `S` is a proportion. -/
lemma avg_indicator {β : Type*} (S : ℕ → Finset β) [∀ n, Nonempty (S n)] (P : ℕ → β → Prop)
    [∀ n, DecidablePred (P n)] (n : ℕ) :
    avg (Ω := fun n => {x // x ∈ S n}) n (fun ω => if P n ω.1 then (1 : ℝ) else 0) =
      (((S n).filter (P n)).card : ℝ) / (S n).card := by
  rw [avg_coe S (fun n t => if P n t then (1 : ℝ) else 0) n, sum_boole]

/-- **Brick 4a: the Poisson law on a finite sample space of targets.** -/
theorem poisson_law_of_sandwich {β : Type*} (S : ℕ → Finset β) [∀ n, Nonempty (S n)]
    (img : ℕ → β → Finset ℕ) (N g : ℕ → ℕ) (L : ℕ → ℝ) (δ : ℕ → ℕ → ℝ) {lam c : ℝ}
    (C : ℕ → ℝ) (hlam : 0 ≤ lam) (hc : 0 ≤ c) (hC : ∀ k, 0 ≤ C k)
    (hL : Tendsto L atTop atTop) (hN : Tendsto (fun n => (N n : ℝ) / L n) atTop (𝓝 lam))
    (hg : Tendsto (fun n => (g n : ℝ) / L n) atTop (𝓝 0))
    (hδ : ∀ k, Tendsto (δ k) atTop (𝓝 0)) (hU : ∀ n, ∀ t ∈ S n, img n t ⊆ range (N n))
    (hapriori : ∀ k ≥ 1, ∀ n, ∀ B ∈ (range (N n)).powersetCard k,
      (((S n).filter (fun t => B ⊆ img n t)).card : ℝ) / (S n).card ≤ C k / L n ^ k)
    (hsand : ∀ k ≥ 1, ∀ n, ∀ B ∈ (range (N n)).powersetCard k, IsSpread (N n) (g n) B →
      |(((S n).filter (fun t => B ⊆ img n t)).card : ℝ) / (S n).card - (c / L n) ^ k| ≤
        ((1 + δ k n) ^ (k + 1) - 1) * (c / L n) ^ k) (j : ℕ) :
    Tendsto (fun n => (((S n).filter (fun t => (img n t).card = j)).card : ℝ) / (S n).card)
      atTop (𝓝 (Real.exp (-(lam * c)) * (lam * c) ^ j / (j.factorial : ℝ))) := by
  have h := poisson_law (Ω := fun n => {x // x ∈ S n}) (fun n ω => img n ω.1) N g L
    (fun k n => (1 + δ k n) ^ (k + 1) - 1) C hlam hc hC hL hN hg
    (fun k => tendsto_rel_err (hδ k) k) (fun n ω => hU n ω.1 ω.2)
    (fun k hk n B hB => by
      rw [avg_indicator S (fun n t => B ⊆ img n t) n]; exact hapriori k hk n B hB)
    (fun k hk n B hB hsp => by
      rw [avg_indicator S (fun n t => B ⊆ img n t) n]; exact hsand k hk n B hB hsp) j
  refine h.congr (fun n => ?_)
  exact avg_indicator S (fun n t => (img n t).card = j) n

end ConicFarey
