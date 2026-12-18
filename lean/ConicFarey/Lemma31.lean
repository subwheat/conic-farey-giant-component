import ConicFarey.SandwichOn
import ConicFarey.PoissonSandwich

/-!
# Brick 4c-ii: Lemma 3.1 assembled

`SandwichData S E θ k ε Bk` bundles what Steps 1–5 give for one spread set of `k` blocks: the
candidate windows `cand i` of the blocks (centres `s`, radii `rad`), a root `r`, weights `w`
and a rate `ρ`, with
* a chain of windows around `θ_t` for every target with the event `E` (`hchain`),
* nesting and one contact per block (`hdec`, `huniq`, `hE`),
* the base counts and the level sums with error `ε` on the windows actually reached
  (as given by `base_counts` and `level_sums`), the lower ones only on the windows inside
  `[lo, hi]` (`innerReach`; the root `J` is one of them), and
* the exact normalisation `ρ^k w r/#S = Bk` (`root_norm`).
`SandwichData.rel` turns it into the relative bound of Step 5.

`lemma_3_1`: if from some `n₀` on, the a priori bound (Step 2) holds for every `k`-set of blocks
and every spread `k`-set has `SandwichData` with `Bk = (c/L)^k` and error `δ k n → 0`, then the
number `Z` of blocks of `{1, …, N}` where `θ_t` has a contact is asymptotically Poisson:
`#{t : Z(t) = j}/#S → e^{-λc}(λc)^j/j!`.
-/

open Finset Filter Topology

namespace ConicFarey

variable {α β : Type*}

/-- **What Steps 1–5 give for one spread set of `k` blocks.** -/
def SandwichData (α : Type*) (S : Finset β) (E : β → Prop) (θ : β → ℝ) (k : ℕ) (ε Bk : ℝ) :
    Prop :=
  ∃ (cand : ℕ → Finset α) (s rad w : α → ℝ) (r : α) (η ρ lo hi : ℝ), 0 ≤ ρ ∧
    (lo ≤ s r - rad r ∧ s r + rad r ≤ hi) ∧
    (∀ i ≤ k, ∀ x ∈ reach cand r i, 0 ≤ w x) ∧
    (∀ t ∈ S, E t → ∃ f : ℕ → α, f 0 = r ∧ (∀ i ≤ k, |θ t - s (f i)| ≤ rad (f i)) ∧
      (∀ i < k, f (i + 1) ∈ cand (i + 1)) ∧ (∀ i < k, rad (f (i + 1)) ≤ η * rad (f i))) ∧
    (∀ j x y, x ∈ reach cand r j → y ∈ cand (j + 1) → |s y - s x| ≤ (1 - η) * rad x →
      rad y ≤ η * rad x) ∧
    (∀ t ∈ S, ∀ j y y', y ∈ cand (j + 1) → y' ∈ cand (j + 1) → |θ t - s y| ≤ rad y →
      |θ t - s y'| ≤ rad y' → y = y') ∧
    (∀ t ∈ S, ∀ f : ℕ → α, f 0 = r → (∀ i ≤ k, |θ t - s (f i)| ≤ rad (f i)) →
      (∀ i < k, f (i + 1) ∈ cand (i + 1)) → E t) ∧
    (∀ x ∈ reach cand r k, ((S.filter (fun t => InW θ s rad k x t)).card : ℝ) ≤ (1 + ε) * w x) ∧
    (∀ x ∈ innerReach cand r s rad lo hi k,
      (1 - ε) * w x ≤ ((S.filter (fun t => InW θ s rad k x t)).card : ℝ)) ∧
    (∀ i < k, ∀ x ∈ reach cand r i,
      ∑ y ∈ succWin cand s rad (1 + η) i x, w y ≤ (1 + ε) * ρ * w x) ∧
    (∀ i < k, ∀ x ∈ innerReach cand r s rad lo hi i,
      (1 - ε) * ρ * w x ≤ ∑ y ∈ succWin cand s rad (1 - η) i x, w y) ∧
    ρ ^ k * w r / S.card = Bk

/-- `SandwichData` gives the relative bound of Step 5. -/
theorem SandwichData.rel {S : Finset β} {E : β → Prop} [DecidablePred E] {θ : β → ℝ} {k : ℕ}
    {ε Bk : ℝ} (h : SandwichData α S E θ k ε Bk) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hS : 0 < S.card) :
    |((S.filter E).card : ℝ) / S.card - Bk| ≤ ((1 + ε) ^ (k + 1) - 1) * Bk := by
  obtain ⟨cand, s, rad, w, r, η, ρ, lo, hi, hρ, hJr, hw, hchain, hdec, huniq, hE, hbP, hbM, hsP,
    hsM, hn⟩ := h
  exact theta_sandwich_on S E cand s rad θ w r hε hε1 hρ hS hw hchain hdec huniq hE hbP hJr hbM
    hsP hsM hn

/-- **Lemma 3.1 (weighted Poisson law), assembled.** -/
theorem lemma_3_1 (S : ℕ → Finset β) [∀ n, Nonempty (S n)] (θ : ℕ → β → ℝ)
    (img : ℕ → β → Finset ℕ) (N g : ℕ → ℕ) (L : ℕ → ℝ) (δ : ℕ → ℕ → ℝ) {lam c : ℝ}
    (C : ℕ → ℝ) (n₀ : ℕ) (hlam : 0 ≤ lam) (hc : 0 ≤ c) (hC : ∀ k, 0 ≤ C k)
    (hL : Tendsto L atTop atTop) (hN : Tendsto (fun n => (N n : ℝ) / L n) atTop (𝓝 lam))
    (hg : Tendsto (fun n => (g n : ℝ) / L n) atTop (𝓝 0))
    (hδ : ∀ k, Tendsto (δ k) atTop (𝓝 0))
    (hδ01 : ∀ k, ∀ n ≥ n₀, 0 ≤ δ k n ∧ δ k n ≤ 1)
    (hU : ∀ n ≥ n₀, ∀ t ∈ S n, img n t ⊆ range (N n))
    (hapriori : ∀ k ≥ 1, ∀ n ≥ n₀, ∀ B ∈ (range (N n)).powersetCard k,
      (((S n).filter (fun t => B ⊆ img n t)).card : ℝ) / (S n).card ≤ C k / L n ^ k)
    (hwin : ∀ k ≥ 1, ∀ n ≥ n₀, ∀ B ∈ (range (N n)).powersetCard k, IsSpread (N n) (g n) B →
      SandwichData α (S n) (fun t => B ⊆ img n t) (θ n) k (δ k n) ((c / L n) ^ k))
    (j : ℕ) :
    Tendsto (fun n => (((S n).filter (fun t => (img n t).card = j)).card : ℝ) / (S n).card)
      atTop (𝓝 (Real.exp (-(lam * c)) * (lam * c) ^ j / (j.factorial : ℝ))) := by
  rw [← tendsto_add_atTop_iff_nat n₀]
  have hsh : Tendsto (fun n => n + n₀) atTop atTop := tendsto_add_atTop_nat n₀
  refine poisson_law_of_sandwich (fun n => S (n + n₀)) (fun n => img (n + n₀))
    (fun n => N (n + n₀)) (fun n => g (n + n₀)) (fun n => L (n + n₀))
    (fun k n => δ k (n + n₀)) C hlam hc hC (hL.comp hsh) (hN.comp hsh) (hg.comp hsh)
    (fun k => (hδ k).comp hsh) (fun n => hU (n + n₀) (by omega))
    (fun k hk n => hapriori k hk (n + n₀) (by omega)) ?_ j
  intro k hk n B hB hsp
  have hS : 0 < (S (n + n₀)).card := Finset.card_pos.2 (by
    obtain ⟨x⟩ := (inferInstance : Nonempty (S (n + n₀)))
    exact ⟨x.1, x.2⟩)
  obtain ⟨h0, h1⟩ := hδ01 k (n + n₀) (by omega)
  exact (hwin k hk (n + n₀) (by omega) B hB hsp).rel h0 h1 hS

end ConicFarey
