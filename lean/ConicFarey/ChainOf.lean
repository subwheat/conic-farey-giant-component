/-
Glue, part 2b (iii-a): from the random `θ` to chains (Step 2 for `θ`).

* `card_le_chains`: if every target `t ∈ T` is the end of a chain `x_0 ∈ S₀`, `x_{i+1} ∈ succ_i(x_i)`,
  `x_n = t`, then `#T ≤ #chains` (the chain remembers its end).
* `contact_step_le`: two contacts `s, s'` of `θ` (radii `r, r'`) satisfy `|s' - s| ≤ r + r'`, which is
  the link condition of Step 2; and `θ` is within `r_k` of the last contact (the last link).
* `avg_occupied_le`: for the uniform measure, `P(B occupied) ≤ #chains/#Ω ≤ (C₁/c₀)(A/L)^n`
  as soon as every `θ` with `B` occupied ends a chain and `#Ω ≥ c₀ H_n²` (`apriori_ratio_le`).
-/
import ConicFarey.Reduction
import ConicFarey.Apriori

open Finset

namespace ConicFarey

variable {α : Type*} [DecidableEq α]

theorem card_le_chains (S₀ : Finset α) (succ : ℕ → α → Finset α) (n : ℕ) (T : Finset α)
    (hT : ∀ t ∈ T, ∃ f : ℕ → α, f 0 ∈ S₀ ∧ (∀ i < n, f (i + 1) ∈ succ i (f i)) ∧ f n = t) :
    T.card ≤ (chains S₀ succ n).card := by
  classical
  choose! F hF0 hFs hFn using hT
  apply card_le_card_of_injOn (fun t => (F t n, hist (F t) n))
  · intro t ht
    exact mem_chains S₀ succ (F t) (hF0 t ht) n (hFs t ht)
  · intro t₁ h₁ t₂ h₂ h
    have := congrArg Prod.fst h
    simp only at this
    rw [hFn t₁ h₁, hFn t₂ h₂] at this
    exact this

lemma contact_step_le {θ s s' r r' : ℝ} (h : |θ - s| ≤ r) (h' : |θ - s'| ≤ r') :
    |s' - s| ≤ r + r' := by
  calc |s' - s| = |(θ - s) - (θ - s')| := by ring_nf
    _ ≤ |θ - s| + |θ - s'| := abs_sub _ _
    _ ≤ r + r' := add_le_add h h'

variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]

/-- **Step 2 for `θ`**: `P(B occupied) ≤ (C₁/c₀)(A/L)^k`. Here `tgt` embeds the sample space into
`α` (the target `(q,p)`), and every `ω` with `B` occupied gives a chain ending at `tgt ω`. -/
theorem avg_occupied_le (n : ℕ) (occ : Ω n → Prop) [DecidablePred occ] (tgt : Ω n → α)
    (htgt : Function.Injective tgt) (S₀ : Finset α) (succ : ℕ → α → Finset α) (H : ℕ → ℝ)
    (hH : ∀ i, 0 < H i) {A C₁ L c₀ : ℝ} (hA : 0 ≤ A) (hL : 0 < L) (hc₀ : 0 < c₀)
    (hS₀ : (S₀.card : ℝ) ≤ C₁ * H 0 ^ 2)
    (hB : ∀ i x, ((succ i x).card : ℝ) ≤ A * (H (i + 1) / H i) ^ 2 / L) (k : ℕ)
    (hΩ : c₀ * H k ^ 2 ≤ Fintype.card (Ω n))
    (hchain : ∀ ω, occ ω → ∃ f : ℕ → α, f 0 ∈ S₀ ∧ (∀ i < k, f (i + 1) ∈ succ i (f i)) ∧
      f k = tgt ω) :
    avg n (fun ω => if occ ω then (1 : ℝ) else 0) ≤ C₁ / c₀ * (A / L) ^ k := by
  classical
  set T := (univ.filter occ).image tgt
  have hT : T.card ≤ (chains S₀ succ k).card := by
    apply card_le_chains S₀ succ k T
    intro t ht
    obtain ⟨ω, hω, rfl⟩ := mem_image.1 ht
    exact hchain ω (mem_filter.1 hω).2
  have hTc : T.card = (univ.filter occ).card := card_image_of_injective _ htgt
  have hsum : ∑ ω, (if occ ω then (1 : ℝ) else 0) = (univ.filter occ).card := by
    rw [← sum_filter]; simp
  unfold avg
  rw [hsum]
  have h := apriori_ratio_le S₀ succ H hH hA hL hc₀ hS₀ hB k hΩ
  calc ((univ.filter occ).card : ℝ) / Fintype.card (Ω n)
      ≤ ((chains S₀ succ k).card : ℝ) / Fintype.card (Ω n) := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        rw [← hTc]; exact_mod_cast hT
    _ ≤ _ := h

end ConicFarey
