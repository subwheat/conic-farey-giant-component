/-
Glue, part 2a: exchanging the sums.

By Step 1 (`choose_Z_eq_card_blocks`), `C(Z,k)` is the number of `k`-sets of blocks that each contain a
contact. For any finite universe `U` of blocks containing the occupied ones,
`avg C(Z,k) = Σ_{B ⊆ U, #B = k} P(every block of B contains a contact)` (`avg_card_powersetCard`).
Splitting the `k`-sets into spread and non-spread ones and applying `assembly_limit` gives the limit of
the binomial moments (`moment_tendsto_of_blocks`), in the form needed by the Bonferroni brick.
-/
import ConicFarey.Assembly
import ConicFarey.Bonferroni

open Finset Filter Topology

namespace ConicFarey

lemma powersetCard_eq_filter {β : Type*} [DecidableEq β] {s U : Finset β} (hs : s ⊆ U) (k : ℕ) :
    s.powersetCard k = (U.powersetCard k).filter (· ⊆ s) := by
  ext B
  simp only [mem_powersetCard, mem_filter]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1.trans hs, h2⟩, h1⟩
  · rintro ⟨⟨_, h2⟩, h1⟩; exact ⟨h1, h2⟩

variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]

omit [∀ n, Nonempty (Ω n)] in
/-- **Exchange of sums**: `avg #(k-subsets of img ω) = Σ_B P(B ⊆ img ω)`. -/
theorem avg_card_powersetCard {β : Type*} [DecidableEq β] (n : ℕ) (img : Ω n → Finset β)
    (U : Finset β) (hU : ∀ ω, img ω ⊆ U) (k : ℕ) :
    avg n (fun ω => (((img ω).powersetCard k).card : ℝ)) =
      ∑ B ∈ U.powersetCard k, avg n (fun ω => if B ⊆ img ω then (1 : ℝ) else 0) := by
  unfold avg
  rw [← sum_div]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro ω _
  show (((img ω).powersetCard k).card : ℝ) = _
  rw [powersetCard_eq_filter (hU ω), card_filter]
  push_cast
  rfl

/-- **Binomial moments from blocks**: the `k`-sets of blocks split into spread (`Sp`) and
non-spread (`NS`) ones; Step 5 on `Sp`, Step 3 on `NS`, and `#Sp · m → main` give
`avg #(k-subsets) → main`. -/
theorem moment_tendsto_of_blocks {β : Type*} [DecidableEq β] (img : ∀ n, Ω n → Finset β)
    (U : ℕ → Finset β) (hU : ∀ n ω, img n ω ⊆ U n) (k : ℕ) (spread : ℕ → Finset β → Prop)
    [∀ n, DecidablePred (spread n)] (m ε : ℕ → ℝ) {main : ℝ}
    (hunif : ∀ n, ∀ B ∈ (U n).powersetCard k, spread n B →
      |avg n (fun ω => if B ⊆ img n ω then (1 : ℝ) else 0) - m n| ≤ ε n * m n)
    (hε : Tendsto ε atTop (𝓝 0))
    (hcount : Tendsto (fun n => (((U n).powersetCard k).filter (spread n)).card * m n) atTop
      (𝓝 main))
    (hns : Tendsto (fun n => ∑ B ∈ ((U n).powersetCard k).filter (fun B => ¬ spread n B),
      avg n (fun ω => if B ⊆ img n ω then (1 : ℝ) else 0)) atTop (𝓝 0)) :
    Tendsto (fun n => avg n (fun ω => (((img n ω).powersetCard k).card : ℝ))) atTop
      (𝓝 main) := by
  have h := assembly_limit (F := atTop)
    (fun n => ((U n).powersetCard k).filter (spread n))
    (fun n => ((U n).powersetCard k).filter (fun B => ¬ spread n B))
    (fun n B => avg n (fun ω => if B ⊆ img n ω then (1 : ℝ) else 0)) m ε
    (fun n B hB => hunif n B (mem_filter.1 hB).1 (mem_filter.1 hB).2) hε hcount hns
  refine h.congr (fun n => ?_)
  rw [avg_card_powersetCard n (img n) (U n) (hU n) k, sum_filter_add_sum_filter_not]

end ConicFarey
