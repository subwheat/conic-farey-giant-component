/-
Glue, part 2b (ii): the lemma reduced to two estimates on the random `θ`.

`binomial_moment_tendsto`: let `img ω ⊆ range N` be the set of occupied blocks (`C(Z,k)` is the number of
its `k`-subsets by Step 1). Assume, for every `k`-set `B` of blocks,
* (Step 2) `P(B occupied) ≤ C/L^k`;
* (Step 5) if `B` is spread, `P(B occupied) = (1 + O(ε)) (c/L)^k` with `ε → 0` uniformly.
If `N/L → λ`, `g/L → 0` and `L → ∞`, then `E C(Z,k) → (λc)^k/k!`. With `λ = 1/(2 log 2)` and
`c = 2aW log 2` the limit is `(aW)^k/k!`, the binomial moment of the Poisson law.
-/
import ConicFarey.SpreadCount

open Finset Filter Topology

namespace ConicFarey

variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]

omit [∀ n, Nonempty (Ω n)] in
lemma avg_nonneg (n : ℕ) {f : Ω n → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ avg n f := by
  unfold avg; exact div_nonneg (sum_nonneg fun ω _ => h ω) (Nat.cast_nonneg _)

/-- **The lemma, reduced**: Step 2 and Step 5 for each `k`-set of blocks give the limit of
`E C(Z,k)`. -/
theorem binomial_moment_tendsto (img : ∀ n, Ω n → Finset ℕ) (N g : ℕ → ℕ) (L ε : ℕ → ℝ)
    {k : ℕ} (hk : 1 ≤ k) {lam c C : ℝ} (hlam : 0 ≤ lam) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hL : Tendsto L atTop atTop) (hN : Tendsto (fun n => (N n : ℝ) / L n) atTop (𝓝 lam))
    (hg : Tendsto (fun n => (g n : ℝ) / L n) atTop (𝓝 0)) (hε : Tendsto ε atTop (𝓝 0))
    (hU : ∀ n ω, img n ω ⊆ range (N n))
    (hapriori : ∀ n, ∀ B ∈ (range (N n)).powersetCard k,
      avg n (fun ω => if B ⊆ img n ω then (1 : ℝ) else 0) ≤ C / L n ^ k)
    (hunif : ∀ n, ∀ B ∈ (range (N n)).powersetCard k, IsSpread (N n) (g n) B →
      |avg n (fun ω => if B ⊆ img n ω then (1 : ℝ) else 0) - (c / L n) ^ k| ≤
        ε n * (c / L n) ^ k) :
    Tendsto (fun n => avg n (fun ω => (((img n ω).powersetCard k).card : ℝ))) atTop
      (𝓝 ((lam * c) ^ k / k.factorial)) := by
  have hLpos : ∀ᶠ n in atTop, 0 < L n := hL.eventually_gt_atTop 0
  apply moment_tendsto_of_blocks img (fun n => range (N n)) hU k
    (fun n => IsSpread (N n) (g n)) (fun n => (c / L n) ^ k) ε hunif hε
    (spread_count_tendsto N g L hk hlam hc hL hN hg)
  -- Step 3: the non-spread `k`-sets contribute `≤ 3 C (g/L) (N/L)^{k-1} → 0`
  have hb : Tendsto (fun n => 3 * C * ((g n : ℝ) / L n) * ((N n : ℝ) / L n) ^ (k - 1)) atTop
      (𝓝 (3 * C * 0 * lam ^ (k - 1))) :=
    (tendsto_const_nhds.mul hg).mul (hN.pow _)
  rw [mul_zero, zero_mul] at hb
  apply squeeze_zero' (Eventually.of_forall fun n => sum_nonneg fun B _ =>
    avg_nonneg n fun ω => by split_ifs <;> norm_num) _ hb
  filter_upwards [hLpos] with n hn
  set NS := ((range (N n)).powersetCard k).filter (fun B => ¬ IsSpread (N n) (g n) B)
  have hcard : (NS.card : ℝ) ≤ 3 * g n * (N n : ℝ) ^ (k - 1) := by
    exact_mod_cast card_nonspread_le (N n) (g n) k
  calc ∑ B ∈ NS, avg n (fun ω => if B ⊆ img n ω then (1 : ℝ) else 0)
      ≤ ∑ _B ∈ NS, C / L n ^ k := sum_le_sum fun B hB => hapriori n B (mem_filter.1 hB).1
    _ = NS.card * (C / L n ^ k) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 3 * g n * (N n : ℝ) ^ (k - 1) * (C / L n ^ k) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 3 * C * ((g n : ℝ) / L n) * ((N n : ℝ) / L n) ^ (k - 1) := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        rw [div_pow, pow_succ]
        field_simp

/-- **Poisson parameter**: with `λ = 1/(2 log 2)` and `c = 2aW log 2`, `(λc)^k/k! = (aW)^k/k!`. -/
lemma poisson_parameter (a W : ℝ) (k : ℕ) :
    ((1 / (2 * Real.log 2)) * (2 * a * W * Real.log 2)) ^ k / k.factorial =
      (a * W) ^ k / k.factorial := by
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  congr 2
  field_simp

/-- **Convergence in law**: if Steps 2 and 5 hold for every `k ≥ 1`, the number of occupied blocks
(`= Z` by Step 1) converges in law to the Poisson law of parameter `λc`. -/
theorem poisson_law (img : ∀ n, Ω n → Finset ℕ) (N g : ℕ → ℕ) (L : ℕ → ℝ) (ε : ℕ → ℕ → ℝ)
    {lam c : ℝ} (C : ℕ → ℝ) (hlam : 0 ≤ lam) (hc : 0 ≤ c) (hC : ∀ k, 0 ≤ C k)
    (hL : Tendsto L atTop atTop) (hN : Tendsto (fun n => (N n : ℝ) / L n) atTop (𝓝 lam))
    (hg : Tendsto (fun n => (g n : ℝ) / L n) atTop (𝓝 0))
    (hε : ∀ k, Tendsto (ε k) atTop (𝓝 0)) (hU : ∀ n ω, img n ω ⊆ range (N n))
    (hapriori : ∀ k ≥ 1, ∀ n, ∀ B ∈ (range (N n)).powersetCard k,
      avg n (fun ω => if B ⊆ img n ω then (1 : ℝ) else 0) ≤ C k / L n ^ k)
    (hunif : ∀ k ≥ 1, ∀ n, ∀ B ∈ (range (N n)).powersetCard k, IsSpread (N n) (g n) B →
      |avg n (fun ω => if B ⊆ img n ω then (1 : ℝ) else 0) - (c / L n) ^ k| ≤
        ε k n * (c / L n) ^ k) (j : ℕ) :
    Tendsto (fun n => avg n (fun ω => if (img n ω).card = j then (1 : ℝ) else 0)) atTop
      (𝓝 (Real.exp (-(lam * c)) * (lam * c) ^ j / (j.factorial : ℝ))) := by
  apply prob_eq_tendsto_of_factorial_moments (fun n ω => (img n ω).card) (lam * c) _ j
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : ∀ n, avg n (fun ω => (((img n ω).card).choose 0 : ℝ)) = 1 := by
      intro n
      unfold avg
      simp only [Nat.choose_zero_right, Nat.cast_one, sum_const, card_univ, nsmul_eq_mul,
        mul_one]
      have : (0 : ℝ) < Fintype.card (Ω n) := by exact_mod_cast Fintype.card_pos
      exact div_self this.ne'
    simp only [this, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    exact tendsto_const_nhds
  · have h := binomial_moment_tendsto img N g L (ε k) hk hlam hc (hC k) hL hN hg (hε k) hU
      (hapriori k hk) (hunif k hk)
    refine h.congr (fun n => ?_)
    congr 1
    funext ω
    rw [card_powersetCard]

end ConicFarey
