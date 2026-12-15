/-
Brick A of the weighted Poisson lemma (Lemma 3.1 of the paper):
convergence of the factorial moments `E (Z choose k) → μ^k / k!` for every `k`
implies `P(Z = 0) → exp (-μ)`, by Bonferroni's inequalities.

The probability space at stage `n` is a finite nonempty type `Ω n` with the
uniform measure, which is the setting of the paper (a uniform rational of
bounded height).
-/
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Choose.Sum

open Finset Filter Topology

namespace ConicFarey

/-- Partial alternating sum `∑_{k ≤ m} (-1)^k (z choose k)`. -/
def bonf (z m : ℕ) : ℤ := ∑ k ∈ range (m + 1), (-1) ^ k * (z.choose k : ℤ)

lemma bonf_eq (z m : ℕ) :
    bonf z m = if z = 0 then 1 else (-1) ^ m * ((z - 1).choose m : ℤ) := by
  unfold bonf
  cases z with
  | zero =>
    simp only [ite_true]
    rw [sum_range_succ']
    simp
  | succ n =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    exact Int.alternating_sum_range_choose_eq_choose

/-- Bonferroni, even order: an upper bound for the indicator of `z = 0`. -/
lemma ind_le_bonf_even (z m : ℕ) :
    (if z = 0 then (1 : ℝ) else 0) ≤ (bonf z (2 * m) : ℝ) := by
  rw [bonf_eq]
  split_ifs with h
  · simp
  · have : ((-1 : ℤ) ^ (2 * m)) = 1 := by rw [pow_mul]; simp
    rw [this]; push_cast; positivity

/-- Bonferroni, odd order: a lower bound for the indicator of `z = 0`. -/
lemma bonf_odd_le_ind (z m : ℕ) :
    (bonf z (2 * m + 1) : ℝ) ≤ (if z = 0 then (1 : ℝ) else 0) := by
  rw [bonf_eq]
  split_ifs with h
  · simp
  · have : ((-1 : ℤ) ^ (2 * m + 1)) = -1 := by rw [pow_succ, pow_mul]; simp
    rw [this]; push_cast
    have : (0 : ℝ) ≤ ((z - 1).choose (2 * m + 1) : ℝ) := by positivity
    linarith

/-- Partial sums of the exponential series at `-μ` converge to `exp (-μ)`. -/
lemma tendsto_partial_exp (μ : ℝ) :
    Tendsto (fun m => ∑ k ∈ range (m + 1), (-μ) ^ k / (k.factorial : ℝ)) atTop
      (𝓝 (Real.exp (-μ))) := by
  have h : HasSum (fun k => (-μ) ^ k / (k.factorial : ℝ)) (Real.exp (-μ)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (-μ)
  exact h.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]

/-- Expectation for the uniform measure on `Ω n`. -/
noncomputable def avg (n : ℕ) (f : Ω n → ℝ) : ℝ :=
  (∑ ω, f ω) / (Fintype.card (Ω n) : ℝ)

lemma avg_mono (n : ℕ) {f g : Ω n → ℝ} (h : ∀ ω, f ω ≤ g ω) : avg n f ≤ avg n g := by
  unfold avg
  have : (0 : ℝ) < Fintype.card (Ω n) := by exact_mod_cast Fintype.card_pos
  exact div_le_div_of_nonneg_right (sum_le_sum fun ω _ => h ω) this.le

omit [∀ n, Nonempty (Ω n)] in
lemma avg_bonf (n : ℕ) (Z : Ω n → ℕ) (m : ℕ) :
    avg n (fun ω => (bonf (Z ω) m : ℝ)) =
      ∑ k ∈ range (m + 1), (-1) ^ k * avg n (fun ω => ((Z ω).choose k : ℝ)) := by
  unfold avg bonf
  push_cast
  rw [sum_comm]
  simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  exact sum_congr rfl fun k _ => sum_congr rfl fun ω _ => by ring

/-- **Brick A.** If every factorial moment of `Z n` converges to that of a Poisson
law of parameter `μ`, then `P(Z n = 0) → exp (-μ)`. -/
theorem prob_zero_tendsto_of_factorial_moments (Z : ∀ n, Ω n → ℕ) (μ : ℝ)
    (hmom : ∀ k : ℕ, Tendsto (fun n => avg n (fun ω => ((Z n ω).choose k : ℝ))) atTop
      (𝓝 (μ ^ k / (k.factorial : ℝ)))) :
    Tendsto (fun n => avg n (fun ω => if Z n ω = 0 then (1 : ℝ) else 0)) atTop
      (𝓝 (Real.exp (-μ))) := by
  -- the Bonferroni averages converge to the partial sums of `exp (-μ)`
  have hS : ∀ m, Tendsto (fun n => avg n (fun ω => (bonf (Z n ω) m : ℝ))) atTop
      (𝓝 (∑ k ∈ range (m + 1), (-μ) ^ k / (k.factorial : ℝ))) := by
    intro m
    simp_rw [avg_bonf]
    apply tendsto_finsetSum
    intro k _
    have : (-μ) ^ k / (k.factorial : ℝ) = (-1) ^ k * (μ ^ k / (k.factorial : ℝ)) := by
      rw [neg_pow]; ring
    rw [this]
    exact (hmom k).const_mul _
  have hT := tendsto_partial_exp μ
  have hodd : Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop :=
    tendsto_atTop_mono (fun m => by simp only [id]; omega) tendsto_id
  have heven : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    tendsto_atTop_mono (fun m => by simp only [id]; omega) tendsto_id
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨m, hm⟩ := ((hT.comp hodd).eventually (lt_mem_nhds ha)).exists
    filter_upwards [(hS (2 * m + 1)).eventually (lt_mem_nhds hm)] with n hn
    exact lt_of_lt_of_le hn (avg_mono n fun ω => bonf_odd_le_ind _ _)
  · intro a ha
    obtain ⟨m, hm⟩ := ((hT.comp heven).eventually (gt_mem_nhds ha)).exists
    filter_upwards [(hS (2 * m)).eventually (gt_mem_nhds hm)] with n hn
    exact lt_of_le_of_lt (avg_mono n fun ω => ind_le_bonf_even _ _) hn

/-! ### The full Poisson law: `P(Z = j) → e^{-μ} μ^j / j!` -/

/-- Truncated inclusion–exclusion for `Z = j`. -/
lemma bonfj_eq (z j m : ℕ) :
    (∑ i ∈ range (m + 1), (-1 : ℤ) ^ i * (((j + i).choose j : ℤ) * (z.choose (j + i) : ℤ))) =
      (z.choose j : ℤ) * bonf (z - j) m := by
  unfold bonf
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h := Nat.choose_mul (n := z) (k := j + i) (s := j) (by omega)
  rw [Nat.add_sub_cancel_left] at h
  have h' : ((j + i).choose j : ℤ) * (z.choose (j + i) : ℤ) = (z.choose j : ℤ) * ((z - j).choose i : ℤ) := by
    rw [mul_comm]; exact_mod_cast h
  rw [h']; ring

lemma ind_eq_choose_mul (z j : ℕ) :
    (if z = j then (1 : ℝ) else 0) = (z.choose j : ℝ) * (if z - j = 0 then (1 : ℝ) else 0) := by
  rcases lt_or_ge z j with h | h
  · rw [Nat.choose_eq_zero_of_lt h]; simp [show z ≠ j by omega]
  · by_cases hz : z = j
    · subst hz; simp
    · simp [hz, show z - j ≠ 0 by omega]

lemma ind_le_bonfj_even (z j m : ℕ) :
    (if z = j then (1 : ℝ) else 0) ≤ (z.choose j : ℝ) * (bonf (z - j) (2 * m) : ℝ) := by
  rw [ind_eq_choose_mul]
  exact mul_le_mul_of_nonneg_left (ind_le_bonf_even _ _) (by positivity)

lemma bonfj_odd_le_ind (z j m : ℕ) :
    (z.choose j : ℝ) * (bonf (z - j) (2 * m + 1) : ℝ) ≤ (if z = j then (1 : ℝ) else 0) := by
  rw [ind_eq_choose_mul]
  exact mul_le_mul_of_nonneg_left (bonf_odd_le_ind _ _) (by positivity)

omit [∀ n, Nonempty (Ω n)] in
lemma avg_bonfj (n : ℕ) (Z : Ω n → ℕ) (j m : ℕ) :
    avg n (fun ω => ((Z ω).choose j : ℝ) * (bonf (Z ω - j) m : ℝ)) =
      ∑ i ∈ range (m + 1), (-1) ^ i * ((j + i).choose j : ℝ) *
        avg n (fun ω => ((Z ω).choose (j + i) : ℝ)) := by
  have hpt : ∀ ω, ((Z ω).choose j : ℝ) * (bonf (Z ω - j) m : ℝ) =
      ∑ i ∈ range (m + 1), (-1) ^ i * ((j + i).choose j : ℝ) * ((Z ω).choose (j + i) : ℝ) := by
    intro ω
    have := congrArg (fun x : ℤ => (x : ℝ)) (bonfj_eq (Z ω) j m)
    push_cast at this
    rw [← this]
    refine sum_congr rfl fun i _ => by ring
  simp_rw [hpt]
  unfold avg
  rw [sum_comm]
  simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun ω _ => by ring

lemma coeff_identity (μ : ℝ) (j i : ℕ) :
    (-1) ^ i * ((j + i).choose j : ℝ) * (μ ^ (j + i) / ((j + i).factorial : ℝ)) =
      μ ^ j / (j.factorial : ℝ) * ((-μ) ^ i / (i.factorial : ℝ)) := by
  have h := Nat.add_choose_mul_factorial_mul_factorial i j
  rw [add_comm i j] at h
  have hf : ((j + i).factorial : ℝ) = ((j + i).choose j : ℝ) * j.factorial * i.factorial := by
    rw [← h]; push_cast; ring
  rw [hf, neg_pow, pow_add]
  have h1 : (0 : ℝ) < ((j + i).choose j : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have h2 : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have h3 : (0 : ℝ) < (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos i
  field_simp
  ring

/-- **Brick A, full form.** If every factorial moment of `Z n` converges to that of a
Poisson law of parameter `μ`, then `Z n` converges in law to that Poisson law:
`P(Z n = j) → e^{-μ} μ^j / j!` for every `j`. -/
theorem prob_eq_tendsto_of_factorial_moments (Z : ∀ n, Ω n → ℕ) (μ : ℝ)
    (hmom : ∀ k : ℕ, Tendsto (fun n => avg n (fun ω => ((Z n ω).choose k : ℝ))) atTop
      (𝓝 (μ ^ k / (k.factorial : ℝ)))) (j : ℕ) :
    Tendsto (fun n => avg n (fun ω => if Z n ω = j then (1 : ℝ) else 0)) atTop
      (𝓝 (Real.exp (-μ) * μ ^ j / (j.factorial : ℝ))) := by
  set c : ℝ := μ ^ j / (j.factorial : ℝ)
  have hS : ∀ m, Tendsto (fun n => avg n (fun ω =>
      ((Z n ω).choose j : ℝ) * (bonf (Z n ω - j) m : ℝ))) atTop
      (𝓝 (c * ∑ i ∈ range (m + 1), (-μ) ^ i / (i.factorial : ℝ))) := by
    intro m
    simp_rw [avg_bonfj]
    rw [mul_sum]
    apply tendsto_finsetSum
    intro i _
    rw [← coeff_identity]
    exact (hmom (j + i)).const_mul _
  have hT : Tendsto (fun m => c * ∑ i ∈ range (m + 1), (-μ) ^ i / (i.factorial : ℝ)) atTop
      (𝓝 (c * Real.exp (-μ))) := (tendsto_partial_exp μ).const_mul c
  have hlim : Real.exp (-μ) * μ ^ j / (j.factorial : ℝ) = c * Real.exp (-μ) := by
    simp only [c]; ring
  rw [hlim]
  have hodd : Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop :=
    tendsto_atTop_mono (fun m => by simp only [id]; omega) tendsto_id
  have heven : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    tendsto_atTop_mono (fun m => by simp only [id]; omega) tendsto_id
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨m, hm⟩ := ((hT.comp hodd).eventually (lt_mem_nhds ha)).exists
    filter_upwards [(hS (2 * m + 1)).eventually (lt_mem_nhds hm)] with n hn
    exact lt_of_lt_of_le hn (avg_mono n fun ω => bonfj_odd_le_ind _ _ _)
  · intro a ha
    obtain ⟨m, hm⟩ := ((hT.comp heven).eventually (gt_mem_nhds ha)).exists
    filter_upwards [(hS (2 * m)).eventually (gt_mem_nhds hm)] with n hn
    exact lt_of_le_of_lt (avg_mono n fun ω => ind_le_bonfj_even _ _ _) hn

end ConicFarey
