/-
Step 2, local count: the neighbours of a primitive vector.

Given a primitive `(Q,P)` with `Q > 0` and an integer `e`, the solutions `(q',p')` of
`p'Q - Pq' = e` with `a ≤ q' < b` form (part of) a coset of `ℤ(Q,P)`, so there are at most
`(b - a)/Q + 1` of them (`card_sol_le`). Summing over `0 < |e| ≤ E` gives at most
`2E((b - a)/Q + 1)` neighbours (`card_nbr_le`), and `|p'/q' - P/Q| ≤ δ` forces
`|p'Q - Pq'| ≤ δQq'` (`abs_cross_le`). This is the count behind (eq:apriori).
-/
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Analysis.SpecialFunctions.Exponential

open Finset

namespace ConicFarey

/-- Solutions of `p'Q - Pq' = e` with `a ≤ q' < b`. -/
def sol (Q P e a b : ℤ) : Finset (ℤ × ℤ) :=
  ((Ico a b).filter (fun q' => Q ∣ e + P * q')).image (fun q' => (q', (e + P * q') / Q))

lemma mem_sol {Q P e a b : ℤ} (hQ : Q ≠ 0) {x : ℤ × ℤ} :
    x ∈ sol Q P e a b ↔ (a ≤ x.1 ∧ x.1 < b) ∧ x.2 * Q - P * x.1 = e := by
  obtain ⟨q', p'⟩ := x
  simp only [sol, mem_image, mem_filter, mem_Ico, Prod.mk.injEq]
  constructor
  · rintro ⟨y, ⟨hy, hd⟩, rfl, rfl⟩
    refine ⟨hy, ?_⟩
    rw [Int.ediv_mul_cancel hd]; ring
  · rintro ⟨hy, he⟩
    refine ⟨q', ⟨hy, ⟨p', by linarith⟩⟩, rfl, ?_⟩
    rw [show e + P * q' = p' * Q by linarith, Int.mul_ediv_cancel _ hQ]

lemma card_sol_le {Q P e a b : ℤ} (hQ : 0 < Q) (hcop : IsCoprime Q P) (hab : a ≤ b) :
    ((sol Q P e a b).card : ℝ) ≤ (b - a) / Q + 1 := by
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hnn : (0 : ℝ) ≤ (b - a) / Q + 1 := by
    have : (0 : ℝ) ≤ (b : ℝ) - a := by
      have : (a : ℝ) ≤ b := by exact_mod_cast hab
      linarith
    positivity
  set F := (Ico a b).filter (fun q' => Q ∣ e + P * q') with hF
  have hc : (sol Q P e a b).card ≤ F.card := card_image_le
  by_cases hne : F.Nonempty
  · obtain ⟨q0, hq0⟩ := hne
    have hq0' := (mem_filter.1 hq0).2
    have hFeq : F = (Ico a b).filter (fun x => x ≡ q0 [ZMOD Q]) := by
      ext x
      simp only [hF, mem_filter, and_congr_right_iff]
      intro _
      show _ ↔ x ≡ q0 [ZMOD Q]
      rw [Int.modEq_comm, Int.modEq_iff_dvd]
      · constructor
        · intro h
          have : Q ∣ P * (x - q0) := by
            have := dvd_sub h hq0'; rw [show e + P * x - (e + P * q0) = P * (x - q0) by ring] at this
            exact this
          exact hcop.dvd_of_dvd_mul_left this
        · intro h
          have : Q ∣ (e + P * q0) + P * (x - q0) := dvd_add hq0' (dvd_mul_of_dvd_right h P)
          rwa [show e + P * q0 + P * (x - q0) = e + P * x by ring] at this
    have hcard := Int.Ico_filter_modEq_card a b hQ q0
    rw [← hFeq] at hcard
    have hceil : ((⌈((b : ℚ) - q0) / Q⌉ - ⌈((a : ℚ) - q0) / Q⌉ : ℤ) : ℚ) < (b - a) / Q + 1 := by
      have h1 := Int.ceil_lt_add_one (((b : ℚ) - q0) / Q)
      have h2 := Int.le_ceil (((a : ℚ) - q0) / Q)
      have : ((b : ℚ) - q0) / Q - ((a : ℚ) - q0) / Q = (b - a) / Q := by ring
      push_cast
      linarith
    have hFq : (F.card : ℚ) ≤ (b - a) / Q + 1 := by
      have : (F.card : ℤ) = max (⌈((b : ℚ) - q0) / Q⌉ - ⌈((a : ℚ) - q0) / Q⌉) 0 := by
        exact_mod_cast hcard
      have hq : (F.card : ℚ) = ((max (⌈((b : ℚ) - q0) / Q⌉ - ⌈((a : ℚ) - q0) / Q⌉) 0 : ℤ) : ℚ) := by
        exact_mod_cast this
      rw [hq]
      have hab' : (0 : ℚ) ≤ (b - a) / Q + 1 := by
        have : (a : ℚ) ≤ b := by exact_mod_cast hab
        have : (0 : ℚ) < Q := by exact_mod_cast hQ
        have : (0 : ℚ) ≤ (b - a) / Q := div_nonneg (by linarith) this.le
        linarith
      rcases le_total (⌈((b : ℚ) - q0) / Q⌉ - ⌈((a : ℚ) - q0) / Q⌉) 0 with h | h
      · rw [max_eq_right h]; simpa using hab'
      · rw [max_eq_left h]; exact hceil.le
    have hFr : (F.card : ℝ) ≤ (b - a) / Q + 1 := by
      have := (Rat.cast_le (K := ℝ)).2 hFq
      push_cast at this
      exact this
    calc ((sol Q P e a b).card : ℝ) ≤ F.card := by exact_mod_cast hc
      _ ≤ _ := hFr
  · rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, card_empty, Nat.le_zero] at hc
    rw [hc]; simpa using hnn

/-- Neighbours: `0 < |p'Q - Pq'| ≤ E`, `a ≤ q' < b`. -/
def nbr (Q P E a b : ℤ) : Finset (ℤ × ℤ) :=
  ((Icc (-E) E).erase 0).biUnion (fun e => sol Q P e a b)

lemma mem_nbr {Q P E a b : ℤ} (hQ : Q ≠ 0) {x : ℤ × ℤ} :
    x ∈ nbr Q P E a b ↔ (a ≤ x.1 ∧ x.1 < b) ∧
      x.2 * Q - P * x.1 ≠ 0 ∧ |x.2 * Q - P * x.1| ≤ E := by
  simp only [nbr, mem_biUnion, mem_erase, mem_Icc, mem_sol hQ]
  constructor
  · rintro ⟨e, ⟨he0, he1, he2⟩, hx, rfl⟩
    exact ⟨hx, he0, abs_le.2 ⟨he1, he2⟩⟩
  · rintro ⟨hx, h0, h1⟩
    exact ⟨_, ⟨h0, (abs_le.1 h1).1, (abs_le.1 h1).2⟩, hx, rfl⟩

/-- **Local count of Step 2**: at most `2E((b - a)/Q + 1)` neighbours. -/
theorem card_nbr_le {Q P E a b : ℤ} (hQ : 0 < Q) (hcop : IsCoprime Q P) (hab : a ≤ b)
    (hE : 0 ≤ E) :
    ((nbr Q P E a b).card : ℝ) ≤ 2 * E * ((b - a) / Q + 1) := by
  have h1 : (nbr Q P E a b).card ≤ ∑ e ∈ (Icc (-E) E).erase 0, (sol Q P e a b).card :=
    card_biUnion_le
  have h2 : (((Icc (-E) E).erase 0).card : ℝ) = 2 * E := by
    rw [card_erase_of_mem (by simp [hE]), Int.card_Icc]
    have h3 : (E + 1 - -E).toNat - 1 = (2 * E).toNat := by omega
    rw [h3]
    have : ((2 * E).toNat : ℤ) = 2 * E := Int.toNat_of_nonneg (by linarith)
    exact_mod_cast this
  calc ((nbr Q P E a b).card : ℝ) ≤ ∑ e ∈ (Icc (-E) E).erase 0, ((sol Q P e a b).card : ℝ) := by
        exact_mod_cast h1
    _ ≤ ∑ e ∈ (Icc (-E) E).erase 0, ((b - a) / Q + 1 : ℝ) :=
        sum_le_sum fun e _ => card_sol_le hQ hcop hab
    _ = 2 * E * ((b - a) / Q + 1) := by rw [sum_const, nsmul_eq_mul, h2]

/-- Closeness of fractions bounds the cross product: `|p'Q - Pq'| ≤ δ Q q'`. -/
lemma abs_cross_le {Q P q' p' : ℤ} {δ : ℝ} (hQ : 0 < Q) (hq : 0 < q')
    (h : |(p' : ℝ) / q' - P / Q| ≤ δ) :
    (|p' * Q - P * q'| : ℝ) ≤ δ * Q * q' := by
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hqR : (0 : ℝ) < q' := by exact_mod_cast hq
  have e : ((p' * Q - P * q' : ℤ) : ℝ) = ((p' : ℝ) / q' - P / Q) * (Q * q') := by
    push_cast; field_simp
  have : |((p' * Q - P * q' : ℤ) : ℝ)| = |(p' : ℝ) / q' - P / Q| * (Q * q') := by
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Q * q')]
  push_cast at this
  rw [this]
  calc |(p' : ℝ) / q' - P / Q| * (Q * q') ≤ δ * (Q * q') :=
        mul_le_mul_of_nonneg_right h (by positivity)
    _ = δ * Q * q' := by ring

/-- **Step 2, one link of the chain**: the vectors `(q',p')` with `H' ≤ q' < 2H'`, `p'/q' ≠ P/Q`
and `|p'/q' - P/Q| ≤ δ` number at most `2E(H'/Q + 1)` as soon as `δQ(2H') ≤ E`. -/
theorem card_close_le {Q P H' E : ℤ} {δ : ℝ} (hQ : 0 < Q) (hcop : IsCoprime Q P) (hH' : 0 < H')
    (hδ : 0 ≤ δ) (hE : δ * Q * (2 * H') ≤ E) (S : Finset (ℤ × ℤ))
    (hS : ∀ x ∈ S, (H' ≤ x.1 ∧ x.1 < 2 * H') ∧ x.2 * Q - P * x.1 ≠ 0 ∧
      |(x.2 : ℝ) / x.1 - P / Q| ≤ δ) :
    (S.card : ℝ) ≤ 2 * E * (H' / Q + 1) := by
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hE0 : 0 ≤ E := by
    have : (0 : ℝ) ≤ δ * Q * (2 * H') := by
      have : (0 : ℝ) < H' := by exact_mod_cast hH'
      positivity
    exact_mod_cast this.trans hE
  have hsub : S ⊆ nbr Q P E H' (2 * H') := by
    intro x hx
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hS x hx
    rw [mem_nbr hQ.ne']
    refine ⟨⟨h1, h2⟩, h3, ?_⟩
    have hx0 : 0 < x.1 := lt_of_lt_of_le hH' h1
    have hc := abs_cross_le hQ hx0 h4
    have hx2 : (x.1 : ℝ) ≤ 2 * H' := by exact_mod_cast h2.le
    have : (|x.2 * Q - P * x.1| : ℝ) ≤ E := by
      calc (|x.2 * Q - P * x.1| : ℝ) ≤ δ * Q * x.1 := hc
        _ ≤ δ * Q * (2 * H') := mul_le_mul_of_nonneg_left hx2 (by positivity)
        _ ≤ E := hE
    exact_mod_cast this
  calc (S.card : ℝ) ≤ (nbr Q P E H' (2 * H')).card := by exact_mod_cast card_le_card hsub
    _ ≤ 2 * E * ((((2 * H' : ℤ) : ℝ) - H') / Q + 1) := by
        have := card_nbr_le hQ hcop (show H' ≤ 2 * H' by linarith) hE0
        push_cast at this ⊢
        exact this
    _ = 2 * E * (H' / Q + 1) := by push_cast; ring

end ConicFarey
