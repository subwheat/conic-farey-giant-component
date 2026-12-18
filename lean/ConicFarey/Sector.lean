/-
Step 2c: lattice points and primitive vectors in a sector.

`sector α β n` is the set of `(q, p)` with `1 ≤ q ≤ n` and `α q ≤ p < β q`
(the rationals `p/q ∈ [α, β)` of height at most `n`). We prove
* `|#sector - (β - α) n (n + 1) / 2| ≤ n`;
* the points with `d ∣ q, d ∣ p` are the dilates of `sector α β (n / d)`;
* hence the primitive points number `∑_{d ≤ n} μ(d) #sector(n / d)`.
-/
import ConicFarey.Lattice
import ConicFarey.Primitive

open Finset
open scoped ArithmeticFunction.Moebius

namespace ConicFarey

/-- Lattice points `(q, p)` with `1 ≤ q ≤ n` and `α q ≤ p < β q`. -/
noncomputable def sector (α β : ℝ) (n : ℕ) : Finset (ℕ × ℤ) :=
  (Icc 1 n).biUnion fun q => (rowSet (α * q) ((β - α) * q)).image fun p => (q, p)

lemma mem_sector {α β : ℝ} {n : ℕ} {x : ℕ × ℤ} :
    x ∈ sector α β n ↔ 1 ≤ x.1 ∧ x.1 ≤ n ∧ α * x.1 ≤ x.2 ∧ (x.2 : ℝ) < β * x.1 := by
  obtain ⟨q, p⟩ := x
  simp only [sector, mem_biUnion, mem_Icc, mem_image, mem_rowSet, Prod.mk.injEq]
  constructor
  · rintro ⟨q', ⟨h1, h2⟩, p', ⟨h3, h4⟩, rfl, rfl⟩
    exact ⟨h1, h2, h3, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨q, ⟨h1, h2⟩, p, ⟨h3, by linarith⟩, rfl, rfl⟩

lemma card_sector (α β : ℝ) (n : ℕ) :
    (sector α β n).card = ∑ q ∈ Icc 1 n, rowCount (α * q) ((β - α) * q) := by
  rw [sector, card_biUnion]
  · refine sum_congr rfl fun q _ => ?_
    rw [card_image_of_injective _ (fun a b h => by simpa using h)]
    rfl
  · intro q _ q' _ hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro x hx hx'
    simp only [mem_image] at hx hx'
    obtain ⟨_, _, rfl⟩ := hx
    obtain ⟨_, _, h⟩ := hx'
    exact hne (congrArg Prod.fst h).symm

/-- **Sector count.** `|#sector - (β - α) n (n+1)/2| ≤ n` for `α ≤ β`. -/
theorem abs_card_sector_sub_le {α β : ℝ} (hαβ : α ≤ β) (n : ℕ) :
    |((sector α β n).card : ℝ) - (β - α) * (n * (n + 1) / 2)| ≤ n := by
  rw [card_sector]
  push_cast
  have hsum : ∑ q ∈ Icc 1 n, (β - α) * (q : ℝ) = (β - α) * (n * (n + 1) / 2) := by
    rw [← mul_sum]
    congr 1
    induction n with
    | zero => simp
    | succ k ih =>
      rw [sum_Icc_succ_top (by omega), ih]; push_cast; ring
  rw [← hsum, ← sum_sub_distrib]
  calc |∑ q ∈ Icc 1 n, ((rowCount (α * q) ((β - α) * q) : ℝ) - (β - α) * q)|
      ≤ ∑ q ∈ Icc 1 n, |(rowCount (α * q) ((β - α) * q) : ℝ) - (β - α) * q| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q ∈ Icc 1 n, (1 : ℝ) :=
        sum_le_sum fun q _ => (abs_rowCount_sub_lt (by positivity)).le
    _ = n := by simp

/-- Points of the sector divisible by `d` are the dilates of `sector α β (n / d)`. -/
lemma filter_dvd_sector {α β : ℝ} {n d : ℕ} (hd : 0 < d) :
    (sector α β n).filter (fun x => d ∣ x.1 ∧ (d : ℤ) ∣ x.2) =
      (sector α β (n / d)).image fun y => (d * y.1, (d : ℤ) * y.2) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  ext ⟨q, p⟩
  simp only [mem_filter, mem_image, mem_sector, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, ⟨q', rfl⟩, ⟨p', rfl⟩⟩
    refine ⟨q', p', ⟨?_, ?_, ?_, ?_⟩, rfl, rfl⟩
    · rcases Nat.eq_zero_or_pos q' with h | h
      · simp [h] at h1
      · exact h
    · exact (Nat.le_div_iff_mul_le hd).2 (by linarith [mul_comm d q'])
    · push_cast at h3; nlinarith
    · push_cast at h4; nlinarith
  · rintro ⟨q', p', ⟨h1, h2, h3, h4⟩, rfl, rfl⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨q', rfl⟩, ⟨p', rfl⟩⟩
    · exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hd.ne' (by omega))
    · have := (Nat.le_div_iff_mul_le hd).1 h2; linarith [mul_comm d q']
    · push_cast; nlinarith
    · push_cast; nlinarith

lemma card_filter_dvd_sector {α β : ℝ} {n d : ℕ} (hd : 0 < d) :
    ((sector α β n).filter (fun x => d ∣ x.1 ∧ (d : ℤ) ∣ x.2)).card = (sector α β (n / d)).card := by
  rw [filter_dvd_sector hd, card_image_of_injective]
  intro y y' h
  simp only [Prod.mk.injEq] at h
  ext
  · exact Nat.eq_of_mul_eq_mul_left hd h.1
  · exact Int.eq_of_mul_eq_mul_left (by exact_mod_cast hd.ne') h.2

/-- **Primitive points of a sector** by Möbius inversion. -/
theorem card_primitive_sector (α β : ℝ) (n : ℕ) :
    (((sector α β n).filter fun x => Nat.gcd x.2.natAbs x.1 = 1).card : ℤ) =
      ∑ d ∈ Icc 1 n, (μ d : ℤ) * (sector α β (n / d)).card := by
  rw [card_primitive_eq (sector α β n) (D := n)
    (fun x hx => by have := mem_sector.1 hx; exact ⟨this.1, this.2.1⟩)]
  refine sum_congr rfl fun d hd => ?_
  rw [card_filter_dvd_sector (by simp at hd; omega)]

end ConicFarey
