/-
Step 4c: the tilted region against its area.

The area of `{α m ≤ n < β m, m + γ n ≤ X}` is `X²/2 · V` with `V = (β - α)/((1 + γα)(1 + γβ))`.
No integral is needed: `h/((1 + γtᵢ)(1 + γtᵢ₊₁))` telescopes to `V`, and it lies between
`h/(1 + γtᵢ₊₁)²` and `h/(1 + γtᵢ)²`. With `c = (6/π²)/(2#classes)` and `m₀ = 1 + γα`,

`|#tilted - c X² V| ≤ c X² γ (β - α)²/(K m₀³) + 2c(β - α) X/m₀ + K · err(X/m₀)`.

In Step 4, `β - α ≍ 1/L`, `X ≍ T`, `γ < 1`: the main term is `≍ T²/L` and the error is
`O(T²/(K L²) + T/L + K T log T)`, a relative `o(1)` as soon as `T ≥ L⁴` (already for `K = 1`).
-/
import ConicFarey.Tilted

open Finset

namespace ConicFarey

/-- Telescoping. -/
lemma sum_telescope {α γ h : ℝ} (hpos : ∀ i : ℕ, 0 < 1 + γ * (α + i * h)) (k : ℕ) :
    ∑ i ∈ range k, h / ((1 + γ * (α + i * h)) * (1 + γ * (α + ((i : ℝ) + 1) * h))) =
      k * h / ((1 + γ * α) * (1 + γ * (α + k * h))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    have h0 := hpos 0
    have hk := hpos k
    have hk1 := hpos (k + 1)
    simp only [Nat.cast_zero, zero_mul, add_zero] at h0
    push_cast at hk1 ⊢
    rw [div_add_div _ _ (by positivity) (by positivity),
      div_eq_div_iff (by positivity) (by positivity)]
    ring

lemma errU_mono {M : ℕ} {h : ℝ} (hh : 0 ≤ h) {N N' : ℝ} (hN : 1 ≤ N) (hNN' : N ≤ N') :
    errU M h N ≤ errU M h N' := by
  unfold errU
  have hA : 0 ≤ h / (2 * (M : ℝ) ^ 2) := by positivity
  have hl : Real.log N ≤ Real.log N' := Real.log_le_log (by linarith) hNN'
  have hl0 : 0 ≤ Real.log N := Real.log_nonneg hN
  have h1 : N * (1 + Real.log N) ≤ N' * (1 + Real.log N') :=
    mul_le_mul hNN' (by linarith) (by linarith) (by linarith)
  have hc : 0 ≤ (1 + 3 * h) + 2 * (h / (2 * (M : ℝ) ^ 2)) := by positivity
  have e : ∀ x : ℝ, ((1 + 3 * h) + 2 * (h / (2 * (M : ℝ) ^ 2))) * x * (1 + Real.log x) =
      ((1 + 3 * h) + 2 * (h / (2 * (M : ℝ) ^ 2))) * (x * (1 + Real.log x)) := fun x => by ring
  rw [e, e]
  have := mul_le_mul_of_nonneg_left h1 hc
  nlinarith

/-- **The tilted region against its area.** -/
theorem abs_card_tilted_sub_le {α β γ X : ℝ} (hγ : 0 ≤ γ) (hα : 0 < 1 + γ * α) (hαβ : α ≤ β)
    (hX : 1 + γ * β ≤ X) {M a : ℕ} {b : ℤ} (hM : 0 < M)
    (hab : Nat.Coprime (Nat.gcd a b.natAbs) M) {K : ℕ} (hK : 0 < K) :
    |((tilted α β γ X M a b).card : ℝ) -
        6 / Real.pi ^ 2 / (2 * (primClasses M).card) * X ^ 2 *
          ((β - α) / ((1 + γ * α) * (1 + γ * β)))| ≤
      6 / Real.pi ^ 2 / (2 * (primClasses M).card) * X ^ 2 * γ * (β - α) ^ 2 /
          (K * (1 + γ * α) ^ 3) +
        2 * (6 / Real.pi ^ 2 / (2 * (primClasses M).card)) * (β - α) * X / (1 + γ * α) +
        K * errU M ((β - α) / K) (X / (1 + γ * α)) := by
  obtain ⟨hlow, hup⟩ := tilted_bounds hγ hα hαβ hX hM hab hK
  set h := (β - α) / K with hdef
  set c := 6 / Real.pi ^ 2 / (2 * (primClasses M).card) with hc
  set m := 1 + γ * α with hm
  set V := (β - α) / ((1 + γ * α) * (1 + γ * β)) with hV
  set E := errU M h (X / m) with hE
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hh : 0 ≤ h := div_nonneg (by linarith) hKR.le
  have hc0 : 0 ≤ c := by
    have : (0 : ℝ) < (primClasses M).card := by exact_mod_cast card_primClasses_pos hM
    positivity
  have hX0 : 0 ≤ X := by nlinarith
  set D : ℝ → ℝ := fun t => 1 + γ * (α + t * h) with hD
  clear_value D
  have hDeq : ∀ t, D t = 1 + γ * (α + t * h) := fun t => by rw [hD]
  have hDm : ∀ t : ℝ, 0 ≤ t → m ≤ D t := fun t ht => by
    simp only [hD, hm]; have : 0 ≤ γ * (t * h) := by positivity
    nlinarith
  have hDpos : ∀ t : ℝ, 0 ≤ t → 0 < D t := fun t ht => lt_of_lt_of_le hα (hDm t ht)
  have hKh : (K : ℝ) * h = β - α := by rw [hdef]; field_simp
  have htel := sum_telescope (α := α) (γ := γ) (h := h)
    (fun i => by rw [← hDeq]; exact hDpos i (Nat.cast_nonneg i)) K
  rw [hKh] at htel
  have hVtel : ∑ i ∈ range K, h / (D i * D ((i : ℝ) + 1)) = V := by
    simp only [hD]; rw [htel, hV]; ring_nf
  have hgap : ∀ i : ℕ, D ((i : ℝ) + 1) - D i = γ * h := fun i => by simp only [hD]; ring
  have hm3 : 0 < m ^ 3 := by positivity
  -- each Riemann defect is at most γ h²/m³
  have hdef1 : ∀ i : ℕ, h / D i ^ 2 - h / (D i * D ((i : ℝ) + 1)) ≤ γ * h ^ 2 / m ^ 3 := by
    intro i
    have h0 := hDpos i (Nat.cast_nonneg i)
    have h1 := hDpos ((i : ℝ) + 1) (by positivity)
    have hm0 := hDm i (Nat.cast_nonneg i)
    have hm1 := hDm ((i : ℝ) + 1) (by positivity)
    have e : h / D i ^ 2 - h / (D i * D ((i : ℝ) + 1)) = γ * h ^ 2 / (D i ^ 2 * D ((i : ℝ) + 1)) := by
      rw [div_sub_div _ _ (by positivity) (by positivity)]
      rw [div_eq_div_iff (by positivity) (by positivity)]
      have := hgap i
      linear_combination (h * D i * D i ^ 2 * D ((i : ℝ) + 1)) * this
    rw [e]
    apply div_le_div_of_nonneg_left (by positivity) hm3
    calc m ^ 3 = m ^ 2 * m := by ring
      _ ≤ D i ^ 2 * D ((i : ℝ) + 1) := by
        apply mul_le_mul (pow_le_pow_left₀ hα.le hm0 2) hm1 hα.le (by positivity)
  have hdef2 : ∀ i : ℕ, h / (D i * D ((i : ℝ) + 1)) - h / D ((i : ℝ) + 1) ^ 2 ≤ γ * h ^ 2 / m ^ 3 := by
    intro i
    have h0 := hDpos i (Nat.cast_nonneg i)
    have h1 := hDpos ((i : ℝ) + 1) (by positivity)
    have hm0 := hDm i (Nat.cast_nonneg i)
    have hm1 := hDm ((i : ℝ) + 1) (by positivity)
    have e : h / (D i * D ((i : ℝ) + 1)) - h / D ((i : ℝ) + 1) ^ 2 =
        γ * h ^ 2 / (D i * D ((i : ℝ) + 1) ^ 2) := by
      rw [div_sub_div _ _ (by positivity) (by positivity)]
      rw [div_eq_div_iff (by positivity) (by positivity)]
      have := hgap i
      linear_combination (h * D ((i : ℝ) + 1) ^ 2 * D i * D ((i : ℝ) + 1)) * this
    rw [e]
    apply div_le_div_of_nonneg_left (by positivity) hm3
    calc m ^ 3 = m * m ^ 2 := by ring
      _ ≤ D i * D ((i : ℝ) + 1) ^ 2 := by
        apply mul_le_mul hm0 (pow_le_pow_left₀ hα.le hm1 2) (by positivity) (by positivity)
  have hKdef : (K : ℝ) * (γ * h ^ 2 / m ^ 3) = γ * (β - α) ^ 2 / (K * m ^ 3) := by
    rw [← hKh]; field_simp
  -- floors are between 1 and X/m
  have hfl1 : ∀ t : ℝ, 0 ≤ t → 1 ≤ ⌊X / D t⌋₊ ∨ True := fun _ _ => Or.inr trivial
  clear hfl1
  have hupper : ((tilted α β γ X M a b).card : ℝ) ≤
      c * X ^ 2 * (V + γ * (β - α) ^ 2 / (K * m ^ 3)) + K * E := by
    refine le_trans hup ?_
    have hpt : ∀ i ∈ range K, c * h * (⌊X / (1 + γ * (α + (i : ℝ) * h))⌋₊ : ℝ) ^ 2 +
        errU M h (⌊X / (1 + γ * (α + (i : ℝ) * h))⌋₊ : ℝ) ≤
        c * X ^ 2 * (h / (D i * D ((i : ℝ) + 1)) + γ * h ^ 2 / m ^ 3) + E := by
      intro i hi
      rw [← hDeq]
      have hDi := hDpos i (Nat.cast_nonneg i)
      have hfl : (⌊X / D i⌋₊ : ℝ) ≤ X / D i := Nat.floor_le (div_nonneg hX0 hDi.le)
      have hfl0 : (0 : ℝ) ≤ ⌊X / D i⌋₊ := Nat.cast_nonneg _
      have hone : (1 : ℝ) ≤ ⌊X / D i⌋₊ := by
        have : 1 ≤ ⌊X / D i⌋₊ := by
          apply Nat.le_floor; rw [Nat.cast_one, le_div_iff₀ hDi]
          have hiK : (i : ℝ) ≤ K := by exact_mod_cast (mem_range.1 hi).le
          have : (i : ℝ) * h ≤ β - α := by rw [← hKh]; exact mul_le_mul_of_nonneg_right hiK hh
          simp only [hD]; nlinarith
        exact_mod_cast this
      have hXm : X / D i ≤ X / m := div_le_div_of_nonneg_left hX0 hα (hDm i (Nat.cast_nonneg i))
      have hsq : (⌊X / D i⌋₊ : ℝ) ^ 2 ≤ X ^ 2 / D i ^ 2 := by
        rw [← div_pow]; exact pow_le_pow_left₀ hfl0 hfl 2
      have herr : errU M h (⌊X / D i⌋₊ : ℝ) ≤ E := errU_mono hh hone (hfl.trans hXm)
      have hd := hdef1 i
      have : c * h * (⌊X / D i⌋₊ : ℝ) ^ 2 ≤ c * X ^ 2 * (h / D i ^ 2) := by
        have := mul_le_mul_of_nonneg_left hsq (mul_nonneg hc0 hh)
        calc c * h * (⌊X / D i⌋₊ : ℝ) ^ 2 ≤ c * h * (X ^ 2 / D i ^ 2) := this
          _ = c * X ^ 2 * (h / D i ^ 2) := by ring
      have h2 : c * X ^ 2 * (h / D i ^ 2) ≤ c * X ^ 2 * (h / (D i * D ((i : ℝ) + 1)) + γ * h ^ 2 / m ^ 3) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      show c * h * (⌊X / D i⌋₊ : ℝ) ^ 2 + errU M h (⌊X / D i⌋₊ : ℝ) ≤ _
      linarith
    refine le_trans (sum_le_sum hpt) (le_of_eq ?_)
    rw [sum_add_distrib, ← mul_sum, sum_add_distrib, hVtel, sum_const, card_range, sum_const,
      card_range, nsmul_eq_mul, nsmul_eq_mul, mul_add, hKdef]
    ring
  have hlower : c * X ^ 2 * (V - γ * (β - α) ^ 2 / (K * m ^ 3)) - 2 * c * (β - α) * X / m - K * E ≤
      ((tilted α β γ X M a b).card : ℝ) := by
    refine le_trans ?_ hlow
    have hpt : ∀ i ∈ range K,
        c * X ^ 2 * (h / (D i * D ((i : ℝ) + 1)) - γ * h ^ 2 / m ^ 3) - 2 * c * h * X / m - E ≤
        c * h * (⌊X / (1 + γ * (α + ((i : ℝ) + 1) * h))⌋₊ : ℝ) ^ 2 -
          errU M h (⌊X / (1 + γ * (α + ((i : ℝ) + 1) * h))⌋₊ : ℝ) := by
      intro i hi
      rw [← hDeq]
      set y := X / D ((i : ℝ) + 1) with hy
      clear_value y
      have hDi := hDpos ((i : ℝ) + 1) (by positivity)
      have hy0 : 0 ≤ y := by rw [hy]; exact div_nonneg hX0 hDi.le
      have hfl : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0
      have hfl' : y - 1 < ⌊y⌋₊ := by have := Nat.lt_floor_add_one y; linarith
      have hfl0 : (0 : ℝ) ≤ ⌊y⌋₊ := Nat.cast_nonneg _
      have hone : (1 : ℝ) ≤ ⌊y⌋₊ := by
        have : 1 ≤ ⌊y⌋₊ := by
          apply Nat.le_floor; rw [Nat.cast_one, hy, le_div_iff₀ hDi]
          have hiK : (i : ℝ) + 1 ≤ K := by exact_mod_cast (mem_range.1 hi)
          have : ((i : ℝ) + 1) * h ≤ β - α := by rw [← hKh]; exact mul_le_mul_of_nonneg_right hiK hh
          simp only [hD]; nlinarith
        exact_mod_cast this
      have hym : y ≤ X / m := by
        rw [hy]; exact div_le_div_of_nonneg_left hX0 hα (hDm _ (by positivity))
      have hsq : y ^ 2 - 2 * y ≤ (⌊y⌋₊ : ℝ) ^ 2 := by nlinarith
      have herr : errU M h (⌊y⌋₊ : ℝ) ≤ E := errU_mono hh hone (hfl.trans hym)
      have hy2 : y ^ 2 = X ^ 2 / D ((i : ℝ) + 1) ^ 2 := by rw [hy, div_pow]
      have hd := hdef2 i
      have h1 : c * X ^ 2 * (h / (D i * D ((i : ℝ) + 1)) - γ * h ^ 2 / m ^ 3) ≤
          c * h * y ^ 2 := by
        have : c * h * y ^ 2 = c * X ^ 2 * (h / D ((i : ℝ) + 1) ^ 2) := by rw [hy2]; ring
        rw [this]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : c * h * (2 * y) ≤ 2 * c * h * X / m := by
        have := mul_le_mul_of_nonneg_left (by linarith : 2 * y ≤ 2 * (X / m)) (mul_nonneg hc0 hh)
        have e : 2 * c * h * X / m = c * h * (2 * (X / m)) := by ring
        rw [e]; exact this
      have h3 : c * h * (y ^ 2 - 2 * y) ≤ c * h * (⌊y⌋₊ : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (mul_nonneg hc0 hh)
      show _ ≤ c * h * (⌊y⌋₊ : ℝ) ^ 2 - errU M h (⌊y⌋₊ : ℝ)
      have e : c * h * (y ^ 2 - 2 * y) = c * h * y ^ 2 - c * h * (2 * y) := by ring
      rw [e] at h3
      linarith
    refine le_trans (le_of_eq ?_) (sum_le_sum hpt)
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_sub_distrib, hVtel, sum_const, card_range,
      sum_const, card_range, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul,
      mul_sub, hKdef]
    have e : (K : ℝ) * (2 * c * h * X / m) = 2 * c * (β - α) * X / m := by rw [← hKh]; ring
    rw [e]
    ring
  rw [abs_le]
  constructor
  · have e : c * X ^ 2 * (V - γ * (β - α) ^ 2 / (K * m ^ 3)) =
        c * X ^ 2 * V - c * X ^ 2 * γ * (β - α) ^ 2 / (K * m ^ 3) := by ring
    rw [e] at hlower
    have : 0 ≤ c * X ^ 2 * γ * (β - α) ^ 2 / (K * m ^ 3) := by positivity
    linarith
  · have e : c * X ^ 2 * (V + γ * (β - α) ^ 2 / (K * m ^ 3)) =
        c * X ^ 2 * V + c * X ^ 2 * γ * (β - α) ^ 2 / (K * m ^ 3) := by ring
    rw [e] at hupper
    have : 0 ≤ 2 * c * (β - α) * X / m := by
      have : 0 ≤ β - α := by linarith
      positivity
    linarith

end ConicFarey
