import ConicFarey.PaperWindow

/-!
# Step 5: the closed windows `|p'/q' - s| ≤ R`

The windows `U^±` of Step 5 are closed; Step 4 is stated for half-open windows `[a₁, a₂)`.
The closed window over the block `[H, 2H)` contains `[-R, R)` and is contained in `[-R, R')`
for any `R' > R`, so its class-weighted sum of `1/q'²` lies between the two half-open sums
(`closedBlock_sum_bounds`): `m · 2R - E ≤ ∑ ≤ m (R + R') + E'`, `m = (6/π²)(∑w)/#classes · log 2`.
-/

open Finset

namespace ConicFarey

variable {Q P Q₀ P₀ : ℤ}

/-- The primitive points of the block `[H, 2H)` with `|p'/q' - P/Q| ≤ R` (any `R' > R`). -/
noncomputable def closedBlock (Q P Q₀ P₀ : ℤ) (R R' : ℝ) (H : ℤ) (M : ℕ) : Finset (ℤ × ℤ) := by
  classical exact (blockSet Q P Q₀ P₀ (angleOf Q Q₀ (-R)) (angleOf Q Q₀ R') ((H - 1 / 2) / Q)
    (2 * ((H - 1 / 2) / Q)) M).filter (fun y => |(y.2 : ℝ) / y.1 - (P : ℝ) / Q| ≤ R)

theorem mem_closedBlock (h : Q * P₀ - P * Q₀ = 1) (hQ : 0 < Q) (hQ₀ : 0 ≤ Q₀) {R R' : ℝ}
    (hRR : R < R') (hR : 0 ≤ R) (hR' : 0 < 1 - R' * Q * Q₀) {H : ℤ} (hH : 1 ≤ H) {M : ℕ}
    (hM : 0 < M) {y : ℤ × ℤ} :
    y ∈ closedBlock Q P Q₀ P₀ R R' H M ↔
      Int.gcd y.1 y.2 = 1 ∧ (H ≤ y.1 ∧ y.1 < 2 * H) ∧ |(y.2 : ℝ) / y.1 - (P : ℝ) / Q| ≤ R := by
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hQ₀R : (0 : ℝ) ≤ Q₀ := by exact_mod_cast hQ₀
  have hm : 0 < 1 - -R * Q * Q₀ := by nlinarith [mul_nonneg (mul_nonneg hR hQR.le) hQ₀R]
  classical
  unfold closedBlock
  rw [mem_filter, mem_blockSet_paper h hQ hQ₀ hm hR' hH hM]
  constructor
  · rintro ⟨⟨hg, hb, -⟩, ha⟩; exact ⟨hg, hb, ha⟩
  · rintro ⟨hg, hb, ha⟩
    rw [abs_le] at ha
    exact ⟨⟨hg, hb, ha.1, by linarith⟩, abs_le.2 ha⟩

/-- **The closed window between two half-open ones.** -/
theorem closedBlock_sum_bounds (h : Q * P₀ - P * Q₀ = 1) (hQ : 0 < Q) (hQ₀ : 0 ≤ Q₀) {R R' : ℝ}
    (hRR : R < R') (hR : 0 ≤ R) (hR' : 0 < 1 - R' * Q * Q₀) {H : ℤ} (hH : 1 ≤ H)
    (hX₁ : 1 / (1 - R' * Q * Q₀) ≤ ((H : ℝ) - 1 / 2) / Q) {M : ℕ} (hM : 0 < M)
    {K J : ℕ} (hK : 0 < K) (hJ : 0 < J) (w : ℕ × ℕ → ℝ) (hw : ∀ κ, 0 ≤ w κ) :
    let m := 6 / Real.pi ^ 2 * (∑ κ ∈ primClasses M, w κ) / (primClasses M).card * Real.log 2
    let S := ∑ y ∈ closedBlock Q P Q₀ P₀ R R' H M, w (resN M y) / ((y.1 : ℤ) : ℝ) ^ 2
    m * (2 * R) - (∑ κ ∈ primClasses M, w κ) *
        errW M K J (angleOf Q Q₀ (-R)) (angleOf Q Q₀ R) ((Q₀ : ℝ) / Q) ((H - 1 / 2) / Q)
          (2 * ((H - 1 / 2) / Q)) / (Q : ℝ) ^ 2 ≤ S ∧
      S ≤ m * (R + R') + (∑ κ ∈ primClasses M, w κ) *
        errW M K J (angleOf Q Q₀ (-R)) (angleOf Q Q₀ R') ((Q₀ : ℝ) / Q) ((H - 1 / 2) / Q)
          (2 * ((H - 1 / 2) / Q)) / (Q : ℝ) ^ 2 := by
  intro m S
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hQ₀R : (0 : ℝ) ≤ Q₀ := by exact_mod_cast hQ₀
  have hm : 0 < 1 - -R * Q * Q₀ := by nlinarith [mul_nonneg (mul_nonneg hR hQR.le) hQ₀R]
  have hRQ : 0 < 1 - R * Q * Q₀ := by
    have : R * Q * Q₀ ≤ R' * Q * Q₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRR.le hQR.le) hQ₀R
    linarith
  have hX₁R : 1 / (1 - R * Q * Q₀) ≤ ((H : ℝ) - 1 / 2) / Q := by
    refine le_trans ?_ hX₁
    apply one_div_le_one_div_of_le hR'
    have : R * Q * Q₀ ≤ R' * Q * Q₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRR.le hQR.le) hQ₀R
    linarith
  have hfnn : ∀ y : ℤ × ℤ, 0 ≤ w (resN M y) / ((y.1 : ℤ) : ℝ) ^ 2 :=
    fun y => div_nonneg (hw _) (sq_nonneg _)
  have hlo := abs_paper_blockSum_sub_le (P := P) (P₀ := P₀) h hQ hQ₀ hm hRQ (by linarith) hX₁R
    hM hK hJ w hw
  have hhi := abs_paper_blockSum_sub_le (P := P) (P₀ := P₀) h hQ hQ₀ hm hR' (by linarith) hX₁
    hM hK hJ w hw
  rw [abs_le] at hlo hhi
  have sub1 : blockSet Q P Q₀ P₀ (angleOf Q Q₀ (-R)) (angleOf Q Q₀ R) ((H - 1 / 2) / Q)
      (2 * ((H - 1 / 2) / Q)) M ⊆ closedBlock Q P Q₀ P₀ R R' H M := by
    intro y hy
    rw [mem_blockSet_paper h hQ hQ₀ hm hRQ hH hM] at hy
    rw [mem_closedBlock h hQ hQ₀ hRR hR hR' hH hM]
    exact ⟨hy.1, hy.2.1, abs_le.2 ⟨hy.2.2.1, hy.2.2.2.le⟩⟩
  have sub2 : closedBlock Q P Q₀ P₀ R R' H M ⊆ blockSet Q P Q₀ P₀ (angleOf Q Q₀ (-R))
      (angleOf Q Q₀ R') ((H - 1 / 2) / Q) (2 * ((H - 1 / 2) / Q)) M := by
    intro y hy
    classical
    unfold closedBlock at hy
    exact (mem_filter.1 hy).1
  have s1 := sum_le_sum_of_subset_of_nonneg sub1 (fun y _ _ => hfnn y)
  have s2 := sum_le_sum_of_subset_of_nonneg sub2 (fun y _ _ => hfnn y)
  have e1 : m * (2 * R) = 6 / Real.pi ^ 2 * (∑ κ ∈ primClasses M, w κ) / (primClasses M).card *
      (R - -R) * Real.log 2 := by simp only [m]; ring
  have e2 : m * (R + R') = 6 / Real.pi ^ 2 * (∑ κ ∈ primClasses M, w κ) / (primClasses M).card *
      (R' - -R) * Real.log 2 := by simp only [m]; ring
  constructor
  · rw [e1]; linarith [hlo.1]
  · rw [e2]; linarith [hhi.2]

end ConicFarey
