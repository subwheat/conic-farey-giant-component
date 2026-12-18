import ConicFarey.RootLevel
import ConicFarey.TargetCount
import ConicFarey.ContactLinks

/-!
# Brick 4d-iii-b: the true targets in a window

The targets are the points `t = (q, p)` of `sample α β M a b n₁ n₂`: primitive, of class
`(a, b)` mod `M`, with slope `p/q ∈ [α, β)` and `n₁ < q ≤ n₂` (`mem_sample`).  For a window
`P/Q + [a₁, a₂)` inside `[α, β)`, the targets with slope in the window are exactly the points
counted by Step 4 for the class `classPermInv (a, b)` with `X_i = n_i/Q`
(`card_targets_window`), so (`abs_targets_window_sub_le`)
`#{t : p/q - P/Q ∈ [a₁, a₂)} = c (a₂ - a₁)(n₂² - n₁²) ± (errT(X₁) + errT(X₂))`:
the base counts of `base_counts`, with `A = c (n₂² - n₁²)`.
-/

open Finset

namespace ConicFarey

variable {Q P Q₀ P₀ : ℤ}

/-- Membership in the sample space. -/
lemma mem_sample {α β : ℝ} {M a : ℕ} {b : ℤ} {n₁ n₂ : ℕ} {t : ℕ × ℤ} :
    t ∈ sample α β M a b n₁ n₂ ↔
      (n₁ < t.1 ∧ t.1 ≤ n₂ ∧ α * t.1 ≤ t.2 ∧ (t.2 : ℝ) < β * t.1) ∧
        (t.1 ≡ a [MOD M] ∧ t.2 ≡ b [ZMOD M]) ∧ Nat.gcd t.2.natAbs t.1 = 1 := by
  simp only [sample, primClassSector, classSector, mem_sdiff, mem_filter, mem_sector]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2, h3, h4⟩, hc⟩, hg⟩, hn⟩
    refine ⟨⟨?_, h2, h3, h4⟩, hc, hg⟩
    by_contra hle
    exact hn ⟨⟨⟨h1, by omega, h3, h4⟩, hc⟩, hg⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, hc, hg⟩
    refine ⟨⟨⟨⟨by omega, h2, h3, h4⟩, hc⟩, hg⟩, ?_⟩
    rintro ⟨⟨⟨-, h, -, -⟩, -⟩, -⟩
    omega

/-- **The targets in a window are the points of Step 4.** -/
theorem card_targets_window (h : Q * P₀ - P * Q₀ = 1) (hQ : 0 < Q) (hQ₀ : 0 ≤ Q₀)
    {a₁ a₂ : ℝ} (ha₁ : 0 < 1 - a₁ * Q * Q₀) (ha₂ : 0 < 1 - a₂ * Q * Q₀) {α β : ℝ}
    (hαw : α ≤ (P : ℝ) / Q + a₁) (hwβ : (P : ℝ) / Q + a₂ ≤ β) {M : ℕ} (hM : 0 < M)
    {a b : ℕ} (hab : (a, b) ∈ primClasses M) (n₁ n₂ : ℕ) :
    ((sample α β M a (b : ℤ) n₁ n₂).filter (fun t : ℕ × ℤ =>
        a₁ ≤ (t.2 : ℝ) / t.1 - (P : ℝ) / Q ∧ (t.2 : ℝ) / t.1 - (P : ℝ) / Q < a₂)).card =
      (img Q P Q₀ P₀ (angleOf Q Q₀ a₁) (angleOf Q Q₀ a₂) ((n₁ : ℝ) / Q) ((n₂ : ℝ) / Q) M
        (classPermInv Q P Q₀ P₀ M (a, b))).card := by
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  set κ := classPermInv Q P Q₀ P₀ M (a, b) with hκ
  -- the class of `toNew κ` is `(a, b)`
  have hcl : resN M (toNew Q P Q₀ P₀ ((κ.1 : ℤ), (κ.2 : ℤ))) = (a, b) :=
    classPerm_classPermInv h hM hab
  obtain ⟨r1, r2⟩ := resN_cast_modEq hM (toNew Q P Q₀ P₀ ((κ.1 : ℤ), (κ.2 : ℤ)))
  rw [hcl] at r1 r2
  simp only at r1 r2
  have hX : (Q : ℝ) * ((n₁ : ℝ) / Q) = n₁ := by field_simp
  have hX' : (Q : ℝ) * ((n₂ : ℝ) / Q) = n₂ := by field_simp
  have hmem := fun y => mem_img_iff (y := y) (κ := κ) (M := M) (X₂ := (n₂ : ℝ) / Q) h hQ hQ₀
    ha₁ ha₂ (by positivity : (0 : ℝ) ≤ (n₁ : ℝ) / Q)
  have himg : img Q P Q₀ P₀ (angleOf Q Q₀ a₁) (angleOf Q Q₀ a₂) ((n₁ : ℝ) / Q) ((n₂ : ℝ) / Q) M κ =
      ((sample α β M a (b : ℤ) n₁ n₂).filter (fun t : ℕ × ℤ =>
        a₁ ≤ (t.2 : ℝ) / t.1 - (P : ℝ) / Q ∧ (t.2 : ℝ) / t.1 - (P : ℝ) / Q < a₂)).image toZ := by
    ext y
    rw [hmem y, hX, hX', mem_image]
    constructor
    · rintro ⟨hg, ⟨hc1, hc2⟩, ⟨hq1, hq2⟩, ⟨hs1, hs2⟩⟩
      have hy0 : 0 < y.1 := by
        have : (0 : ℝ) < y.1 := lt_of_le_of_lt (Nat.cast_nonneg _) hq1
        exact_mod_cast this
      have hyn : ((y.1.toNat : ℕ) : ℤ) = y.1 := Int.toNat_of_nonneg hy0.le
      have hyR : ((y.1.toNat : ℕ) : ℝ) = (y.1 : ℝ) := by
        rw [← Int.cast_natCast, hyn]
      refine ⟨(y.1.toNat, y.2), ?_, ?_⟩
      · rw [mem_filter, mem_sample]
        simp only
        rw [hyR]
        have hsl1 : α ≤ (y.2 : ℝ) / y.1 := by linarith
        have hsl2 : (y.2 : ℝ) / y.1 < β := by linarith
        have hyR0 : (0 : ℝ) < y.1 := by exact_mod_cast hy0
        refine ⟨⟨⟨by have : (n₁ : ℤ) < y.1 := by exact_mod_cast hq1
                     omega, ?_, ?_, ?_⟩, ⟨?_, hc2.trans r2.symm⟩, ?_⟩, hs1, hs2⟩
        · have : ((y.1.toNat : ℕ) : ℝ) ≤ (n₂ : ℝ) := by rw [hyR]; exact hq2
          exact_mod_cast this
        · rwa [le_div_iff₀ hyR0] at hsl1
        · rwa [div_lt_iff₀ hyR0] at hsl2
        · rw [← Int.natCast_modEq_iff, hyn]
          exact hc1.trans r1.symm
        · have hg' : Int.gcd y.1 y.2 = 1 := hg
          rw [Int.gcd, ← hyn] at hg'
          simp only [Int.natAbs_natCast] at hg'
          rw [Nat.gcd_comm]; exact hg'
      · simp only [toZ, hyn]
    · rintro ⟨t, ht, rfl⟩
      rw [mem_filter, mem_sample] at ht
      obtain ⟨⟨⟨hq1, hq2, hs1, hs2⟩, ⟨hc1, hc2⟩, hg⟩, hw1, hw2⟩ := ht
      simp only [toZ, Int.cast_natCast]
      refine ⟨?_, ⟨?_, hc2.trans r2⟩, ⟨by exact_mod_cast hq1, by exact_mod_cast hq2⟩, hw1, hw2⟩
      · show Int.gcd (t.1 : ℤ) t.2 = 1
        rw [Int.gcd, Int.natAbs_natCast, Nat.gcd_comm]; exact hg
      · exact (Int.natCast_modEq_iff.2 hc1).trans r1
  rw [himg, card_image_of_injective _ toZ_injective]

/-- **The base counts with the true targets.** -/
theorem abs_targets_window_sub_le (h : Q * P₀ - P * Q₀ = 1) (hQ : 0 < Q) (hQ₀ : 0 ≤ Q₀)
    {a₁ a₂ : ℝ} (ha₁ : 0 < 1 - a₁ * Q * Q₀) (ha₂ : 0 < 1 - a₂ * Q * Q₀) (ha : a₁ ≤ a₂)
    {α β : ℝ} (hαw : α ≤ (P : ℝ) / Q + a₁) (hwβ : (P : ℝ) / Q + a₂ ≤ β) {M : ℕ} (hM : 0 < M)
    {a b : ℕ} (hab : (a, b) ∈ primClasses M) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂)
    (hX₁ : 1 / (1 - a₂ * Q * Q₀) ≤ (n₁ : ℝ) / Q) {K : ℕ} (hK : 0 < K) :
    |(((sample α β M a (b : ℤ) n₁ n₂).filter (fun t : ℕ × ℤ =>
        a₁ ≤ (t.2 : ℝ) / t.1 - (P : ℝ) / Q ∧ (t.2 : ℝ) / t.1 - (P : ℝ) / Q < a₂)).card : ℝ) -
        6 / Real.pi ^ 2 / (2 * (primClasses M).card) * (a₂ - a₁) * ((n₂ : ℝ) ^ 2 - (n₁ : ℝ) ^ 2)| ≤
      errT M K (angleOf Q Q₀ a₁) (angleOf Q Q₀ a₂) ((Q₀ : ℝ) / Q) ((n₁ : ℝ) / Q) +
        errT M K (angleOf Q Q₀ a₁) (angleOf Q Q₀ a₂) ((Q₀ : ℝ) / Q) ((n₂ : ℝ) / Q) := by
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  rw [card_targets_window h hQ hQ₀ ha₁ ha₂ hαw hwβ hM hab n₁ n₂]
  have key := abs_card_img_paper_sub_le h hQ hQ₀ ha₁ ha₂ ha hX₁
    (div_le_div_of_nonneg_right (by exact_mod_cast hn : (n₁ : ℝ) ≤ n₂) hQR.le) hM (classPermInv_mem h hM hab) hK
  have hX : (Q : ℝ) * ((n₁ : ℝ) / Q) = n₁ := by field_simp
  have hX' : (Q : ℝ) * ((n₂ : ℝ) / Q) = n₂ := by field_simp
  rwa [hX, hX'] at key

end ConicFarey
