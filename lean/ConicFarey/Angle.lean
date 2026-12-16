/-
Step 4g: the angle in the original coordinates.

For `U = [P/Q + a₁, P/Q + a₂)` with `1 - aᵢ Q Q₀ > 0`, put `A(a) = a Q²/(1 - a Q Q₀)`. Then the
image of the window of class `κ` with angle `[A(a₁), A(a₂))` is exactly the set of the paper:
primitive `(q', p')` of class `toNew κ` with `Q X₁ < q' ≤ Q X₂` and `p'/q' ∈ U` (`mem_img_iff`).
-/
import ConicFarey.Bridge

open Finset

namespace ConicFarey

/-- The slope in the `(m, n)` plane that corresponds to `p'/q' - P/Q = a`. -/
noncomputable def angleOf (Q Q₀ : ℤ) (a : ℝ) : ℝ := a * (Q : ℝ) ^ 2 / (1 - a * Q * Q₀)

/-- `a ≤ n/(Q q')` iff `A(a) m ≤ n`, where `q' = Q m + Q₀ n > 0`. -/
lemma le_slope_iff {Q Q₀ : ℤ} (hQ : 0 < Q) {a m n : ℝ} (ha : 0 < 1 - a * Q * Q₀)
    (hq : 0 < (Q : ℝ) * m + Q₀ * n) :
    a ≤ n / ((Q : ℝ) * ((Q : ℝ) * m + Q₀ * n)) ↔ angleOf Q Q₀ a * m ≤ n := by
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  rw [le_div_iff₀ (by positivity), angleOf, div_mul_eq_mul_div, div_le_iff₀ ha]
  constructor <;> intro h <;> nlinarith

lemma slope_lt_iff {Q Q₀ : ℤ} (hQ : 0 < Q) {a m n : ℝ} (ha : 0 < 1 - a * Q * Q₀)
    (hq : 0 < (Q : ℝ) * m + Q₀ * n) :
    n / ((Q : ℝ) * ((Q : ℝ) * m + Q₀ * n)) < a ↔ n < angleOf Q Q₀ a * m := by
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  rw [div_lt_iff₀ (by positivity), angleOf, div_mul_eq_mul_div, lt_div_iff₀ ha]
  constructor <;> intro h <;> nlinarith

lemma one_add_angleOf {Q Q₀ : ℤ} (hQ : 0 < Q) {a : ℝ} (ha : 0 < 1 - a * Q * Q₀) :
    1 + (Q₀ : ℝ) / Q * angleOf Q Q₀ a = 1 / (1 - a * Q * Q₀) := by
  have hQR : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  rw [eq_div_iff ha.ne', add_mul, one_mul, angleOf]
  have : (Q₀ : ℝ) / Q * (a * (Q : ℝ) ^ 2 / (1 - a * Q * Q₀)) * (1 - a * Q * Q₀) = a * Q * Q₀ := by
    rw [mul_assoc, div_mul_cancel₀ _ ha.ne']; field_simp
  linarith

variable {Q P Q₀ P₀ : ℤ}

/-- **The counted set, in the paper's terms.** -/
theorem mem_img_iff (h : Q * P₀ - P * Q₀ = 1) (hQ : 0 < Q) (hQ₀ : 0 ≤ Q₀) {a₁ a₂ X₁ X₂ : ℝ}
    (ha₁ : 0 < 1 - a₁ * Q * Q₀) (ha₂ : 0 < 1 - a₂ * Q * Q₀) (hX₁ : 0 ≤ X₁) {M : ℕ}
    {κ : ℕ × ℕ} {y : ℤ × ℤ} :
    y ∈ img Q P Q₀ P₀ (angleOf Q Q₀ a₁) (angleOf Q Q₀ a₂) X₁ X₂ M κ ↔
      Int.gcd y.1 y.2 = 1 ∧
      (y.1 ≡ (toNew Q P Q₀ P₀ ((κ.1 : ℤ), (κ.2 : ℤ))).1 [ZMOD M] ∧
        y.2 ≡ (toNew Q P Q₀ P₀ ((κ.1 : ℤ), (κ.2 : ℤ))).2 [ZMOD M]) ∧
      ((Q : ℝ) * X₁ < (y.1 : ℝ) ∧ (y.1 : ℝ) ≤ Q * X₂) ∧
      (a₁ ≤ (y.2 : ℝ) / y.1 - (P : ℝ) / Q ∧ (y.2 : ℝ) / y.1 - (P : ℝ) / Q < a₂) := by
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hγ : 0 ≤ (Q₀ : ℝ) / Q := div_nonneg (by exact_mod_cast hQ₀) hQR.le
  have hα : 0 < 1 + (Q₀ : ℝ) / Q * angleOf Q Q₀ a₁ := by
    rw [one_add_angleOf hQ ha₁]; positivity
  constructor
  · intro hy
    obtain ⟨hg, hc, hw1, hw2⟩ := mem_img h hQ hγ hα hy
    refine ⟨hg, hc, ⟨hw1, hw2⟩, ?_⟩
    rw [img, mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [mem_sdiff, mem_tilted hγ hα] at hx
    obtain ⟨⟨⟨-, h2, h3, -⟩, -⟩, -⟩ := hx
    have hq : 0 < (((toNew Q P Q₀ P₀ (emb x)).1 : ℤ) : ℝ) := by
      have : (0 : ℝ) ≤ Q * X₁ := by positivity
      linarith
    rw [slope_toNew h hQ.ne' (emb x) (by exact_mod_cast hq.ne')]
    have hq' : (((toNew Q P Q₀ P₀ (emb x)).1 : ℤ) : ℝ) = (Q : ℝ) * (x.1 : ℝ) + (Q₀ : ℝ) * x.2 := by
      simp only [toNew, emb]; push_cast; ring
    rw [hq'] at hq ⊢
    simp only [emb]
    exact ⟨(le_slope_iff hQ ha₁ hq).2 h2, (slope_lt_iff hQ ha₂ hq).2 h3⟩
  · rintro ⟨hg, ⟨hc1, hc2⟩, ⟨hw1, hw2⟩, ⟨hs1, hs2⟩⟩
    set x₀ := toOld Q P Q₀ P₀ y with hx₀
    have hyx : toNew Q P Q₀ P₀ x₀ = y := toNew_toOld h y
    have hq : 0 < (y.1 : ℝ) := by have : (0 : ℝ) ≤ Q * X₁ := by positivity
                                  linarith
    -- the slope offset and `n`
    have hn : (x₀.2 : ℝ) = Q * y.1 * ((y.2 : ℝ) / y.1 - (P : ℝ) / Q) := by
      simp only [hx₀, toOld]; push_cast; field_simp
    -- `Q m = q' - Q₀ n > 0`
    have hm : (Q : ℝ) * x₀.1 = y.1 - Q₀ * x₀.2 := by
      simp only [hx₀, toOld]; push_cast
      have : (Q : ℝ) * P₀ = 1 + P * Q₀ := by
        have := congrArg (fun z : ℤ => (z : ℝ)) h; push_cast at this; linarith
      linear_combination (y.1 : ℝ) * this
    have hm0 : 0 < x₀.1 := by
      have hδ : (Q₀ : ℝ) * x₀.2 < y.1 := by
        rw [hn]
        have hQ0R : (0 : ℝ) ≤ Q₀ := by exact_mod_cast hQ₀
        have : (Q₀ : ℝ) * (Q * y.1 * ((y.2 : ℝ) / y.1 - (P : ℝ) / Q)) ≤
            (Q₀ : ℝ) * (Q * y.1 * a₂) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs2.le (by positivity)) hQ0R
        nlinarith
      have : (0 : ℝ) < Q * x₀.1 := by linarith
      have : (0 : ℝ) < x₀.1 := pos_of_mul_pos_right this hQR.le
      exact_mod_cast this
    set x : ℕ × ℤ := (x₀.1.toNat, x₀.2) with hxdef
    have hemb : emb x = x₀ := by
      simp only [emb, hxdef, Int.toNat_of_nonneg hm0.le]
    have hxm : ((x.1 : ℕ) : ℝ) = (x₀.1 : ℝ) := by
      simp only [hxdef]; exact_mod_cast Int.toNat_of_nonneg hm0.le
    have hqm : (y.1 : ℝ) = Q * ((x.1 : ℝ) + (Q₀ : ℝ) / Q * x.2) := by
      rw [← hyx, ← hemb, q_toNew_emb hQ]
    have hq2 : (y.1 : ℝ) = (Q : ℝ) * (x.1 : ℝ) + Q₀ * x.2 := by
      rw [hqm]; field_simp
    -- class of x
    have hcl := (class_toNew_iff h (M := (M : ℤ)) x₀
      (toNew Q P Q₀ P₀ ((κ.1 : ℤ), (κ.2 : ℤ)))).1
      (by rw [hyx]; exact ⟨hc1, hc2⟩)
    rw [toOld_toNew h] at hcl
    have hc1' : x.1 ≡ κ.1 [MOD M] := by
      apply (Int.natCast_modEq_iff).1
      simp only [hxdef, Int.toNat_of_nonneg hm0.le]; exact hcl.1
    rw [img, mem_image]
    refine ⟨x, ?_, by rw [hemb, hyx]⟩
    have hslope := slope_toNew h hQ.ne' x₀ (by rw [hyx]; exact_mod_cast hq.ne')
    rw [hyx] at hslope
    have hs1' : a₁ ≤ (x.2 : ℝ) / ((Q : ℝ) * ((Q : ℝ) * (x.1 : ℝ) + Q₀ * x.2)) := by
      rw [← hq2]; simpa [hxdef, hslope] using hs1
    have hs2' : (x.2 : ℝ) / ((Q : ℝ) * ((Q : ℝ) * (x.1 : ℝ) + Q₀ * x.2)) < a₂ := by
      rw [← hq2]; simpa [hxdef, hslope] using hs2
    have hq2pos : 0 < (Q : ℝ) * (x.1 : ℝ) + Q₀ * x.2 := by rw [← hq2]; exact hq
    have hgcd : Nat.gcd x.2.natAbs x.1 = 1 := by
      have := gcd_toNew h x₀
      rw [hyx, hg] at this
      rw [← hemb] at this
      simp only [emb, Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast] at this
      rw [Nat.gcd_comm]; exact this.symm
    rw [mem_sdiff, mem_tilted hγ hα, mem_tilted hγ hα]
    have hX2 : (x.1 : ℝ) + (Q₀ : ℝ) / Q * x.2 ≤ X₂ := by
      rw [hqm] at hw2; exact le_of_mul_le_mul_left hw2 hQR
    have hX1 : X₁ < (x.1 : ℝ) + (Q₀ : ℝ) / Q * x.2 := by
      rw [hqm] at hw1; exact lt_of_mul_lt_mul_left hw1 hQR.le
    refine ⟨⟨⟨?_, (le_slope_iff hQ ha₁ hq2pos).1 hs1', (slope_lt_iff hQ ha₂ hq2pos).1 hs2', hX2⟩,
      ⟨hc1', hcl.2⟩, hgcd⟩, ?_⟩
    · have : 0 < x.1 := by simp only [hxdef]; omega
      exact this
    · rintro ⟨⟨-, -, -, h4⟩, -⟩
      linarith

end ConicFarey
