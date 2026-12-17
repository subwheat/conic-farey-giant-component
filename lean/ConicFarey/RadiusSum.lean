import ConicFarey.ClosedWindow
import ConicFarey.RelAsympNeg

/-!
# Step 5, `hsum`: the radii of the successors

Over the closed window `|p'/q' - s| ≤ R` of the next block, the class-weighted sum of `1/q'²`
is `m · 2R` up to the relative factors `1 - κ` and `(1 + η/2)(1 + κ)`, where `R' = (1 + η) R`,
`m = (6/π²)(∑w)/#classes · log 2` and `κ = C/(2 log 2 · s)` comes from the uniform error
`errW ≤ c V C/s` (`closedBlock_rel`).  The radius of a contact is `a · w(class)/(L q'²)`, so
the radii of the successors sum to `(1 ± ε) ρ · (radius window)`, which is `hsum` of
`sandwich_count`.  `errW_angle_le` turns `errW_sqrt_le_neg` into the bound used here
(`V = Q²(a₂ - a₁)`).
-/

open Finset

namespace ConicFarey

variable {Q P Q₀ P₀ : ℤ}

/-- Pure arithmetic: absolute bounds with errors `≤ κ ·` main term give relative bounds. -/
lemma rel_of_abs_bounds {S m R η κ E E' : ℝ} (hm : 0 ≤ m) (hR : 0 ≤ R) (hη : 0 ≤ η)
    (hκ : 0 ≤ κ) (hlo : m * (2 * R) - E ≤ S) (hE : E ≤ m * (2 * R) * κ)
    (hhi : S ≤ m * (R + (1 + η) * R) + E') (hE' : E' ≤ m * (R + (1 + η) * R) * κ) :
    (1 - κ) * (m * (2 * R)) ≤ S ∧ S ≤ (1 + η / 2) * (1 + κ) * (m * (2 * R)) := by
  constructor
  · nlinarith
  · have : m * (R + (1 + η) * R) = (1 + η / 2) * (m * (2 * R)) := by ring
    rw [this] at hhi hE'
    nlinarith

/-- `errW_sqrt_le_neg` in the coordinates of the paper: `V = Q²(a₂ - a₁)`. -/
lemma errW_angle_le (hQ : 0 < Q) {a₁ a₂ : ℝ} (ha₁ : 0 < 1 - a₁ * Q * Q₀)
    (ha₂ : 0 < 1 - a₂ * Q * Q₀) {Γ B X s : ℝ} (hγ : 0 ≤ (Q₀ : ℝ) / Q) (hγΓ : (Q₀ : ℝ) / Q ≤ Γ)
    (hm : 1 / 2 ≤ 1 + (Q₀ : ℝ) / Q * angleOf Q Q₀ a₁) (hβ0 : 0 ≤ angleOf Q Q₀ a₂)
    (hαβ : angleOf Q Q₀ a₁ < angleOf Q Q₀ a₂) (hβB : angleOf Q Q₀ a₂ ≤ B) (hX : 1 + Γ * B ≤ X)
    (hs : 1 ≤ s) {d₀ d₁ : ℝ} (hd₀ : 0 < d₀)
    (hDs₀ : d₀ ≤ (angleOf Q Q₀ a₂ - angleOf Q Q₀ a₁) * s ^ 2)
    (hDs₁ : (angleOf Q Q₀ a₂ - angleOf Q Q₀ a₁) * s ^ 2 ≤ d₁)
    (hD1 : angleOf Q Q₀ a₂ - angleOf Q Q₀ a₁ ≤ 1) (hXs : s ^ 8 ≤ X)
    {M J : ℕ} (hM : 0 < M) (hJs : s ≤ J) (hJ2 : (J : ℝ) ≤ 2 * s) :
    errW M 1 J (angleOf Q Q₀ a₁) (angleOf Q Q₀ a₂) ((Q₀ : ℝ) / Q) X (2 * X) ≤
      6 / Real.pi ^ 2 / (2 * (primClasses M).card) * ((Q : ℝ) ^ 2 * (a₂ - a₁)) *
        ((4 + 64 * Γ * (1 + Γ * B) * d₁ +
          224 * (1 + Γ * B) / (6 / Real.pi ^ 2 / (2 * (primClasses M).card) * d₀)) / s) := by
  have h := errW_sqrt_le_neg hγ hγΓ hm hβ0 hαβ hβB hX hs hd₀ hDs₀ hDs₁ hD1 hXs hM hJs hJ2
  simp only at h
  rwa [V_angleOf hQ ha₁ ha₂] at h

/-- **`hsum` in relative form** for the closed window of radius `R` (`R' = (1 + η) R`). -/
theorem closedBlock_rel (h : Q * P₀ - P * Q₀ = 1) (hQ : 0 < Q) (hQ₀ : 0 ≤ Q₀) {R η : ℝ}
    (hR : 0 < R) (hη : 0 < η) (hR' : 0 < 1 - (1 + η) * R * Q * Q₀) {H : ℤ} (hH : 1 ≤ H)
    (hX₁ : 1 / (1 - (1 + η) * R * Q * Q₀) ≤ ((H : ℝ) - 1 / 2) / Q) {M : ℕ} (hM : 0 < M)
    {J : ℕ} (hJ : 0 < J) (w : ℕ × ℕ → ℝ) (hw : ∀ κ, 0 ≤ w κ) {C s : ℝ} (hs : 0 < s)
    (hC : 0 ≤ C)
    (herr₁ : errW M 1 J (angleOf Q Q₀ (-R)) (angleOf Q Q₀ R) ((Q₀ : ℝ) / Q) ((H - 1 / 2) / Q)
        (2 * ((H - 1 / 2) / Q)) ≤
      6 / Real.pi ^ 2 / (2 * (primClasses M).card) * ((Q : ℝ) ^ 2 * (R - -R)) * (C / s))
    (herr₂ : errW M 1 J (angleOf Q Q₀ (-R)) (angleOf Q Q₀ ((1 + η) * R)) ((Q₀ : ℝ) / Q)
        ((H - 1 / 2) / Q) (2 * ((H - 1 / 2) / Q)) ≤
      6 / Real.pi ^ 2 / (2 * (primClasses M).card) * ((Q : ℝ) ^ 2 * ((1 + η) * R - -R)) *
        (C / s)) :
    let m := 6 / Real.pi ^ 2 * (∑ κ ∈ primClasses M, w κ) / (primClasses M).card * Real.log 2
    let S := ∑ y ∈ closedBlock Q P Q₀ P₀ R ((1 + η) * R) H M,
      w (resN M y) / ((y.1 : ℤ) : ℝ) ^ 2
    (1 - C / (2 * Real.log 2 * s)) * (m * (2 * R)) ≤ S ∧
      S ≤ (1 + η / 2) * (1 + C / (2 * Real.log 2 * s)) * (m * (2 * R)) := by
  intro m S
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hRR : R < (1 + η) * R := by nlinarith
  have hb := closedBlock_sum_bounds (P := P) (P₀ := P₀) h hQ hQ₀ hRR hR.le hR' hH hX₁ hM one_pos
    hJ w hw
  simp only at hb
  obtain ⟨hlo, hhi⟩ := hb
  set W := ∑ κ ∈ primClasses M, w κ with hWdef
  have hW : 0 ≤ W := sum_nonneg (fun κ _ => hw κ)
  have hcard : (0 : ℝ) < (primClasses M).card := by exact_mod_cast card_primClasses_pos hM
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpi : 0 < Real.pi := Real.pi_pos
  set c := 6 / Real.pi ^ 2 / (2 * ((primClasses M).card : ℝ)) with hcdef
  have hmc : m = 2 * c * W * Real.log 2 := by
    simp only [m, c]; field_simp; ring
  have hm0 : 0 ≤ m := by rw [hmc]; have : 0 < c := by positivity
                         positivity
  have hQ2 : (0 : ℝ) < (Q : ℝ) ^ 2 := by positivity
  set κ := C / (2 * Real.log 2 * s) with hκdef
  have hκ : 0 ≤ κ := by positivity
  apply rel_of_abs_bounds hm0 hR.le hη.le hκ hlo _ hhi
  ·
    rw [div_le_iff₀ hQ2]
    calc W * errW M 1 J (angleOf Q Q₀ (-R)) (angleOf Q Q₀ ((1 + η) * R)) ((Q₀ : ℝ) / Q)
          ((H - 1 / 2) / Q) (2 * ((H - 1 / 2) / Q))
        ≤ W * (c * ((Q : ℝ) ^ 2 * ((1 + η) * R - -R)) * (C / s)) :=
          mul_le_mul_of_nonneg_left herr₂ hW
      _ = m * (R + (1 + η) * R) * κ * (Q : ℝ) ^ 2 := by
          rw [hmc, hκdef]; field_simp; ring
  ·
    rw [div_le_iff₀ hQ2]
    calc W * errW M 1 J (angleOf Q Q₀ (-R)) (angleOf Q Q₀ R) ((Q₀ : ℝ) / Q)
          ((H - 1 / 2) / Q) (2 * ((H - 1 / 2) / Q))
        ≤ W * (c * ((Q : ℝ) ^ 2 * (R - -R)) * (C / s)) := mul_le_mul_of_nonneg_left herr₁ hW
      _ = m * (2 * R) * κ * (Q : ℝ) ^ 2 := by
          rw [hmc, hκdef]; field_simp; ring

end ConicFarey
