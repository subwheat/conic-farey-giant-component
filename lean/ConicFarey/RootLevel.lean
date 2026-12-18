import ConicFarey.UniformWindow
import ConicFarey.FirstBlockSum

/-!
# Brick 4d-iii-a: the level sums at the root

The root is the interval `J` (centre `c₀`, half-length `r₀`); its successors are the
candidates of the first block `[H, 2H)` within `(1 ± η) r₀` of `c₀`.  Step 4 with the trivial
basis (`firstBlock_sum_le`) counts the half-open windows `[a₁, a₂)` with relative error
`rootErr` (`root_rel`); the closed windows lie between two half-open ones, so `hsum_of_rel`
gives `hsumP`, `hsumM` at the root with the same `ρ = 2am` as at the other levels and
`ε = (1 + η)²(1 + e) - 1` (`root_level_sums`).  `rootErr → 0` when `J ≍ X^{1/3}`.
-/

open Finset

namespace ConicFarey

/-- The relative error of the first block (`firstBlock_sum_le`, divided by the main term). -/
noncomputable def rootErr (M J : ℕ) (H : ℤ) (D : ℝ) : ℝ :=
  (4 / J + 2 * J * (4 / ((H : ℝ) - 1 / 2) + 2 * (1 + 4 * D) *
    (2 + Real.log (2 * ((H : ℝ) - 1 / 2))) /
      (6 / Real.pi ^ 2 / (2 * (primClasses M).card) * D * ((H : ℝ) - 1 / 2)))) /
    (2 * Real.log 2)

/-- `firstBlock_sum_le` in relative form. -/
theorem root_rel {a₁ a₂ : ℝ} (ha : a₁ < a₂) {H : ℤ} (hH : 2 ≤ H) {M : ℕ} (hM : 0 < M)
    {J : ℕ} (hJ : 0 < J) (w : ℕ × ℕ → ℝ) (hw : ∀ κ, 0 ≤ w κ) :
    let m := 6 / Real.pi ^ 2 * (∑ κ ∈ primClasses M, w κ) / (primClasses M).card * Real.log 2
    |∑ y ∈ blockSet 1 0 0 1 a₁ a₂ ((H - 1 / 2) / 1) (2 * ((H - 1 / 2) / 1)) M,
          w (resN M y) / ((y.1 : ℤ) : ℝ) ^ 2 - m * (a₂ - a₁)| ≤
      rootErr M J H (a₂ - a₁) * (m * (a₂ - a₁)) := by
  intro m
  have h := firstBlock_sum_le ha hH hM hJ w hw
  dsimp only at h
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hcard : ((primClasses M).card : ℝ) ≠ 0 := by
    have := card_primClasses_pos hM; positivity
  have e1 : 6 / Real.pi ^ 2 * (∑ κ ∈ primClasses M, w κ) / (primClasses M).card *
      (a₂ - a₁) * Real.log 2 = m * (a₂ - a₁) := by simp only [m]; ring
  rw [e1] at h
  refine h.trans (le_of_eq ?_)
  simp only [rootErr, m]
  field_simp

/-- **Brick 4d-iii-a: `hsumP`, `hsumM` at the root.** -/
theorem root_level_sums (cand : ℕ → Finset (ℤ × ℤ)) (s rad : ℤ × ℤ → ℝ) (r : ℤ × ℤ)
    {H : ℤ} (hH : 2 ≤ H) {u v : ℝ} (hcand : cand (0 + 1) = candBlock H u v)
    (hs : ∀ y ∈ candBlock H u v, s y = (y.2 : ℝ) / y.1) {c₀ r₀ : ℝ} (hsr : s r = c₀)
    (hrr : rad r = r₀) (hr₀ : 0 < r₀) {M : ℕ} (hM : 0 < M) (w : ℕ × ℕ → ℝ)
    (hw : ∀ κ, 0 ≤ w κ) {a ν : ℝ} (ha : 0 ≤ a) (hν : 0 ≤ ν)
    (hrad : ∀ y ∈ candBlock H u v, rad y = a * w (resN M y) / ((y.1 : ℤ) : ℝ) ^ 2)
    {η : ℝ} (hη : 0 < η) (hη1 : η < 1)
    (hu : u ≤ c₀ - (1 + η) * r₀) (hv : c₀ + (1 + η) * r₀ ≤ v) {J : ℕ} (hJ : 0 < J) {e : ℝ}
    (he : 0 ≤ e) (heP : rootErr M J H ((1 + η) * (2 + η) * r₀) ≤ e)
    (heM : rootErr M J H (2 * (1 - η) * r₀) ≤ e) :
    let m := 6 / Real.pi ^ 2 * (∑ κ ∈ primClasses M, w κ) / (primClasses M).card * Real.log 2
    let ε := (1 + η) ^ 2 * (1 + e) - 1
    (∑ y ∈ succWin cand s rad (1 + η) 0 r, 2 * ν * rad y ≤
        (1 + ε) * (2 * a * m) * (2 * ν * rad r)) ∧
      ((1 - ε) * (2 * a * m) * (2 * ν * rad r) ≤
        ∑ y ∈ succWin cand s rad (1 - η) 0 r, 2 * ν * rad y) := by
  intro m ε
  have hH0 : (0 : ℤ) < H := by omega
  have hH1 : (1 : ℤ) ≤ H := by omega
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hW : 0 ≤ ∑ κ ∈ primClasses M, w κ := sum_nonneg (fun κ _ => hw κ)
  have hm : 0 ≤ m := by simp only [m]; positivity
  have hη1' : 0 < 1 - η := by linarith
  set f : ℤ × ℤ → ℝ := fun y => w (resN M y) / ((y.1 : ℤ) : ℝ) ^ 2 with hf
  have hf0 : ∀ y, 0 ≤ f y := fun y => by simp only [hf]; exact div_nonneg (hw _) (sq_nonneg _)
  -- the successor windows of the root, in slopes
  have hsucc : ∀ c, succWin cand s rad c 0 r =
      (candBlock H u v).filter (fun y => |(y.2 : ℝ) / y.1 - c₀| ≤ c * r₀) := by
    intro c
    ext y
    rw [mem_succWin, mem_filter, hcand, hsr, hrr]
    constructor
    · rintro ⟨hy, h⟩; exact ⟨hy, by rwa [hs y hy] at h⟩
    · rintro ⟨hy, h⟩; exact ⟨hy, by rwa [hs y hy]⟩
  have hsumw : ∀ c, ∑ y ∈ succWin cand s rad c 0 r, 2 * ν * rad y =
      2 * (ν * a) * ∑ y ∈ (candBlock H u v).filter
        (fun y => |(y.2 : ℝ) / y.1 - c₀| ≤ c * r₀), f y := by
    intro c
    rw [hsucc, mul_sum]
    refine sum_congr rfl (fun y hy => ?_)
    rw [hrad y (mem_filter.1 hy).1]
    simp only [hf]; ring
  -- upper: the closed window lies in a half-open one
  set a₁P := c₀ - (1 + η) * r₀
  set a₂P := c₀ + (1 + η) * ((1 + η) * r₀)
  have hP_sub : (candBlock H u v).filter (fun y => |(y.2 : ℝ) / y.1 - c₀| ≤ (1 + η) * r₀) ⊆
      blockSet 1 0 0 1 a₁P a₂P ((H - 1 / 2) / 1) (2 * ((H - 1 / 2) / 1)) M := by
    intro y hy
    rw [mem_filter, mem_candBlock hH0] at hy
    obtain ⟨⟨hb, -, -⟩, hg⟩ := hy.1
    have habs := abs_le.1 hy.2
    rw [mem_firstBlockSet hH1 hM]
    have hpos : 0 < η * ((1 + η) * r₀) := by positivity
    have : (1 + η) * r₀ < (1 + η) * ((1 + η) * r₀) := by
      linarith [show (1 + η) * ((1 + η) * r₀) = (1 + η) * r₀ + η * ((1 + η) * r₀) by ring]
    exact ⟨hg, hb, by simp only [a₁P]; linarith, by simp only [a₂P]; linarith⟩
  have hDP : a₂P - a₁P = (1 + η) * (2 + η) * r₀ := by simp only [a₁P, a₂P]; ring
  have haP : a₁P < a₂P := by
    have : 0 < (1 + η) * (2 + η) * r₀ := by positivity
    linarith
  have hrelP := root_rel haP hH hM hJ w hw
  dsimp only at hrelP
  rw [hDP] at hrelP
  have hSP : ∑ y ∈ (candBlock H u v).filter
      (fun y => |(y.2 : ℝ) / y.1 - c₀| ≤ (1 + η) * r₀), f y ≤
      (1 + η / 2) * (1 + e) * (m * (2 * ((1 + η) * r₀))) := by
    have h1 := sum_le_sum_of_subset_of_nonneg hP_sub (fun y _ _ => hf0 y)
    have h2 := (abs_le.1 hrelP).2
    have h3 : rootErr M J H ((1 + η) * (2 + η) * r₀) * (m * ((1 + η) * (2 + η) * r₀)) ≤
        e * (m * ((1 + η) * (2 + η) * r₀)) :=
      mul_le_mul_of_nonneg_right heP (by positivity)
    have h4 : (1 + η / 2) * (1 + e) * (m * (2 * ((1 + η) * r₀))) =
        (1 + e) * (m * ((1 + η) * (2 + η) * r₀)) := by ring
    rw [h4]
    simp only [hf] at h1 ⊢
    linarith
  -- lower: a half-open window lies in the closed one
  set a₁M := c₀ - (1 - η) * r₀
  set a₂M := c₀ + (1 - η) * r₀
  have hM_sub : blockSet 1 0 0 1 a₁M a₂M ((H - 1 / 2) / 1) (2 * ((H - 1 / 2) / 1)) M ⊆
      (candBlock H u v).filter (fun y => |(y.2 : ℝ) / y.1 - c₀| ≤ (1 - η) * r₀) := by
    intro y hy
    rw [mem_firstBlockSet hH1 hM] at hy
    obtain ⟨hg, hb, h1, h2⟩ := hy
    rw [mem_filter, mem_candBlock hH0]
    have : (1 - η) * r₀ ≤ (1 + η) * r₀ := by
      have : 0 ≤ 2 * η * r₀ := by positivity
      linarith [show (1 + η) * r₀ = (1 - η) * r₀ + 2 * η * r₀ by ring]
    refine ⟨⟨⟨hb, by simp only [a₁M] at h1; linarith, by simp only [a₂M] at h2; linarith⟩, hg⟩,
      abs_le.2 ⟨by simp only [a₁M] at h1; linarith, by simp only [a₂M] at h2; linarith⟩⟩
  have hDM : a₂M - a₁M = 2 * (1 - η) * r₀ := by simp only [a₁M, a₂M]; ring
  have haM : a₁M < a₂M := by
    have : 0 < 2 * (1 - η) * r₀ := by positivity
    linarith
  have hrelM := root_rel haM hH hM hJ w hw
  dsimp only at hrelM
  rw [hDM] at hrelM
  have hSM : (1 - e) * (m * (2 * ((1 - η) * r₀))) ≤ ∑ y ∈ (candBlock H u v).filter
      (fun y => |(y.2 : ℝ) / y.1 - c₀| ≤ (1 - η) * r₀), f y := by
    have h1 := sum_le_sum_of_subset_of_nonneg hM_sub (fun y _ _ => hf0 y)
    have h2 := (abs_le.1 hrelM).1
    have h3 : rootErr M J H (2 * (1 - η) * r₀) * (m * (2 * (1 - η) * r₀)) ≤
        e * (m * (2 * (1 - η) * r₀)) :=
      mul_le_mul_of_nonneg_right heM (by positivity)
    have h4 : (1 - e) * (m * (2 * ((1 - η) * r₀))) = (1 - e) * (m * (2 * (1 - η) * r₀)) := by
      ring
    rw [h4]
    simp only [hf] at h1 ⊢
    linarith
  have hrel := hsum_of_rel (c' := ν * a) hm hr₀.le (by positivity) hη.le he hSP hSM
  rw [hsumw, hsumw, hrr]
  constructor
  · calc 2 * (ν * a) * _ ≤ (1 + ((1 + η) ^ 2 * (1 + e) - 1)) * (2 * (ν * a) * m) * (2 * r₀) :=
          hrel.1
      _ = (1 + ε) * (2 * a * m) * (2 * ν * r₀) := by ring
  · calc (1 - ε) * (2 * a * m) * (2 * ν * r₀) =
          (1 - ((1 + η) ^ 2 * (1 + e) - 1)) * (2 * (ν * a) * m) * (2 * r₀) := by ring
      _ ≤ _ := hrel.2

end ConicFarey
