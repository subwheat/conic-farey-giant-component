import ConicFarey.WindowSandwich
import ConicFarey.CandBlock

/-!
# Brick 4b-ii-a: the level sums of the true windows

The candidates of level `i + 1` are the primitive points of a block `[H, 2H)` with slope in a
box `[u, v]` (`cand (i + 1) = candBlock H u v`); a candidate `y = (q', p')` has centre
`s y = p'/q'` and radius `rad y = a w(class y)/q'²`; the weight is `wgt = 2ν · rad`.
For a parent `x` with centre `P/Q` (basis `Q P₀ - P Q₀ = 1`) and radius `r`, the windows
`(1 ± η) r` are closed windows of Step 4 (`candBlock_filter_eq`), so `closedBlock_rel` and
`hsum_of_rel` give `hsumP`, `hsumM` of `theta_sandwich` with
`ρ = 2 a m` and `ε = (1 + η)²(1 + κ) - 1` (`level_sums`).
-/

open Finset

namespace ConicFarey

variable {Q P Q₀ P₀ : ℤ}

/-- The successor window of `x` is the closed window of Step 4. -/
lemma succWin_eq_closed (cand : ℕ → Finset (ℤ × ℤ)) (s rad : ℤ × ℤ → ℝ) {i : ℕ} {x : ℤ × ℤ}
    {H : ℤ} {u v : ℝ} (hcand : cand (i + 1) = candBlock H u v)
    (hs : ∀ y ∈ candBlock H u v, s y = (y.2 : ℝ) / y.1) (hsx : s x = (P : ℝ) / Q) (c : ℝ) :
    succWin cand s rad c i x =
      (candBlock H u v).filter (fun y => |(y.2 : ℝ) / y.1 - (P : ℝ) / Q| ≤ c * rad x) := by
  ext y
  rw [mem_succWin, mem_filter, hcand, hsx]
  constructor
  · rintro ⟨hy, h⟩
    exact ⟨hy, by rwa [hs y hy] at h⟩
  · rintro ⟨hy, h⟩
    exact ⟨hy, by rwa [hs y hy]⟩

/-- **Brick 4b-ii-a: `hsumP` and `hsumM` at one parent.** -/
theorem level_sums (h : Q * P₀ - P * Q₀ = 1) (hQ : 0 < Q) (hQ₀ : 0 ≤ Q₀)
    (cand : ℕ → Finset (ℤ × ℤ)) (s rad : ℤ × ℤ → ℝ) {i : ℕ} {x : ℤ × ℤ} {H : ℤ} (hH : 1 ≤ H)
    {u v : ℝ} (hcand : cand (i + 1) = candBlock H u v)
    (hs : ∀ y ∈ candBlock H u v, s y = (y.2 : ℝ) / y.1)
    (hsx : s x = (P : ℝ) / Q) {M : ℕ} (hM : 0 < M) (w : ℕ × ℕ → ℝ) (hw : ∀ κ, 0 ≤ w κ)
    {a ν : ℝ} (ha : 0 ≤ a) (hν : 0 ≤ ν)
    (hrad : ∀ y ∈ candBlock H u v, rad y = a * w (resN M y) / ((y.1 : ℤ) : ℝ) ^ 2)
    {η : ℝ} (hη : 0 < η) (hη1 : η < 1) (hr : 0 < rad x)
    (hu : u ≤ (P : ℝ) / Q - (1 + η) * rad x) (hv : (P : ℝ) / Q + (1 + η) * rad x ≤ v)
    (hRP : 0 < 1 - (1 + η) * ((1 + η) * rad x) * Q * Q₀)
    (hRM : 0 < 1 - (1 + η) * ((1 - η) * rad x) * Q * Q₀)
    (hXP : 1 / (1 - (1 + η) * ((1 + η) * rad x) * Q * Q₀) ≤ ((H : ℝ) - 1 / 2) / Q)
    (hXM : 1 / (1 - (1 + η) * ((1 - η) * rad x) * Q * Q₀) ≤ ((H : ℝ) - 1 / 2) / Q)
    {J : ℕ} (hJ : 0 < J) {C sc : ℝ} (hsc : 0 < sc) (hC : 0 ≤ C)
    (herrP₁ : errW M 1 J (angleOf Q Q₀ (-((1 + η) * rad x))) (angleOf Q Q₀ ((1 + η) * rad x))
        ((Q₀ : ℝ) / Q) ((H - 1 / 2) / Q) (2 * ((H - 1 / 2) / Q)) ≤
      6 / Real.pi ^ 2 / (2 * (primClasses M).card) *
        ((Q : ℝ) ^ 2 * ((1 + η) * rad x - -((1 + η) * rad x))) * (C / sc))
    (herrP₂ : errW M 1 J (angleOf Q Q₀ (-((1 + η) * rad x)))
        (angleOf Q Q₀ ((1 + η) * ((1 + η) * rad x))) ((Q₀ : ℝ) / Q) ((H - 1 / 2) / Q)
        (2 * ((H - 1 / 2) / Q)) ≤
      6 / Real.pi ^ 2 / (2 * (primClasses M).card) *
        ((Q : ℝ) ^ 2 * ((1 + η) * ((1 + η) * rad x) - -((1 + η) * rad x))) * (C / sc))
    (herrM₁ : errW M 1 J (angleOf Q Q₀ (-((1 - η) * rad x))) (angleOf Q Q₀ ((1 - η) * rad x))
        ((Q₀ : ℝ) / Q) ((H - 1 / 2) / Q) (2 * ((H - 1 / 2) / Q)) ≤
      6 / Real.pi ^ 2 / (2 * (primClasses M).card) *
        ((Q : ℝ) ^ 2 * ((1 - η) * rad x - -((1 - η) * rad x))) * (C / sc))
    (herrM₂ : errW M 1 J (angleOf Q Q₀ (-((1 - η) * rad x)))
        (angleOf Q Q₀ ((1 + η) * ((1 - η) * rad x))) ((Q₀ : ℝ) / Q) ((H - 1 / 2) / Q)
        (2 * ((H - 1 / 2) / Q)) ≤
      6 / Real.pi ^ 2 / (2 * (primClasses M).card) *
        ((Q : ℝ) ^ 2 * ((1 + η) * ((1 - η) * rad x) - -((1 - η) * rad x))) * (C / sc)) :
    let m := 6 / Real.pi ^ 2 * (∑ κ ∈ primClasses M, w κ) / (primClasses M).card * Real.log 2
    let κ := C / (2 * Real.log 2 * sc)
    let ε := (1 + η) ^ 2 * (1 + κ) - 1
    (∑ y ∈ succWin cand s rad (1 + η) i x, 2 * ν * rad y ≤
        (1 + ε) * (2 * a * m) * (2 * ν * rad x)) ∧
      ((1 - ε) * (2 * a * m) * (2 * ν * rad x) ≤
        ∑ y ∈ succWin cand s rad (1 - η) i x, 2 * ν * rad y) := by
  intro m κ ε
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hκ : 0 ≤ κ := by positivity
  have hm : 0 ≤ m := by
    have : 0 ≤ ∑ κ ∈ primClasses M, w κ := sum_nonneg (fun κ _ => hw κ)
    positivity
  set r := rad x with hrdef
  have hRp : 0 < (1 + η) * r := by positivity
  have hRm : 0 < (1 - η) * r := mul_pos (by linarith) hr
  -- the plus window
  have hP := closedBlock_rel (P := P) (P₀ := P₀) h hQ hQ₀ hRp hη hRP hH hXP hM hJ w hw hsc hC
    herrP₁ herrP₂
  have hMn := closedBlock_rel (P := P) (P₀ := P₀) h hQ hQ₀ hRm hη hRM hH hXM hM hJ w hw hsc hC
    herrM₁ herrM₂
  simp only at hP hMn
  -- sums over the successor windows
  have hsumW : ∀ c R', c * r < R' → 0 < 1 - R' * Q * Q₀ → 0 ≤ c * r →
      (P : ℝ) / Q - c * r ≥ u → (P : ℝ) / Q + c * r ≤ v →
      ∑ y ∈ succWin cand s rad c i x, 2 * ν * rad y =
        2 * (ν * a) * ∑ y ∈ closedBlock Q P Q₀ P₀ (c * r) R' H M,
          w (resN M y) / ((y.1 : ℤ) : ℝ) ^ 2 := by
    intro c R' hcR hR' hc0 hu' hv'
    rw [succWin_eq_closed cand s rad hcand hs hsx c,
      sum_congr rfl (fun y hy => by rw [hrad y (mem_filter.1 hy).1]),
      sum_candBlock_filter_eq h hQ hQ₀ hcR hc0 hR' hH hM hu' hv', mul_sum]
    refine sum_congr rfl (fun y _ => ?_)
    ring
  have hplus := hsumW (1 + η) ((1 + η) * ((1 + η) * r)) (by nlinarith) hRP hRp.le
    (by linarith) hv
  have hminus := hsumW (1 - η) ((1 + η) * ((1 - η) * r)) (by nlinarith) hRM hRm.le
    (by nlinarith) (by nlinarith)
  have hrel := hsum_of_rel (c' := ν * a) hm hr.le (by positivity) hη.le hκ
    (SP := ∑ y ∈ closedBlock Q P Q₀ P₀ ((1 + η) * r) ((1 + η) * ((1 + η) * r)) H M,
      w (resN M y) / ((y.1 : ℤ) : ℝ) ^ 2)
    (SM := ∑ y ∈ closedBlock Q P Q₀ P₀ ((1 - η) * r) ((1 + η) * ((1 - η) * r)) H M,
      w (resN M y) / ((y.1 : ℤ) : ℝ) ^ 2) hP.2 hMn.1
  rw [hplus, hminus]
  constructor
  · calc 2 * (ν * a) * _ ≤ (1 + ((1 + η) ^ 2 * (1 + κ) - 1)) * (2 * (ν * a) * m) * (2 * r) :=
          hrel.1
      _ = (1 + ε) * (2 * a * m) * (2 * ν * r) := by ring
  · calc (1 - ε) * (2 * a * m) * (2 * ν * r) =
          (1 - ((1 + η) ^ 2 * (1 + κ) - 1)) * (2 * (ν * a) * m) * (2 * r) := by ring
      _ ≤ _ := hrel.2

end ConicFarey
