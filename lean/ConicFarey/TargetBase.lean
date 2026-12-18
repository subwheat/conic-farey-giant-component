import ConicFarey.TargetWindow
import ConicFarey.TargetRel
import ConicFarey.BaseRoot
import ConicFarey.UniformWindow

/-!
# Brick 4d-iii-c: the base counts with the true targets, closed windows

The base of the sandwich counts the targets `t = (q, p)` of `sample α β M a b n₁ n₂` whose
slope lies in the closed window `|p/q - s| ≤ r` of a candidate `x = (Q, P)`, `s = P/Q`.

* `closed_count_le`, `closed_count_ge`: a closed window lies between the half-open windows
  `[s - r, s + r)` and `[s - r, s + r + ζ)`; for the upper bound no inclusion in `[α, β)` is
  needed (the targets of a window that sticks out of `J` are targets of the longer window).
* `abs_sample_sub_le`: the targets of a half-open window are the points of Step 4 in the basis
  of `x` (from `abs_targets_window_sub_le`).
* `sample_rel_le`: the error relative to `c (R₁ + R₂)(n₂² - n₁²)`, uniform:
  `targetErr = (1 + 1/λ)(3 v₁ + 3/Y + 4 (2 + log 2n₂)/(c v₀ Y))` whenever
  `v₀ ≤ Q²(R₁ + R₂) ≤ v₁`, `Q²(R₁ + R₂) ≤ 1/4`, `Y ≤ n₁/Q`; for the true radii
  `r = a w(class)/Q²` the window `Q² r = a w(class)` does not depend on `Q`.
* `sample_root_rel`: the root `J = [α, β)` (trivial basis), error `rootTargetErr`.
* `base_one_sided`, `cand_base`: the base `hbaseP` for every candidate, and `hbaseM` for the
  candidates whose window lies in `J`, with weight `w x = 2 (#S/|J|) r`.
-/

open Finset

namespace ConicFarey

/-- The slope of a target. -/
lemma sample_slope {α β : ℝ} {M a : ℕ} {b : ℤ} {n₁ n₂ : ℕ} {t : ℕ × ℤ}
    (ht : t ∈ sample α β M a b n₁ n₂) :
    (0 : ℝ) < t.1 ∧ α ≤ (t.2 : ℝ) / t.1 ∧ (t.2 : ℝ) / t.1 < β := by
  obtain ⟨⟨h1, -, h3, h4⟩, -, -⟩ := mem_sample.1 ht
  have hq : (0 : ℝ) < t.1 := by exact_mod_cast (Nat.zero_le n₁).trans_lt h1
  exact ⟨hq, (le_div_iff₀ hq).2 h3, (div_lt_iff₀ hq).2 h4⟩

/-- A target is a target of any slope interval containing its slope. -/
lemma mem_sample_of_slope {α β α' β' : ℝ} {M a : ℕ} {b : ℤ} {n₁ n₂ : ℕ} {t : ℕ × ℤ}
    (ht : t ∈ sample α β M a b n₁ n₂) (h1 : α' ≤ (t.2 : ℝ) / t.1)
    (h2 : (t.2 : ℝ) / t.1 < β') : t ∈ sample α' β' M a b n₁ n₂ := by
  have hq := (sample_slope ht).1
  obtain ⟨⟨g1, g2, -, -⟩, hc, hg⟩ := mem_sample.1 ht
  exact mem_sample.2 ⟨⟨g1, g2, (le_div_iff₀ hq).1 h1, (div_lt_iff₀ hq).1 h2⟩, hc, hg⟩

/-- **Upper bound**: the targets in a closed window are targets of a longer half-open
window (no inclusion in `[α, β)` needed). -/
theorem closed_count_le {α β s r ζ : ℝ} (hζ : 0 < ζ) {M a : ℕ} {b : ℤ} {n₁ n₂ : ℕ} :
    ((sample α β M a b n₁ n₂).filter (fun t : ℕ × ℤ => |(t.2 : ℝ) / t.1 - s| ≤ r)).card ≤
      (sample (s - r) (s + r + ζ) M a b n₁ n₂).card := by
  apply card_le_card
  intro t ht
  rw [mem_filter] at ht
  obtain ⟨h1, h2⟩ := abs_le.1 ht.2
  exact mem_sample_of_slope ht.1 (by linarith) (by linarith)

/-- **Lower bound**: for a window inside `[α, β)`, the half-open window is in the closed one. -/
theorem closed_count_ge {α β s r : ℝ} (hα : α ≤ s - r) (hβ : s + r ≤ β) {M a : ℕ} {b : ℤ}
    {n₁ n₂ : ℕ} :
    (sample (s - r) (s + r) M a b n₁ n₂).card ≤
      ((sample α β M a b n₁ n₂).filter (fun t : ℕ × ℤ => |(t.2 : ℝ) / t.1 - s| ≤ r)).card := by
  apply card_le_card
  intro t ht
  obtain ⟨-, h1, h2⟩ := sample_slope ht
  rw [mem_filter]
  exact ⟨mem_sample_of_slope ht (by linarith) (by linarith),
    abs_le.2 ⟨by linarith, by linarith⟩⟩

variable {Q P Q₀ P₀ : ℤ}

/-- The targets of a half-open window `P/Q + [a₁, a₂)`, counted by Step 4 in the basis of `P/Q`. -/
theorem abs_sample_sub_le (h : Q * P₀ - P * Q₀ = 1) (hQ : 0 < Q) (hQ₀ : 0 ≤ Q₀)
    {a₁ a₂ : ℝ} (ha₁ : 0 < 1 - a₁ * Q * Q₀) (ha₂ : 0 < 1 - a₂ * Q * Q₀) (ha : a₁ ≤ a₂)
    {M : ℕ} (hM : 0 < M) {a b : ℕ} (hab : (a, b) ∈ primClasses M) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂)
    (hX₁ : 1 / (1 - a₂ * Q * Q₀) ≤ (n₁ : ℝ) / Q) :
    |((sample ((P : ℝ) / Q + a₁) ((P : ℝ) / Q + a₂) M a (b : ℤ) n₁ n₂).card : ℝ) -
        6 / Real.pi ^ 2 / (2 * (primClasses M).card) * (a₂ - a₁) *
          ((n₂ : ℝ) ^ 2 - (n₁ : ℝ) ^ 2)| ≤
      errT M 1 (angleOf Q Q₀ a₁) (angleOf Q Q₀ a₂) ((Q₀ : ℝ) / Q) ((n₁ : ℝ) / Q) +
        errT M 1 (angleOf Q Q₀ a₁) (angleOf Q Q₀ a₂) ((Q₀ : ℝ) / Q) ((n₂ : ℝ) / Q) := by
  have key := abs_targets_window_sub_le h hQ hQ₀ ha₁ ha₂ ha le_rfl le_rfl hM hab hn hX₁ one_pos
  rwa [filter_true_of_mem] at key
  intro t ht
  obtain ⟨-, h1, h2⟩ := sample_slope ht
  constructor <;> linarith

/-- The uniform relative error of the targets in a small window. -/
noncomputable def targetErr (M : ℕ) (lam v₀ v₁ Y n₂ : ℝ) : ℝ :=
  (1 + 1 / lam) * (3 * v₁ + 3 / Y +
    4 * (2 + Real.log (2 * n₂)) / (6 / Real.pi ^ 2 / (2 * (primClasses M).card) * v₀ * Y))

/-- The relative error of the targets in the root window `J = [α, β)`. -/
noncomputable def rootTargetErr (M : ℕ) (lam D n₁ n₂ : ℝ) : ℝ :=
  (1 + 1 / lam) * (2 / n₁ + (1 + 4 * D) * (2 + Real.log n₂) /
    (6 / Real.pi ^ 2 / (2 * (primClasses M).card) * D * n₁))

/-- The three terms of `errT_pair_rel_le`, bounded uniformly. -/
lemma err_terms {γ D m m₂ X₁ V v₀ v₁ Y c lg L : ℝ} (_hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hD0 : 4 / 5 * V ≤ D) (hD1 : D ≤ 4 / 3 * V) (hm0 : 4 / 5 ≤ m) (hm₂0 : 1 ≤ m₂)
    (hm₂1 : m₂ ≤ 4 / 3) (hV : V ≤ 1 / 4) (hv₀ : 0 < v₀) (hV₀ : v₀ ≤ V) (hV₁ : V ≤ v₁)
    (hY : 2 ≤ Y) (hYX : Y ≤ X₁) (hc : 0 < c) (hlg0 : 0 ≤ lg) (hlg : lg ≤ L) :
    γ * D * m₂ / m ^ 2 + 2 * m₂ / X₁ + (1 + 4 * D) * m₂ * (2 + lg) / (c * D * X₁) ≤
      3 * v₁ + 3 / Y + 4 * (2 + L) / (c * v₀ * Y) := by
  have hV0 : 0 < V := lt_of_lt_of_le hv₀ hV₀
  have hD : 0 < D := by linarith
  have hX : 0 < X₁ := by linarith
  have hm : 0 < m := by linarith
  have t1 : γ * D * m₂ / m ^ 2 ≤ 3 * v₁ := by
    rw [div_le_iff₀ (by positivity)]
    have a1 : γ * D * m₂ ≤ 1 * (4 / 3 * V) * (4 / 3) :=
      mul_le_mul (mul_le_mul hγ1 hD1 hD.le zero_le_one) hm₂1 (by linarith) (by positivity)
    have a2 : (16 / 25 : ℝ) ≤ m ^ 2 := by nlinarith
    have a3 : 3 * v₁ * (16 / 25) ≤ 3 * v₁ * m ^ 2 := mul_le_mul_of_nonneg_left a2 (by linarith)
    linarith
  have t2 : 2 * m₂ / X₁ ≤ 3 / Y := by
    rw [div_le_div_iff₀ hX (by linarith)]
    have := mul_le_mul_of_nonneg_right (by linarith : 2 * m₂ ≤ 3) (by linarith : (0 : ℝ) ≤ Y)
    linarith
  have t3 : (1 + 4 * D) * m₂ * (2 + lg) / (c * D * X₁) ≤ 4 * (2 + L) / (c * v₀ * Y) := by
    have hN : (1 + 4 * D) * m₂ * (2 + lg) ≤ 28 / 9 * (2 + L) := by
      have b1 : 1 + 4 * D ≤ 7 / 3 := by linarith
      have b2 : (1 + 4 * D) * m₂ ≤ 7 / 3 * (4 / 3) :=
        mul_le_mul b1 hm₂1 (by linarith) (by norm_num)
      have := mul_le_mul b2 (by linarith : 2 + lg ≤ 2 + L) (by linarith) (by norm_num)
      linarith
    have hden : c * (4 / 5 * v₀) * Y ≤ c * D * X₁ :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hc.le) hYX (by linarith)
        (by positivity)
    calc (1 + 4 * D) * m₂ * (2 + lg) / (c * D * X₁)
        ≤ 28 / 9 * (2 + L) / (c * (4 / 5 * v₀) * Y) :=
          div_le_div₀ (by linarith) hN (by positivity) hden
      _ = 35 / 9 * (2 + L) / (c * v₀ * Y) := by field_simp; ring
      _ ≤ 4 * (2 + L) / (c * v₀ * Y) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- **The targets of a small window, with a uniform relative error.** -/
theorem sample_rel_le (h : Q * P₀ - P * Q₀ = 1) (hQ : 0 < Q) (hQ₀ : 0 ≤ Q₀) (hQQ : Q₀ < Q)
    {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 < R₂) (hsmall : (Q : ℝ) ^ 2 * (R₁ + R₂) ≤ 1 / 4)
    {v₀ v₁ : ℝ} (hv₀ : 0 < v₀) (hV₀ : v₀ ≤ (Q : ℝ) ^ 2 * (R₁ + R₂))
    (hV₁ : (Q : ℝ) ^ 2 * (R₁ + R₂) ≤ v₁) {M : ℕ} (hM : 0 < M) {a b : ℕ}
    (hab : (a, b) ∈ primClasses M) {n₁ n₂ : ℕ} {Y lam : ℝ} (hY : 2 ≤ Y)
    (hYn : Y ≤ (n₁ : ℝ) / Q) (hlam : 0 < lam) (hn : (1 + lam) * n₁ ≤ n₂) :
    |((sample ((P : ℝ) / Q + -R₁) ((P : ℝ) / Q + R₂) M a (b : ℤ) n₁ n₂).card : ℝ) -
        6 / Real.pi ^ 2 / (2 * (primClasses M).card) * (R₂ - -R₁) *
          ((n₂ : ℝ) ^ 2 - (n₁ : ℝ) ^ 2)| ≤
      6 / Real.pi ^ 2 / (2 * (primClasses M).card) * (R₂ - -R₁) *
          ((n₂ : ℝ) ^ 2 - (n₁ : ℝ) ^ 2) * targetErr M lam v₀ v₁ Y n₂ := by
  have hq' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hq0' : (0 : ℝ) ≤ Q₀ := by exact_mod_cast hQ₀
  have hqq : (Q₀ : ℝ) ≤ Q := by exact_mod_cast hQQ.le
  have hq1 : (1 : ℝ) ≤ Q := by
    have : (1 : ℤ) ≤ Q := by omega
    exact_mod_cast this
  have hR1q : (Q : ℝ) ^ 2 * R₁ ≤ 1 / 4 := by nlinarith
  have hR2q : (Q : ℝ) ^ 2 * R₂ ≤ 1 / 4 := by nlinarith
  have ht1 : 0 ≤ R₁ * Q * Q₀ := by positivity
  have ht2 : 0 ≤ R₂ * Q * Q₀ := by positivity
  have ht1' : R₁ * Q * Q₀ ≤ 1 / 4 := by
    nlinarith [mul_le_mul_of_nonneg_left hqq (by positivity : 0 ≤ R₁ * Q)]
  have ht2' : R₂ * Q * Q₀ ≤ 1 / 4 := by
    nlinarith [mul_le_mul_of_nonneg_left hqq (by positivity : 0 ≤ R₂ * Q)]
  have ha₁ : 0 < 1 - -R₁ * Q * Q₀ := by linarith
  have ha₂ : 0 < 1 - R₂ * Q * Q₀ := by linarith
  have hn1 : (0 : ℝ) ≤ n₁ := Nat.cast_nonneg n₁
  have hn12r : (n₁ : ℝ) ≤ n₂ := by nlinarith [mul_nonneg hlam.le hn1]
  have hn12 : n₁ ≤ n₂ := by exact_mod_cast hn12r
  have hX1 : 2 ≤ (n₁ : ℝ) / Q := hY.trans hYn
  have hX₁ : 1 / (1 - R₂ * Q * Q₀) ≤ (n₁ : ℝ) / Q := by
    refine le_trans ?_ hX1
    rw [div_le_iff₀ ha₂]; linarith
  have key := abs_sample_sub_le (P := P) (P₀ := P₀) h hQ hQ₀ ha₁ ha₂ (by linarith) hM hab
    hn12 hX₁
  -- the angles
  have eA1 : angleOf Q Q₀ (-R₁) = -((Q : ℝ) ^ 2 * R₁ / (1 + R₁ * Q * Q₀)) := by
    rw [angleOf]
    have : (1 - -R₁ * (Q : ℝ) * Q₀) = 1 + R₁ * Q * Q₀ := by ring
    rw [this]; ring
  have eA2 : angleOf Q Q₀ R₂ = (Q : ℝ) ^ 2 * R₂ / (1 - R₂ * Q * Q₀) := by
    rw [angleOf]; ring
  obtain ⟨b1lo, b1hi⟩ := div_one_add_bounds (by positivity : 0 ≤ (Q : ℝ) ^ 2 * R₁) ht1 ht1'
  obtain ⟨b2lo, b2hi⟩ := div_one_sub_bounds (by positivity : 0 ≤ (Q : ℝ) ^ 2 * R₂) ht2 ht2'
  have hdiff : angleOf Q Q₀ R₂ - angleOf Q Q₀ (-R₁) =
      (Q : ℝ) ^ 2 * R₂ / (1 - R₂ * Q * Q₀) + (Q : ℝ) ^ 2 * R₁ / (1 + R₁ * Q * Q₀) := by
    rw [eA1, eA2]; ring
  have hdlo : 4 / 5 * ((Q : ℝ) ^ 2 * (R₁ + R₂)) ≤ angleOf Q Q₀ R₂ - angleOf Q Q₀ (-R₁) := by
    rw [hdiff]; nlinarith
  have hdhi : angleOf Q Q₀ R₂ - angleOf Q Q₀ (-R₁) ≤ 4 / 3 * ((Q : ℝ) ^ 2 * (R₁ + R₂)) := by
    rw [hdiff]; nlinarith
  have hVpos : 0 < (Q : ℝ) ^ 2 * (R₁ + R₂) := by positivity
  have hαβ : angleOf Q Q₀ (-R₁) < angleOf Q Q₀ R₂ := by linarith
  have hm := one_add_angleOf hQ ha₁
  have hm₂ := one_add_angleOf hQ ha₂
  have hmlo : 4 / 5 ≤ 1 + (Q₀ : ℝ) / Q * angleOf Q Q₀ (-R₁) := by
    rw [hm, le_div_iff₀ ha₁]; linarith
  have hmhi : 1 + (Q₀ : ℝ) / Q * angleOf Q Q₀ (-R₁) ≤ 1 := by
    rw [hm, div_le_one ha₁]; linarith
  have hm₂lo : 1 ≤ 1 + (Q₀ : ℝ) / Q * angleOf Q Q₀ R₂ := by
    rw [hm₂, le_div_iff₀ ha₂]; linarith
  have hm₂hi : 1 + (Q₀ : ℝ) / Q * angleOf Q Q₀ R₂ ≤ 4 / 3 := by
    rw [hm₂, div_le_iff₀ ha₂]; linarith
  have hγ : 0 ≤ (Q₀ : ℝ) / Q := div_nonneg hq0' hq'.le
  have hγ1 : (Q₀ : ℝ) / Q ≤ 1 := (div_le_one hq').2 hqq
  have hX₂ : (1 + lam) * ((n₁ : ℝ) / Q) ≤ (n₂ : ℝ) / Q := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hn hq'.le
  have hp := errT_pair_rel_le hγ (by linarith) hαβ (by linarith) hlam hX₂ hM
  simp only at hp
  -- the main term
  have hDm : (angleOf Q Q₀ R₂ - angleOf Q Q₀ (-R₁)) /
      ((1 + (Q₀ : ℝ) / Q * angleOf Q Q₀ (-R₁)) * (1 + (Q₀ : ℝ) / Q * angleOf Q Q₀ R₂)) =
      (Q : ℝ) ^ 2 * (R₁ + R₂) := by
    have h1 : (1 + R₁ * Q * Q₀ : ℝ) ≠ 0 := by positivity
    have h2 : (1 - R₂ * Q * Q₀ : ℝ) ≠ 0 := ha₂.ne'
    rw [hm, hm₂, hdiff]
    have : (1 - -R₁ * (Q : ℝ) * Q₀) = 1 + R₁ * Q * Q₀ := by ring
    rw [this, div_add_div _ _ h2 h1, div_eq_iff (by positivity)]
    field_simp
    ring
  rw [hDm] at hp
  have hid : 6 / Real.pi ^ 2 / (2 * (primClasses M).card) *
      (((n₂ : ℝ) / Q) ^ 2 - ((n₁ : ℝ) / Q) ^ 2) * ((Q : ℝ) ^ 2 * (R₁ + R₂)) =
      6 / Real.pi ^ 2 / (2 * (primClasses M).card) * (R₂ - -R₁) *
        ((n₂ : ℝ) ^ 2 - (n₁ : ℝ) ^ 2) := by
    field_simp; ring
  rw [hid] at hp
  refine key.trans (hp.trans ?_)
  have hc : 0 < 6 / Real.pi ^ 2 / (2 * ((primClasses M).card : ℝ)) := by
    have : (0 : ℝ) < (primClasses M).card := by exact_mod_cast card_primClasses_pos hM
    positivity
  have hsq : (n₁ : ℝ) ^ 2 ≤ (n₂ : ℝ) ^ 2 := by gcongr
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg hc.le (by linarith)) (by linarith))
  rw [targetErr]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  -- the logarithm
  have hn1pos : (0 : ℝ) < n₁ := by
    have := hX1; rw [le_div_iff₀ hq'] at this; linarith
  have hn2pos : (0 : ℝ) < n₂ := by linarith
  have hX2 : 2 ≤ (n₂ : ℝ) / Q := by
    have : (n₁ : ℝ) / Q ≤ (n₂ : ℝ) / Q := div_le_div_of_nonneg_right hn12r hq'.le
    linarith
  have hmpos : 0 < 1 + (Q₀ : ℝ) / Q * angleOf Q Q₀ (-R₁) := by linarith
  have hlg0 : 0 ≤ Real.log ((n₂ : ℝ) / Q / (1 + (Q₀ : ℝ) / Q * angleOf Q Q₀ (-R₁))) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hmpos]; linarith
  have hlg : Real.log ((n₂ : ℝ) / Q / (1 + (Q₀ : ℝ) / Q * angleOf Q Q₀ (-R₁))) ≤
      Real.log (2 * n₂) := by
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hmpos]
    have e1 : (n₂ : ℝ) / Q ≤ n₂ := div_le_self hn2pos.le hq1
    have e2 := mul_le_mul_of_nonneg_left hmlo (by linarith : (0 : ℝ) ≤ 2 * n₂)
    linarith
  exact err_terms hγ hγ1 hdlo hdhi hmlo hm₂lo hm₂hi hsmall hv₀ hV₀ hV₁ hY hYn hc hlg0 hlg

/-- **The root `J = [α, β)`**: all the targets, counted with the trivial basis. -/
theorem sample_root_rel {α β : ℝ} (hαβ : α < β) {M : ℕ} (hM : 0 < M) {a b : ℕ}
    (hab : (a, b) ∈ primClasses M) {n₁ n₂ : ℕ} {lam : ℝ} (hn₁ : (1 : ℝ) ≤ n₁) (hlam : 0 < lam)
    (hn : (1 + lam) * n₁ ≤ n₂) :
    |((sample α β M a (b : ℤ) n₁ n₂).card : ℝ) -
        6 / Real.pi ^ 2 / (2 * (primClasses M).card) * (β - α) *
          ((n₂ : ℝ) ^ 2 - (n₁ : ℝ) ^ 2)| ≤
      6 / Real.pi ^ 2 / (2 * (primClasses M).card) * (β - α) *
          ((n₂ : ℝ) ^ 2 - (n₁ : ℝ) ^ 2) * rootTargetErr M lam (β - α) n₁ n₂ := by
  have hn1 : (0 : ℝ) ≤ n₁ := Nat.cast_nonneg n₁
  have hn12r : (n₁ : ℝ) ≤ n₂ := by nlinarith [mul_nonneg hlam.le hn1]
  have hn12 : n₁ ≤ n₂ := by exact_mod_cast hn12r
  have h1 : (1 : ℤ) * 1 - 0 * 0 = 1 := by norm_num
  have key := abs_sample_sub_le (Q := 1) (P := 0) (Q₀ := 0) (P₀ := 1) h1 one_pos le_rfl
    (a₁ := α) (a₂ := β) (by simp) (by simp) hαβ.le hM hab hn12 (by simpa using hn₁)
  simp only [Int.cast_zero, Int.cast_one, zero_div, zero_add, div_one, angleOf_one_zero] at key
  have hp := errT_pair_rel_le (γ := 0) (α := α) (β := β) (X₁ := n₁) (X₂ := n₂) le_rfl
    (by simp) hαβ (by simpa using hn₁) hlam hn hM
  simp only [zero_mul, add_zero, mul_one, div_one, zero_add, one_pow] at hp
  refine key.trans (hp.trans (le_of_eq ?_))
  rw [rootTargetErr]
  ring

/-- **The base from one-sided counts.** -/
theorem base_one_sided {NU S A r J e ε : ℝ} (hA : 0 < A) (hr : 0 ≤ r) (hJ : 0 < J)
    (he : 0 ≤ e) (he1 : e < 1) (hε : 2 * e / (1 - e) ≤ ε) (hSc : |S - A * J| ≤ e * (A * J)) :
    (NU ≤ (1 + e) * (A * (2 * r)) → NU ≤ (1 + ε) * (2 * (S / J) * r)) ∧
      ((1 - e) * (A * (2 * r)) ≤ NU → (1 - ε) * (2 * (S / J) * r) ≤ NU) := by
  obtain ⟨hS1, hS2⟩ := abs_le.1 hSc
  have h1e : 0 < 1 - e := by linarith
  have h2e : 0 < 1 + e := by linarith
  have hWe : 2 * (S / J) * r = S * (2 * r) / J := by ring
  have hW1 : (1 - e) * (A * (2 * r)) ≤ 2 * (S / J) * r := by
    rw [hWe, le_div_iff₀ hJ]
    have := mul_le_mul_of_nonneg_right (show (1 - e) * (A * J) ≤ S by linarith)
      (by linarith : (0 : ℝ) ≤ 2 * r)
    linarith
  have hW2 : 2 * (S / J) * r ≤ (1 + e) * (A * (2 * r)) := by
    rw [hWe, div_le_iff₀ hJ]
    have := mul_le_mul_of_nonneg_right (show S ≤ (1 + e) * (A * J) by linarith)
      (by linarith : (0 : ℝ) ≤ 2 * r)
    linarith
  have hWnn : 0 ≤ 2 * (S / J) * r := le_trans (by positivity) hW1
  constructor
  · intro hN
    have h1 : (1 + e) * (A * (2 * r)) ≤ (1 + e) / (1 - e) * (2 * (S / J) * r) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h1e]
      have := mul_le_mul_of_nonneg_left hW1 h2e.le
      linarith
    have e1 : (1 + e) / (1 - e) = 1 + 2 * e / (1 - e) := by
      field_simp; ring
    have h2 : (1 + 2 * e / (1 - e)) * (2 * (S / J) * r) ≤ (1 + ε) * (2 * (S / J) * r) :=
      mul_le_mul_of_nonneg_right (by linarith) hWnn
    rw [e1] at h1
    linarith
  · intro hN
    have hq : 1 - ε ≤ (1 - e) / (1 + e) := by
      have : 2 * e / (1 + e) ≤ 2 * e / (1 - e) :=
        div_le_div_of_nonneg_left (by linarith) h1e (by linarith)
      have e2 : (1 - e) / (1 + e) = 1 - 2 * e / (1 + e) := by field_simp; ring
      linarith
    have h3 : (1 - ε) * (2 * (S / J) * r) ≤ (1 - e) / (1 + e) * (2 * (S / J) * r) :=
      mul_le_mul_of_nonneg_right hq hWnn
    have h4 : (1 - e) / (1 + e) * (2 * (S / J) * r) ≤ (1 - e) * (A * (2 * r)) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h2e]
      have := mul_le_mul_of_nonneg_left hW2 h1e.le
      linarith
    linarith

/-- **The base for one candidate** `x = (Q, P)` of radius `r`: the upper bound for every window,
the lower bound for a window inside the root `J = [α, β)`; weight `2 (#S/|J|) r`. -/
theorem cand_base {α β : ℝ} (hαβ : α < β) {M : ℕ} (hM : 0 < M) {a b : ℕ}
    (hab : (a, b) ∈ primClasses M) {n₁ n₂ : ℕ} {Y lam : ℝ} (hY : 2 ≤ Y) (hlam : 0 < lam)
    (hn : (1 + lam) * n₁ ≤ n₂) {x : ℤ × ℤ} (hQ : 0 < x.1) (hg : Int.gcd x.1 x.2 = 1)
    {r e : ℝ} (hr : 0 < r) (he : 0 < e) (he1 : e ≤ 1) (hsmall : (x.1 : ℝ) ^ 2 * r ≤ 1 / 12)
    {v₀ v₁ : ℝ} (hv₀ : 0 < v₀) (hV₀ : v₀ ≤ 2 * ((x.1 : ℝ) ^ 2 * r))
    (hV₁ : 3 * ((x.1 : ℝ) ^ 2 * r) ≤ v₁) (hYn : Y ≤ (n₁ : ℝ) / x.1) {e' ε : ℝ}
    (he' : e + 2 * targetErr M lam v₀ v₁ Y n₂ ≤ e')
    (hroot : rootTargetErr M lam (β - α) n₁ n₂ ≤ e') (he'1 : e' < 1)
    (hε : 2 * e' / (1 - e') ≤ ε) :
    (((sample α β M a (b : ℤ) n₁ n₂).filter (fun t : ℕ × ℤ =>
        |(t.2 : ℝ) / t.1 - (x.2 : ℝ) / x.1| ≤ r)).card : ℝ) ≤
      (1 + ε) * (2 * (((sample α β M a (b : ℤ) n₁ n₂).card : ℝ) / (β - α)) * r) ∧
    (α ≤ (x.2 : ℝ) / x.1 - r → (x.2 : ℝ) / x.1 + r ≤ β →
      (1 - ε) * (2 * (((sample α β M a (b : ℤ) n₁ n₂).card : ℝ) / (β - α)) * r) ≤
        (((sample α β M a (b : ℤ) n₁ n₂).filter (fun t : ℕ × ℤ =>
          |(t.2 : ℝ) / t.1 - (x.2 : ℝ) / x.1| ≤ r)).card : ℝ)) := by
  obtain ⟨Q₀, P₀, hb, hQ₀, hQQ⟩ := exists_basis hQ hg
  have hq : (0 : ℝ) < x.1 := by exact_mod_cast hQ
  have hq1 : (1 : ℝ) ≤ x.1 := by
    have : (1 : ℤ) ≤ x.1 := by omega
    exact_mod_cast this
  have hA0 : 0 ≤ (x.1 : ℝ) ^ 2 * r := by positivity
  have hn1 : (2 : ℝ) ≤ n₁ := by
    have := hY.trans hYn
    rw [le_div_iff₀ hq] at this
    nlinarith
  have hn12 : (n₁ : ℝ) < n₂ := by nlinarith
  have hsq : (n₁ : ℝ) ^ 2 < (n₂ : ℝ) ^ 2 := by gcongr
  have hT0 : 0 ≤ targetErr M lam v₀ v₁ Y n₂ := by
    rw [targetErr]
    have hlog : 0 ≤ Real.log (2 * n₂) := Real.log_nonneg (by linarith)
    apply mul_nonneg (by positivity)
    exact add_nonneg (add_nonneg (by linarith) (by positivity))
      (div_nonneg (by linarith) (by positivity))
  have hTe : targetErr M lam v₀ v₁ Y n₂ ≤ e' := by linarith
  have he'0 : 0 ≤ e' := by linarith
  -- the three counts of Step 4
  have hS := sample_root_rel hαβ hM hab (by linarith) hlam hn
  have hU := sample_rel_le (P := x.2) hb hQ hQ₀ hQQ (R₁ := r) (R₂ := r + e * r) (v₀ := v₀) (v₁ := v₁) hr.le
    (by positivity) (by nlinarith [mul_le_mul_of_nonneg_right he1 hA0]) hv₀
    (by nlinarith [mul_nonneg he.le hA0]) (by nlinarith [mul_le_mul_of_nonneg_right he1 hA0])
    hM hab hY hYn hlam hn
  have hL := sample_rel_le (P := x.2) hb hQ hQ₀ hQQ (R₁ := r) (R₂ := r) (v₀ := v₀) (v₁ := v₁) hr.le hr
    (by nlinarith) hv₀ (by nlinarith) (by nlinarith) hM hab hY hYn hlam hn
  rw [show (x.2 : ℝ) / x.1 + -r = x.2 / x.1 - r by ring,
    show (x.2 : ℝ) / x.1 + (r + e * r) = x.2 / x.1 + r + e * r by ring] at hU
  rw [show (x.2 : ℝ) / x.1 + -r = x.2 / x.1 - r by ring] at hL
  have hcl := closed_count_le (α := α) (β := β) (s := (x.2 : ℝ) / x.1) (r := r) (ζ := e * r)
    (by positivity) (M := M) (a := a) (b := (b : ℤ)) (n₁ := n₁) (n₂ := n₂)
  set c := 6 / Real.pi ^ 2 / (2 * ((primClasses M).card : ℝ)) with hcdef
  have hc : 0 < c := by
    have : (0 : ℝ) < (primClasses M).card := by exact_mod_cast card_primClasses_pos hM
    positivity
  set A := (n₂ : ℝ) ^ 2 - (n₁ : ℝ) ^ 2 with hAdef
  have hA : 0 < A := by linarith
  set T := targetErr M lam v₀ v₁ Y n₂ with hTdef
  have hSc : |((sample α β M a (b : ℤ) n₁ n₂).card : ℝ) - c * A * (β - α)| ≤
      e' * (c * A * (β - α)) := by
    have e1 : c * A * (β - α) = c * (β - α) * A := by ring
    rw [e1]
    refine hS.trans ?_
    have := mul_le_mul_of_nonneg_left hroot
      (by have : 0 < β - α := by linarith
          positivity : 0 ≤ c * (β - α) * A)
    linarith
  obtain ⟨hup, hlow⟩ := base_one_sided (NU := (((sample α β M a (b : ℤ) n₁ n₂).filter
    (fun t : ℕ × ℤ => |(t.2 : ℝ) / t.1 - (x.2 : ℝ) / x.1| ≤ r)).card : ℝ))
    (by positivity : 0 < c * A) hr.le (by linarith : 0 < β - α) he'0 he'1 hε hSc
  have hcAr : 0 ≤ c * A * r := by positivity
  constructor
  · apply hup
    have h1 : (((sample α β M a (b : ℤ) n₁ n₂).filter (fun t : ℕ × ℤ =>
        |(t.2 : ℝ) / t.1 - (x.2 : ℝ) / x.1| ≤ r)).card : ℝ) ≤
        ((sample ((x.2 : ℝ) / x.1 - r) ((x.2 : ℝ) / x.1 + r + e * r) M a (b : ℤ) n₁ n₂).card :
          ℝ) := by exact_mod_cast hcl
    have h3 := (abs_le.1 hU).2
    have hk : (2 + e) * (1 + T) ≤ 2 * (1 + e') := by
      have := mul_le_mul_of_nonneg_right he1 hT0
      linarith
    have := mul_le_mul_of_nonneg_left hk hcAr
    linarith
  · intro hα hβ
    apply hlow
    have h1 : ((sample ((x.2 : ℝ) / x.1 - r) ((x.2 : ℝ) / x.1 + r) M a (b : ℤ) n₁ n₂).card :
        ℝ) ≤ (((sample α β M a (b : ℤ) n₁ n₂).filter (fun t : ℕ × ℤ =>
        |(t.2 : ℝ) / t.1 - (x.2 : ℝ) / x.1| ≤ r)).card : ℝ) := by
      exact_mod_cast closed_count_ge hα hβ
    have h3 := (abs_le.1 hL).1
    have := mul_le_mul_of_nonneg_left hTe hcAr
    linarith

end ConicFarey
