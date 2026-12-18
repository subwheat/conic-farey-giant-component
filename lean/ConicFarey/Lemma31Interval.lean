import ConicFarey.Lemma31Nonneg

/-!
# Brick P5: Lemma 3.1 for any bounded interval `J`

The paper takes `θ` in "a bounded interval `J` of positive length": open, closed or half-open.
`lemma_3_1_paper_nonneg` takes `J = [α, β)`.  Any `J` with `(α, β) ⊆ J ⊆ [α, β]` gives
EVENTUALLY THE SAME targets (`targetsJ_eventually_eq`): a primitive `(q, p)` with `p/q = x` is
unique, so for `bR` larger than its denominator no target has slope `α` or `β`
(`eventually_no_slope`).
-/

open Finset Filter Topology

namespace ConicFarey

/-- For a fixed `x`, eventually no primitive `(q, p)` with `q ≥ bR` has `p/q = x`. -/
lemma eventually_no_slope (x : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ R in atTop, ∀ t : ℕ × ℤ, b * R ≤ t.1 → Nat.gcd t.2.natAbs t.1 = 1 →
      (t.2 : ℝ) / t.1 ≠ x := by
  by_cases h : ∃ t₀ : ℕ × ℤ, 0 < t₀.1 ∧ (t₀.2 : ℝ) / t₀.1 = x
  · obtain ⟨t₀, h0, hx⟩ := h
    filter_upwards [eventually_gt_atTop ((t₀.1 : ℝ) / b)] with R hR t ht hg heq
    have hR' : (t₀.1 : ℝ) < b * R := by rw [div_lt_iff₀ hb] at hR; linarith
    have hq : (t₀.1 : ℝ) < t.1 := lt_of_lt_of_le hR' ht
    have h0' : (0 : ℝ) < t₀.1 := by exact_mod_cast h0
    have hq0 : (0 : ℝ) < t.1 := lt_trans h0' hq
    rw [← hx, div_eq_div_iff hq0.ne' h0'.ne'] at heq
    have eZ : t.2 * (t₀.1 : ℤ) = t₀.2 * (t.1 : ℤ) := by exact_mod_cast heq
    have eN : t.2.natAbs * t₀.1 = t₀.2.natAbs * t.1 := by
      have := congrArg Int.natAbs eZ
      simpa [Int.natAbs_mul] using this
    have hd : t.1 ∣ t.2.natAbs * t₀.1 := ⟨t₀.2.natAbs, by rw [eN, mul_comm]⟩
    have hc : Nat.Coprime t.1 t.2.natAbs := Nat.Coprime.symm hg
    have hdv : t.1 ∣ t₀.1 := hc.dvd_of_dvd_mul_left hd
    have hle : (t.1 : ℝ) ≤ t₀.1 := by exact_mod_cast Nat.le_of_dvd h0 hdv
    linarith
  · filter_upwards [eventually_gt_atTop 0] with R hR t ht hg heq
    have : (0 : ℝ) < t.1 := lt_of_lt_of_le (mul_pos hb hR) ht
    exact h ⟨t, by exact_mod_cast this, heq⟩

/-- The targets of the paper for an interval `J ⊆ [α, β]`: the primitive `(q, p)` of the class
`(a₀, b₀)` mod `M` with `bR ≤ q < b'R` and `p/q ∈ J` (`mem_targetsJ`). -/
noncomputable def targetsJ (J : Set ℝ) (α β : ℝ) (M a₀ : ℕ) (b₀ : ℤ) (b b' R : ℝ) :
    Finset (ℕ × ℤ) := by
  classical
  exact (paperTargets (α - 1) (β + 1) M a₀ b₀ b b' R).filter
    (fun t => (t.2 : ℝ) / t.1 ∈ J)

lemma mem_targetsJ {J : Set ℝ} {α β : ℝ} (hJ : J ⊆ Set.Icc α β) {M a₀ : ℕ} {b₀ : ℤ}
    {b b' R : ℝ} (hbR : 0 < b * R) (hb'R : 0 < b' * R) {t : ℕ × ℤ} :
    t ∈ targetsJ J α β M a₀ b₀ b b' R ↔
      (b * R ≤ t.1 ∧ (t.1 : ℝ) < b' * R ∧ (t.2 : ℝ) / t.1 ∈ J) ∧
        (t.1 ≡ a₀ [MOD M] ∧ t.2 ≡ b₀ [ZMOD M]) ∧ Nat.gcd t.2.natAbs t.1 = 1 := by
  classical
  simp only [targetsJ, mem_filter, mem_paperTargets hbR hb'R]
  constructor
  · rintro ⟨⟨⟨h1, h2, -, -⟩, hc, hg⟩, hJt⟩
    exact ⟨⟨h1, h2, hJt⟩, hc, hg⟩
  · rintro ⟨⟨h1, h2, hJt⟩, hc, hg⟩
    obtain ⟨g1, g2⟩ := hJ hJt
    exact ⟨⟨⟨h1, h2, by linarith, by linarith⟩, hc, hg⟩, hJt⟩

/-- Eventually, the targets of `J` are those of `[α, β)`. -/
lemma targetsJ_eventually_eq {J : Set ℝ} {α β : ℝ} (hJ1 : Set.Ioo α β ⊆ J)
    (hJ2 : J ⊆ Set.Icc α β) (M a₀ : ℕ) (b₀ : ℤ) {b b' : ℝ} (hb : 0 < b) (hbb : b < b') :
    ∀ᶠ R in atTop, targetsJ J α β M a₀ b₀ b b' R = paperTargets α β M a₀ b₀ b b' R := by
  filter_upwards [eventually_no_slope α hb, eventually_no_slope β hb, eventually_gt_atTop 0]
    with R hα hβ hR
  have hbR : 0 < b * R := mul_pos hb hR
  have hb'R : 0 < b' * R := mul_pos (by linarith) hR
  ext t
  rw [mem_targetsJ hJ2 hbR hb'R, mem_paperTargets hbR hb'R]
  constructor
  · rintro ⟨⟨h1, h2, hJt⟩, hc, hg⟩
    obtain ⟨g1, g2⟩ := hJ2 hJt
    exact ⟨⟨h1, h2, g1, lt_of_le_of_ne g2 (hβ t h1 hg)⟩, hc, hg⟩
  · rintro ⟨⟨h1, h2, g1, g2⟩, hc, hg⟩
    exact ⟨⟨h1, h2, hJ1 ⟨lt_of_le_of_ne g1 (hα t h1 hg).symm, g2⟩⟩, hc, hg⟩

/-- **Lemma 3.1 of the paper (weighted Poisson law), as stated.**  Let `J` be a bounded
interval of positive length (`(α, β) ⊆ J ⊆ [α, β]`, `α < β`: open, closed or half-open),
`w ≥ 0` on the primitive classes mod `M`, `a > 0`, `0 < b < b'`, `κ₀ = (a₀, b₀)` a primitive
class.  As `R → ∞`, with `L = 2 log R`, for `(q, p)` uniform among the primitive vectors of
class `κ₀` with `bR ≤ q < b'R` and `θ = p/q ∈ J` (`targetsJ`, `mem_targetsJ`), and `Z` the
number of contacts of `θ` (`Zpaper`): `E C(Z, k) → (aW_*)^k/k!` and
`P(Z = j) → e^{-aW_*}(aW_*)^j/j!`. -/
theorem weighted_poisson_law {α β : ℝ} (hαβ : α < β) (J : Set ℝ) (hJ1 : Set.Ioo α β ⊆ J)
    (hJ2 : J ⊆ Set.Icc α β) {M : ℕ} (hM : 0 < M) {a₀ b₀ : ℕ} (hab : (a₀, b₀) ∈ primClasses M)
    (w : ℕ × ℕ → ℝ) (hw : ∀ κ ∈ primClasses M, 0 ≤ w κ) {a b b' : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hbb : b < b') :
    (∀ k : ℕ, Tendsto (fun R => (∑ t ∈ targetsJ J α β M a₀ b₀ b b' R,
        (((Zpaper M w a R t).choose k : ℕ) : ℝ)) / (targetsJ J α β M a₀ b₀ b b' R).card)
      atTop (𝓝 ((a * WStar M w) ^ k / (k.factorial : ℝ)))) ∧
    (∀ j : ℕ, Tendsto (fun R => (((targetsJ J α β M a₀ b₀ b b' R).filter
        (fun t => Zpaper M w a R t = j)).card : ℝ) / (targetsJ J α β M a₀ b₀ b b' R).card)
      atTop (𝓝 (Real.exp (-(a * WStar M w)) * (a * WStar M w) ^ j / (j.factorial : ℝ)))) := by
  obtain ⟨h1, h2⟩ := lemma_3_1_paper_nonneg hαβ hM hab w hw ha hb hbb
  have heq := targetsJ_eventually_eq hJ1 hJ2 M a₀ (b₀ : ℤ) hb hbb
  refine ⟨fun k => (h2 k).congr' ?_, fun j => (h1 j).congr' ?_⟩
  · filter_upwards [heq] with R hR
    rw [hR]
  · filter_upwards [heq] with R hR
    rw [hR]


/-- Only the values of `w` on the primitive classes enter `Z`. -/
lemma Zpaper_restrict {M : ℕ} (hM : 0 < M) (w : ℕ × ℕ → ℝ) (a R : ℝ) (t : ℕ × ℤ) :
    Zpaper M (fun κ => if κ ∈ primClasses M then w κ else 0) a R t = Zpaper M w a R t := by
  unfold Zpaper
  rw [contactSet_congr_w]
  intro Q P hcop
  have hg : Int.gcd ((Q : ℤ), P).1 ((Q : ℤ), P).2 = 1 := by
    simp only [Int.gcd_eq_natAbs, Int.natAbs_natCast]
    exact Nat.Coprime.symm hcop
  simp only [wPair, resN_mem_primClasses hM hg, ite_true]

/-- **`Z` is non-decreasing in `a`** (the last sentence of Lemma 3.1), for the paper's `Z`
and weights, once `L = 2 log R ≥ a'W + 1`. -/
theorem Zpaper_mono_a {M : ℕ} (hM : 0 < M) (w : ℕ × ℕ → ℝ) (hw : ∀ κ ∈ primClasses M, 0 ≤ w κ)
    {a a' : ℝ} (ha : 0 ≤ a) (haa : a ≤ a') :
    ∀ᶠ R in atTop, ∀ t : ℕ × ℤ, 0 < t.1 → Zpaper M w a R t ≤ Zpaper M w a' R t := by
  set W := ∑ κ ∈ primClasses M, w κ with hW
  have hW0 : 0 ≤ W := sum_nonneg (fun i hi => hw i hi)
  filter_upwards [tendsto_LOf.eventually_ge_atTop (a' * W + 1)] with R hL t ht
  have ha' : 0 ≤ a' := ha.trans haa
  have hL0 : 0 < LOf R := lt_of_lt_of_le (by positivity) hL
  rw [← Zpaper_restrict hM w a R t, ← Zpaper_restrict hM w a' R t]
  unfold Zpaper
  have hbd : ∀ Q P, 0 ≤ wPair M (fun κ => if κ ∈ primClasses M then w κ else 0) Q P ∧
      wPair M (fun κ => if κ ∈ primClasses M then w κ else 0) Q P ≤ W := by
    intro Q P
    simp only [wPair]
    split_ifs with hκ
    · exact ⟨hw _ hκ, single_le_sum (fun i hi => hw i hi) hκ⟩
    · exact ⟨le_rfl, hW0⟩
  refine ncard_contactSet_mono (div_nonneg ha hL0.le)
    (div_le_div_of_nonneg_right haa hL0.le) hbd ?_ ht
  rw [div_mul_eq_mul_div, div_le_one hL0]
  linarith

end ConicFarey
