/-
Glue, part 2b (iii-b): the first block of Step 2, and the size of the sample space.

`firstBlock H u v` is the set of pairs `(Q,P)` with `H ≤ Q < 2H` and `u ≤ P/Q ≤ v` (for Step 2 take
`[u,v]` = the interval `J` enlarged by `1`). `mem_firstBlock` describes it, and `card_firstBlock_le`
gives `#firstBlock ≤ (2(v - u) + 1) H²` for `H ≥ 1`: the bound `C₁H₁²` of (eq:apriori).

The sample space of the lemma is `sample α β M a b n₁ n₂`: primitive `(q,p)` of class `(a,b)` mod `M` with
`α ≤ p/q < β` and `n₁ < q ≤ n₂`. `sample_card_tendsto`: if `n₁/R → b₁`, `n₂/R → b₂`, then
`#sample/R² → K (b₂² - b₁²)` with `K = (β - α)/2 · (6/π²)/#classes`; in particular `#Ω ≥ c₀R²` for large
`R` (`sample_card_eventually_ge`).
-/
import ConicFarey.ChainOf
import ConicFarey.ClassDensity

open Finset Filter Topology

namespace ConicFarey

/-- Pairs `(Q,P)`, `H ≤ Q < 2H`, `uQ ≤ P ≤ vQ`. -/
noncomputable def firstBlock (H : ℤ) (u v : ℝ) : Finset (ℤ × ℤ) :=
  (Ico H (2 * H)).biUnion (fun Q => (Icc ⌈u * Q⌉ ⌊v * Q⌋).image (fun P => (Q, P)))

lemma mem_firstBlock {H : ℤ} {u v : ℝ} {x : ℤ × ℤ} (hH : 0 < H) :
    x ∈ firstBlock H u v ↔ (H ≤ x.1 ∧ x.1 < 2 * H) ∧ u ≤ (x.2 : ℝ) / x.1 ∧ (x.2 : ℝ) / x.1 ≤ v := by
  obtain ⟨Q, P⟩ := x
  simp only [firstBlock, mem_biUnion, mem_Ico, mem_image, mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨Q', hQ', P', ⟨h1, h2⟩, rfl, rfl⟩
    have hQ0 : (0 : ℝ) < Q' := by exact_mod_cast lt_of_lt_of_le hH hQ'.1
    refine ⟨hQ', ?_, ?_⟩
    · rw [le_div_iff₀ hQ0]; exact (Int.ceil_le.1 h1)
    · rw [div_le_iff₀ hQ0]; exact (Int.le_floor.1 h2)
  · rintro ⟨hQ, h1, h2⟩
    have hQ0 : (0 : ℝ) < Q := by exact_mod_cast lt_of_lt_of_le hH hQ.1
    refine ⟨Q, hQ, P, ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩, rfl, rfl⟩
    · rwa [le_div_iff₀ hQ0] at h1
    · rwa [div_le_iff₀ hQ0] at h2

/-- **First block**: at most `(2(v - u) + 1) H²` pairs. -/
theorem card_firstBlock_le {H : ℤ} {u v : ℝ} (hH : 1 ≤ H) (huv : u ≤ v) :
    ((firstBlock H u v).card : ℝ) ≤ (2 * (v - u) + 1) * (H : ℝ) ^ 2 := by
  have hHR : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hrow : ∀ Q ∈ Ico H (2 * H),
      (((Icc ⌈u * Q⌉ ⌊v * Q⌋).image (fun P => (Q, P))).card : ℝ) ≤ (v - u) * (2 * H) + 1 := by
    intro Q hQ
    obtain ⟨hQ1, hQ2⟩ := mem_Ico.1 hQ
    have hQR : (Q : ℝ) < 2 * H := by exact_mod_cast hQ2
    have hQ0 : (0 : ℝ) ≤ Q := by have : (H : ℝ) ≤ Q := by exact_mod_cast hQ1
                                 linarith
    calc (((Icc ⌈u * Q⌉ ⌊v * Q⌋).image (fun P => (Q, P))).card : ℝ)
        ≤ (Icc ⌈u * Q⌉ ⌊v * Q⌋).card := by exact_mod_cast card_image_le
      _ ≤ (v - u) * (2 * H) + 1 := by
        rw [Int.card_Icc]
        have h1 := Int.floor_le (v * Q)
        have h2 := Int.le_ceil (u * Q)
        have hvu : (v - u) * Q ≤ (v - u) * (2 * H) :=
          mul_le_mul_of_nonneg_left hQR.le (by linarith)
        rcases le_total (⌊v * Q⌋ + 1 - ⌈u * Q⌉) 0 with h | h
        · rw [Int.toNat_of_nonpos h]; push_cast
          have : (0 : ℝ) ≤ (v - u) * (2 * H) := by
            have : (0 : ℝ) ≤ 2 * H := by linarith
            positivity
          linarith
        · have : ((⌊v * Q⌋ + 1 - ⌈u * Q⌉).toNat : ℝ) = ((⌊v * Q⌋ + 1 - ⌈u * Q⌉ : ℤ) : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg h
          rw [this]; push_cast
          nlinarith
  calc ((firstBlock H u v).card : ℝ)
      ≤ ∑ Q ∈ Ico H (2 * H), (((Icc ⌈u * Q⌉ ⌊v * Q⌋).image (fun P => (Q, P))).card : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ _Q ∈ Ico H (2 * H), ((v - u) * (2 * H) + 1) := sum_le_sum hrow
    _ = H * ((v - u) * (2 * H) + 1) := by
        rw [sum_const, Int.card_Ico, nsmul_eq_mul]
        have : ((2 * H - H).toNat : ℝ) = H := by
          rw [show 2 * H - H = H by ring]; exact_mod_cast Int.toNat_of_nonneg (by linarith)
        rw [this]
    _ ≤ (2 * (v - u) + 1) * (H : ℝ) ^ 2 := by nlinarith

lemma primClassSector_mono {α β : ℝ} {M a : ℕ} {b : ℤ} {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    primClassSector α β n₁ M a b ⊆ primClassSector α β n₂ M a b := by
  intro x hx
  simp only [primClassSector, classSector, mem_filter, mem_sector] at hx ⊢
  exact ⟨⟨⟨hx.1.1.1, hx.1.1.2.1.trans h, hx.1.1.2.2⟩, hx.1.2⟩, hx.2⟩

/-- The sample space: primitive `(q,p)` of class `(a,b)`, `α ≤ p/q < β`, `n₁ < q ≤ n₂`. -/
noncomputable def sample (α β : ℝ) (M a : ℕ) (b : ℤ) (n₁ n₂ : ℕ) : Finset (ℕ × ℤ) :=
  primClassSector α β n₂ M a b \ primClassSector α β n₁ M a b

lemma card_sample {α β : ℝ} {M a : ℕ} {b : ℤ} {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    ((sample α β M a b n₁ n₂).card : ℝ) =
      (primClassSector α β n₂ M a b).card - (primClassSector α β n₁ M a b).card := by
  rw [sample, card_sdiff_of_subset (primClassSector_mono h)]
  rw [Nat.cast_sub (card_le_card (primClassSector_mono h))]

/-- **Size of the sample space**: `#Ω / R² → K (b₂² - b₁²)`. -/
theorem sample_card_tendsto {α β : ℝ} (hαβ : α ≤ β) {M a : ℕ} {b : ℤ} (hM : 0 < M)
    (hab : Nat.Coprime (Nat.gcd a b.natAbs) M) (R : ℕ → ℝ) (n₁ n₂ : ℕ → ℕ) {b₁ b₂ : ℝ}
    (h12 : ∀ r, n₁ r ≤ n₂ r) (hn₁ : Tendsto n₁ atTop atTop) (hn₂ : Tendsto n₂ atTop atTop)
    (hR : ∀ᶠ r in atTop, R r ≠ 0)
    (h₁ : Tendsto (fun r => (n₁ r : ℝ) / R r) atTop (𝓝 b₁))
    (h₂ : Tendsto (fun r => (n₂ r : ℝ) / R r) atTop (𝓝 b₂)) :
    Tendsto (fun r => ((sample α β M a b (n₁ r) (n₂ r)).card : ℝ) / R r ^ 2) atTop
      (𝓝 ((β - α) / 2 * (6 / Real.pi ^ 2) / (primClasses M).card * (b₂ ^ 2 - b₁ ^ 2))) := by
  set K := (β - α) / 2 * (6 / Real.pi ^ 2) / (primClasses M).card
  have hK := tendsto_primClassSector_six hαβ hM hab (a := a) (b := b)
  have t₁ := ((hK.comp hn₁).mul (h₁.pow 2))
  have t₂ := ((hK.comp hn₂).mul (h₂.pow 2))
  have := t₂.sub t₁
  rw [show K * b₂ ^ 2 - K * b₁ ^ 2 = K * (b₂ ^ 2 - b₁ ^ 2) by ring] at this
  refine this.congr' ?_
  have e₁ : ∀ᶠ r in atTop, n₁ r ≠ 0 := hn₁.eventually_ne_atTop 0
  have e₂ : ∀ᶠ r in atTop, n₂ r ≠ 0 := hn₂.eventually_ne_atTop 0
  filter_upwards [hR, e₁, e₂] with r hr hr₁ hr₂
  have : ((n₁ r : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hr₁
  have : ((n₂ r : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hr₂
  simp only [Function.comp, card_sample (h12 r)]
  field_simp

/-- **`#Ω ≥ c₀ R²`** for large `R`, with any `c₀` below the limit. -/
theorem sample_card_eventually_ge {α β : ℝ} (hαβ : α ≤ β) {M a : ℕ} {b : ℤ} (hM : 0 < M)
    (hab : Nat.Coprime (Nat.gcd a b.natAbs) M) (R : ℕ → ℝ) (n₁ n₂ : ℕ → ℕ) {b₁ b₂ c₀ : ℝ}
    (h12 : ∀ r, n₁ r ≤ n₂ r) (hn₁ : Tendsto n₁ atTop atTop) (hn₂ : Tendsto n₂ atTop atTop)
    (hRpos : ∀ᶠ r in atTop, 0 < R r)
    (h₁ : Tendsto (fun r => (n₁ r : ℝ) / R r) atTop (𝓝 b₁))
    (h₂ : Tendsto (fun r => (n₂ r : ℝ) / R r) atTop (𝓝 b₂))
    (hc₀ : c₀ < (β - α) / 2 * (6 / Real.pi ^ 2) / (primClasses M).card * (b₂ ^ 2 - b₁ ^ 2)) :
    ∀ᶠ r in atTop, c₀ * R r ^ 2 ≤ (sample α β M a b (n₁ r) (n₂ r)).card := by
  have h := sample_card_tendsto hαβ hM hab R n₁ n₂ h12 hn₁ hn₂ (hRpos.mono fun r h => h.ne') h₁ h₂
  filter_upwards [h.eventually (eventually_ge_nhds hc₀), hRpos] with r hr hR
  rwa [le_div_iff₀ (by positivity)] at hr

end ConicFarey
