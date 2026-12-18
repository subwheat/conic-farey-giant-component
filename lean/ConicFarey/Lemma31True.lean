import ConicFarey.ParamLimits

/-!
# Brick 4d-iv-b: Lemma 3.1 for the true `θ`

The targets are the primitive `t = (q, p)` of one class mod `M` with `n₁ < q ≤ 2n₁`
(`n₁ = 2^N n⁶`) and slope `p/q ∈ [α, β)` (`targetsOf`).  A block `b < N = ⌊λn²⌋₊` is occupied
when `p/q` has a contact `|p/q - y.2/y.1| ≤ (a/n²) w(class of y)/y.1²` with a primitive `y`,
`2^b ≤ y.1 < 2^{b+1}`, of slope in `[α - (β - α), β + (β - α)]` (`blocksOf`).

`lemma_3_1_true`: the number `Z` of occupied blocks is asymptotically Poisson with mean
`λ · 2am`, `m = (6/π²)(Σ_κ w(κ)/#classes) log 2` (`massOf`):
`#{t : Z(t) = j}/#targets → e^{-2λam}(2λam)^j/j!`.

The proof feeds `lemma_3_1` (in the form `lemma_3_1_ev`, targets nonempty from some `n₀` on)
with `apriori_sample` (Step 2) and `true_sandwich` (Steps 3–5), with the parameters of
`ParamLimits.lean` and `ε = max(level, root, base errors) → 0`.
-/

open Finset Filter Topology

namespace ConicFarey

/-- `lemma_3_1` when the targets are nonempty only from `n₀` on. -/
theorem lemma_3_1_ev {β : Type*} (S : ℕ → Finset β) (θ : ℕ → β → ℝ)
    (img : ℕ → β → Finset ℕ) (N g : ℕ → ℕ) (L : ℕ → ℝ) (δ : ℕ → ℕ → ℝ) {lam c : ℝ}
    (C : ℕ → ℝ) (n₀ : ℕ) (hne : ∀ n ≥ n₀, (S n).Nonempty) (hlam : 0 ≤ lam) (hc : 0 ≤ c)
    (hC : ∀ k, 0 ≤ C k)
    (hL : Tendsto L atTop atTop) (hN : Tendsto (fun n => (N n : ℝ) / L n) atTop (𝓝 lam))
    (hg : Tendsto (fun n => (g n : ℝ) / L n) atTop (𝓝 0))
    (hδ : ∀ k, Tendsto (δ k) atTop (𝓝 0))
    (hδ01 : ∀ k, ∀ n ≥ n₀, 0 ≤ δ k n ∧ δ k n ≤ 1)
    (hU : ∀ n ≥ n₀, ∀ t ∈ S n, img n t ⊆ range (N n))
    (hapriori : ∀ k ≥ 1, ∀ n ≥ n₀, ∀ B ∈ (range (N n)).powersetCard k,
      (((S n).filter (fun t => B ⊆ img n t)).card : ℝ) / (S n).card ≤ C k / L n ^ k)
    (hwin : ∀ k ≥ 1, ∀ n ≥ n₀, ∀ B ∈ (range (N n)).powersetCard k, IsSpread (N n) (g n) B →
      SandwichData (ℤ × ℤ) (S n) (fun t => B ⊆ img n t) (θ n) k (δ k n) ((c / L n) ^ k))
    (j : ℕ) :
    Tendsto (fun n => (((S n).filter (fun t => (img n t).card = j)).card : ℝ) / (S n).card)
      atTop (𝓝 (Real.exp (-(lam * c)) * (lam * c) ^ j / (j.factorial : ℝ))) := by
  rw [← tendsto_add_atTop_iff_nat n₀]
  have hsh : Tendsto (fun n => n + n₀) atTop atTop := tendsto_add_atTop_nat n₀
  refine @poisson_law_of_sandwich β (fun n => S (n + n₀))
    (fun n => (hne (n + n₀) (by omega)).to_subtype) (fun n => img (n + n₀))
    (fun n => N (n + n₀)) (fun n => g (n + n₀)) (fun n => L (n + n₀))
    (fun k n => δ k (n + n₀)) lam c C hlam hc hC (hL.comp hsh) (hN.comp hsh) (hg.comp hsh)
    (fun k => (hδ k).comp hsh) (fun n => hU (n + n₀) (by omega))
    (fun k hk n => hapriori k hk (n + n₀) (by omega)) ?_ j
  intro k hk n B hB hsp
  have hS : 0 < (S (n + n₀)).card := Finset.card_pos.2 (hne (n + n₀) (by omega))
  obtain ⟨h0, h1⟩ := hδ01 k (n + n₀) (by omega)
  exact (hwin k hk (n + n₀) (by omega) B hB hsp).rel h0 h1 hS

/-- The mass `m = (6/π²)(Σ_κ w(κ)/#classes) log 2` of one block. -/
noncomputable def massOf (M : ℕ) (w : ℕ × ℕ → ℝ) : ℝ :=
  6 / Real.pi ^ 2 * (∑ κ ∈ primClasses M, w κ) / (primClasses M).card * Real.log 2

/-- The targets at the scale `n`. -/
noncomputable def targetsOf (α β : ℝ) (M a₀ : ℕ) (b₀ : ℤ) (lam : ℝ) (n : ℕ) :
    Finset (ℕ × ℤ) :=
  sample α β M a₀ b₀ (n₁Of (NOf lam n) n) (2 * n₁Of (NOf lam n) n)

/-- The occupied blocks of the target `t` at the scale `n`. -/
noncomputable def blocksOf (α β : ℝ) (M : ℕ) (w : ℕ × ℕ → ℝ) (a lam : ℝ) (n : ℕ)
    (t : ℕ × ℤ) : Finset ℕ :=
  (range (NOf lam n)).filter (fun b => ∃ y ∈ candBlock ((2 : ℤ) ^ b) (α - (β - α))
    (β + (β - α)), |(t.2 : ℝ) / t.1 - sTrue ((α + β) / 2) y| ≤
      radTrue M w (a / (n : ℝ) ^ 2) ((β - α) / 2) y)

/-- The `η` of the scale `n`. -/
noncomputable def etaOf (w₀ w₁ a r₀ : ℝ) (n : ℕ) : ℝ :=
  (4 * (w₁ / w₀) + a * w₁ / r₀) / (2 : ℝ) ^ gOf n

/-- The base error `e'` of the scale `n`. -/
noncomputable def ebOf (M : ℕ) (w₀ w₁ a lam D : ℝ) (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1) + 2 * |targetErr M 1 (2 * (a / (n : ℝ) ^ 2 * w₀))
      (3 * (a / (n : ℝ) ^ 2 * w₁)) (((n₁Of (NOf lam n) n : ℕ) : ℝ) / (2 : ℝ) ^ NOf lam n)
      ((2 * n₁Of (NOf lam n) n : ℕ) : ℝ)| +
    |rootTargetErr M 1 D ((n₁Of (NOf lam n) n : ℕ) : ℝ) ((2 * n₁Of (NOf lam n) n : ℕ) : ℝ)|

/-- The total error `ε` of the scale `n`. -/
noncomputable def epsOf (M : ℕ) (w₀ w₁ a lam r₀ D : ℝ) (n : ℕ) : ℝ :=
  max ((1 + etaOf w₀ w₁ a r₀ n) ^ 2 *
      (1 + levelErr M (a / (n : ℝ) ^ 2) w₀ w₁ (etaOf w₀ w₁ a r₀ n) n) - 1)
    (max ((1 + etaOf w₀ w₁ a r₀ n) ^ 2 * (1 + eROf M r₀ n) - 1)
      (2 * ebOf M w₀ w₁ a lam D n / (1 - ebOf M w₀ w₁ a lam D n)))

/-- **Lemma 3.1 (weighted Poisson law) for the true `θ`.** -/
theorem lemma_3_1_true {α β : ℝ} (hαβ : α < β) {M : ℕ} (hM : 0 < M) {a₀ b₀ : ℕ}
    (hab : (a₀, b₀) ∈ primClasses M) (w : ℕ × ℕ → ℝ) {w₀ w₁ : ℝ} (hw₀ : 0 < w₀)
    (hw : ∀ κ, w₀ ≤ w κ ∧ w κ ≤ w₁) {a lam : ℝ} (ha : 0 < a) (hlam : 0 ≤ lam) (j : ℕ) :
    Tendsto (fun n => (((targetsOf α β M a₀ b₀ lam n).filter
        (fun t => (blocksOf α β M w a lam n t).card = j)).card : ℝ) /
          (targetsOf α β M a₀ b₀ lam n).card)
      atTop (𝓝 (Real.exp (-(lam * (2 * a * massOf M w))) * (lam * (2 * a * massOf M w)) ^ j /
        (j.factorial : ℝ))) := by
  -- constants
  set r₀ : ℝ := (β - α) / 2 with hr₀
  have hβα : 0 < β - α := by linarith
  have hr0 : 0 < r₀ := by rw [hr₀]; linarith
  have hw₁ : 0 < w₁ := hw₀.trans_le ((hw (0, 0)).1.trans (hw (0, 0)).2)
  have hcard : (0 : ℝ) < (primClasses M).card := by exact_mod_cast card_primClasses_pos hM
  set c' : ℝ := 6 / Real.pi ^ 2 / (2 * ((primClasses M).card : ℝ)) with hc'
  have hc'0 : 0 < c' := by have := Real.pi_pos; positivity
  set c₀ : ℝ := c' * (β - α) / 6 with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  have hm0 : 0 ≤ massOf M w := by
    have : 0 ≤ ∑ κ ∈ primClasses M, w κ := sum_nonneg fun κ _ => hw₀.le.trans (hw κ).1
    rw [massOf]; positivity
  set η := etaOf w₀ w₁ a r₀ with hηdef
  set eb := ebOf M w₀ w₁ a lam (β - α) with hebdef
  set ε := epsOf M w₀ w₁ a lam r₀ (β - α) with hεdef
  -- limits
  have hη : Tendsto η atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_two_pow_gOf
  have heb : Tendsto eb atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := (tendsto_targetErr hM (w₁ := w₁) ha hw₀ hlam).abs
    have h3 := (tendsto_rootTargetErr M (β - α) hlam).abs
    have := (h1.add (h2.const_mul 2)).add h3
    simp only [abs_zero, mul_zero, add_zero] at this
    exact this
  have hε : Tendsto ε atTop (𝓝 0) :=
    tendsto_max_err (tendsto_level_err hη (tendsto_levelErr hM (w₁ := w₁) ha hw₀ hη))
      (tendsto_max_err (tendsto_level_err hη (tendsto_eROf M r₀)) (tendsto_ratio_err heb))
  have haw : Tendsto (fun n : ℕ => a / (n : ℝ) ^ 2 * w₁) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := a)).div_atTop
      ((tendsto_pow_atTop (two_ne_zero)).comp tendsto_natCast_atTop_atTop)
    simpa using this.mul_const w₁
  have hrt := tendsto_rootTargetErr M (β - α) hlam
  -- from some `n₀` on
  have hgood : ∀ᶠ n in atTop, 2 ≤ n ∧ η n ≤ 1 / 2 ∧ a / (n : ℝ) ^ 2 * w₁ ≤ 1 / 32 ∧
      rootTargetErr M 1 (β - α) ((n₁Of (NOf lam n) n : ℕ) : ℝ)
        ((2 * n₁Of (NOf lam n) n : ℕ) : ℝ) ≤ 1 / 2 ∧ eb n < 1 ∧ ε n ≤ 1 := by
    filter_upwards [eventually_ge_atTop 2,
      hη.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
      haw.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 / 32 by norm_num)),
      hrt.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
      heb.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
      hε.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
      with n h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hgood
  -- enough targets
  have hn₁pos : ∀ n ≥ n₀, 1 ≤ n₁Of (NOf lam n) n := by
    intro n hn
    have h2 := (hn₀ n hn).1
    unfold n₁Of
    exact Nat.mul_pos (by positivity) (pow_pos (by omega) 6)
  have hS_ge : ∀ n ≥ n₀, c₀ * (((2 * n₁Of (NOf lam n) n : ℕ) : ℝ) + 1) ^ 2 ≤
      (targetsOf α β M a₀ b₀ lam n).card := by
    intro n hn
    exact sample_card_ge hαβ hM hab (hn₁pos n hn) (hn₀ n hn).2.2.2.1
  have hS_pos : ∀ n ≥ n₀, (0 : ℝ) < (targetsOf α β M a₀ b₀ lam n).card := by
    intro n hn
    exact lt_of_lt_of_le (mul_pos hc₀0 (by positivity)) (hS_ge n hn)
  have hεn : ∀ n, ε n = max ((1 + η n) ^ 2 *
      (1 + levelErr M (a / (n : ℝ) ^ 2) w₀ w₁ (η n) n) - 1)
      (max ((1 + η n) ^ 2 * (1 + eROf M r₀ n) - 1) (2 * eb n / (1 - eb n))) := fun n => rfl
  have heb0 : ∀ n, 0 ≤ eb n := by
    intro n
    simp only [hebdef, ebOf]
    positivity
  refine lemma_3_1_ev (fun n => targetsOf α β M a₀ b₀ lam n) (fun _ t => (t.2 : ℝ) / t.1)
    (fun n t => blocksOf α β M w a lam n t) (NOf lam) gOf (fun n => (n : ℝ) ^ 2)
    (fun _ n => ε n) (c := 2 * a * massOf M w)
    (fun k => (2 * (β - α + 2) + 1) / c₀ * (48 * (a * w₁)) ^ k) n₀
    (fun n hn => Finset.card_pos.1 (by exact_mod_cast hS_pos n hn)) hlam (by positivity)
    (fun k => mul_nonneg (div_nonneg (by linarith) hc₀0.le) (pow_nonneg (by positivity) k))
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop) (tendsto_NOf_div hlam)
    tendsto_gOf_div (fun _ => hε) ?_ (fun n _ t _ => filter_subset _ _) ?_ ?_ j
  · -- `0 ≤ ε ≤ 1`
    intro k n hn
    obtain ⟨-, -, -, -, heb1, hε1⟩ := hn₀ n hn
    refine ⟨?_, hε1⟩
    rw [hεn]
    exact le_trans (div_nonneg (by have := heb0 n; positivity) (by linarith))
      (le_trans (le_max_right _ _) (le_max_right _ _))
  · -- the a priori bound
    intro k hk n hn B hB
    obtain ⟨h2, -, haw32, -, -, -⟩ := hn₀ n hn
    rw [mem_powersetCard] at hB
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have ha' : 0 < a / (n : ℝ) ^ 2 := by positivity
    have hgap : 2 ^ NOf lam n ≤ n₁Of (NOf lam n) n + 1 := by
      unfold n₁Of
      have : 1 ≤ n ^ 6 := Nat.one_le_pow _ _ (by omega)
      have := Nat.le_mul_of_pos_right (2 ^ NOf lam n) this
      omega
    have h := apriori_sample (α := α) (β := β) (M := M) (a₀ := a₀) (b₀ := (b₀ : ℤ))
      (n₁ := n₁Of (NOf lam n) n) (n₂ := 2 * n₁Of (NOf lam n) n) (by omega) hB.2 hk hB.1
      (u := α - (β - α)) (v := β + (β - α)) (sTrue ((α + β) / 2))
      (radTrue M w (a / (n : ℝ) ^ 2) ((β - α) / 2)) (fun y => w (resN M y))
      (mul_pos ha' hw₁) (by linarith) ha'.le (fun y => (hw _).2)
      (fun b _ y hy => sTrue_of_pos (candBlock_pos (by positivity) hy))
      (fun b _ y hy => radTrue_of_pos (candBlock_pos (by positivity) hy)) hαβ.le hc₀0
      (hS_ge n hn) hgap
    refine h.trans (le_of_eq ?_)
    rw [show 48 * (a / (n : ℝ) ^ 2 * w₁) = 48 * (a * w₁) / (n : ℝ) ^ 2 by ring, div_pow]
    ring
  · -- the sandwich
    intro k hk n hn B hB hsp
    obtain ⟨h2, hη2, haw32, -, heb1, -⟩ := hn₀ n hn
    rw [mem_powersetCard] at hB
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h2
    have ha' : 0 < a / (n : ℝ) ^ 2 := by positivity
    have hP : (1 : ℝ) ≤ 2 ^ gOf n := one_le_pow₀ (by norm_num)
    have hPP : (2 : ℝ) ^ gOf n ≤ ((2 : ℝ) ^ gOf n) ^ 2 := by nlinarith
    have hηpos : 0 < η n := by
      simp only [hηdef, etaOf]
      have := div_pos (mul_pos ha hw₁) hr0
      positivity
    have hηg : 4 * (w₁ / w₀) / ((2 : ℝ) ^ gOf n) ^ 2 ≤ η n := by
      calc 4 * (w₁ / w₀) / ((2 : ℝ) ^ gOf n) ^ 2 ≤ 4 * (w₁ / w₀) / 2 ^ gOf n :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hPP
        _ ≤ η n := by
          simp only [hηdef, etaOf]
          apply div_le_div_of_nonneg_right _ (by positivity)
          have := div_pos (mul_pos ha hw₁) hr0
          linarith
    have hrootη : a / (n : ℝ) ^ 2 * w₁ / ((2 : ℝ) ^ gOf n) ^ 2 ≤ η n * r₀ := by
      have hA : a / (n : ℝ) ^ 2 * w₁ ≤ a * w₁ := by
        have : a / (n : ℝ) ^ 2 ≤ a := div_le_self ha.le (one_le_pow₀ hn1)
        exact mul_le_mul_of_nonneg_right this hw₁.le
      have h1 : a / (n : ℝ) ^ 2 * w₁ / ((2 : ℝ) ^ gOf n) ^ 2 ≤ a * w₁ / 2 ^ gOf n :=
        div_le_div₀ (by positivity) hA (by positivity) hPP
      have e : η n * r₀ = (4 * (w₁ / w₀) * r₀ + a * w₁) / 2 ^ gOf n := by
        simp only [hηdef, etaOf]
        field_simp
      rw [e]
      refine h1.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      have : 0 ≤ 4 * (w₁ / w₀) * r₀ := by positivity
      linarith
    have heR0 : 0 ≤ eROf M r₀ n := by
      rw [eROf]
      have := rootErrConst_nonneg M hr0
      have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      positivity
    have hY : 2 ≤ ((n₁Of (NOf lam n) n : ℕ) : ℝ) / (2 : ℝ) ^ NOf lam n := by
      have e : ((n₁Of (NOf lam n) n : ℕ) : ℝ) / (2 : ℝ) ^ NOf lam n = (n : ℝ) ^ 6 := by
        rw [n₁Of_cast]; field_simp
      rw [e]
      exact hn2.trans (le_self_pow₀ hn1 (by norm_num))
    have hT := le_abs_self (targetErr M 1 (2 * (a / (n : ℝ) ^ 2 * w₀))
      (3 * (a / (n : ℝ) ^ 2 * w₁)) (((n₁Of (NOf lam n) n : ℕ) : ℝ) / (2 : ℝ) ^ NOf lam n)
      ((2 * n₁Of (NOf lam n) n : ℕ) : ℝ))
    have hR := le_abs_self (rootTargetErr M 1 (β - α) ((n₁Of (NOf lam n) n : ℕ) : ℝ)
      ((2 * n₁Of (NOf lam n) n : ℕ) : ℝ))
    have hT0 := abs_nonneg (targetErr M 1 (2 * (a / (n : ℝ) ^ 2 * w₀))
      (3 * (a / (n : ℝ) ^ 2 * w₁)) (((n₁Of (NOf lam n) n : ℕ) : ℝ) / (2 : ℝ) ^ NOf lam n)
      ((2 * n₁Of (NOf lam n) n : ℕ) : ℝ))
    have hR0 := abs_nonneg (rootTargetErr M 1 (β - α) ((n₁Of (NOf lam n) n : ℕ) : ℝ)
      ((2 * n₁Of (NOf lam n) n : ℕ) : ℝ))
    have hζ0 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    have hebn : eb n = 1 / ((n : ℝ) + 1) + 2 * |targetErr M 1 (2 * (a / (n : ℝ) ^ 2 * w₀))
      (3 * (a / (n : ℝ) ^ 2 * w₁)) (((n₁Of (NOf lam n) n : ℕ) : ℝ) / (2 : ℝ) ^ NOf lam n)
      ((2 * n₁Of (NOf lam n) n : ℕ) : ℝ)| +
        |rootTargetErr M 1 (β - α) ((n₁Of (NOf lam n) n : ℕ) : ℝ)
          ((2 * n₁Of (NOf lam n) n : ℕ) : ℝ)| := rfl
    have hTS := true_sandwich hαβ hM hab (n₁ := n₁Of (NOf lam n) n)
      (n₂ := 2 * n₁Of (NOf lam n) n) (lam := 1) one_pos (by push_cast; linarith)
      (by exact_mod_cast hS_pos n hn) w hw₀ hw ha' haw32 hB.2 hk hB.1 hsp hηpos
      (by linarith) hηg hrootη (sc := n) hn1 (J := n) le_rfl (by linarith)
      (gs_le n (by omega)) heR0 (fun b hb => rootErr_tail hM (by omega) hr0 hηpos.le hη2 b hb)
      (ζ := 1 / ((n : ℝ) + 1)) (by positivity) (by rw [div_le_one (by positivity)]; linarith)
      hY (by rw [hebn]; linarith) (by rw [hebn]; linarith) heb1 (ε := ε n)
      (by rw [hεn]; exact le_max_left _ _)
      (by rw [hεn]; exact le_trans (le_max_left _ _) (le_max_right _ _))
      (by rw [hεn]; exact le_trans (le_max_right _ _) (le_max_right _ _))
    have e : 2 * (a / (n : ℝ) ^ 2) * (6 / Real.pi ^ 2 * (∑ κ ∈ primClasses M, w κ) /
        (primClasses M).card * Real.log 2) = 2 * a * massOf M w / (n : ℝ) ^ 2 := by
      rw [massOf]; ring
    rw [e] at hTS
    exact hTS

end ConicFarey
