import ConicFarey.PaperParams

/-!
# Brick P3: Lemma 3.1 in the paper's exact form

The setting of Lemma 3.1 of the paper: `M ≥ 1`, weights `w` on the classes mod `M` with
`0 < w₀ ≤ w ≤ w₁`, `a > 0`, `0 < b < b'`, `J = [α, β)` with `α < β`, a primitive class
`κ₀ = (a₀, b₀)`.  For a real `R`, `L = 2 log R` (`LOf`), the target `(q, p)` is uniform among the
primitive vectors of the class `κ₀` with `bR ≤ q < b'R` and `θ = p/q ∈ J` (`paperTargets`,
`mem_paperTargets`), and `Z = Zpaper` is the number of ALL the contacts of `θ`: primitive
`(Q, P)`, `Q ≥ 1`, `P/Q ≠ θ`, `|θ - P/Q| ≤ a w(class of (Q, P))/(L Q²)`.

**`lemma_3_1_paper`**: as `R → ∞`,
* `P(Z = j) → e^{-aW_*}(aW_*)^j/j!` for every `j`, and
* `E C(Z, k) → (aW_*)^k/k!` for every `k` (the statement of the paper),
with `W_* = (6/π²) Σ_κ w(κ)/#classes` (`WStar`).  `Z` is non-decreasing in `a`
(`ncard_contactSet_mono`, AllContacts.lean).

Proof: along any sequence `R_n → ∞` (`lemma_3_1_paper_seq`), `lemma_3_1_ev` and `moments_ev`
are fed with all `Na = ⌊log₂(n₁ + 1)⌋` blocks, the gap `ga = g + (Na - Nw)` (a spread set of
`range Na` is a spread set of `range Nw`, `spread_restrict`), `apriori_sample` for every set of
blocks and `true_sandwich` with `Nw` window blocks; `card_blocks_eq_ncard` turns the occupied
blocks into all the contacts; `λ = 1/(2 log 2)` and `c = 2a·massOf` give `λc = aW_*`.
-/

open Finset Filter Topology

namespace ConicFarey

/-- The factorial moments under the hypotheses of `lemma_3_1_ev`. -/
theorem moments_ev {β : Type*} (S : ℕ → Finset β) (θ : ℕ → β → ℝ)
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
    (k : ℕ) :
    Tendsto (fun n => (∑ t ∈ S n, (((img n t).card.choose k : ℕ) : ℝ)) / (S n).card)
      atTop (𝓝 ((lam * c) ^ k / (k.factorial : ℝ))) := by
  rw [← tendsto_add_atTop_iff_nat n₀]
  have hsh : Tendsto (fun n => n + n₀) atTop atTop := tendsto_add_atTop_nat n₀
  have : ∀ n, Nonempty {x // x ∈ S (n + n₀)} := fun n => (hne (n + n₀) (by omega)).to_subtype
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have e : ∀ n, (∑ t ∈ S (n + n₀), (((img (n + n₀) t).card.choose 0 : ℕ) : ℝ)) /
        (S (n + n₀)).card = 1 := by
      intro n
      simp only [Nat.choose_zero_right, Nat.cast_one, sum_const, nsmul_eq_mul, mul_one]
      have : (0 : ℝ) < (S (n + n₀)).card := by
        exact_mod_cast Finset.card_pos.2 (hne (n + n₀) (by omega))
      exact div_self this.ne'
    simp only [e, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    exact tendsto_const_nhds
  · have h := binomial_moment_tendsto (Ω := fun n => {x // x ∈ S (n + n₀)})
      (fun n ω => img (n + n₀) ω.1) (fun n => N (n + n₀)) (fun n => g (n + n₀))
      (fun n => L (n + n₀)) (fun n => (1 + δ k (n + n₀)) ^ (k + 1) - 1) hk hlam hc (hC k)
      (hL.comp hsh) (hN.comp hsh) (hg.comp hsh) (tendsto_rel_err ((hδ k).comp hsh) k)
      (fun n ω => hU (n + n₀) (by omega) ω.1 ω.2) ?_ ?_
    · refine h.congr (fun n => ?_)
      refine (avg_coe (fun n => S (n + n₀))
        (fun n t => (((img (n + n₀) t).powersetCard k).card : ℝ)) n).trans ?_
      simp only [card_powersetCard]
    · intro n B hB
      refine (le_of_eq (avg_indicator (fun n => S (n + n₀))
        (fun n t => B ⊆ img (n + n₀) t) n)).trans ?_
      exact hapriori k hk (n + n₀) (by omega) B hB
    · intro n B hB hsp
      rw [avg_indicator (fun n => S (n + n₀)) (fun n t => B ⊆ img (n + n₀) t) n]
      have hS : 0 < (S (n + n₀)).card := Finset.card_pos.2 (hne (n + n₀) (by omega))
      obtain ⟨h0, h1⟩ := hδ01 k (n + n₀) (by omega)
      exact (hwin k hk (n + n₀) (by omega) B hB hsp).rel h0 h1 hS

/-- A spread set of `range N'` with the gap `g + (N' - N)` is a spread set of `range N`. -/
lemma spread_restrict {N N' g : ℕ} {B : Finset ℕ} (hg : 1 ≤ g) (hN : N ≤ N')
    (h : IsSpread N' (g + (N' - N)) B) : B ⊆ range N ∧ IsSpread N g B := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx y hy hxy => ?_⟩
  · have := h1 x hx; rw [mem_range]; omega
  · have := h1 x hx; exact ⟨by omega, by omega⟩
  · have := h2 x hx y hy hxy; omega

/-- `W_* = (6/π²) Σ_κ w(κ)/#classes`. -/
noncomputable def WStar (M : ℕ) (w : ℕ × ℕ → ℝ) : ℝ :=
  6 / Real.pi ^ 2 * (∑ κ ∈ primClasses M, w κ) / (primClasses M).card

/-- The targets of the paper: the primitive `(q, p)` of the class `(a₀, b₀)` mod `M` with
`bR ≤ q < b'R` and `p/q ∈ [α, β)` (`mem_paperTargets`). -/
noncomputable def paperTargets (α β : ℝ) (M a₀ : ℕ) (b₀ : ℤ) (b b' R : ℝ) : Finset (ℕ × ℤ) :=
  sample α β M a₀ b₀ (lowOf b R) (lowOf b' R)

lemma mem_paperTargets {α β : ℝ} {M a₀ : ℕ} {b₀ : ℤ} {b b' R : ℝ} (hbR : 0 < b * R)
    (hb'R : 0 < b' * R) {t : ℕ × ℤ} :
    t ∈ paperTargets α β M a₀ b₀ b b' R ↔
      (b * R ≤ t.1 ∧ (t.1 : ℝ) < b' * R ∧ α ≤ (t.2 : ℝ) / t.1 ∧ (t.2 : ℝ) / t.1 < β) ∧
        (t.1 ≡ a₀ [MOD M] ∧ t.2 ≡ b₀ [ZMOD M]) ∧ Nat.gcd t.2.natAbs t.1 = 1 := by
  rw [paperTargets, mem_sample, lowOf_lt_iff hbR, le_lowOf_iff hb'R]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, hc, hg⟩
    have hq : (0 : ℝ) < t.1 := lt_of_lt_of_le hbR h1
    exact ⟨⟨h1, h2, (le_div_iff₀ hq).2 h3, (div_lt_iff₀ hq).2 h4⟩, hc, hg⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, hc, hg⟩
    have hq : (0 : ℝ) < t.1 := lt_of_lt_of_le hbR h1
    exact ⟨⟨h1, h2, (le_div_iff₀ hq).1 h3, (div_lt_iff₀ hq).1 h4⟩, hc, hg⟩

/-- The paper's `Z`: the number of all the contacts of `p/q`, with the radius
`a w(class of (Q, P))/(L Q²)` and `L = 2 log R`. -/
noncomputable def Zpaper (M : ℕ) (w : ℕ × ℕ → ℝ) (a R : ℝ) (t : ℕ × ℤ) : ℕ :=
  (contactSet ((t.2 : ℝ) / t.1) (a / LOf R) (wPair M w)).ncard

/-- The occupied blocks below `Na`. -/
noncomputable def blocksPaper (α β : ℝ) (M : ℕ) (w : ℕ × ℕ → ℝ) (a b R : ℝ) (t : ℕ × ℤ) :
    Finset ℕ :=
  (range (NaOf b R)).filter (fun i : ℕ => ∃ y ∈ candBlock ((2 : ℤ) ^ i) (α - (β - α))
    (β + (β - α)), |(t.2 : ℝ) / t.1 - sTrue ((α + β) / 2) y| ≤
      radTrue M w (a / LOf R) ((β - α) / 2) y)

/-- **Lemma 3.1 along a sequence `R_n → ∞`.** -/
theorem lemma_3_1_paper_seq {α β : ℝ} (hαβ : α < β) {M : ℕ} (hM : 0 < M) {a₀ b₀ : ℕ}
    (hab : (a₀, b₀) ∈ primClasses M) (w : ℕ × ℕ → ℝ) {w₀ w₁ : ℝ} (hw₀ : 0 < w₀)
    (hw : ∀ κ, w₀ ≤ w κ ∧ w κ ≤ w₁) {a b b' : ℝ} (ha : 0 < a) (hb : 0 < b) (hbb : b < b')
    (Rs : ℕ → ℝ) (hR : Tendsto Rs atTop atTop) :
    (∀ j : ℕ, Tendsto (fun n => (((paperTargets α β M a₀ b₀ b b' (Rs n)).filter
        (fun t => Zpaper M w a (Rs n) t = j)).card : ℝ) /
          (paperTargets α β M a₀ b₀ b b' (Rs n)).card)
      atTop (𝓝 (Real.exp (-(a * WStar M w)) * (a * WStar M w) ^ j / (j.factorial : ℝ)))) ∧
    (∀ k : ℕ, Tendsto (fun n => (∑ t ∈ paperTargets α β M a₀ b₀ b b' (Rs n),
        (((Zpaper M w a (Rs n) t).choose k : ℕ) : ℝ)) /
          (paperTargets α β M a₀ b₀ b b' (Rs n)).card)
      atTop (𝓝 ((a * WStar M w) ^ k / (k.factorial : ℝ)))) := by
  -- constants
  set r₀ : ℝ := (β - α) / 2 with hr₀
  have hβα : 0 < β - α := by linarith
  have hr0 : 0 < r₀ := by rw [hr₀]; linarith
  have hb' : 0 < b' := by linarith
  have hw₁ : 0 < w₁ := hw₀.trans_le ((hw (0, 0)).1.trans (hw (0, 0)).2)
  have hcard : (0 : ℝ) < (primClasses M).card := by exact_mod_cast card_primClasses_pos hM
  set c' : ℝ := 6 / Real.pi ^ 2 / (2 * ((primClasses M).card : ℝ)) with hc'
  have hc'0 : 0 < c' := by have := Real.pi_pos; positivity
  set lr : ℝ := (b' - b) / (2 * b) with hlr
  have hlr0 : 0 < lr := div_pos (by linarith) (by positivity)
  set c₀ : ℝ := c' * (β - α) * lr / (4 * (1 + lr) ^ 2) with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  have hm0 : 0 ≤ massOf M w := by
    have : 0 ≤ ∑ κ ∈ primClasses M, w κ := sum_nonneg fun κ _ => hw₀.le.trans (hw κ).1
    rw [massOf]; positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- the parameters along the sequence
  set Ln : ℕ → ℝ := fun n => LOf (Rs n) with hLn
  set Jn : ℕ → ℕ := fun n => JOf (Rs n) with hJn
  set η : ℕ → ℝ := fun n => etaOf w₀ w₁ a r₀ (Jn n) with hηdef
  set eb : ℕ → ℝ := fun n => 1 / ((Jn n : ℝ) + 1) + 2 * |targetErr M lr
      (2 * (a / Ln n * w₀)) (3 * (a / Ln n * w₁)) ((lowOf b (Rs n) : ℝ) / 2 ^ NwOf b (Rs n))
      (lowOf b' (Rs n))| + |rootTargetErr M lr (β - α) (lowOf b (Rs n)) (lowOf b' (Rs n))|
    with hebdef
  set ε : ℕ → ℝ := fun n => max ((1 + η n) ^ 2 *
      (1 + levelErr M (a / Ln n) w₀ w₁ (η n) (Real.sqrt (Ln n))) - 1)
    (max ((1 + η n) ^ 2 * (1 + eROf M r₀ (Jn n)) - 1) (2 * eb n / (1 - eb n))) with hεdef
  -- limits
  have hJ : Tendsto Jn atTop atTop := tendsto_JOf.comp hR
  have hη : Tendsto η atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_two_pow_gOf.comp hJ)
  have hlev : Tendsto (fun n => levelErr M (a / Ln n) w₀ w₁ (η n) (Real.sqrt (Ln n))) atTop
      (𝓝 0) := by
    refine (tendsto_levelErr_sc hM ha hw₀ (w₁ := w₁) hη (tendsto_sqrt_LOf.comp hR)).congr' ?_
    filter_upwards [hR.eventually (tendsto_LOf.eventually_ge_atTop 0)] with n hn
    simp only [Function.comp, hLn, Real.sq_sqrt hn]
  have heb : Tendsto eb atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => 1 / ((Jn n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hJ
    have h2 := ((tendsto_targetErr_paper hM (lam := lr) (w₁ := w₁) ha hw₀ hb hbb).comp hR).abs
    have h3 := ((tendsto_rootTargetErr_paper M (β - α) lr hb hbb).comp hR).abs
    have := (h1.add (h2.const_mul 2)).add h3
    simp only [abs_zero, mul_zero, add_zero] at this
    exact this
  have hε : Tendsto ε atTop (𝓝 0) :=
    tendsto_max_err (tendsto_level_err hη hlev)
      (tendsto_max_err (tendsto_level_err hη ((tendsto_eROf M r₀).comp hJ))
        (tendsto_ratio_err heb))
  have haL : Tendsto (fun n => a / Ln n * w₁) atTop (𝓝 0) := by
    have := ((tendsto_const_nhds (x := a)).div_atTop (tendsto_LOf.comp hR)).mul_const w₁
    simpa using this
  have hrt := (tendsto_rootTargetErr_paper M (β - α) lr hb hbb).comp hR
  -- from some `n₀` on
  have hgood : ∀ᶠ n in atTop, 2 ≤ Ln n ∧ 2 / b ≤ Rs n ∧ η n ≤ 1 / 2 ∧
      a / Ln n * w₁ ≤ 1 / 32 ∧ a / Ln n * w₁ ≤ β - α ∧
      rootTargetErr M lr (β - α) (lowOf b (Rs n)) (lowOf b' (Rs n)) ≤ 1 / 2 ∧ eb n < 1 ∧
      ε n ≤ 1 ∧ (1 + lr) * (lowOf b (Rs n) : ℝ) ≤ lowOf b' (Rs n) ∧
      Ln n ^ 3 ≤ (lowOf b (Rs n) : ℝ) / 2 ^ NwOf b (Rs n) ∧
      a / Ln n * w₁ * (lowOf b' (Rs n) : ℝ) < 2 ^ NaOf b (Rs n) := by
    filter_upwards [hR.eventually (tendsto_LOf.eventually_ge_atTop 2),
      hR.eventually (eventually_ge_atTop (2 / b)),
      hη.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
      haL.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 / 32 by norm_num)),
      haL.eventually (Iic_mem_nhds hβα),
      hrt.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
      heb.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
      hε.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
      hR.eventually (ev_ratio hb hbb), hR.eventually (ev_Y_L hb),
      hR.eventually (ev_height hb hbb ha.le hw₁.le)]
      with n h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hgood
  -- basic facts at `n ≥ n₀`
  have hbasic : ∀ n ≥ n₀, 0 < b * Rs n ∧ 0 < b' * Rs n ∧ (1 : ℝ) ≤ lowOf b (Rs n) ∧
      (1 : ℝ) ≤ Ln n ∧ 0 < a / Ln n := by
    intro n hn
    obtain ⟨hL2, hRb, -⟩ := hn₀ n hn
    have hbR : 2 ≤ b * Rs n := by rwa [div_le_iff₀ hb, mul_comm] at hRb
    have hR0 : 0 < Rs n := lt_of_lt_of_le (by positivity) hRb
    obtain ⟨h1, -⟩ := lowOf_bounds (by linarith : 0 < b * Rs n)
    exact ⟨by linarith, mul_pos hb' hR0, by linarith, by linarith,
      div_pos ha (by linarith)⟩
  have hS_ge : ∀ n ≥ n₀, c₀ * (((lowOf b' (Rs n) : ℕ) : ℝ) + 1) ^ 2 ≤
      (paperTargets α β M a₀ b₀ b b' (Rs n)).card := by
    intro n hn
    obtain ⟨-, -, -, -, -, hrt2, -, -, hrat, -⟩ := hn₀ n hn
    obtain ⟨-, -, hn1, -⟩ := hbasic n hn
    exact sample_card_ge' hαβ hM hab hlr0 hn1 hrat hrt2
  have hS_pos : ∀ n ≥ n₀, (0 : ℝ) < (paperTargets α β M a₀ b₀ b b' (Rs n)).card := by
    intro n hn
    exact lt_of_lt_of_le (mul_pos hc₀0 (by positivity)) (hS_ge n hn)
  have heb0 : ∀ n, 0 ≤ eb n := by
    intro n
    simp only [hebdef]
    have : (0 : ℝ) ≤ Jn n := by positivity
    positivity
  have hga : ∀ n, gaOf b (Rs n) = gOf (Jn n) + (NaOf b (Rs n) - NwOf b (Rs n)) := fun n => rfl
  -- the hypotheses of `lemma_3_1_ev`
  have hne : ∀ n ≥ n₀, (paperTargets α β M a₀ b₀ b b' (Rs n)).Nonempty :=
    fun n hn => Finset.card_pos.1 (by exact_mod_cast hS_pos n hn)
  have hδ01 : ∀ k : ℕ, ∀ n ≥ n₀, 0 ≤ ε n ∧ ε n ≤ 1 := by
    intro k n hn
    obtain ⟨-, -, -, -, -, -, heb1, hε1, -⟩ := hn₀ n hn
    refine ⟨?_, hε1⟩
    exact le_trans (div_nonneg (by have := heb0 n; positivity) (by linarith))
      (le_trans (le_max_right _ _) (le_max_right _ _))
  have hU : ∀ n ≥ n₀, ∀ t ∈ paperTargets α β M a₀ b₀ b b' (Rs n),
      blocksPaper α β M w a b (Rs n) t ⊆ range (NaOf b (Rs n)) :=
    fun n _ t _ => filter_subset _ _
  have hapr : ∀ k ≥ 1, ∀ n ≥ n₀, ∀ B ∈ (range (NaOf b (Rs n))).powersetCard k,
      (((paperTargets α β M a₀ b₀ b b' (Rs n)).filter
        (fun t => B ⊆ blocksPaper α β M w a b (Rs n) t)).card : ℝ) /
          (paperTargets α β M a₀ b₀ b b' (Rs n)).card ≤
        (2 * (β - α + 2) + 1) / c₀ * (48 * (a * w₁)) ^ k / Ln n ^ k := by
    intro k hk n hn B hB
    obtain ⟨-, -, -, haw32, -⟩ := hn₀ n hn
    obtain ⟨hbR, -, hn1, hL1, ha'⟩ := hbasic n hn
    rw [mem_powersetCard] at hB
    have hgap : 2 ^ NaOf b (Rs n) ≤ lowOf b (Rs n) + 1 := Nat.pow_log_le_self 2 (by omega)
    have hn12 : lowOf b (Rs n) ≤ lowOf b' (Rs n) := by
      obtain ⟨-, -, -, -, -, -, -, -, hrat, -⟩ := hn₀ n hn
      have : (lowOf b (Rs n) : ℝ) ≤ lowOf b' (Rs n) := by
        have := mul_nonneg hlr0.le (by positivity : (0 : ℝ) ≤ lowOf b (Rs n))
        linarith
      exact_mod_cast this
    have h := apriori_sample (α := α) (β := β) (M := M) (a₀ := a₀) (b₀ := (b₀ : ℤ))
      (n₁ := lowOf b (Rs n)) (n₂ := lowOf b' (Rs n)) hn12 hB.2 hk hB.1
      (u := α - (β - α)) (v := β + (β - α)) (sTrue ((α + β) / 2))
      (radTrue M w (a / Ln n) ((β - α) / 2)) (fun y => w (resN M y))
      (mul_pos ha' hw₁) (by linarith) ha'.le (fun y => (hw _).2)
      (fun b _ y hy => sTrue_of_pos (candBlock_pos (by positivity) hy))
      (fun b _ y hy => radTrue_of_pos (candBlock_pos (by positivity) hy)) hαβ.le hc₀0
      (hS_ge n hn) hgap
    refine h.trans (le_of_eq ?_)
    rw [show 48 * (a / Ln n * w₁) = 48 * (a * w₁) / Ln n by ring, div_pow]
    ring
  have hwin : ∀ k ≥ 1, ∀ n ≥ n₀, ∀ B ∈ (range (NaOf b (Rs n))).powersetCard k,
      IsSpread (NaOf b (Rs n)) (gaOf b (Rs n)) B →
      SandwichData (ℤ × ℤ) (paperTargets α β M a₀ b₀ b b' (Rs n))
        (fun t => B ⊆ blocksPaper α β M w a b (Rs n) t) (fun t => (t.2 : ℝ) / t.1) k (ε n)
        ((2 * a * massOf M w / Ln n) ^ k) := by
    intro k hk n hn B hB hsp
    obtain ⟨hL2, -, hη2, haw32, -, -, heb1, -, hrat, hYL, -⟩ := hn₀ n hn
    obtain ⟨hbR, -, hn1, hL1, ha'⟩ := hbasic n hn
    rw [mem_powersetCard] at hB
    obtain ⟨hs1, hsJ, hJ2, hJ1⟩ := JOf_bounds (R := Rs n) hL1
    have hg1 : 1 ≤ gOf (Jn n) := by unfold gOf; omega
    obtain ⟨hBw, hsp'⟩ := spread_restrict hg1 (NwOf_le_NaOf b (Rs n)) (hga n ▸ hsp)
    have hP : (1 : ℝ) ≤ 2 ^ gOf (Jn n) := one_le_pow₀ (by norm_num)
    have hPP : (2 : ℝ) ^ gOf (Jn n) ≤ ((2 : ℝ) ^ gOf (Jn n)) ^ 2 := by nlinarith
    have hηpos : 0 < η n := by
      simp only [hηdef, etaOf]
      have := div_pos (mul_pos ha hw₁) hr0
      positivity
    have hηg : 4 * (w₁ / w₀) / ((2 : ℝ) ^ gOf (Jn n)) ^ 2 ≤ η n := by
      calc 4 * (w₁ / w₀) / ((2 : ℝ) ^ gOf (Jn n)) ^ 2 ≤ 4 * (w₁ / w₀) / 2 ^ gOf (Jn n) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hPP
        _ ≤ η n := by
          simp only [hηdef, etaOf]
          apply div_le_div_of_nonneg_right _ (by positivity)
          have := div_pos (mul_pos ha hw₁) hr0
          linarith
    have hrootη : a / Ln n * w₁ / ((2 : ℝ) ^ gOf (Jn n)) ^ 2 ≤ η n * r₀ := by
      have hA : a / Ln n * w₁ ≤ a * w₁ := by
        have : a / Ln n ≤ a := div_le_self ha.le hL1
        exact mul_le_mul_of_nonneg_right this hw₁.le
      have h1 : a / Ln n * w₁ / ((2 : ℝ) ^ gOf (Jn n)) ^ 2 ≤ a * w₁ / 2 ^ gOf (Jn n) :=
        div_le_div₀ (by positivity) hA (by positivity) hPP
      have e : η n * r₀ = (4 * (w₁ / w₀) * r₀ + a * w₁) / 2 ^ gOf (Jn n) := by
        simp only [hηdef, etaOf]
        field_simp
      rw [e]
      refine h1.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      have : 0 ≤ 4 * (w₁ / w₀) * r₀ := by positivity
      linarith
    have heR0 : 0 ≤ eROf M r₀ (Jn n) := by
      rw [eROf]
      have := rootErrConst_nonneg M hr0
      have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      positivity
    have hgs : 2 * max 2 (Real.sqrt (Ln n) ^ 8) + 1 ≤ (2 : ℝ) ^ gOf (Jn n) := by
      have h := gs_le (Jn n) hJ1
      have : Real.sqrt (Ln n) ^ 8 ≤ (Jn n : ℝ) ^ 8 := pow_le_pow_left₀ (by positivity) hsJ 8
      have : max 2 (Real.sqrt (Ln n) ^ 8) ≤ max 2 ((Jn n : ℝ) ^ 8) := max_le_max le_rfl this
      linarith
    have hY : 2 ≤ ((lowOf b (Rs n) : ℕ) : ℝ) / (2 : ℝ) ^ NwOf b (Rs n) := by
      have : Ln n ≤ Ln n ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
      linarith
    have hT := le_abs_self (targetErr M lr (2 * (a / Ln n * w₀)) (3 * (a / Ln n * w₁))
      ((lowOf b (Rs n) : ℝ) / 2 ^ NwOf b (Rs n)) (lowOf b' (Rs n)))
    have hRT := le_abs_self (rootTargetErr M lr (β - α) (lowOf b (Rs n)) (lowOf b' (Rs n)))
    have hT0 := abs_nonneg (targetErr M lr (2 * (a / Ln n * w₀)) (3 * (a / Ln n * w₁))
      ((lowOf b (Rs n) : ℝ) / 2 ^ NwOf b (Rs n)) (lowOf b' (Rs n)))
    have hRT0 := abs_nonneg (rootTargetErr M lr (β - α) (lowOf b (Rs n)) (lowOf b' (Rs n)))
    have hζ0 : (0 : ℝ) < 1 / ((Jn n : ℝ) + 1) := by positivity
    have hebn : eb n = 1 / ((Jn n : ℝ) + 1) + 2 * |targetErr M lr (2 * (a / Ln n * w₀))
        (3 * (a / Ln n * w₁)) ((lowOf b (Rs n) : ℝ) / 2 ^ NwOf b (Rs n)) (lowOf b' (Rs n))| +
          |rootTargetErr M lr (β - α) (lowOf b (Rs n)) (lowOf b' (Rs n))| := rfl
    have hεn : ε n = max ((1 + η n) ^ 2 *
        (1 + levelErr M (a / Ln n) w₀ w₁ (η n) (Real.sqrt (Ln n))) - 1)
        (max ((1 + η n) ^ 2 * (1 + eROf M r₀ (Jn n)) - 1) (2 * eb n / (1 - eb n))) := rfl
    have hTS := true_sandwich hαβ hM hab (n₁ := lowOf b (Rs n)) (n₂ := lowOf b' (Rs n))
      (lam := lr) hlr0 hrat (by exact_mod_cast hS_pos n hn) w hw₀ hw ha' haw32 hB.2 hk hBw hsp'
      hηpos (by linarith) hηg hrootη (sc := Real.sqrt (Ln n)) hs1 (J := Jn n) hsJ hJ2 hgs heR0
      (fun b hb => rootErr_tail hM hJ1 hr0 hηpos.le hη2 b hb) (ζ := 1 / ((Jn n : ℝ) + 1)) hζ0
      (by rw [div_le_one (by positivity)]; linarith) hY (by rw [hebn]; linarith)
      (by rw [hebn]; linarith) heb1 (ε := ε n) (by rw [hεn]; exact le_max_left _ _)
      (by rw [hεn]; exact le_trans (le_max_left _ _) (le_max_right _ _))
      (by rw [hεn]; exact le_trans (le_max_right _ _) (le_max_right _ _))
    have e : 2 * (a / Ln n) * (6 / Real.pi ^ 2 * (∑ κ ∈ primClasses M, w κ) /
        (primClasses M).card * Real.log 2) = 2 * a * massOf M w / Ln n := by
      rw [massOf]; ring
    rw [e] at hTS
    have hpred : (fun t : ℕ × ℤ => B ⊆ (range (NwOf b (Rs n))).filter (fun i : ℕ =>
        ∃ y ∈ candBlock ((2 : ℤ) ^ i) (α - (β - α)) (β + (β - α)),
          |(t.2 : ℝ) / t.1 - sTrue ((α + β) / 2) y| ≤
            radTrue M w (a / Ln n) ((β - α) / 2) y)) =
        (fun t => B ⊆ blocksPaper α β M w a b (Rs n) t) := by
      funext t
      apply propext
      have hNN := NwOf_le_NaOf b (Rs n)
      constructor
      · intro h x hx
        have := h hx
        rw [mem_filter, mem_range] at this
        rw [blocksPaper, mem_filter, mem_range]
        exact ⟨lt_of_lt_of_le this.1 hNN, this.2⟩
      · intro h x hx
        have := h hx
        rw [blocksPaper, mem_filter] at this
        rw [mem_filter]
        exact ⟨hBw hx, this.2⟩
    rw [hpred] at hTS
    exact hTS
  -- the two limits for the occupied blocks
  have hlamc : 1 / (2 * Real.log 2) * (2 * a * massOf M w) = a * WStar M w := by
    rw [massOf, WStar]
    field_simp
  have hcore := lemma_3_1_ev (fun n => paperTargets α β M a₀ b₀ b b' (Rs n))
    (fun _ t => (t.2 : ℝ) / t.1) (fun n t => blocksPaper α β M w a b (Rs n) t)
    (fun n => NaOf b (Rs n)) (fun n => gaOf b (Rs n)) Ln (fun _ n => ε n)
    (lam := 1 / (2 * Real.log 2)) (c := 2 * a * massOf M w)
    (fun k => (2 * (β - α + 2) + 1) / c₀ * (48 * (a * w₁)) ^ k) n₀ hne (by positivity)
    (by positivity)
    (fun k => mul_nonneg (div_nonneg (by linarith) hc₀0.le) (pow_nonneg (by positivity) k))
    (tendsto_LOf.comp hR) ((tendsto_NaOf_div hb).comp hR) ((tendsto_gaOf_div b).comp hR)
    (fun _ => hε) hδ01 hU hapr hwin
  have hmom := moments_ev (fun n => paperTargets α β M a₀ b₀ b b' (Rs n))
    (fun _ t => (t.2 : ℝ) / t.1) (fun n t => blocksPaper α β M w a b (Rs n) t)
    (fun n => NaOf b (Rs n)) (fun n => gaOf b (Rs n)) Ln (fun _ n => ε n)
    (lam := 1 / (2 * Real.log 2)) (c := 2 * a * massOf M w)
    (fun k => (2 * (β - α + 2) + 1) / c₀ * (48 * (a * w₁)) ^ k) n₀ hne (by positivity)
    (by positivity)
    (fun k => mul_nonneg (div_nonneg (by linarith) hc₀0.le) (pow_nonneg (by positivity) k))
    (tendsto_LOf.comp hR) ((tendsto_NaOf_div hb).comp hR) ((tendsto_gaOf_div b).comp hR)
    (fun _ => hε) hδ01 hU hapr hwin
  -- the occupied blocks are all the contacts
  have hZ : ∀ n ≥ n₀, ∀ t ∈ paperTargets α β M a₀ b₀ b b' (Rs n),
      (blocksPaper α β M w a b (Rs n) t).card = Zpaper M w a (Rs n) t := by
    intro n hn t ht
    obtain ⟨-, -, -, haw32, hbox, -, -, -, -, -, hht⟩ := hn₀ n hn
    obtain ⟨-, -, -, -, ha'⟩ := hbasic n hn
    exact card_blocks_eq_ncard ht w ha'.le (fun κ => ⟨hw₀.le.trans (hw κ).1, (hw κ).2⟩)
      (by linarith) hbox (Nat.pow_log_le_self 2 (by omega)) hht
  rw [hlamc] at hcore hmom
  refine ⟨fun j => (hcore j).congr' ?_, fun k => (hmom k).congr' ?_⟩
  · filter_upwards [eventually_ge_atTop n₀] with n hn
    congr 3
    exact Finset.filter_congr (fun t ht => by rw [hZ n hn t ht])
  · filter_upwards [eventually_ge_atTop n₀] with n hn
    congr 1
    exact Finset.sum_congr rfl (fun t ht => by rw [hZ n hn t ht])

/-- **Lemma 3.1 of the paper (weighted Poisson law), exact form.**  As `R → ∞`, for the
uniform target `(q, p)` of `paperTargets` (`bR ≤ q < b'R`, `p/q ∈ [α, β)`, class `κ₀`) and
`Z = Zpaper` (all the contacts, radius `a w/(L Q²)`, `L = 2 log R`):
`P(Z = j) → e^{-aW_*}(aW_*)^j/j!` and `E C(Z, k) → (aW_*)^k/k!`. -/
theorem lemma_3_1_paper {α β : ℝ} (hαβ : α < β) {M : ℕ} (hM : 0 < M) {a₀ b₀ : ℕ}
    (hab : (a₀, b₀) ∈ primClasses M) (w : ℕ × ℕ → ℝ) {w₀ w₁ : ℝ} (hw₀ : 0 < w₀)
    (hw : ∀ κ, w₀ ≤ w κ ∧ w κ ≤ w₁) {a b b' : ℝ} (ha : 0 < a) (hb : 0 < b) (hbb : b < b') :
    (∀ j : ℕ, Tendsto (fun R => (((paperTargets α β M a₀ b₀ b b' R).filter
        (fun t => Zpaper M w a R t = j)).card : ℝ) / (paperTargets α β M a₀ b₀ b b' R).card)
      atTop (𝓝 (Real.exp (-(a * WStar M w)) * (a * WStar M w) ^ j / (j.factorial : ℝ)))) ∧
    (∀ k : ℕ, Tendsto (fun R => (∑ t ∈ paperTargets α β M a₀ b₀ b b' R,
        (((Zpaper M w a R t).choose k : ℕ) : ℝ)) / (paperTargets α β M a₀ b₀ b b' R).card)
      atTop (𝓝 ((a * WStar M w) ^ k / (k.factorial : ℝ)))) := by
  refine ⟨fun j => ?_, fun k => ?_⟩
  · rw [tendsto_iff_seq_tendsto]
    intro Rs hRs
    exact (lemma_3_1_paper_seq hαβ hM hab w hw₀ hw ha hb hbb Rs hRs).1 j
  · rw [tendsto_iff_seq_tendsto]
    intro Rs hRs
    exact (lemma_3_1_paper_seq hαβ hM hab w hw₀ hw ha hb hbb Rs hRs).2 k

end ConicFarey
