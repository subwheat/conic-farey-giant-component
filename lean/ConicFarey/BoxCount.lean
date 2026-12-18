import ConicFarey.BoxLaw

/-!
# Brick Q15: the size of a box and the absolute law on a box

* `tendsto_card_paperTargets`, `tendsto_card_targetsJ`: the number of targets of a box of
  Lemma 3.1 (class `κ₀`, `b√X ≤ q < b'√X`, `θ ∈ J`, `|J| = β - α`) is
  `~ (β - α)/2 · (6/π²)/#classes · (b'² - b²) X`;
* `box_isolated_abs`: the number of isolated departures of a box, divided by `X`, is eventually
  within `δ` of `[vol e^{-a₊W*}, vol e^{-a₋W*}]`, `vol` the limit above.
-/

open Finset Filter Topology

namespace ConicFarey

lemma tendsto_lowOf_div {b : ℝ} (hb : 0 < b) :
    Tendsto (fun R : ℝ => (lowOf b R : ℝ) / R) atTop (𝓝 b) := by
  have h1 : Tendsto (fun R : ℝ => b - 1 / R) atTop (𝓝 b) := by
    have h0 : Tendsto (fun R : ℝ => (1 : ℝ) / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (tendsto_const_nhds (x := b)).sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with R hR
    obtain ⟨l1, -⟩ := lowOf_bounds (mul_pos hb hR)
    rw [le_div_iff₀ hR]
    have : (b - 1 / R) * R = b * R - 1 := by field_simp
    linarith
  · filter_upwards [eventually_gt_atTop 0] with R hR
    obtain ⟨-, l2⟩ := lowOf_bounds (mul_pos hb hR)
    rw [div_le_iff₀ hR]
    linarith

lemma tendsto_lowOf_atTop {b : ℝ} (hb : 0 < b) : Tendsto (fun R : ℝ => lowOf b R) atTop atTop := by
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  have h : Tendsto (fun R : ℝ => b * R - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hb)
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [eventually_gt_atTop 0] with R hR
  exact (lowOf_bounds (mul_pos hb hR)).1

/-- **The size of a box**, along a real `R`. -/
theorem tendsto_card_paperTargets {α β : ℝ} (hαβ : α ≤ β) {M a₀ : ℕ} {b₀ : ℤ} (hM : 0 < M)
    (hab : Nat.Coprime (Nat.gcd a₀ b₀.natAbs) M) {b b' : ℝ} (hb : 0 < b) (hbb : b < b') :
    Tendsto (fun R : ℝ => ((paperTargets α β M a₀ b₀ b b' R).card : ℝ) / R ^ 2) atTop
      (𝓝 ((β - α) / 2 * (6 / Real.pi ^ 2) / (primClasses M).card * (b' ^ 2 - b ^ 2))) := by
  set K := (β - α) / 2 * (6 / Real.pi ^ 2) / (primClasses M).card with hKdef
  have hK := tendsto_primClassSector_six hαβ hM hab (a := a₀) (b := b₀)
  have hb' : 0 < b' := hb.trans hbb
  have t₁ := (hK.comp (tendsto_lowOf_atTop hb)).mul ((tendsto_lowOf_div hb).pow 2)
  have t₂ := (hK.comp (tendsto_lowOf_atTop hb')).mul ((tendsto_lowOf_div hb').pow 2)
  have := t₂.sub t₁
  rw [show K * b' ^ 2 - K * b ^ 2 = K * (b' ^ 2 - b ^ 2) by ring] at this
  refine this.congr' ?_
  filter_upwards [(tendsto_lowOf_atTop hb).eventually_ne_atTop 0,
    (tendsto_lowOf_atTop hb').eventually_ne_atTop 0, eventually_gt_atTop 0] with R h1 h2 hR
  have hle : lowOf b R ≤ lowOf b' R := by
    unfold lowOf
    exact Nat.sub_le_sub_right (Nat.ceil_mono (mul_le_mul_of_nonneg_right hbb.le hR.le)) 1
  simp only [Function.comp, paperTargets, card_sample hle]
  have : (lowOf b R : ℝ) ≠ 0 := by exact_mod_cast h1
  have : (lowOf b' R : ℝ) ≠ 0 := by exact_mod_cast h2
  field_simp

/-- **The size of a box**, `R = √X`. -/
theorem tendsto_card_targetsJ {α β : ℝ} (hαβ : α < β) {J : Set ℝ} (hJ1 : Set.Ioo α β ⊆ J)
    (hJ2 : J ⊆ Set.Icc α β) {M a₀ b₀ : ℕ} (hM : 0 < M) (hab : (a₀, b₀) ∈ primClasses M)
    {b b' : ℝ} (hb : 0 < b) (hbb : b < b') :
    Tendsto (fun X : ℝ => ((targetsJ J α β M a₀ b₀ b b' √X).card : ℝ) / X) atTop
      (𝓝 ((β - α) / 2 * (6 / Real.pi ^ 2) / (primClasses M).card * (b' ^ 2 - b ^ 2))) := by
  have hab' : Nat.Coprime (Nat.gcd a₀ (b₀ : ℤ).natAbs) M := by
    have := (mem_filter.1 hab).2
    simpa only [Int.natAbs_natCast] using this
  have h := (tendsto_card_paperTargets hαβ.le hM hab' hb hbb).comp Real.tendsto_sqrt_atTop
  refine h.congr' ?_
  filter_upwards [Real.tendsto_sqrt_atTop.eventually
    (targetsJ_eventually_eq hJ1 hJ2 M a₀ (b₀ : ℤ) hb hbb), eventually_gt_atTop 0] with X hX hX0
  simp only [Function.comp] at hX ⊢
  rw [hX, Real.sq_sqrt hX0.le]

/-- The arithmetic of the absolute law: `p ∈ [L - ε', U + ε']`, `t ∈ [v - η, v + η]`, `p, t ≥ 0`,
`L, U ≤ 1`, `η ≤ δ/4`, `η ≤ 1`, `ε'(v + 1) ≤ δ/4` give `L v - δ ≤ p t ≤ U v + δ`. -/
lemma abs_law_arith {p t L U v ε' η δ : ℝ} (hp0 : 0 ≤ p) (ht0 : 0 ≤ t) (hL0 : 0 ≤ L)
    (hL1 : L ≤ 1) (hU0 : 0 ≤ U) (hU1 : U ≤ 1) (hv : 0 ≤ v) (hε' : 0 ≤ ε') (hη0 : 0 ≤ η)
    (hpL : L - ε' ≤ p) (hpU : p ≤ U + ε') (htl : v - η ≤ t) (htu : t ≤ v + η)
    (hηδ : η ≤ δ / 4) (hη1 : η ≤ 1) (hεδ : ε' * (v + 1) ≤ δ / 4) :
    L * v - δ ≤ p * t ∧ p * t ≤ U * v + δ := by
  constructor
  · rcases le_or_gt 0 (L - ε') with h | h
    · have k1 : (L - ε') * t ≤ p * t := mul_le_mul_of_nonneg_right hpL ht0
      have k2 : (L - ε') * (v - η) ≤ (L - ε') * t := mul_le_mul_of_nonneg_left htl h
      nlinarith
    · have : L * v ≤ ε' * v := mul_le_mul_of_nonneg_right (by linarith) hv
      nlinarith [mul_nonneg hp0 ht0]
  · have k1 : p * t ≤ (U + ε') * t := mul_le_mul_of_nonneg_right hpU ht0
    have k2 : (U + ε') * t ≤ (U + ε') * (v + η) := mul_le_mul_of_nonneg_left htu (by linarith)
    nlinarith

/-- **Theorem 4.2 on a box, absolute form**: with `vol` the limit of `#box/X`, eventually
`|#box/X - vol| ≤ δ` and `vol e^{-a₊W*} - δ ≤ #isolated/X ≤ vol e^{-a₋W*} + δ`. -/
theorem box_isolated_abs {σ S c₀ d₀ u₀ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : Squarefree S)
    (hS0 : 0 < S) (h0 : IsDeparture σ S c₀ d₀ u₀) {α β : ℝ} (hαβ : α < β)
    (hα : sInf (Theta c₀ d₀) < α) (hβ : β < sSup (Theta c₀ d₀)) {J : Set ℝ}
    (hJ1 : Set.Ioo α β ⊆ J) (hJ2 : J ⊆ Set.Icc α β) {a₀ b₀ : ℕ}
    (hab : (a₀, b₀) ∈ primClasses (modulus c₀ d₀))
    (hw0 : 0 < classWeight c₀ d₀ (modulus c₀ d₀) (a₀, b₀)) {b b' : ℝ} (hb : 0 < b)
    (hbb : b < b')
    (hbox : ∀ θ ∈ Set.Icc α β, b' ^ 2 * C0 c₀ d₀ θ ≤ classWeight c₀ d₀ (modulus c₀ d₀) (a₀, b₀))
    {lam ε aLo aHi : ℝ} (hlam : 0 < lam) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (haLo : 0 < aLo)
    (hlo : ∀ θ ∈ Set.Icc α β,
      aLo * (|((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ)| * b' ^ 2 * (1 - 2 * θ ^ 2)) ≤
        (1 - ε) * lam * classWeight c₀ d₀ (modulus c₀ d₀) (a₀, b₀))
    (hhi : ∀ θ ∈ Set.Icc α β, (1 + ε) * lam * classWeight c₀ d₀ (modulus c₀ d₀) (a₀, b₀) ≤
      aHi * (|((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ)| * b ^ 2 * (1 - 2 * θ ^ 2)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X in atTop,
      |((targetsJ J α β (modulus c₀ d₀) a₀ b₀ b b' √X).card : ℝ) / X -
          (β - α) / 2 * (6 / Real.pi ^ 2) / (primClasses (modulus c₀ d₀)).card * (b' ^ 2 - b ^ 2)|
          ≤ δ ∧
      (β - α) / 2 * (6 / Real.pi ^ 2) / (primClasses (modulus c₀ d₀)).card * (b' ^ 2 - b ^ 2) *
          Real.exp (-(aHi * WStar (modulus c₀ d₀) (classWeight c₀ d₀ (modulus c₀ d₀)))) - δ ≤
        (((targetsJ J α β (modulus c₀ d₀) a₀ b₀ b b' √X).filter (fun t =>
          degK σ S X ⌊lam * X / Real.log X⌋₊ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0)).card : ℝ) / X ∧
      (((targetsJ J α β (modulus c₀ d₀) a₀ b₀ b b' √X).filter (fun t =>
          degK σ S X ⌊lam * X / Real.log X⌋₊ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0)).card : ℝ) / X ≤
        (β - α) / 2 * (6 / Real.pi ^ 2) / (primClasses (modulus c₀ d₀)).card * (b' ^ 2 - b ^ 2) *
          Real.exp (-(aLo * WStar (modulus c₀ d₀) (classWeight c₀ d₀ (modulus c₀ d₀)))) + δ := by
  have hΔ := h0.delta_ne_zero hσ hS0
  have hMpos := modulus_pos hΔ
  set v := (β - α) / 2 * (6 / Real.pi ^ 2) / (primClasses (modulus c₀ d₀)).card *
    (b' ^ 2 - b ^ 2) with hv
  have hv0 : 0 ≤ v := by
    have : b ^ 2 ≤ b' ^ 2 := pow_le_pow_left₀ hb.le hbb.le 2
    have : 0 ≤ b' ^ 2 - b ^ 2 := by linarith
    have : 0 ≤ β - α := by linarith
    positivity
  set η := min (δ / 4) 1 with hη
  have hη0 : 0 < η := lt_min (by linarith) one_pos
  set ε' := δ / (4 * (v + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hεδ : ε' * (v + 1) ≤ δ / 4 := by
    rw [hε']; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hC := tendsto_card_targetsJ hαβ hJ1 hJ2 hMpos hab hb hbb
  have hCe : ∀ᶠ X in atTop, |((targetsJ J α β (modulus c₀ d₀) a₀ b₀ b b' √X).card : ℝ) / X - v|
      ≤ η := by
    have := (Metric.tendsto_nhds.1 hC) η hη0
    filter_upwards [this] with X hX
    rw [Real.dist_eq] at hX; exact hX.le
  filter_upwards [hCe, box_isolated hσ hS hS0 h0 hαβ hα hβ hJ1 hJ2 hab hw0 hb hbb hbox hlam hε0
    hε1 haLo hlo hhi hε'0, eventually_gt_atTop 0] with X hX hiso hX0
  set T := targetsJ J α β (modulus c₀ d₀) a₀ b₀ b b' √X with hT
  set I := T.filter (fun t =>
    degK σ S X ⌊lam * X / Real.log X⌋₊ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0) with hI
  have hIT : (I.card : ℝ) ≤ T.card := by exact_mod_cast card_le_card (filter_subset _ _)
  have hηδ : η ≤ δ := (min_le_left _ _).trans (by linarith)
  refine ⟨hX.trans hηδ, ?_⟩
  -- `#I/X = (#I/#T)(#T/X)`
  have hsplit : (I.card : ℝ) / X = ((I.card : ℝ) / T.card) * ((T.card : ℝ) / X) := by
    rcases (Nat.cast_nonneg T.card : (0 : ℝ) ≤ T.card).lt_or_eq with h | h
    · field_simp
    · have hI0 : (I.card : ℝ) = 0 := le_antisymm (h ▸ hIT) (Nat.cast_nonneg _)
      rw [hI0, ← h]; simp
  rw [hsplit]
  rw [abs_le] at hX
  have hW := (Real.exp_pos (-(aHi * WStar (modulus c₀ d₀) (classWeight c₀ d₀ (modulus c₀ d₀)))))
  have hW' := (Real.exp_pos (-(aLo * WStar (modulus c₀ d₀) (classWeight c₀ d₀ (modulus c₀ d₀)))))
  have hWS : 0 ≤ WStar (modulus c₀ d₀) (classWeight c₀ d₀ (modulus c₀ d₀)) := by
    unfold WStar
    have : 0 ≤ ∑ κ ∈ primClasses (modulus c₀ d₀), classWeight c₀ d₀ (modulus c₀ d₀) κ :=
      sum_nonneg fun κ _ => classWeight_nonneg _ _ _ _
    positivity
  have haHi : 0 ≤ aHi := by
    have hmid : α ∈ Set.Icc α β := ⟨le_rfl, hαβ.le⟩
    have h1 := hhi α hmid
    by_contra hneg
    replace hneg := not_le.1 hneg
    have hg : 0 < 1 - 2 * α ^ 2 := by
      have hd' : (0 : ℝ) < d₀ := by exact_mod_cast h0.pos_d
      have hdc' : (d₀ : ℝ) < c₀ := by exact_mod_cast h0.lt_c
      have hΔ' : (c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2 ≠ 0 := by exact_mod_cast hΔ
      obtain ⟨hΘ, -, -, -, -⟩ := Theta_eq_Ioo hd' hdc' hΔ'
      have : α ∈ Theta c₀ d₀ := by rw [hΘ]; exact ⟨hα, by linarith⟩
      linarith [this.1]
    have : aHi * (|((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ)| * b ^ 2 * (1 - 2 * α ^ 2)) < 0 :=
      mul_neg_of_neg_of_pos hneg (by positivity)
    have : 0 < (1 + ε) * lam * classWeight c₀ d₀ (modulus c₀ d₀) (a₀, b₀) := by positivity
    linarith
  have hL1 : Real.exp (-(aHi * WStar (modulus c₀ d₀) (classWeight c₀ d₀ (modulus c₀ d₀)))) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith)
  have hU1 : Real.exp (-(aLo * WStar (modulus c₀ d₀) (classWeight c₀ d₀ (modulus c₀ d₀)))) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith)
  have hp0 : 0 ≤ (I.card : ℝ) / T.card := by positivity
  have ht0 : 0 ≤ (T.card : ℝ) / X := by positivity
  obtain ⟨A1, A2⟩ := abs_law_arith hp0 ht0 hW.le hL1 hW'.le hU1 hv0 hε'0.le hη0.le hiso.1 hiso.2
    (by linarith [hX.1]) (by linarith [hX.2]) (min_le_left _ _) (min_le_right _ _) hεδ
  exact ⟨by linarith, by linarith⟩

end ConicFarey
