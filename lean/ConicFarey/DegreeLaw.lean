import ConicFarey.Riemann

/-!
# Brick Q18: Theorem 4.2 (degree law), the mixture over boxes

The boxes of Lemma 3.1 on a grid (`θ`-strips `[θᵢ, θᵢ + h)`, classes `κ`, slices
`k/n ≤ q² Cmax/(w(κ) X) < (k+1)/n`) are disjoint sets of departures; on each of them the proportion
of isolated departures is known (`box_isolated_abs`).  Summing and letting the grid shrink gives
`V(⌊λX/log X⌋)/N_S(X) → F_σ(ν_S λ)`, the conclusion of Theorem 4.2 (`degreeLawV`), and Theorem 4.3
without hypothesis (`tendsto_threshold`).
-/

open Set Filter Topology Real MeasureTheory

namespace ConicFarey

/-! ### Counting over disjoint boxes -/

lemma sum_card_filter_le {ι α : Type*} [DecidableEq α] {s : Finset ι} {T : ι → Finset α}
    {U : Finset α} (hT : ∀ j ∈ s, T j ⊆ U)
    (hd : ∀ j ∈ s, ∀ j' ∈ s, ∀ t, t ∈ T j → t ∈ T j' → j = j') (P : α → Prop)
    [DecidablePred P] : ∑ j ∈ s, ((T j).filter P).card ≤ (U.filter P).card := by
  rw [← Finset.card_biUnion]
  · apply Finset.card_le_card
    intro t ht
    rw [Finset.mem_biUnion] at ht
    obtain ⟨j, hj, ht⟩ := ht
    rw [Finset.mem_filter] at ht ⊢
    exact ⟨hT j hj ht.1, ht.2⟩
  · intro j hj j' hj' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro t h1 h2
    exact hne (hd j (Finset.mem_coe.1 hj) j' (Finset.mem_coe.1 hj') t (Finset.mem_filter.1 h1).1
      (Finset.mem_filter.1 h2).1)

lemma degK_eq_zero_iff (σ S : ℤ) (X K : ℝ) (x : ℤ × ℤ × ℤ) :
    degK σ S X K x = 0 ↔ ¬∃ y, (graphK σ S X K).Adj x y := by
  classical
  unfold degK
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · rintro h ⟨y, hy⟩; exact h hy.2.1 hy
  · intro h y _ hy; exact h ⟨y, hy⟩

/-- `V(K)` counted on the parameters. -/
lemma Vcount_eq_paramSet {σ S c₀ d₀ u₀ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : Squarefree S)
    (hS0 : 0 < S) (h0 : IsDeparture σ S c₀ d₀ u₀) {m : ℝ} (hm : 0 < m)
    (hg : ∀ θ ∈ Set.Icc (sInf (Theta c₀ d₀)) (sSup (Theta c₀ d₀)), m ≤ C0 c₀ d₀ θ)
    {X : ℝ} (hX : 1 ≤ m * X) (K : ℝ) :
    Vcount σ S X K = ((paramSet c₀ d₀ X).filter
      (fun t => degK σ S X K (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) ≠ 0)).card := by
  classical
  have hb := paramSet_bijOn hσ hS hS0 h0 hm hg hX
  unfold Vcount
  symm
  apply Finset.card_nbij (fun x : ℕ × ℤ => param c₀ d₀ u₀ ((x.1 : ℤ), x.2))
  · intro t ht
    rw [Finset.mem_coe, Finset.mem_filter] at ht ⊢
    refine ⟨hb.mapsTo ht.1, ?_⟩
    by_contra hne
    exact ht.2 ((degK_eq_zero_iff _ _ _ _ _).2 hne)
  · exact hb.injOn.mono (fun t ht => (Finset.mem_filter.1 ht).1)
  · intro y hy
    rw [Finset.mem_coe, Finset.mem_filter] at hy
    obtain ⟨t, ht, rfl⟩ := hb.surjOn hy.1
    refine ⟨t, ?_, rfl⟩
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨ht, fun h0' => ((degK_eq_zero_iff _ _ _ _ _).1 h0') hy.2⟩

/-! ### The grid boxes -/

/-- `|Δ|`. -/
noncomputable def absD (c₀ d₀ : ℤ) : ℝ := |((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ)|

/-- `C₀(θ) + 4(c₀ + d₀)h ≥ C₀` on `[θ, θ + h]`. -/
noncomputable def Cmx (c₀ d₀ : ℤ) (θ h : ℝ) : ℝ := C0 c₀ d₀ θ + 4 * ((c₀ : ℝ) + d₀) * h

/-- The weight of a class. -/
noncomputable def wk (c₀ d₀ : ℤ) (κ : ℕ × ℕ) : ℝ := classWeight c₀ d₀ (modulus c₀ d₀) κ

/-- The exponent for the lower bound: `(1 + h)λW* Cmax/(|Δ|(1 - 2θ² - 4h))`. -/
noncomputable def cPlus (c₀ d₀ : ℤ) (lam θ h : ℝ) : ℝ :=
  (1 + h) * lam * Wstar c₀ d₀ * Cmx c₀ d₀ θ h / (absD c₀ d₀ * (1 - 2 * θ ^ 2 - 4 * h))

/-- The exponent for the upper bound: `(1 - h)λW* Cmax/(|Δ|(1 - 2θ² + 4h))`. -/
noncomputable def cMinus (c₀ d₀ : ℤ) (lam θ h : ℝ) : ℝ :=
  (1 - h) * lam * Wstar c₀ d₀ * Cmx c₀ d₀ θ h / (absD c₀ d₀ * (1 - 2 * θ ^ 2 + 4 * h))

/-- The box `(θ, κ, k)`: `θ ≤ p/q < θ + h`, class `κ`, `k/n ≤ q² Cmax/(w(κ) X) < (k+1)/n`. -/
noncomputable def boxT (c₀ d₀ : ℤ) (θ h : ℝ) (n k : ℕ) (κ : ℕ × ℕ) (X : ℝ) : Finset (ℕ × ℤ) :=
  targetsJ (Set.Ico θ (θ + h)) θ (θ + h) (modulus c₀ d₀) κ.1 (κ.2 : ℤ)
    √((k : ℝ) / n * wk c₀ d₀ κ / Cmx c₀ d₀ θ h)
    √(((k + 1 : ℕ) : ℝ) / n * wk c₀ d₀ κ / Cmx c₀ d₀ θ h) √X

/-- Its asymptotic size divided by `X`. -/
noncomputable def boxVol (c₀ d₀ : ℤ) (θ h : ℝ) (n : ℕ) (κ : ℕ × ℕ) : ℝ :=
  h / 2 * (6 / Real.pi ^ 2) / (primClasses (modulus c₀ d₀)).card *
    (wk c₀ d₀ κ / (n * Cmx c₀ d₀ θ h))

lemma WStar_eq_Wstar (c₀ d₀ : ℤ) :
    WStar (modulus c₀ d₀) (classWeight c₀ d₀ (modulus c₀ d₀)) = Wstar c₀ d₀ := by
  unfold WStar Wstar; ring

/-- **The law of a grid box** (from `box_isolated_abs`). -/
theorem boxT_law {σ S c₀ d₀ u₀ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : Squarefree S) (hS0 : 0 < S)
    (h0 : IsDeparture σ S c₀ d₀ u₀) {α β : ℝ} (hα : sInf (Theta (c₀ : ℝ) d₀) < α)
    (hβ : β < sSup (Theta (c₀ : ℝ) d₀)) {θ h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2)
    (hθα : α ≤ θ) (hθβ : θ + h ≤ β) (hg : 4 * h < 1 - 2 * θ ^ 2) {κ : ℕ × ℕ}
    (hκ : κ ∈ primClasses (modulus c₀ d₀)) (hw : 0 < wk c₀ d₀ κ) {n k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k < n) {lam : ℝ} (hlam : 0 < lam) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X in atTop,
      |((boxT c₀ d₀ θ h n k κ X).card : ℝ) / X - boxVol c₀ d₀ θ h n κ| ≤ δ ∧
      boxVol c₀ d₀ θ h n κ * exp (-cPlus c₀ d₀ lam θ h / ((k : ℝ) / n)) - δ ≤
        (((boxT c₀ d₀ θ h n k κ X).filter (fun t =>
          degK σ S X ⌊lam * X / Real.log X⌋₊ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0)).card : ℝ) / X ∧
      (((boxT c₀ d₀ θ h n k κ X).filter (fun t =>
          degK σ S X ⌊lam * X / Real.log X⌋₊ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0)).card : ℝ) / X ≤
        boxVol c₀ d₀ θ h n κ * exp (-cMinus c₀ d₀ lam θ h / (((k + 1 : ℕ) : ℝ) / n)) + δ ∧
      boxT c₀ d₀ θ h n k κ X ⊆ paramSet c₀ d₀ X := by
  have hd' : (0 : ℝ) < d₀ := by exact_mod_cast h0.pos_d
  have hdc' : (d₀ : ℝ) < c₀ := by exact_mod_cast h0.lt_c
  have hΔ := h0.delta_ne_zero hσ hS0
  have hΔ' : (c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2 ≠ 0 := by exact_mod_cast hΔ
  have hD : 0 < absD c₀ d₀ := by unfold absD; exact abs_pos.2 (by exact_mod_cast hΔ)
  have hW := Wstar_pos hσ hS0 h0
  obtain ⟨hΘ, -, -, -, -⟩ := Theta_eq_Ioo hd' hdc' hΔ'
  have hmemΘ : ∀ θ' ∈ Icc θ (θ + h), θ' ∈ Theta (c₀ : ℝ) d₀ := fun θ' h' => by
    rw [hΘ]; exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
  have hθΘ := hmemΘ θ ⟨le_rfl, by linarith⟩
  have hC : 0 < C0 (c₀ : ℝ) d₀ θ := by obtain ⟨-, a, b⟩ := hθΘ; linarith
  have hL : 0 < 4 * ((c₀ : ℝ) + d₀) := by linarith
  have hCm : 0 < Cmx c₀ d₀ θ h := by unfold Cmx; positivity
  have hn0 : 0 < n := by omega
  have hn : (0 : ℝ) < n := by exact_mod_cast hn0
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk' : ((k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hkn
  have hy : 0 < (k : ℝ) / n := by positivity
  have hyy : (k : ℝ) / n < ((k + 1 : ℕ) : ℝ) / n := by
    apply div_lt_div_of_pos_right _ hn; push_cast; linarith
  have hy1 : ((k + 1 : ℕ) : ℝ) / n ≤ 1 := (div_le_one hn).2 hk'
  set w := wk c₀ d₀ κ with hwdef
  set Cm := Cmx c₀ d₀ θ h with hCmdef
  set y := (k : ℝ) / n with hydef
  set y' := ((k + 1 : ℕ) : ℝ) / n with hy'def
  set b := √(y * w / Cm) with hbdef
  set b' := √(y' * w / Cm) with hb'def
  have hb2 : b ^ 2 = y * w / Cm := Real.sq_sqrt (by positivity)
  have hb'2 : b' ^ 2 = y' * w / Cm := Real.sq_sqrt (by positivity)
  have hb : 0 < b := Real.sqrt_pos.2 (by positivity)
  have hbb : b < b' := Real.sqrt_lt_sqrt (by positivity) (by gcongr)
  -- bounds on `[θ, θ + h]`
  have hθ1 : θ ∈ Icc (-1 : ℝ) 1 := Theta_subset hθΘ
  have hCle : ∀ θ' ∈ Icc θ (θ + h), C0 (c₀ : ℝ) d₀ θ' ≤ Cm := by
    intro θ' h'
    have hlip := C0_lipschitz (by linarith : (0 : ℝ) ≤ c₀) hd'.le θ' (Theta_subset (hmemΘ θ' h'))
      θ hθ1
    rw [abs_of_nonneg (sub_nonneg.2 h'.1)] at hlip
    have := (le_abs_self _).trans hlip
    have h2 : 4 * ((c₀ : ℝ) + d₀) * (θ' - θ) ≤ 4 * ((c₀ : ℝ) + d₀) * h :=
      mul_le_mul_of_nonneg_left (by linarith [h'.2]) hL.le
    rw [hCmdef]; unfold Cmx
    linarith
  have hgle : ∀ θ' ∈ Icc θ (θ + h), |(1 - 2 * θ' ^ 2) - (1 - 2 * θ ^ 2)| ≤ 4 * h := by
    intro θ' h'
    have h1' := Theta_subset (hmemΘ θ' h')
    have e : (1 - 2 * θ' ^ 2) - (1 - 2 * θ ^ 2) = 2 * (θ - θ') * (θ + θ') := by ring
    rw [e, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonpos (by linarith [h'.1] : θ - θ' ≤ 0)]
    have : |θ + θ'| ≤ 2 := abs_le.2 ⟨by linarith [hθ1.1, h1'.1], by linarith [hθ1.2, h1'.2]⟩
    have h3 : -(θ - θ') ≤ h := by linarith [h'.2]
    calc 2 * -(θ - θ') * |θ + θ'| ≤ 2 * h * 2 :=
          mul_le_mul (by linarith) this (abs_nonneg _) (by linarith)
      _ = 4 * h := by ring
  have hbox : ∀ θ' ∈ Icc θ (θ + h), b' ^ 2 * C0 (c₀ : ℝ) d₀ θ' ≤ w := by
    intro θ' h'
    rw [hb'2]
    calc y' * w / Cm * C0 (c₀ : ℝ) d₀ θ' ≤ y' * w / Cm * Cm :=
          mul_le_mul_of_nonneg_left (hCle θ' h') (by positivity)
      _ = y' * w := by field_simp
      _ ≤ 1 * w := mul_le_mul_of_nonneg_right hy1 hw.le
      _ = w := one_mul w
  set gmin := 1 - 2 * θ ^ 2 - 4 * h with hgmin
  set gmax := 1 - 2 * θ ^ 2 + 4 * h with hgmax
  have hgmin0 : 0 < gmin := by rw [hgmin]; linarith
  have hgmax0 : 0 < gmax := by rw [hgmax]; linarith
  set aLo := cMinus c₀ d₀ lam θ h / (Wstar c₀ d₀ * y') with haLodef
  set aHi := cPlus c₀ d₀ lam θ h / (Wstar c₀ d₀ * y) with haHidef
  have haLo : 0 < aLo := by
    rw [haLodef]; unfold cMinus
    have : 0 < 1 - h := by linarith
    have : 0 < y' := by linarith
    rw [← hCmdef, ← hgmax]
    positivity
  have hlo : ∀ θ' ∈ Icc θ (θ + h),
      aLo * (|((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ)| * b' ^ 2 * (1 - 2 * θ' ^ 2)) ≤
        (1 - h) * lam * w := by
    intro θ' h'
    have hg' := abs_le.1 (hgle θ' h')
    have hg'0 : 0 < 1 - 2 * θ' ^ 2 := by linarith [hg'.1]
    have e : aLo * (|((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ)| * b' ^ 2 * (1 - 2 * θ' ^ 2)) =
        (1 - h) * lam * w * ((1 - 2 * θ' ^ 2) / gmax) := by
      rw [hb'2, haLodef]; unfold cMinus absD
      rw [← hCmdef, ← hgmax]
      have : 0 < y' := by linarith
      field_simp
    rw [e]
    have : (1 - 2 * θ' ^ 2) / gmax ≤ 1 := (div_le_one hgmax0).2 (by rw [hgmax]; linarith [hg'.2])
    have hnn : 0 ≤ (1 - h) * lam * w := by
      have : 0 ≤ 1 - h := by linarith
      positivity
    calc (1 - h) * lam * w * ((1 - 2 * θ' ^ 2) / gmax) ≤ (1 - h) * lam * w * 1 :=
          mul_le_mul_of_nonneg_left this hnn
      _ = (1 - h) * lam * w := mul_one _
  have hhi : ∀ θ' ∈ Icc θ (θ + h), (1 + h) * lam * w ≤
      aHi * (|((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ)| * b ^ 2 * (1 - 2 * θ' ^ 2)) := by
    intro θ' h'
    have hg' := abs_le.1 (hgle θ' h')
    have e : aHi * (|((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ)| * b ^ 2 * (1 - 2 * θ' ^ 2)) =
        (1 + h) * lam * w * ((1 - 2 * θ' ^ 2) / gmin) := by
      rw [hb2, haHidef]; unfold cPlus absD
      rw [← hCmdef, ← hgmin]
      field_simp
    rw [e]
    have : 1 ≤ (1 - 2 * θ' ^ 2) / gmin := (one_le_div hgmin0).2 (by rw [hgmin]; linarith [hg'.1])
    have hnn : 0 ≤ (1 + h) * lam * w := by positivity
    calc (1 + h) * lam * w = (1 + h) * lam * w * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left this hnn
  have hκ' : (κ.1, κ.2) ∈ primClasses (modulus c₀ d₀) := hκ
  have H := box_isolated_abs hσ hS hS0 h0 (α := θ) (β := θ + h) (by linarith) (by linarith)
    (by linarith) Set.Ioo_subset_Ico_self Set.Ico_subset_Icc_self hκ' hw hb hbb hbox hlam hh0
    (by linarith) haLo hlo hhi hδ
  have hvol : (θ + h - θ) / 2 * (6 / Real.pi ^ 2) / (primClasses (modulus c₀ d₀)).card *
      (b' ^ 2 - b ^ 2) = boxVol c₀ d₀ θ h n κ := by
    rw [hb2, hb'2]; unfold boxVol
    rw [← hwdef, ← hCmdef, hydef, hy'def]
    push_cast
    field_simp
    ring
  have hWS := WStar_eq_Wstar c₀ d₀
  have hexpHi : aHi * WStar (modulus c₀ d₀) (classWeight c₀ d₀ (modulus c₀ d₀)) =
      cPlus c₀ d₀ lam θ h / y := by
    rw [hWS, haHidef]; field_simp
  have hexpLo : aLo * WStar (modulus c₀ d₀) (classWeight c₀ d₀ (modulus c₀ d₀)) =
      cMinus c₀ d₀ lam θ h / y' := by
    have : 0 < y' := by linarith
    rw [hWS, haLodef]; field_simp
  obtain ⟨m₀, hm₀, hg₀⟩ := Theta_C0_lower hd' hdc' hΔ'
  filter_upwards [H, eventually_ge_atTop (1 / m₀), eventually_gt_atTop 0] with X hX hXm hX0
  rw [hvol, hexpHi, hexpLo] at hX
  simp only [neg_div] at hX ⊢
  refine ⟨hX.1, hX.2.1, hX.2.2, fun t ht => ?_⟩
  have hXm' : 1 ≤ m₀ * X := by rwa [div_le_iff₀' hm₀] at hXm
  exact (box_target_facts h0.pos_d h0.lt_c hΔ hm₀ hg₀ (α := θ) (β := θ + h) (by linarith)
    (by linarith) Set.Ico_subset_Icc_self hκ' hw hb hbb hbox hXm' hX0 ht).1

lemma mem_primClasses_lt {M : ℕ} {κ : ℕ × ℕ} (hκ : κ ∈ primClasses M) : κ.1 < M ∧ κ.2 < M := by
  unfold primClasses at hκ
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hκ
  exact hκ.1

/-- **The grid boxes are disjoint.** -/
lemma boxT_disjoint {c₀ d₀ : ℤ} {α h : ℝ} (hh0 : 0 < h) {n : ℕ} {X : ℝ} (hX : 0 < X)
    {i i' k k' : ℕ} {κ κ' : ℕ × ℕ} (hκ : κ ∈ primClasses (modulus c₀ d₀))
    (hκ' : κ' ∈ primClasses (modulus c₀ d₀)) (hw : 0 < wk c₀ d₀ κ) (hw' : 0 < wk c₀ d₀ κ')
    (hk : 1 ≤ k) (hk' : 1 ≤ k') (hn : 0 < n) (hC : 0 < Cmx c₀ d₀ (α + i * h) h)
    (hC' : 0 < Cmx c₀ d₀ (α + i' * h) h) {t : ℕ × ℤ}
    (ht : t ∈ boxT c₀ d₀ (α + i * h) h n k κ X) (ht' : t ∈ boxT c₀ d₀ (α + i' * h) h n k' κ' X) :
    i = i' ∧ κ = κ' ∧ k = k' := by
  have hR : 0 < √X := Real.sqrt_pos.2 hX
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkr' : (1 : ℝ) ≤ k' := by exact_mod_cast hk'
  have hb : ∀ (j : ℕ) (κ₁ : ℕ × ℕ) (θ : ℝ), 1 ≤ (j : ℝ) → 0 < wk c₀ d₀ κ₁ →
      0 < Cmx c₀ d₀ θ h → 0 < √((j : ℝ) / n * wk c₀ d₀ κ₁ / Cmx c₀ d₀ θ h) * √X ∧
        0 < √(((j + 1 : ℕ) : ℝ) / n * wk c₀ d₀ κ₁ / Cmx c₀ d₀ θ h) * √X := by
    intro j κ₁ θ hj hw₁ hC₁
    have : (0 : ℝ) < j := by linarith
    have : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    exact ⟨by positivity, by positivity⟩
  obtain ⟨hb1, hb1'⟩ := hb k κ _ hkr hw hC
  obtain ⟨hb2, hb2'⟩ := hb k' κ' _ hkr' hw' hC'
  unfold boxT at ht ht'
  rw [mem_targetsJ Set.Ico_subset_Icc_self hb1 hb1'] at ht
  rw [mem_targetsJ Set.Ico_subset_Icc_self hb2 hb2'] at ht'
  obtain ⟨⟨q1, q2, hJ⟩, ⟨c1, c2⟩, -⟩ := ht
  obtain ⟨⟨q1', q2', hJ'⟩, ⟨c1', c2'⟩, -⟩ := ht'
  -- the strip
  have hii : i = i' := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have : ((i + 1 : ℕ) : ℝ) ≤ i' := by exact_mod_cast hlt
      push_cast at this
      have := mul_le_mul_of_nonneg_right this hh0.le
      linarith [hJ.2, hJ'.1]
    · have : ((i' + 1 : ℕ) : ℝ) ≤ i := by exact_mod_cast hlt
      push_cast at this
      have := mul_le_mul_of_nonneg_right this hh0.le
      linarith [hJ.1, hJ'.2]
  subst hii
  -- the class
  obtain ⟨l1, l2⟩ := mem_primClasses_lt hκ
  obtain ⟨l1', l2'⟩ := mem_primClasses_lt hκ'
  have e1 : κ.1 = κ'.1 := by
    have := c1.symm.trans c1'
    unfold Nat.ModEq at this
    rwa [Nat.mod_eq_of_lt l1, Nat.mod_eq_of_lt l1'] at this
  have e2 : κ.2 = κ'.2 := by
    have := c2.symm.trans c2'
    unfold Int.ModEq at this
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast l2),
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast l2')] at this
    exact_mod_cast this
  have hκκ : κ = κ' := Prod.ext e1 e2
  subst hκκ
  refine ⟨rfl, rfl, ?_⟩
  -- the slice
  by_contra hne
  have key : ∀ a a' : ℕ, a < a' →
      √(((a + 1 : ℕ) : ℝ) / n * wk c₀ d₀ κ / Cmx c₀ d₀ (α + i * h) h) * √X ≤
        √((a' : ℝ) / n * wk c₀ d₀ κ / Cmx c₀ d₀ (α + i * h) h) * √X := by
    intro a a' haa
    have : ((a + 1 : ℕ) : ℝ) ≤ a' := by exact_mod_cast haa
    gcongr
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := key k k' hlt; linarith
  · have := key k' k hlt; linarith

/-! ### Sums over a strip -/

/-- The admitted classes (of positive weight). -/
noncomputable def admClasses (c₀ d₀ : ℤ) : Finset (ℕ × ℕ) := by
  classical
  exact (primClasses (modulus c₀ d₀)).filter (fun κ => 0 < wk c₀ d₀ κ)

lemma sum_boxVol (c₀ d₀ : ℤ) (θ h : ℝ) (n : ℕ) :
    ∑ κ ∈ admClasses c₀ d₀, boxVol c₀ d₀ θ h n κ = h * Wstar c₀ d₀ / (2 * n * Cmx c₀ d₀ θ h) := by
  classical
  unfold boxVol admClasses wk
  rw [← Finset.mul_sum, ← Finset.sum_div]
  rw [Finset.sum_filter_of_ne (fun κ _ hne =>
    lt_of_le_of_ne (classWeight_nonneg _ _ _ _) (Ne.symm hne))]
  unfold Wstar
  rcases eq_or_ne (n : ℝ) 0 with hn | hn
  · rw [hn]; simp
  rcases eq_or_ne (Cmx c₀ d₀ θ h) 0 with hC | hC
  · rw [hC]; simp
  rcases eq_or_ne ((primClasses (modulus c₀ d₀)).card : ℝ) 0 with hc | hc
  · rw [hc]; simp
  · field_simp

/-- **A strip, lower bound for the isolated part.** -/
lemma strip_lower_plus {c₀ d₀ : ℤ} {θ h c : ℝ} (hc : 0 ≤ c) (hh : 0 ≤ h)
    (hC : 0 < Cmx c₀ d₀ θ h) (hW : 0 ≤ Wstar c₀ d₀) {n : ℕ} (hn : 1 ≤ n) :
    h * (Wstar c₀ d₀ / (2 * Cmx c₀ d₀ θ h) * E2c c) - h * Wstar c₀ d₀ / (2 * Cmx c₀ d₀ θ h * n) ≤
      ∑ κ ∈ admClasses c₀ d₀, ∑ k ∈ Finset.Ico 1 n,
        boxVol c₀ d₀ θ h n κ * exp (-c / ((k : ℝ) / n)) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, sum_boxVol]
  have hy := ysum_lower hc hn
  have hA : 0 ≤ h * Wstar c₀ d₀ / (2 * Cmx c₀ d₀ θ h) := by positivity
  have := mul_le_mul_of_nonneg_left hy hA
  have e1 : h * Wstar c₀ d₀ / (2 * n * Cmx c₀ d₀ θ h) *
      ∑ k ∈ Finset.Ico 1 n, exp (-c / ((k : ℝ) / n)) =
      h * Wstar c₀ d₀ / (2 * Cmx c₀ d₀ θ h) * (1 / n * ∑ k ∈ Finset.Ico 1 n, exp (-c / ((k : ℝ) / n))) := by
    field_simp
  rw [e1]
  have e2 : h * (Wstar c₀ d₀ / (2 * Cmx c₀ d₀ θ h) * E2c c) -
      h * Wstar c₀ d₀ / (2 * Cmx c₀ d₀ θ h * n) =
      h * Wstar c₀ d₀ / (2 * Cmx c₀ d₀ θ h) * (E2c c - 1 / n) := by
    field_simp
  rw [e2]
  exact this

/-- **A strip, lower bound for the non-isolated part.** -/
lemma strip_lower_minus {c₀ d₀ : ℤ} {θ h c : ℝ} (hc : 0 ≤ c) (hh : 0 ≤ h)
    (hC : 0 < Cmx c₀ d₀ θ h) (hW : 0 ≤ Wstar c₀ d₀) {n : ℕ} (hn : 1 ≤ n) :
    h * (Wstar c₀ d₀ / (2 * Cmx c₀ d₀ θ h) * (1 - E2c c)) - h * Wstar c₀ d₀ / (Cmx c₀ d₀ θ h * n) ≤
      ∑ κ ∈ admClasses c₀ d₀, ∑ k ∈ Finset.Ico 1 n,
        boxVol c₀ d₀ θ h n κ * (1 - exp (-c / (((k + 1 : ℕ) : ℝ) / n))) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, sum_boxVol]
  have hy := ysum_upper hc hn
  have hA : 0 ≤ h * Wstar c₀ d₀ / (2 * Cmx c₀ d₀ θ h) := by positivity
  have := mul_le_mul_of_nonneg_left hy hA
  have e1 : h * Wstar c₀ d₀ / (2 * n * Cmx c₀ d₀ θ h) *
      ∑ k ∈ Finset.Ico 1 n, (1 - exp (-c / (((k + 1 : ℕ) : ℝ) / n))) =
      h * Wstar c₀ d₀ / (2 * Cmx c₀ d₀ θ h) *
        (1 / n * ∑ k ∈ Finset.Ico 1 n, (1 - exp (-c / (((k + 1 : ℕ) : ℝ) / n)))) := by
    field_simp
  rw [e1]
  have e2 : h * (Wstar c₀ d₀ / (2 * Cmx c₀ d₀ θ h) * (1 - E2c c)) -
      h * Wstar c₀ d₀ / (Cmx c₀ d₀ θ h * n) =
      h * Wstar c₀ d₀ / (2 * Cmx c₀ d₀ θ h) * (1 - E2c c - 2 / n) := by
    field_simp
  rw [e2]
  exact this

/-! ### The ends of `Θ` -/

lemma integral_Theta_le_inner {c₀ d₀ : ℝ} (hd : 0 < d₀) (hdc : d₀ < c₀)
    (hΔ : c₀ ^ 2 - 2 * d₀ ^ 2 ≠ 0) {φ : ℝ → ℝ} (hφm : Measurable φ) (hφ0 : ∀ θ, 0 ≤ φ θ)
    (hφ1 : ∀ θ, φ θ ≤ 1) {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hg : ∀ θ ∈ Icc (sInf (Theta c₀ d₀)) (sSup (Theta c₀ d₀)), m₀ ≤ C0 c₀ d₀ θ) {α β : ℝ}
    (hα : sInf (Theta c₀ d₀) ≤ α) (hαβ : α ≤ β) (hβ : β ≤ sSup (Theta c₀ d₀)) :
    ∫ θ in sInf (Theta c₀ d₀)..sSup (Theta c₀ d₀), φ θ / C0 c₀ d₀ θ ≤
      (∫ θ in α..β, φ θ / C0 c₀ d₀ θ) +
        ((α - sInf (Theta c₀ d₀)) + (sSup (Theta c₀ d₀) - β)) / m₀ := by
  set θ₁ := sInf (Theta c₀ d₀)
  set θ₂ := sSup (Theta c₀ d₀)
  have hI := intervalIntegrable_div_C0 hd hdc hΔ hφm hφ0 hφ1
  have hsub : ∀ a b, θ₁ ≤ a → a ≤ b → b ≤ θ₂ →
      IntervalIntegrable (fun θ => φ θ / C0 c₀ d₀ θ) volume a b := by
    intro a b ha hab hb
    refine hI.mono_set ?_
    rw [uIcc_of_le hab, uIcc_of_le (ha.trans (hab.trans hb))]
    exact Icc_subset_Icc ha hb
  have hend : ∀ a b, θ₁ ≤ a → a ≤ b → b ≤ θ₂ →
      ∫ θ in a..b, φ θ / C0 c₀ d₀ θ ≤ (b - a) / m₀ := by
    intro a b ha hab hb
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1 / m₀) ?_).trans
      (le_of_eq ?_)
    · intro x hx
      rw [uIoc_of_le hab] at hx
      have hx' : x ∈ Icc θ₁ θ₂ := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hC := hg x hx'
      have hC0 : 0 < C0 c₀ d₀ x := lt_of_lt_of_le hm₀ hC
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hφ0 x) hC0.le)]
      calc φ x / C0 c₀ d₀ x ≤ 1 / C0 c₀ d₀ x := div_le_div_of_nonneg_right (hφ1 x) hC0.le
        _ ≤ 1 / m₀ := one_div_le_one_div_of_le hm₀ hC
    · rw [abs_of_nonneg (by linarith)]; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hsub θ₁ α le_rfl hα (hαβ.trans hβ))
    (hsub α θ₂ hα (hαβ.trans hβ) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (hsub α β hα hαβ hβ)
      (hsub β θ₂ (hα.trans hαβ) hβ le_rfl)]
  have e1 := hend θ₁ α le_rfl hα (hαβ.trans hβ)
  have e2 := hend β θ₂ (hα.trans hαβ) hβ le_rfl
  have : (α - θ₁ + (θ₂ - β)) / m₀ = (α - θ₁) / m₀ + (θ₂ - β) / m₀ := by ring
  linarith

/-! ### The integrands of the Riemann sums -/

/-- `W*/(2 Cmax) E₂(c₊)`. -/
noncomputable def PsiP (c₀ d₀ : ℤ) (lam θ s : ℝ) : ℝ :=
  Wstar c₀ d₀ / (2 * Cmx c₀ d₀ θ s) * E2c (cPlus c₀ d₀ lam θ s)

/-- `W*/(2 Cmax) (1 - E₂(c₋))`. -/
noncomputable def PsiM (c₀ d₀ : ℤ) (lam θ s : ℝ) : ℝ :=
  Wstar c₀ d₀ / (2 * Cmx c₀ d₀ θ s) * (1 - E2c (cMinus c₀ d₀ lam θ s))

lemma PsiP_zero (c₀ d₀ : ℤ) (lam θ : ℝ) :
    PsiP c₀ d₀ lam θ 0 =
      Wstar c₀ d₀ / 2 * (E2c (betaOf c₀ d₀ lam (Wstar c₀ d₀) θ) / C0 c₀ d₀ θ) := by
  unfold PsiP cPlus Cmx betaOf absD
  simp only [mul_zero, add_zero, sub_zero, one_mul]
  ring

lemma PsiM_zero (c₀ d₀ : ℤ) (lam θ : ℝ) :
    PsiM c₀ d₀ lam θ 0 =
      Wstar c₀ d₀ / 2 * ((1 - E2c (betaOf c₀ d₀ lam (Wstar c₀ d₀) θ)) / C0 c₀ d₀ θ) := by
  unfold PsiM cMinus Cmx betaOf absD
  simp only [mul_zero, add_zero, sub_zero, one_mul]
  ring

lemma continuous_Cmx (c₀ d₀ : ℤ) : Continuous (fun p : ℝ × ℝ => Cmx c₀ d₀ p.1 p.2) := by
  unfold Cmx C0; fun_prop

lemma continuousOn_PsiP (c₀ d₀ : ℤ) (lam : ℝ) {D : Set (ℝ × ℝ)}
    (hD : ∀ p ∈ D, 0 < Cmx c₀ d₀ p.1 p.2 ∧ 0 < 1 - 2 * p.1 ^ 2 - 4 * p.2)
    (habs : 0 < absD c₀ d₀) :
    ContinuousOn (fun p : ℝ × ℝ => PsiP c₀ d₀ lam p.1 p.2) D := by
  have hC := continuous_Cmx c₀ d₀
  unfold PsiP cPlus
  apply ContinuousOn.mul
  · exact continuousOn_const.div (continuous_const.mul hC).continuousOn
      (fun p hp => (mul_pos two_pos (hD p hp).1).ne')
  · apply continuous_E2c.comp_continuousOn
    apply ContinuousOn.div
    · exact ((((continuous_const.add continuous_snd).mul continuous_const).mul
        continuous_const).mul hC).continuousOn
    · exact (by fun_prop : Continuous fun p : ℝ × ℝ =>
        absD c₀ d₀ * (1 - 2 * p.1 ^ 2 - 4 * p.2)).continuousOn
    · intro p hp; exact (mul_pos habs (hD p hp).2).ne'

lemma continuousOn_PsiM (c₀ d₀ : ℤ) (lam : ℝ) {D : Set (ℝ × ℝ)}
    (hD : ∀ p ∈ D, 0 < Cmx c₀ d₀ p.1 p.2 ∧ 0 < 1 - 2 * p.1 ^ 2 + 4 * p.2)
    (habs : 0 < absD c₀ d₀) :
    ContinuousOn (fun p : ℝ × ℝ => PsiM c₀ d₀ lam p.1 p.2) D := by
  have hC := continuous_Cmx c₀ d₀
  unfold PsiM cMinus
  apply ContinuousOn.mul
  · exact continuousOn_const.div (continuous_const.mul hC).continuousOn
      (fun p hp => (mul_pos two_pos (hD p hp).1).ne')
  · apply continuousOn_const.sub
    apply continuous_E2c.comp_continuousOn
    apply ContinuousOn.div
    · exact ((((continuous_const.sub continuous_snd).mul continuous_const).mul
        continuous_const).mul hC).continuousOn
    · exact (by fun_prop : Continuous fun p : ℝ × ℝ =>
        absD c₀ d₀ * (1 - 2 * p.1 ^ 2 + 4 * p.2)).continuousOn
    · intro p hp; exact (mul_pos habs (hD p hp).2).ne'

/-! ### The mixture over the grid -/

/-- **The mixture**: for every `δ > 0`, eventually `V/X ≥ ν_S F_σ(ν_S λ) - δ` and
`(N_S - V)/X ≥ ν_S (1 - F_σ(ν_S λ)) - δ`. -/
theorem box_mixture {σ S c₀ d₀ u₀ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : Squarefree S) (hS0 : 0 < S)
    (h0 : IsDeparture σ S c₀ d₀ u₀) {lam : ℝ} (hlam : 0 < lam) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X in atTop,
      nuS σ c₀ d₀ * Fsigma σ (nuS σ c₀ d₀ * lam) - δ ≤
        (Vcount σ S X ⌊lam * X / Real.log X⌋₊ : ℝ) / X ∧
      nuS σ c₀ d₀ * (1 - Fsigma σ (nuS σ c₀ d₀ * lam)) - δ ≤
        (((departures σ S X).card : ℝ) - Vcount σ S X ⌊lam * X / Real.log X⌋₊) / X := by
  have hd' : (0 : ℝ) < d₀ := by exact_mod_cast h0.pos_d
  have hdc' : (d₀ : ℝ) < c₀ := by exact_mod_cast h0.lt_c
  have hΔ := h0.delta_ne_zero hσ hS0
  have hΔ' : (c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2 ≠ 0 := by exact_mod_cast hΔ
  have hD : 0 < absD c₀ d₀ := by unfold absD; exact abs_pos.2 (by exact_mod_cast hΔ)
  have hW := Wstar_pos hσ hS0 h0
  obtain ⟨hΘ, h1, h2, -, -⟩ := Theta_eq_Ioo hd' hdc' hΔ'
  obtain ⟨m₀, hm₀, hg₀⟩ := Theta_C0_lower hd' hdc' hΔ'
  set θ₁ := sInf (Theta (c₀ : ℝ) d₀) with hθ₁
  set θ₂ := sSup (Theta (c₀ : ℝ) d₀) with hθ₂
  set W := Wstar c₀ d₀ with hWdef
  -- the ends of `Θ`
  set r := min ((θ₂ - θ₁) / 4) (δ * m₀ / (4 * (W + 1))) with hr
  have hr0 : 0 < r := lt_min (by linarith) (by positivity)
  have hr1 : r ≤ (θ₂ - θ₁) / 4 := min_le_left _ _
  have hr2 : r ≤ δ * m₀ / (4 * (W + 1)) := min_le_right _ _
  set α := θ₁ + r with hα
  set β := θ₂ - r with hβ
  have hαβ : α < β := by linarith
  have hmemΘ : ∀ θ ∈ Icc α β, θ ∈ Theta (c₀ : ℝ) d₀ := fun θ hθ => by
    rw [hΘ]; exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hαΘ := hmemΘ α ⟨le_rfl, hαβ.le⟩
  have hβΘ := hmemΘ β ⟨hαβ.le, le_rfl⟩
  have hCm₀ : ∀ θ ∈ Icc α β, m₀ ≤ C0 (c₀ : ℝ) d₀ θ := fun θ hθ =>
    hg₀ θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hWr : W * r / m₀ ≤ δ / 4 := by
    have k1 : W * r / m₀ ≤ W * (δ * m₀ / (4 * (W + 1))) / m₀ := by gcongr
    have k2 : W * (δ * m₀ / (4 * (W + 1))) / m₀ = δ / 4 * (W / (W + 1)) := by
      field_simp
    have k3 : W / (W + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have k4 : δ / 4 * (W / (W + 1)) ≤ δ / 4 * 1 := mul_le_mul_of_nonneg_left k3 (by positivity)
    linarith
  -- `1 - 2θ²` on `[α, β]`
  set g₀ := min (1 - 2 * α ^ 2) (1 - 2 * β ^ 2) with hg₀def
  have hg₀0 : 0 < g₀ := lt_min (by linarith [hαΘ.1]) (by linarith [hβΘ.1])
  have hgθ : ∀ θ ∈ Icc α β, g₀ ≤ 1 - 2 * θ ^ 2 := by
    intro θ hθ
    rcases le_total 0 θ with h | h
    · have : θ ^ 2 ≤ β ^ 2 := by nlinarith [hθ.2]
      exact (min_le_right _ _).trans (by linarith)
    · have : θ ^ 2 ≤ α ^ 2 := by nlinarith [hθ.1]
      exact (min_le_left _ _).trans (by linarith)
  set s0 := min (g₀ / 8) (1 / 2) with hs0
  have hs00 : 0 < s0 := lt_min (by linarith) (by norm_num)
  have hs0g : s0 ≤ g₀ / 8 := min_le_left _ _
  have hs01 : s0 ≤ 1 / 2 := min_le_right _ _
  have hL : 0 ≤ 4 * ((c₀ : ℝ) + d₀) := by linarith
  have hdom : ∀ p ∈ Icc α β ×ˢ Icc (0 : ℝ) s0,
      m₀ ≤ Cmx c₀ d₀ p.1 p.2 ∧ g₀ / 2 ≤ 1 - 2 * p.1 ^ 2 - 4 * p.2 ∧ 0 ≤ p.2 := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Set.mem_prod.1 hp
    refine ⟨?_, ?_, hp2.1⟩
    · unfold Cmx
      have := hCm₀ p.1 hp1
      have : 0 ≤ 4 * ((c₀ : ℝ) + d₀) * p.2 := mul_nonneg hL hp2.1
      linarith
    · have := hgθ p.1 hp1
      linarith [hp2.2]
  -- the strips: Riemann sums
  have hRp := riemann_param hαβ hs00 (f := fun θ s => PsiP c₀ d₀ lam θ s)
    (continuousOn_PsiP c₀ d₀ lam (fun p hp => ⟨lt_of_lt_of_le hm₀ (hdom p hp).1,
      lt_of_lt_of_le (by linarith) (hdom p hp).2.1⟩) hD) (η := δ / 4) (by positivity)
  have hRm := riemann_param hαβ hs00 (f := fun θ s => PsiM c₀ d₀ lam θ s)
    (continuousOn_PsiM c₀ d₀ lam (fun p hp => ⟨lt_of_lt_of_le hm₀ (hdom p hp).1,
      by have := (hdom p hp).2; linarith⟩) hD) (η := δ / 4) (by positivity)
  have hhs : Tendsto (fun m : ℕ => (β - α) / m) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  obtain ⟨m, hm1, hm2, hm3, hm4⟩ := (hRp.and (hRm.and (((tendsto_order.1 hhs).2 s0 hs00).and
    (eventually_ge_atTop 1)))).exists
  set h := (β - α) / m with hh
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm4
  have hh0 : 0 < h := div_pos (by linarith) hmr
  have hmh : (m : ℝ) * h = β - α := by rw [hh]; field_simp
  have hhs0 : h < s0 := hm3
  -- the slices
  have hnC : Tendsto (fun n : ℕ => (β - α) * W / m₀ / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  obtain ⟨n, hn1, hn2⟩ := (((tendsto_order.1 hnC).2 (δ / 8) (by positivity)).and
    (eventually_ge_atTop 1)).exists
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn2
  -- the cells
  have hstrip : ∀ i ∈ Finset.range m, α ≤ α + i * h ∧ α + i * h + h ≤ β ∧
      α + i * h ∈ Icc α β := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hi' : ((i + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hi
    push_cast at hi'
    have k1 : 0 ≤ (i : ℝ) * h := by positivity
    have k2 := mul_le_mul_of_nonneg_right hi' hh0.le
    rw [add_mul, one_mul, hmh] at k2
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hcell : ∀ i ∈ Finset.range m, m₀ ≤ Cmx c₀ d₀ (α + i * h) h ∧
      4 * h < 1 - 2 * (α + i * h) ^ 2 := by
    intro i hi
    obtain ⟨-, -, hθ⟩ := hstrip i hi
    have := hdom (α + i * h, h) (Set.mk_mem_prod hθ ⟨hh0.le, hhs0.le⟩)
    refine ⟨this.1, ?_⟩
    have := hgθ _ hθ
    linarith
  -- the boxes
  set B := Finset.range m ×ˢ (admClasses c₀ d₀ ×ˢ Finset.Ico 1 n) with hB
  set δ' := δ / (8 * ((B.card : ℝ) + 1)) with hδ'
  have hδ'0 : 0 < δ' := by positivity
  have hBδ : (B.card : ℝ) * δ' ≤ δ / 8 := by
    have hB0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
    have e : (B.card : ℝ) * δ' = δ / 8 * (B.card / (B.card + 1)) := by
      rw [hδ']; field_simp
    rw [e]
    have : (B.card : ℝ) / (B.card + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ δ / 8)
    linarith
  have hmemB : ∀ j ∈ B, j.1 ∈ Finset.range m ∧
      (j.2.1 ∈ primClasses (modulus c₀ d₀) ∧ 0 < wk c₀ d₀ j.2.1) ∧ 1 ≤ j.2.2 ∧ j.2.2 < n := by
    intro j hj
    rw [hB, Finset.mem_product, Finset.mem_product] at hj
    obtain ⟨hi, hκ, hk⟩ := hj
    unfold admClasses at hκ
    rw [Finset.mem_filter] at hκ
    rw [Finset.mem_Ico] at hk
    exact ⟨hi, hκ, hk⟩
  have hall := (Filter.eventually_all_finset B).2 (fun j hj => by
    obtain ⟨hi, ⟨hκ, hw⟩, hk1, hkn⟩ := hmemB j hj
    obtain ⟨hθα, hθβ, -⟩ := hstrip j.1 hi
    exact boxT_law hσ hS hS0 h0 (α := α) (β := β) (by linarith) (by linarith) hh0
      (by linarith) hθα hθβ (hcell j.1 hi).2 hκ hw hk1 hkn hlam hδ'0)
  filter_upwards [hall, eventually_gt_atTop 0, eventually_ge_atTop (1 / m₀)] with X hX hX0 hXm
  have hXm' : 1 ≤ m₀ * X := by rwa [div_le_iff₀' hm₀] at hXm
  -- the counts
  have hsub : ∀ j ∈ B, boxT c₀ d₀ (α + j.1 * h) h n j.2.2 j.2.1 X ⊆ paramSet c₀ d₀ X :=
    fun j hj => (hX j hj).2.2.2
  have hdisj : ∀ j ∈ B, ∀ j' ∈ B, ∀ t, t ∈ boxT c₀ d₀ (α + j.1 * h) h n j.2.2 j.2.1 X →
      t ∈ boxT c₀ d₀ (α + j'.1 * h) h n j'.2.2 j'.2.1 X → j = j' := by
    intro j hj j' hj' t ht ht'
    obtain ⟨hi, ⟨hκ, hw⟩, hk1, -⟩ := hmemB j hj
    obtain ⟨hi', ⟨hκ', hw'⟩, hk1', -⟩ := hmemB j' hj'
    obtain ⟨e1, e2, e3⟩ := boxT_disjoint hh0 hX0 hκ hκ' hw hw' hk1 hk1' (by omega)
      (lt_of_lt_of_le hm₀ (hcell _ hi).1) (lt_of_lt_of_le hm₀ (hcell _ hi').1) ht ht'
    exact Prod.ext e1 (Prod.ext e2 e3)
  have hIso := sum_card_filter_le hsub hdisj
    (fun t => degK σ S X ⌊lam * X / Real.log X⌋₊ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0)
  have hVp := sum_card_filter_le hsub hdisj
    (fun t => ¬ degK σ S X ⌊lam * X / Real.log X⌋₊ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0)
  have hVeq : (Vcount σ S X ⌊lam * X / Real.log X⌋₊ : ℝ) = ((paramSet c₀ d₀ X).filter (fun t =>
      ¬ degK σ S X ⌊lam * X / Real.log X⌋₊ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0)).card := by
    rw [Vcount_eq_paramSet hσ hS hS0 h0 hm₀ hg₀ hXm']
  have hNeq : ((departures σ S X).card : ℝ) = ((paramSet c₀ d₀ X).filter (fun t =>
      degK σ S X ⌊lam * X / Real.log X⌋₊ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0)).card +
      ((paramSet c₀ d₀ X).filter (fun t =>
      ¬ degK σ S X ⌊lam * X / Real.log X⌋₊ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0)).card := by
    rw [card_departures_eq_paramSet hσ hS hS0 h0 hm₀ hg₀ hXm',
      ← Finset.card_filter_add_card_filter_not (s := paramSet c₀ d₀ X) (fun t =>
        degK σ S X ⌊lam * X / Real.log X⌋₊ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0)]
    push_cast; ring
  set K := ⌊lam * X / Real.log X⌋₊ with hK
  -- each box
  have hboxV : ∀ j ∈ B, boxVol c₀ d₀ (α + j.1 * h) h n j.2.1 *
      (1 - exp (-cMinus c₀ d₀ lam (α + j.1 * h) h / (((j.2.2 + 1 : ℕ) : ℝ) / n))) - 2 * δ' ≤
      (((boxT c₀ d₀ (α + j.1 * h) h n j.2.2 j.2.1 X).filter (fun t =>
        ¬ degK σ S X K (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0)).card : ℝ) / X := by
    intro j hj
    obtain ⟨A1, -, A3, -⟩ := hX j hj
    have hc := Finset.card_filter_add_card_filter_not
      (s := boxT c₀ d₀ (α + j.1 * h) h n j.2.2 j.2.1 X)
      (fun t => degK σ S X K (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0)
    have e : (((boxT c₀ d₀ (α + j.1 * h) h n j.2.2 j.2.1 X).filter (fun t =>
        ¬ degK σ S X K (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0)).card : ℝ) =
        (boxT c₀ d₀ (α + j.1 * h) h n j.2.2 j.2.1 X).card -
        (((boxT c₀ d₀ (α + j.1 * h) h n j.2.2 j.2.1 X).filter (fun t =>
          degK σ S X K (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0)).card : ℝ) := by
      rw [← hc]; push_cast; ring
    rw [e, sub_div]
    rw [abs_le] at A1
    linarith [A1.1, A3]
  -- summing the boxes
  have hI1 : ∑ j ∈ B, (boxVol c₀ d₀ (α + j.1 * h) h n j.2.1 *
      exp (-cPlus c₀ d₀ lam (α + j.1 * h) h / ((j.2.2 : ℝ) / n)) - δ') ≤
      (((paramSet c₀ d₀ X).filter (fun t =>
        degK σ S X K (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0)).card : ℝ) / X := by
    refine (Finset.sum_le_sum (fun j hj => (hX j hj).2.1)).trans ?_
    rw [← Finset.sum_div, ← Nat.cast_sum]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hIso) hX0.le
  have hV1 : ∑ j ∈ B, (boxVol c₀ d₀ (α + j.1 * h) h n j.2.1 *
      (1 - exp (-cMinus c₀ d₀ lam (α + j.1 * h) h / (((j.2.2 + 1 : ℕ) : ℝ) / n))) - 2 * δ') ≤
      (((paramSet c₀ d₀ X).filter (fun t =>
        ¬ degK σ S X K (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0)).card : ℝ) / X := by
    refine (Finset.sum_le_sum hboxV).trans ?_
    rw [← Finset.sum_div, ← Nat.cast_sum]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hVp) hX0.le
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hI1 hV1
  have hsumP : ∑ j ∈ B, boxVol c₀ d₀ (α + j.1 * h) h n j.2.1 *
      exp (-cPlus c₀ d₀ lam (α + j.1 * h) h / ((j.2.2 : ℝ) / n)) =
      ∑ i ∈ Finset.range m, ∑ κ ∈ admClasses c₀ d₀, ∑ k ∈ Finset.Ico 1 n,
        boxVol c₀ d₀ (α + i * h) h n κ * exp (-cPlus c₀ d₀ lam (α + i * h) h / ((k : ℝ) / n)) := by
    rw [hB, Finset.sum_product]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_product]
  have hsumM : ∑ j ∈ B, boxVol c₀ d₀ (α + j.1 * h) h n j.2.1 *
      (1 - exp (-cMinus c₀ d₀ lam (α + j.1 * h) h / (((j.2.2 + 1 : ℕ) : ℝ) / n))) =
      ∑ i ∈ Finset.range m, ∑ κ ∈ admClasses c₀ d₀, ∑ k ∈ Finset.Ico 1 n,
        boxVol c₀ d₀ (α + i * h) h n κ *
          (1 - exp (-cMinus c₀ d₀ lam (α + i * h) h / (((k + 1 : ℕ) : ℝ) / n))) := by
    rw [hB, Finset.sum_product]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_product]
  -- the strips
  have hstripP : ∀ i ∈ Finset.range m, h * PsiP c₀ d₀ lam (α + i * h) h - h * W / (m₀ * n) ≤
      ∑ κ ∈ admClasses c₀ d₀, ∑ k ∈ Finset.Ico 1 n,
        boxVol c₀ d₀ (α + i * h) h n κ * exp (-cPlus c₀ d₀ lam (α + i * h) h / ((k : ℝ) / n)) := by
    intro i hi
    have hC := (hcell i hi).1
    have hCp : 0 < Cmx c₀ d₀ (α + i * h) h := lt_of_lt_of_le hm₀ hC
    have hcP : 0 ≤ cPlus c₀ d₀ lam (α + i * h) h := by
      unfold cPlus
      have : 0 < 1 - 2 * (α + i * h) ^ 2 - 4 * h := by linarith [(hcell i hi).2]
      positivity
    have := strip_lower_plus hcP hh0.le hCp hW.le hn2
    have k1 := mul_le_mul_of_nonneg_right hC hnr.le
    have k2 := mul_pos hCp hnr
    have hle : h * W / (2 * Cmx c₀ d₀ (α + i * h) h * n) ≤ h * W / (m₀ * n) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    unfold PsiP
    linarith
  have hstripM : ∀ i ∈ Finset.range m, h * PsiM c₀ d₀ lam (α + i * h) h - h * W / (m₀ * n) ≤
      ∑ κ ∈ admClasses c₀ d₀, ∑ k ∈ Finset.Ico 1 n,
        boxVol c₀ d₀ (α + i * h) h n κ *
          (1 - exp (-cMinus c₀ d₀ lam (α + i * h) h / (((k + 1 : ℕ) : ℝ) / n))) := by
    intro i hi
    have hC := (hcell i hi).1
    have hCp : 0 < Cmx c₀ d₀ (α + i * h) h := lt_of_lt_of_le hm₀ hC
    have hcM : 0 ≤ cMinus c₀ d₀ lam (α + i * h) h := by
      unfold cMinus
      have : 0 < 1 - 2 * (α + i * h) ^ 2 + 4 * h := by linarith [(hcell i hi).2]
      have : 0 ≤ 1 - h := by linarith
      positivity
    have := strip_lower_minus hcM hh0.le hCp hW.le hn2
    have k1 := mul_le_mul_of_nonneg_right hC hnr.le
    have hle : h * W / (Cmx c₀ d₀ (α + i * h) h * n) ≤ h * W / (m₀ * n) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) k1
    unfold PsiM
    linarith
  have hsP := Finset.sum_le_sum hstripP
  have hsM := Finset.sum_le_sum hstripM
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsP hsM
  have hmW : (m : ℝ) * (h * W / (m₀ * n)) = (β - α) * W / m₀ / n := by
    rw [← hmh]; field_simp
  -- Riemann
  rw [abs_le] at hm1 hm2
  have hintP : ∫ θ in α..β, PsiP c₀ d₀ lam θ 0 =
      W / 2 * ∫ θ in α..β, E2c (betaOf c₀ d₀ lam W θ) / C0 c₀ d₀ θ := by
    simp_rw [PsiP_zero]; rw [intervalIntegral.integral_const_mul]
  have hintM : ∫ θ in α..β, PsiM c₀ d₀ lam θ 0 =
      W / 2 * ∫ θ in α..β, (1 - E2c (betaOf c₀ d₀ lam W θ)) / C0 c₀ d₀ θ := by
    simp_rw [PsiM_zero]; rw [intervalIntegral.integral_const_mul]
  -- the ends
  have hbm := measurable_betaOf c₀ d₀ lam W
  have hendP := integral_Theta_le_inner hd' hdc' hΔ'
    (φ := fun θ => E2c (betaOf c₀ d₀ lam W θ)) (continuous_E2c.measurable.comp hbm)
    (fun θ => E2c_nonneg _) (fun θ => E2c_le_one _) hm₀ hg₀ (α := α) (β := β)
    (by linarith) hαβ.le (by linarith)
  have hendM := integral_Theta_le_inner hd' hdc' hΔ'
    (φ := fun θ => 1 - E2c (betaOf c₀ d₀ lam W θ))
    (measurable_const.sub (continuous_E2c.measurable.comp hbm))
    (fun θ => by linarith [E2c_le_one (betaOf c₀ d₀ lam W θ)])
    (fun θ => by linarith [E2c_nonneg (betaOf c₀ d₀ lam W θ)]) hm₀ hg₀ (α := α) (β := β)
    (by linarith) hαβ.le (by linarith)
  beta_reduce at hendP hendM
  have hW2 : 0 ≤ W / 2 := by positivity
  have hendP' := mul_le_mul_of_nonneg_left hendP hW2
  have hendM' := mul_le_mul_of_nonneg_left hendM hW2
  have hends : W / 2 * ((α - θ₁ + (θ₂ - β)) / m₀) = W * r / m₀ := by
    rw [hα, hβ]; ring
  rw [mul_add, hends] at hendP' hendM'
  have hνP := nu_mul_one_sub_Fsigma hσ hS0 h0 hlam.le
  have hνM := nu_mul_Fsigma hσ hS0 h0 hlam.le
  rw [← hWdef] at hνP hνM
  rw [← hνP] at hendP'
  rw [← hνM] at hendM'
  rw [hsumP] at hI1
  rw [hsumM] at hV1
  rw [hintP] at hm1
  rw [hintM] at hm2
  have hBδ2 : (B.card : ℝ) * (2 * δ') ≤ δ / 4 := by linarith
  constructor
  · rw [hVeq]
    linarith [hm2.1]
  · rw [hNeq, hVeq, add_sub_cancel_right]
    linarith [hm1.1]

/-! ### Theorem 4.2 and Theorem 4.3 -/

/-- **Theorem 4.2 (degree law)**: `V(⌊λX/log X⌋)/N_S(X) → F_σ(ν_S λ)` for every `λ > 0`. -/
theorem degreeLawV {σ S c₀ d₀ u₀ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : Squarefree S) (hS0 : 0 < S)
    (h0 : IsDeparture σ S c₀ d₀ u₀) : DegreeLawV σ S c₀ d₀ := by
  intro lam hlam
  have hν := nuS_pos hσ hS0 h0
  have hN := tendsto_departures_nu hσ hS hS0 h0
  have hVX : Tendsto (fun X : ℝ => (Vcount σ S X ⌊lam * X / Real.log X⌋₊ : ℝ) / X) atTop
      (𝓝 (nuS σ c₀ d₀ * Fsigma σ (nuS σ c₀ d₀ * lam))) := by
    rw [tendsto_order]
    constructor
    · intro a ha
      filter_upwards [box_mixture hσ hS hS0 h0 hlam (δ := (nuS σ c₀ d₀ * Fsigma σ (nuS σ c₀ d₀ * lam) - a) / 2)
        (by linarith)] with X hX
      linarith [hX.1]
    · intro b hb
      have hδ : 0 < (b - nuS σ c₀ d₀ * Fsigma σ (nuS σ c₀ d₀ * lam)) / 3 := by linarith
      filter_upwards [box_mixture hσ hS hS0 h0 hlam hδ,
        (tendsto_order.1 hN).2 (nuS σ c₀ d₀ + (b - nuS σ c₀ d₀ * Fsigma σ (nuS σ c₀ d₀ * lam)) / 3) (by linarith)]
        with X hX hNX
      have h2 := hX.2
      have h3 : (((departures σ S X).card : ℝ) - Vcount σ S X ⌊lam * X / Real.log X⌋₊) / X =
          ((departures σ S X).card : ℝ) / X - (Vcount σ S X ⌊lam * X / Real.log X⌋₊ : ℝ) / X :=
        sub_div _ _ _
      have h4 := mul_one_sub (nuS σ c₀ d₀) (Fsigma σ (nuS σ c₀ d₀ * lam))
      linarith
  have h := hVX.div hN hν.ne'
  rw [mul_div_cancel_left₀ _ hν.ne'] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with X hX
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ hX.ne']

/-- **Theorem 4.3 (threshold)**: for `0 < r < 1` and `z = F_σ⁻¹(r)`,
`K_r(X) log X/X → z/ν_S`. -/
theorem tendsto_threshold {σ S c₀ d₀ u₀ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : Squarefree S)
    (hS0 : 0 < S) (h0 : IsDeparture σ S c₀ d₀ u₀) {r z : ℝ} (hz : 0 < z)
    (hFz : Fsigma σ z = r) :
    Tendsto (fun X : ℝ => (Kthr σ S X r : ℝ) * Real.log X / X) atTop
      (𝓝 (z / nuS σ c₀ d₀)) :=
  tendsto_threshold_of_degreeLaw hσ hS hS0 h0 (degreeLawV hσ hS hS0 h0) hz hFz

/-- **Theorem 4.3, second form**: `N_S(X) K_r(X) log X/X² → F_σ⁻¹(r)`. -/
theorem tendsto_threshold_N {σ S c₀ d₀ u₀ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : Squarefree S)
    (hS0 : 0 < S) (h0 : IsDeparture σ S c₀ d₀ u₀) {r z : ℝ} (hz : 0 < z)
    (hFz : Fsigma σ z = r) :
    Tendsto (fun X : ℝ => ((departures σ S X).card : ℝ) * Kthr σ S X r * Real.log X / X ^ 2)
      atTop (𝓝 z) :=
  tendsto_threshold_N_of_degreeLaw hσ hS hS0 h0 (degreeLawV hσ hS hS0 h0) hz hFz

end ConicFarey
