import ConicFarey.Components
import ConicFarey.Fsigma

/-!
# Brick Q12: Theorem 4.3 (threshold) from the conclusion of Theorem 4.2

`K_r(X) = min{K : C(K) ≥ r N_S(X)}` (`Kthr`).  The paper proves Theorem 4.3 from Theorem 4.2
(`V(K)/N_S(X) → F_σ(ν_S λ)` for `K = ⌊λX/log X⌋`), Proposition 4.1 and the properties of `F_σ`.
Here the conclusion of Theorem 4.2 is the hypothesis `DegreeLawV`; it is proved in
`DegreeLaw.lean` (`degreeLawV`), where Theorem 4.3 is stated without hypothesis
(`tendsto_threshold`, `tendsto_threshold_N`).

* `Ccount_mono`: `C(K)` is non-decreasing in `K`;
* `tendsto_C_of_degreeLaw`: `C(⌊λX/log X⌋)/N_S(X) → F_σ(ν_S λ)` (from `DegreeLawV` and
  Theorem 1.2, since `⌊λX/log X⌋ = o(X)`);
* `exists_Fsigma_eq`: for `0 < r < 1` there is `z > 0` with `F_σ(z) = r` (unique by strict
  monotonicity): this is `F_σ⁻¹(r)`;
* `tendsto_threshold_of_degreeLaw`: `K_r(X) log X/X → λ_r = F_σ⁻¹(r)/ν_S`;
* `tendsto_threshold_N_of_degreeLaw`: `N_S(X) K_r(X) log X/X² → F_σ⁻¹(r)`.
-/

open Finset Filter Topology

namespace ConicFarey

/-- The threshold `K_r(X) = min{K : C(K) ≥ r N_S(X)}`. -/
noncomputable def Kthr (σ S : ℤ) (X r : ℝ) : ℕ :=
  sInf {K : ℕ | r * (departures σ S X).card ≤ Ccount σ S X K}

/-- **The conclusion of Theorem 4.2 used in Theorem 4.3** (taken as a hypothesis in this file, proved
in `DegreeLaw.lean` as `degreeLawV`): `V(⌊λX/log X⌋)/N_S(X) → F_σ(ν_S λ)` for every `λ > 0`. -/
def DegreeLawV (σ S c₀ d₀ : ℤ) : Prop :=
  ∀ lam : ℝ, 0 < lam → Tendsto (fun X : ℝ =>
    (Vcount σ S X (⌊lam * X / Real.log X⌋₊ : ℕ) : ℝ) / (departures σ S X).card) atTop
      (𝓝 (Fsigma σ (nuS σ c₀ d₀ * lam)))

lemma graphK_mono (σ S : ℤ) (X : ℝ) {K K' : ℝ} (h : K ≤ K') :
    graphK σ S X K ≤ graphK σ S X K' :=
  fun _ _ hxy => ⟨hxy.1, hxy.2.1, hxy.2.2.1, hxy.2.2.2.trans h⟩

/-- `C(K)` is non-decreasing in `K`. -/
lemma Ccount_mono (σ S : ℤ) (X : ℝ) {K K' : ℝ} (h : K ≤ K') :
    Ccount σ S X K ≤ Ccount σ S X K' := by
  classical
  unfold Ccount
  apply Finset.sup_mono_fun
  intro x _
  apply card_le_card
  intro y hy
  rw [mem_filter] at hy ⊢
  exact ⟨hy.1, hy.2.mono (graphK_mono σ S X h)⟩

lemma tendsto_card_departures {σ S c₀ d₀ u₀ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : Squarefree S)
    (hS0 : 0 < S) (h0 : IsDeparture σ S c₀ d₀ u₀) :
    Tendsto (fun X => ((departures σ S X).card : ℝ)) atTop atTop := by
  have h := (tendsto_departures_nu hσ hS hS0 h0).pos_mul_atTop (nuS_pos hσ hS0 h0) tendsto_id
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with X hX
  simp only [id]
  field_simp

/-- `⌊λX/log X⌋ = o(X)`. -/
lemma tendsto_floor_div_log {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun X : ℝ => ((⌊lam * X / Real.log X⌋₊ : ℕ) : ℝ) / X) atTop (𝓝 0) := by
  have h1 : Tendsto (fun X : ℝ => lam / Real.log X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with X hX
    positivity
  · filter_upwards [eventually_gt_atTop 1] with X hX
    have hL : 0 < Real.log X := Real.log_pos hX
    have hX0 : 0 < X := by linarith
    rw [div_le_iff₀ hX0]
    calc ((⌊lam * X / Real.log X⌋₊ : ℕ) : ℝ) ≤ lam * X / Real.log X :=
          Nat.floor_le (by positivity)
      _ = lam / Real.log X * X := by ring

/-- **Theorem 4.3, first part**: `C(⌊λX/log X⌋)/N_S(X) → F_σ(ν_S λ)`, given Theorem 4.2. -/
theorem tendsto_C_of_degreeLaw {σ S c₀ d₀ u₀ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : Squarefree S)
    (hS0 : 0 < S) (h0 : IsDeparture σ S c₀ d₀ u₀) (hdeg : DegreeLawV σ S c₀ d₀) {lam : ℝ}
    (hlam : 0 < lam) :
    Tendsto (fun X : ℝ =>
      (Ccount σ S X (⌊lam * X / Real.log X⌋₊ : ℕ) : ℝ) / (departures σ S X).card) atTop
        (𝓝 (Fsigma σ (nuS σ c₀ d₀ * lam))) := by
  have hV := hdeg lam hlam
  have hVC := tendsto_V_sub_C hσ hS hS0 h0
    (K := fun X => ((⌊lam * X / Real.log X⌋₊ : ℕ) : ℝ)) (tendsto_floor_div_log hlam)
  have h := hV.sub hVC
  rw [sub_zero] at h
  refine h.congr' (Eventually.of_forall fun X => ?_)
  simp only
  ring

/-- `F_σ⁻¹(r)` exists for `0 < r < 1`. -/
theorem exists_Fsigma_eq {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ z, 0 < z ∧ Fsigma σ z = r := by
  obtain ⟨Z, hZ⟩ := eventually_atTop.1 ((tendsto_Fsigma hσ).eventually (lt_mem_nhds hr1))
  have hFZ : r < Fsigma σ (max Z 1) := hZ _ (le_max_left _ _)
  have hZ1 : (0 : ℝ) ≤ max Z 1 := le_trans zero_le_one (le_max_right _ _)
  have hIVT := intermediate_value_Icc hZ1
    ((continuousOn_Fsigma hσ).mono Set.Icc_subset_Ici_self)
  rw [Fsigma_zero] at hIVT
  obtain ⟨z, hz, hFz⟩ := hIVT ⟨hr0.le, hFZ.le⟩
  refine ⟨z, ?_, hFz⟩
  rcases eq_or_lt_of_le hz.1 with h | h
  · rw [← h, Fsigma_zero] at hFz; linarith
  · exact h

lemma eventually_rN_lt_C {σ S c₀ d₀ u₀ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : Squarefree S)
    (hS0 : 0 < S) (h0 : IsDeparture σ S c₀ d₀ u₀) (hdeg : DegreeLawV σ S c₀ d₀) {r z l : ℝ}
    (hz : 0 < z) (hFz : Fsigma σ z = r) (hl : z / nuS σ c₀ d₀ < l) :
    ∀ᶠ X in atTop, r * (departures σ S X).card <
      (Ccount σ S X (⌊l * X / Real.log X⌋₊ : ℕ) : ℝ) := by
  have hν := nuS_pos hσ hS0 h0
  have hl0 : 0 < l := lt_trans (div_pos hz hν) hl
  have hzl : z < nuS σ c₀ d₀ * l := by rwa [div_lt_iff₀' hν] at hl
  have hF : r < Fsigma σ (nuS σ c₀ d₀ * l) := by
    rw [← hFz]
    exact Fsigma_strictMonoOn hσ (Set.mem_Ici.2 hz.le) (Set.mem_Ici.2 (by positivity)) hzl
  filter_upwards [(tendsto_C_of_degreeLaw hσ hS hS0 h0 hdeg hl0).eventually (lt_mem_nhds hF),
    (tendsto_card_departures hσ hS hS0 h0).eventually_gt_atTop 0] with X hX hN
  rwa [lt_div_iff₀ hN] at hX

lemma eventually_C_lt_rN {σ S c₀ d₀ u₀ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : Squarefree S)
    (hS0 : 0 < S) (h0 : IsDeparture σ S c₀ d₀ u₀) (hdeg : DegreeLawV σ S c₀ d₀) {r z l : ℝ}
    (hFz : Fsigma σ z = r) (hl0 : 0 < l) (hl : l < z / nuS σ c₀ d₀) :
    ∀ᶠ X in atTop, (Ccount σ S X (⌊l * X / Real.log X⌋₊ : ℕ) : ℝ) <
      r * (departures σ S X).card := by
  have hν := nuS_pos hσ hS0 h0
  have hzl : nuS σ c₀ d₀ * l < z := by rwa [lt_div_iff₀' hν] at hl
  have hνl : 0 < nuS σ c₀ d₀ * l := by positivity
  have hF : Fsigma σ (nuS σ c₀ d₀ * l) < r := by
    rw [← hFz]
    exact Fsigma_strictMonoOn hσ (Set.mem_Ici.2 hνl.le) (Set.mem_Ici.2 (hνl.trans hzl).le) hzl
  filter_upwards [(tendsto_C_of_degreeLaw hσ hS hS0 h0 hdeg hl0).eventually (gt_mem_nhds hF),
    (tendsto_card_departures hσ hS hS0 h0).eventually_gt_atTop 0] with X hX hN
  rwa [div_lt_iff₀ hN] at hX

/-- **Theorem 4.3 (threshold)**, given Theorem 4.2: for `0 < r < 1` and `z = F_σ⁻¹(r)`,
`K_r(X) log X/X → λ_r = z/ν_S`. -/
theorem tendsto_threshold_of_degreeLaw {σ S c₀ d₀ u₀ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hS : Squarefree S) (hS0 : 0 < S) (h0 : IsDeparture σ S c₀ d₀ u₀)
    (hdeg : DegreeLawV σ S c₀ d₀) {r z : ℝ} (hz : 0 < z) (hFz : Fsigma σ z = r) :
    Tendsto (fun X : ℝ => (Kthr σ S X r : ℝ) * Real.log X / X) atTop
      (𝓝 (z / nuS σ c₀ d₀)) := by
  have hν := nuS_pos hσ hS0 h0
  set lr := z / nuS σ c₀ d₀ with hlr
  have hlr0 : 0 < lr := div_pos hz hν
  -- `K_r ≤ ⌊l X/log X⌋` for `l > λ_r`
  have hup : ∀ l, lr < l → ∀ᶠ X in atTop, (Kthr σ S X r : ℝ) * Real.log X / X ≤ l := by
    intro l hl
    have hl0 : 0 < l := hlr0.trans hl
    filter_upwards [eventually_rN_lt_C hσ hS hS0 h0 hdeg hz hFz hl, eventually_gt_atTop 1]
      with X hX hX1
    have hL : 0 < Real.log X := Real.log_pos hX1
    have hX0 : 0 < X := by linarith
    have hK : Kthr σ S X r ≤ ⌊l * X / Real.log X⌋₊ := Nat.sInf_le hX.le
    have hK' : (Kthr σ S X r : ℝ) ≤ l * X / Real.log X :=
      le_trans (by exact_mod_cast hK) (Nat.floor_le (by positivity))
    rw [div_le_iff₀ hX0]
    calc (Kthr σ S X r : ℝ) * Real.log X ≤ l * X / Real.log X * Real.log X :=
          mul_le_mul_of_nonneg_right hK' hL.le
      _ = l * X := by field_simp
  -- `K_r > ⌊l X/log X⌋` for `0 < l < λ_r`
  have hlow : ∀ l, 0 < l → l < lr → ∀ᶠ X in atTop, l < (Kthr σ S X r : ℝ) * Real.log X / X := by
    intro l hl0 hl
    filter_upwards [eventually_C_lt_rN hσ hS hS0 h0 hdeg hFz hl0 hl,
      eventually_rN_lt_C hσ hS hS0 h0 hdeg hz hFz (show lr < lr + 1 by linarith),
      eventually_gt_atTop 1] with X hX hX2 hX1
    have hL : 0 < Real.log X := Real.log_pos hX1
    have hX0 : 0 < X := by linarith
    have hne : {K : ℕ | r * (departures σ S X).card ≤ Ccount σ S X K}.Nonempty :=
      ⟨_, hX2.le⟩
    have hmem := Nat.sInf_mem hne
    have hgt : ⌊l * X / Real.log X⌋₊ < Kthr σ S X r := by
      by_contra hcon
      have hle := Ccount_mono σ S X (K := (Kthr σ S X r : ℝ))
        (K' := (⌊l * X / Real.log X⌋₊ : ℝ)) (by exact_mod_cast not_lt.1 hcon)
      have hle' : (Ccount σ S X (Kthr σ S X r : ℝ) : ℝ) ≤
          Ccount σ S X (⌊l * X / Real.log X⌋₊ : ℝ) := by exact_mod_cast hle
      have : r * (departures σ S X).card ≤ Ccount σ S X (Kthr σ S X r : ℝ) := hmem
      linarith
    have h1 : l * X / Real.log X < (Kthr σ S X r : ℝ) := by
      have := Nat.lt_floor_add_one (l * X / Real.log X)
      have h2 : (⌊l * X / Real.log X⌋₊ : ℝ) + 1 ≤ (Kthr σ S X r : ℝ) := by exact_mod_cast hgt
      linarith
    rw [lt_div_iff₀ hX0]
    calc l * X = l * X / Real.log X * Real.log X := by field_simp
      _ < (Kthr σ S X r : ℝ) * Real.log X := mul_lt_mul_of_pos_right h1 hL
  rw [tendsto_order]
  constructor
  · intro a ha
    have hl0 : 0 < max a (lr / 2) := lt_of_lt_of_le (half_pos hlr0) (le_max_right _ _)
    have hllr : max a (lr / 2) < lr := max_lt ha (half_lt_self hlr0)
    filter_upwards [hlow _ hl0 hllr] with X hX
    exact lt_of_le_of_lt (le_max_left _ _) hX
  · intro b hb
    filter_upwards [hup ((lr + b) / 2) (by linarith)] with X hX
    linarith

/-- **Theorem 4.3, second form**: `N_S(X) K_r(X) log X/X² → F_σ⁻¹(r)`, given Theorem 4.2. -/
theorem tendsto_threshold_N_of_degreeLaw {σ S c₀ d₀ u₀ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hS : Squarefree S) (hS0 : 0 < S) (h0 : IsDeparture σ S c₀ d₀ u₀)
    (hdeg : DegreeLawV σ S c₀ d₀) {r z : ℝ} (hz : 0 < z) (hFz : Fsigma σ z = r) :
    Tendsto (fun X : ℝ => ((departures σ S X).card : ℝ) * Kthr σ S X r * Real.log X / X ^ 2)
      atTop (𝓝 z) := by
  have hν := nuS_pos hσ hS0 h0
  have h := (tendsto_departures_nu hσ hS hS0 h0).mul
    (tendsto_threshold_of_degreeLaw hσ hS hS0 h0 hdeg hz hFz)
  rw [mul_div_cancel₀ _ hν.ne'] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with X hX
  field_simp

end ConicFarey
