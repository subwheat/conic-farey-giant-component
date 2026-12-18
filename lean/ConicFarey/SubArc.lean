import ConicFarey.OneComponent

/-!
# Brick Q10a: departures on a sub-arc of `Θ`

`arcSet c₀ d₀ a b X` is the set of admitted vectors `(q, p)` with `c ≤ X` whose slope
`θ = p/q` lies in `[a, b]`.  For `θ₁ ≤ a ≤ b ≤ θ₂` (`θ₁ = inf Θ`, `θ₂ = sup Θ`):

* `tendsto_arcSet`: `#arcSet(a, b, X)/X → W*/2 · ∫_a^b dθ/C₀(θ)`.

Upper bound: the arc's class regions (`[a, b)`, plus at most one primitive vector of slope `b`).
Lower bound: the total count (`tendsto_departures`) minus the two outer arcs `[θ₁, a)` and
`(b, θ₂)`, whose counts are bounded by their class regions.
-/

open Filter Topology Finset

namespace ConicFarey

/-- Admitted vectors with `c ≤ X` and slope `p/q ∈ [a, b]`. -/
noncomputable def arcSet (c₀ d₀ : ℤ) (a b X : ℝ) : Finset (ℕ × ℤ) :=
  (paramSet c₀ d₀ X).filter fun x => a ≤ (x.2 : ℝ) / x.1 ∧ (x.2 : ℝ) / x.1 ≤ b

lemma conicRegion_self (g : ℝ → ℝ) (a T : ℝ) (M a' : ℕ) (b' : ℤ) :
    conicRegion g a a T M a' b' = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  have hx' := (mem_filter.1 hx).1
  rw [mem_primClassSector] at hx'
  obtain ⟨⟨-, -, h3, h4⟩, -, -⟩ := hx'
  have : (a * x.1 : ℝ) < a * x.1 := lt_of_le_of_lt h3 h4
  exact lt_irrefl _ this

/-- `tendsto_weighted_conicRegion`, degenerate arcs allowed. -/
lemma tendsto_weighted_conicRegion' {c₀ d₀ : ℤ} (hd : 0 < d₀) (hdc : d₀ < c₀)
    (hΔ : c₀ ^ 2 - 2 * d₀ ^ 2 ≠ 0) {a b : ℝ} (hab : a ≤ b) (ha : sInf (Theta c₀ d₀) ≤ a)
    (hb : b ≤ sSup (Theta c₀ d₀)) :
    Tendsto (fun X : ℝ => (∑ κ ∈ primClasses (modulus c₀ d₀),
        ((conicRegion (C0 c₀ d₀) a b (classWeight c₀ d₀ (modulus c₀ d₀) κ * X) (modulus c₀ d₀)
          κ.1 κ.2).card : ℝ)) / X) atTop
      (𝓝 (Wstar c₀ d₀ / 2 * ∫ θ in a..b, 1 / C0 c₀ d₀ θ)) := by
  rcases eq_or_lt_of_le hab with h | h
  · subst h
    simp only [conicRegion_self, card_empty, Nat.cast_zero, sum_const_zero, zero_div,
      intervalIntegral.integral_same, mul_zero]
    exact tendsto_const_nhds (x := (0 : ℝ))
  · exact tendsto_weighted_conicRegion hd hdc hΔ h ha hb

/-- The vectors with slope in `[a, b)` lie in the class arcs `[a, b)`. -/
lemma filter_slope_Ico_subset {c₀ d₀ : ℤ} (X a b : ℝ) :
    (paramSet c₀ d₀ X).filter (fun x : ℕ × ℤ => a ≤ (x.2 : ℝ) / x.1 ∧ (x.2 : ℝ) / x.1 < b) ⊆
      (primClasses (modulus c₀ d₀)).biUnion fun κ =>
        conicRegion (C0 c₀ d₀) a b
          (classWeight c₀ d₀ (modulus c₀ d₀) κ * X) (modulus c₀ d₀) κ.1 κ.2 := by
  intro x hx
  rw [mem_filter, paramSet, mem_biUnion] at hx
  obtain ⟨⟨κ, hκ, hx⟩, hlo, hhi⟩ := hx
  rw [mem_biUnion]
  refine ⟨κ, hκ, ?_⟩
  have h1 := (mem_filter.1 hx).1
  rw [conicRegion, mem_filter] at h1 ⊢
  refine ⟨?_, h1.2⟩
  have h2 := h1.1
  rw [mem_primClassSector] at h2 ⊢
  obtain ⟨⟨q1, q2, -, -⟩, hc, hp⟩ := h2
  have hq : (0 : ℝ) < x.1 := by exact_mod_cast q1
  exact ⟨⟨q1, q2, (le_div_iff₀ hq).1 hlo, (div_lt_iff₀ hq).1 hhi⟩, hc, hp⟩

/-- At most one admitted vector has a given slope. -/
lemma card_slope_eq_le {c₀ d₀ : ℤ} (X b : ℝ) :
    ((paramSet c₀ d₀ X).filter fun x : ℕ × ℤ => (x.2 : ℝ) / x.1 = b).card ≤ 1 := by
  apply card_le_one.2
  intro x hx y hy
  rw [mem_filter, paramSet, mem_biUnion] at hx hy
  obtain ⟨⟨κ, -, hx⟩, ex⟩ := hx
  obtain ⟨⟨κ', -, hy⟩, ey⟩ := hy
  have hx' := (mem_filter.1 (mem_filter.1 hx).1).1
  have hy' := (mem_filter.1 (mem_filter.1 hy).1).1
  rw [mem_primClassSector] at hx' hy'
  obtain ⟨⟨hx1, -, -, -⟩, -, hxg⟩ := hx'
  obtain ⟨⟨hy1, -, -, -⟩, -, hyg⟩ := hy'
  exact prim_eq_of_slope_eq hx1 hy1 hxg hyg (ex.trans ey.symm)

lemma card_le_sum_conicRegion {c₀ d₀ : ℤ} {X a b : ℝ} {s : Finset (ℕ × ℤ)}
    (hs : s ⊆ (primClasses (modulus c₀ d₀)).biUnion fun κ =>
        conicRegion (C0 c₀ d₀) a b
          (classWeight c₀ d₀ (modulus c₀ d₀) κ * X) (modulus c₀ d₀) κ.1 κ.2) :
    (s.card : ℝ) ≤ ∑ κ ∈ primClasses (modulus c₀ d₀),
        ((conicRegion (C0 c₀ d₀) a b (classWeight c₀ d₀ (modulus c₀ d₀) κ * X) (modulus c₀ d₀)
          κ.1 κ.2).card : ℝ) := by
  have := (card_le_card hs).trans card_biUnion_le
  exact_mod_cast this

/-- `#P ≤ #[θ < a] + #arcSet(a, b) + #[b < θ]`. -/
lemma card_paramSet_le_three (c₀ d₀ : ℤ) (a b X : ℝ) :
    (paramSet c₀ d₀ X).card ≤
      ((paramSet c₀ d₀ X).filter (fun x : ℕ × ℤ => (x.2 : ℝ) / x.1 < a)).card +
        (arcSet c₀ d₀ a b X).card +
        ((paramSet c₀ d₀ X).filter (fun x : ℕ × ℤ => b < (x.2 : ℝ) / x.1)).card := by
  set P := paramSet c₀ d₀ X
  rw [← card_filter_add_card_filter_not (s := P) (fun x : ℕ × ℤ => (x.2 : ℝ) / x.1 < a)]
  have h2 : (P.filter (fun x : ℕ × ℤ => ¬ (x.2 : ℝ) / x.1 < a)).card ≤
      (arcSet c₀ d₀ a b X).card + (P.filter (fun x : ℕ × ℤ => b < (x.2 : ℝ) / x.1)).card := by
    rw [← card_filter_add_card_filter_not (s := P.filter (fun x : ℕ × ℤ => ¬ (x.2 : ℝ) / x.1 < a))
      (fun x : ℕ × ℤ => (x.2 : ℝ) / x.1 ≤ b)]
    apply add_le_add
    · apply card_le_card
      intro x hx
      simp only [mem_filter, arcSet] at hx ⊢
      exact ⟨hx.1.1, not_lt.1 hx.1.2, hx.2⟩
    · apply card_le_card
      intro x hx
      simp only [mem_filter] at hx ⊢
      exact ⟨hx.1.1, not_le.1 hx.2⟩
  omega

/-- `#arcSet(a, b) ≤ Σ_κ #(class arc [a, b)) + 1`. -/
lemma card_arcSet_le (c₀ d₀ : ℤ) (a b X : ℝ) :
    ((arcSet c₀ d₀ a b X).card : ℝ) ≤ (∑ κ ∈ primClasses (modulus c₀ d₀),
        ((conicRegion (C0 c₀ d₀) a b (classWeight c₀ d₀ (modulus c₀ d₀) κ * X) (modulus c₀ d₀)
          κ.1 κ.2).card : ℝ)) + 1 := by
  set A := arcSet c₀ d₀ a b X
  have e := card_filter_add_card_filter_not (s := A) (fun x : ℕ × ℤ => (x.2 : ℝ) / x.1 < b)
  have h1 : ((A.filter (fun x : ℕ × ℤ => (x.2 : ℝ) / x.1 < b)).card : ℝ) ≤
      ∑ κ ∈ primClasses (modulus c₀ d₀),
        ((conicRegion (C0 c₀ d₀) a b (classWeight c₀ d₀ (modulus c₀ d₀) κ * X) (modulus c₀ d₀)
          κ.1 κ.2).card : ℝ) := by
    apply card_le_sum_conicRegion
    refine subset_trans ?_ (filter_slope_Ico_subset X a b)
    intro x hx
    simp only [mem_filter, A, arcSet] at hx ⊢
    exact ⟨hx.1.1, hx.1.2.1, hx.2⟩
  have h2 : (A.filter (fun x : ℕ × ℤ => ¬ (x.2 : ℝ) / x.1 < b)).card ≤ 1 := by
    refine le_trans (card_le_card ?_) (card_slope_eq_le (c₀ := c₀) (d₀ := d₀) X b)
    intro x hx
    simp only [mem_filter, A, arcSet] at hx ⊢
    exact ⟨hx.1.1, le_antisymm hx.1.2.2 (not_lt.1 hx.2)⟩
  have h2' : ((A.filter (fun x : ℕ × ℤ => ¬ (x.2 : ℝ) / x.1 < b)).card : ℝ) ≤ 1 := by
    exact_mod_cast h2
  have e' : (A.card : ℝ) = ((A.filter (fun x : ℕ × ℤ => (x.2 : ℝ) / x.1 < b)).card : ℝ) +
      ((A.filter (fun x : ℕ × ℤ => ¬ (x.2 : ℝ) / x.1 < b)).card : ℝ) := by
    exact_mod_cast e.symm
  linarith

/-- **Sub-arcs**: for `θ₁ ≤ a ≤ b ≤ θ₂`, `#{c ≤ X, θ ∈ [a, b]}/X → W*/2 · ∫_a^b dθ/C₀`. -/
theorem tendsto_arcSet {σ S c₀ d₀ u₀ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : Squarefree S)
    (hS0 : 0 < S) (h0 : IsDeparture σ S c₀ d₀ u₀) {a b : ℝ} (hab : a ≤ b)
    (ha : sInf (Theta c₀ d₀) ≤ a) (hb : b ≤ sSup (Theta c₀ d₀)) :
    Tendsto (fun X : ℝ => ((arcSet c₀ d₀ a b X).card : ℝ) / X) atTop
      (𝓝 (Wstar c₀ d₀ / 2 * ∫ θ in a..b, 1 / C0 c₀ d₀ θ)) := by
  have hd := h0.pos_d
  have hdc := h0.lt_c
  have hΔ := h0.delta_ne_zero hσ hS0
  have hd' : (0 : ℝ) < d₀ := by exact_mod_cast hd
  have hdc' : (d₀ : ℝ) < c₀ := by exact_mod_cast hdc
  have hΔ' : (c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2 ≠ 0 := by exact_mod_cast hΔ
  obtain ⟨m, hm, hg⟩ := Theta_C0_lower hd' hdc' hΔ'
  set θ₁ := sInf (Theta (c₀ : ℝ) d₀) with hθ₁def
  set θ₂ := sSup (Theta (c₀ : ℝ) d₀) with hθ₂def
  set M := modulus c₀ d₀ with hMdef
  have hint : ∀ s t, θ₁ ≤ s → s ≤ t → t ≤ θ₂ →
      IntervalIntegrable (fun θ => 1 / C0 c₀ d₀ θ) MeasureTheory.volume s t := by
    intro s t hs hst ht
    have hc : ContinuousOn (fun θ => 1 / C0 c₀ d₀ θ) (Set.Icc s t) :=
      continuousOn_const.div (continuous_C0 c₀ d₀).continuousOn
        (fun θ (hθ : θ ∈ Set.Icc s t) =>
          (lt_of_lt_of_le hm (hg θ ⟨hs.trans hθ.1, hθ.2.trans ht⟩)).ne')
    exact hc.intervalIntegrable_of_Icc hst
  set U : ℝ → ℝ → ℝ → ℝ := fun s t X => ∑ κ ∈ primClasses M,
      ((conicRegion (C0 c₀ d₀) s t (classWeight c₀ d₀ M κ * X) M κ.1 κ.2).card : ℝ) with hU
  have hleft := tendsto_weighted_conicRegion' hd hdc hΔ ha le_rfl (hab.trans hb)
  have hmid := tendsto_weighted_conicRegion' hd hdc hΔ hab ha hb
  have hright := tendsto_weighted_conicRegion' hd hdc hΔ hb (ha.trans hab) le_rfl
  have htot := tendsto_departures hσ hS hS0 h0
  set I1 := ∫ θ in θ₁..a, 1 / C0 c₀ d₀ θ
  set I2 := ∫ θ in a..b, 1 / C0 c₀ d₀ θ
  set I3 := ∫ θ in b..θ₂, 1 / C0 c₀ d₀ θ
  have hsum : (∫ θ in θ₁..θ₂, 1 / C0 c₀ d₀ θ) = I1 + I2 + I3 := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hint _ _ le_rfl ha (hab.trans hb))
        (hint _ _ ha hab hb),
      intervalIntegral.integral_add_adjacent_intervals (hint _ _ le_rfl (ha.trans hab) hb)
        (hint _ _ (ha.trans hab) hb le_rfl)]
  rw [hsum] at htot
  have hlow : Tendsto (fun X : ℝ => ((departures σ S X).card : ℝ) / X - U θ₁ a X / X -
      U b θ₂ X / X) atTop (𝓝 (Wstar c₀ d₀ / 2 * I2)) := by
    have := (htot.sub hleft).sub hright
    convert this using 2
    ring
  have hup : Tendsto (fun X : ℝ => U a b X / X + 1 / X) atTop (𝓝 (Wstar c₀ d₀ / 2 * I2)) := by
    simpa using hmid.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 / m), eventually_gt_atTop 0] with X hX hX0
    have hmX : 1 ≤ m * X := by
      rw [div_le_iff₀ hm] at hX; linarith
    rw [card_departures_eq_paramSet hσ hS hS0 h0 hm hg hmX]
    have h3 := card_paramSet_le_three c₀ d₀ a b X
    have h3' : ((paramSet c₀ d₀ X).card : ℝ) ≤
        (((paramSet c₀ d₀ X).filter (fun x : ℕ × ℤ => (x.2 : ℝ) / x.1 < a)).card : ℝ) +
        ((arcSet c₀ d₀ a b X).card : ℝ) +
        (((paramSet c₀ d₀ X).filter (fun x : ℕ × ℤ => b < (x.2 : ℝ) / x.1)).card : ℝ) := by
      exact_mod_cast h3
    have hl : (((paramSet c₀ d₀ X).filter (fun x : ℕ × ℤ => (x.2 : ℝ) / x.1 < a)).card : ℝ) ≤
        U θ₁ a X := card_le_sum_conicRegion (filter_slope_lt_subset X a)
    have hr : (((paramSet c₀ d₀ X).filter (fun x : ℕ × ℤ => b < (x.2 : ℝ) / x.1)).card : ℝ) ≤
        U b θ₂ X := card_le_sum_conicRegion (filter_slope_gt_subset X b)
    rw [← sub_div, ← sub_div, div_le_div_iff_of_pos_right hX0]
    linarith
  · filter_upwards [eventually_gt_atTop 0] with X hX0
    rw [← add_div, div_le_div_iff_of_pos_right hX0]
    exact card_arcSet_le c₀ d₀ a b X

end ConicFarey
