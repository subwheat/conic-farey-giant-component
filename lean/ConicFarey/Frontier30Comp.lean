import ConicFarey.Frontier30

/-!
# Brick Q24: Corollary 5.2 for the largest components at the thresholds

Let `0 < r < 1`, `z = F₊⁻¹(r)`, `λ = z/ν_S`, and let `C₁`, `C_D` be largest components of `G_K` at
`K = K_r(X)` and of `G^D_μ` at `μ = Q_D(r)` (any choice).  Then
`|C₁ ∩ C_D|/N_S(X) → I_r = (r + 3B_r)/2` (`tendsto_inter_components`).

The proof squeezes the two thresholds between `t₋λX/log X`, `t₊λX/log X` (resp. `√2 t±λX/log X`)
(Theorem 4.3, Corollary 5.1), uses the joint law of `Frontier30.lean` at the scaled parameters and
the continuity of `F_J` along the scaling (`tendsto_FJ_scale`, dominated convergence), and compares
each largest component with the set of active vertices (`inter_comp_le`, `inter_comp_ge`), whose
difference is `o(N_S)` by Theorem 1.2 and its `D`-analogue at a moving threshold
(`VD_sub_CD_le_gen`).
-/

open Set Filter Topology Real MeasureTheory

namespace ConicFarey

/-! ### Components and active vertices -/

section Comp

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
lemma reach_ne_adj {G : SimpleGraph V} {x w : V} (h : G.Reachable x w) (hne : w ≠ x) :
    ∃ y, G.Adj w y := by
  obtain ⟨p⟩ := h.symm
  cases p with
  | nil => exact absurd rfl hne
  | cons hadj _ => exact ⟨_, hadj⟩

open Classical in
/-- A component lies in the active set, up to its base point. -/
lemma comp_subset_insert (G : SimpleGraph V) (D : Finset V) (x : V) :
    D.filter (fun y => G.Reachable x y) ⊆ insert x (D.filter fun w => ∃ y, G.Adj w y) := by
  intro w hw
  rw [Finset.mem_filter] at hw
  by_cases hwx : w = x
  · exact Finset.mem_insert.2 (Or.inl hwx)
  · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hw.1, reach_ne_adj hw.2 hwx⟩)

open Classical in
/-- `|C₁ ∩ C₂| ≤ |A₁ ∩ A₂| + 2`. -/
lemma inter_comp_le (G H : SimpleGraph V) (D : Finset V) (x₁ x₂ : V) :
    ((D.filter (fun y => G.Reachable x₁ y)) ∩ (D.filter (fun y => H.Reachable x₂ y))).card ≤
      (D.filter (fun w => (∃ y, G.Adj w y) ∧ ∃ y, H.Adj w y)).card + 2 := by
  have hsub : (D.filter (fun y => G.Reachable x₁ y)) ∩ (D.filter (fun y => H.Reachable x₂ y)) ⊆
      (D.filter (fun w => (∃ y, G.Adj w y) ∧ ∃ y, H.Adj w y)) ∪ {x₁, x₂} := by
    intro w hw
    rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hw
    by_cases h1 : w = x₁
    · exact Finset.mem_union_right _ (by rw [h1]; exact Finset.mem_insert_self _ _)
    by_cases h2 : w = x₂
    · exact Finset.mem_union_right _ (by rw [h2]; simp)
    exact Finset.mem_union_left _ (Finset.mem_filter.2
      ⟨hw.1.1, reach_ne_adj hw.1.2 h1, reach_ne_adj hw.2.2 h2⟩)
  have h2 : ({x₁, x₂} : Finset V).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton])
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

open Classical in
/-- `|A \ C| ≤ |A| - |C| + 1` for the component `C` of `x`. -/
lemma card_active_sdiff_comp (G : SimpleGraph V) (D : Finset V) (x : V) :
    (((D.filter fun w => ∃ y, G.Adj w y) \ D.filter (fun y => G.Reachable x y)).card : ℝ) ≤
      (D.filter fun w => ∃ y, G.Adj w y).card - (D.filter (fun y => G.Reachable x y)).card + 1 := by
  set A := D.filter fun w => ∃ y, G.Adj w y
  set C := D.filter (fun y => G.Reachable x y)
  have h1 := Finset.card_sdiff_add_card_inter A C
  have hsub : C ⊆ insert x (A ∩ C) := by
    intro w hw
    rcases Finset.mem_insert.1 (comp_subset_insert G D x hw) with h | h
    · exact Finset.mem_insert.2 (Or.inl h)
    · exact Finset.mem_insert_of_mem (Finset.mem_inter.2 ⟨h, hw⟩)
  have h2 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have h1' : ((A \ C).card : ℝ) + (A ∩ C).card = A.card := by exact_mod_cast h1
  have h2' : (C.card : ℝ) ≤ (A ∩ C).card + 1 := by exact_mod_cast h2
  linarith

open Classical in
/-- `|A₁ ∩ A₂| ≤ |C₁ ∩ C₂| + (|A₁| - |C₁| + 1) + (|A₂| - |C₂| + 1)`. -/
lemma inter_comp_ge (G H : SimpleGraph V) (D : Finset V) (x₁ x₂ : V) :
    ((D.filter (fun w => (∃ y, G.Adj w y) ∧ ∃ y, H.Adj w y)).card : ℝ) ≤
      (((D.filter (fun y => G.Reachable x₁ y)) ∩ (D.filter (fun y => H.Reachable x₂ y))).card : ℝ) +
      (((D.filter fun w => ∃ y, G.Adj w y).card : ℝ) - (D.filter (fun y => G.Reachable x₁ y)).card + 1) +
      (((D.filter fun w => ∃ y, H.Adj w y).card : ℝ) - (D.filter (fun y => H.Reachable x₂ y)).card + 1) := by
  set C₁ := D.filter (fun y => G.Reachable x₁ y)
  set C₂ := D.filter (fun y => H.Reachable x₂ y)
  set A₁ := D.filter fun w => ∃ y, G.Adj w y
  set A₂ := D.filter fun w => ∃ y, H.Adj w y
  have hsub : D.filter (fun w => (∃ y, G.Adj w y) ∧ ∃ y, H.Adj w y) ⊆
      ((C₁ ∩ C₂) ∪ (A₁ \ C₁)) ∪ (A₂ \ C₂) := by
    intro w hw
    rw [Finset.mem_filter] at hw
    have hA₁ : w ∈ A₁ := Finset.mem_filter.2 ⟨hw.1, hw.2.1⟩
    have hA₂ : w ∈ A₂ := Finset.mem_filter.2 ⟨hw.1, hw.2.2⟩
    by_cases h1 : w ∈ C₁
    · by_cases h2 : w ∈ C₂
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.2 ⟨h1, h2⟩))
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hA₂, h2⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hA₁, h1⟩))
  have hc := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hc' : ((D.filter (fun w => (∃ y, G.Adj w y) ∧ ∃ y, H.Adj w y)).card : ℝ) ≤
      (C₁ ∩ C₂).card + (A₁ \ C₁).card + (A₂ \ C₂).card := by exact_mod_cast hc
  have e1 := card_active_sdiff_comp G D x₁
  have e2 := card_active_sdiff_comp H D x₂
  linarith

end Comp

lemma VJcount_mono (S : ℤ) (X : ℝ) {K K' μ μ' : ℝ} (hK : K ≤ K') (hμ : μ ≤ μ') :
    VJcount S X K μ ≤ VJcount S X K' μ' := by
  classical
  unfold VJcount
  apply Finset.card_le_card
  intro x hx
  rw [Finset.mem_filter] at hx ⊢
  obtain ⟨hxD, ⟨y, hy⟩, ⟨y', hy'⟩⟩ := hx
  exact ⟨hxD, ⟨y, graphK_mono 1 S X hK hy⟩, ⟨y', graphD_mono 1 S X hμ hy'⟩⟩

/-! ### Continuity of `F_J` along the scaling -/

/-- `F_J(tλ, tμ) → F_J(λ, μ)` as `t → 1` (dominated convergence in the angle form). -/
lemma tendsto_FJ_scale (c₀ d₀ : ℤ) {lam μ : ℝ} (hlam : 0 ≤ lam) (hμ : 0 ≤ μ)
    (hν : 0 ≤ nuS 1 c₀ d₀) :
    Tendsto (fun t : ℝ => FJ c₀ d₀ (t * lam) (t * μ)) (𝓝 1) (𝓝 (FJ c₀ d₀ lam μ)) := by
  have hpi := Real.pi_pos
  have e : ∀ᶠ t in 𝓝 (1 : ℝ), (2 / π * ∫ φ in (0 : ℝ)..π / 2,
      (1 - E2c (betaS c₀ d₀ * min (t * lam) (t * μ / (2 * √2 * sin φ)) / cos φ))) =
      FJ c₀ d₀ (t * lam) (t * μ) := by
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact (FJ_eq_phi c₀ d₀ (by positivity) (by positivity) hν).symm
  rw [FJ_eq_phi c₀ d₀ hlam hμ hν]
  refine Tendsto.congr' e ?_
  refine Tendsto.const_mul _ ?_
  have hlim : (∫ φ in (0 : ℝ)..π / 2,
      (1 - E2c (betaS c₀ d₀ * min lam (μ / (2 * √2 * sin φ)) / cos φ))) =
      ∫ φ in (0 : ℝ)..π / 2,
        (1 - E2c (betaS c₀ d₀ * min (1 * lam) (1 * μ / (2 * √2 * sin φ)) / cos φ)) := by
    simp only [one_mul]
  rw [hlim]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    (Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => ?_) intervalIntegrable_const
    (Eventually.of_forall fun φ _ => ?_)
  · exact (measurable_const.sub (continuous_E2c.measurable.comp ((measurable_const.mul
      (measurable_const.min (measurable_const.div (measurable_const.mul
        continuous_sin.measurable)))).div continuous_cos.measurable))).aestronglyMeasurable
  · refine Eventually.of_forall fun φ _ => ?_
    rw [Real.norm_eq_abs, abs_le]
    have a := E2c_nonneg (betaS c₀ d₀ * min (t * lam) (t * μ / (2 * √2 * sin φ)) / cos φ)
    have b := E2c_le_one (betaS c₀ d₀ * min (t * lam) (t * μ / (2 * √2 * sin φ)) / cos φ)
    constructor <;> linarith
  · have hc : Continuous fun t : ℝ =>
        1 - E2c (betaS c₀ d₀ * min (t * lam) (t * μ / (2 * √2 * sin φ)) / cos φ) :=
      continuous_const.sub (continuous_E2c.comp ((continuous_const.mul
        ((continuous_id.mul continuous_const).min
          ((continuous_id.mul continuous_const).div_const _))).div_const _))
    exact hc.tendsto 1

/-! ### `V_D - C_D` at a moving threshold -/

open Finset in
/-- **`V_D - C_D ≤ εN_S`** at a moving threshold `0 < M(X) ≤ μX/log X`, for `X` large. -/
theorem VD_sub_CD_le_gen {S c₀ d₀ u₀ : ℤ} (hS : Squarefree S) (hS0 : 0 < S)
    (h0 : IsDeparture 1 S c₀ d₀ u₀) {μ : ℝ} (hμ : 0 < μ) {Mf : ℝ → ℝ}
    (hMf : ∀ᶠ X in atTop, 0 < Mf X ∧ Mf X ≤ μ * X / Real.log X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X in atTop, (VDcount 1 S X (Mf X) : ℝ) ≤
      CDcount 1 S X (Mf X) + ε * (departures 1 S X).card := by
  classical
  have hσ : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := Or.inl rfl
  obtain ⟨t₀, ht₀, η, hη, A₀, hA₀, hev⟩ := one_component_strong hS hS0 h0 hε
  have hc₀ : ∀ᶠ X in atTop, ((c₀, d₀, u₀) : ℤ × ℤ × ℤ) ∈ departures 1 S X := by
    filter_upwards [eventually_ge_atTop (c₀ : ℝ)] with X hX
    rw [mem_departures hσ hS0]
    exact ⟨h0, hX⟩
  have hc₀r : (0 : ℝ) < c₀ := by exact_mod_cast h0.pos_d.trans h0.lt_c
  have hL : Tendsto (fun X : ℝ => (Real.log X)⁻¹) atTop (𝓝 0) :=
    Real.tendsto_log_atTop.inv_tendsto_atTop
  have Esmall : ∀ᶠ X : ℝ in atTop,
      c₀ * A₀ * μ / (2 * t₀ ^ 2 * η) * (Real.log X)⁻¹ ≤ 1 := by
    have := hL.const_mul (c₀ * A₀ * μ / (2 * t₀ ^ 2 * η))
    rw [mul_zero] at this
    exact this.eventually_le_const one_pos
  filter_upwards [hev, hc₀, Esmall, eventually_gt_atTop 1, hMf] with X hX hx₀ hsm hX1 hMX
  have hX0 : 0 < X := by linarith
  have hlog : 0 < Real.log X := Real.log_pos hX1
  obtain ⟨A, hA, hcard, hprop⟩ := hX
  set M := Mf X with hM
  have hM0 : 0 < M := hMX.1
  set D := departures 1 S X with hD
  set G := graphD 1 S X M with hG
  have hsm' : c₀ * A₀ * M ≤ 2 * t₀ ^ 2 * η * X := by
    have e : c₀ * A₀ * (μ * X / Real.log X) / (2 * t₀ ^ 2 * η * X) =
        c₀ * A₀ * μ / (2 * t₀ ^ 2 * η) * (Real.log X)⁻¹ := by
      field_simp
    rw [← e, div_le_one (by positivity)] at hsm
    have : c₀ * A₀ * M ≤ c₀ * A₀ * (μ * X / Real.log X) :=
      mul_le_mul_of_nonneg_left hMX.2 (by positivity)
    linarith
  -- the non-isolated members of `A` are reachable from `x₀`
  have hreach : A.filter (fun x => ∃ y, G.Adj x y) ⊆
      D.filter (fun y => G.Reachable (c₀, d₀, u₀) y) := by
    intro x hx
    rw [mem_filter] at hx ⊢
    obtain ⟨hxA, y, hxy⟩ := hx
    refine ⟨hA hxA, ?_⟩
    obtain ⟨hxD, hyD, hne, hDxy⟩ := hxy
    obtain ⟨hτx, hcx, hcc⟩ := hprop x hxA
    obtain ⟨hx1, hx2⟩ := mem_departures_facts hxD
    obtain ⟨hy1, hy2⟩ := mem_departures_facts hyD
    have hyx : G.Adj y x := ⟨hyD, hxD, hne.symm, by rw [Dist_comm]; exact hDxy⟩
    by_cases hy : y = (c₀, d₀, u₀)
    · rw [← hy]
      exact hyx.reachable
    · -- `K₁(x, y) ≤ M/(2t₀)`
      have hτy : (0 : ℝ) ≤ (y.2.1 : ℝ) / y.1 := by
        have : (0 : ℝ) ≤ y.2.1 := by exact_mod_cast hy2
        have : (0 : ℝ) < y.1 := by exact_mod_cast hy1
        positivity
      have hK0 := K1_nonneg x y
      have hDeq := Dist_eq_K1 hx1 hy1 hx2 hy2
      have hK1 : 2 * t₀ * K1 x y ≤ M := by
        have : 2 * K1 x y * t₀ ≤ 2 * K1 x y * ((x.2.1 : ℝ) / x.1 + (y.2.1 : ℝ) / y.1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      -- `c_y ≤ A₀ K₁²/(ηX)`
      have hcy := hcc y hyD (fun h => hne h.symm)
      have hy1r : (0 : ℝ) ≤ y.1 := by exact_mod_cast hy1.le
      have k1 : η * X * y.1 ≤ A₀ * K1 x y ^ 2 :=
        le_trans (mul_le_mul_of_nonneg_right hcx hy1r) hcy
      have k2 : (2 * t₀) ^ 2 * (A₀ * K1 x y ^ 2) ≤ A₀ * M ^ 2 := by
        have : (2 * t₀ * K1 x y) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by positivity) hK1 2
        nlinarith
      -- `D(x₀, y) < 2c₀ c_y ≤ M`
      have hbase := K1_base_lt (c := y.1) (d := y.2.1) (u := y.2.2) h0
        ((mem_departures hσ hS0).1 hyD).1
      have hτ0 : (d₀ : ℝ) / c₀ < 1 := by
        rw [div_lt_one hc₀r]; exact_mod_cast h0.lt_c
      have hτy1 := tau_lt_one hyD
      have hD0 := Dist_eq_K1 (x := ((c₀, d₀, u₀) : ℤ × ℤ × ℤ)) (y := y)
        (h0.pos_d.trans h0.lt_c) hy1 h0.pos_d.le hy2
      simp only at hD0
      have hK0y := K1_nonneg ((c₀, d₀, u₀) : ℤ × ℤ × ℤ) y
      have k3 : Dist (c₀, d₀, u₀) y ≤ 2 * c₀ * y.1 := by
        rw [hD0]
        have : (d₀ : ℝ) / c₀ + (y.2.1 : ℝ) / y.1 ≤ 2 := by linarith
        calc 2 * K1 (c₀, d₀, u₀) y * ((d₀ : ℝ) / c₀ + (y.2.1 : ℝ) / y.1)
            ≤ 2 * K1 (c₀, d₀, u₀) y * 2 := mul_le_mul_of_nonneg_left this (by positivity)
          _ ≤ 2 * ((c₀ : ℝ) * y.1 / 2) * 2 := by
            have := hbase.le
            nlinarith
          _ = 2 * c₀ * y.1 := by ring
      have k4 : 2 * c₀ * y.1 ≤ M := by
        have hηX : 0 < η * X := by positivity
        have e1 : 2 * c₀ * y.1 * (η * X) * (2 * t₀) ^ 2 ≤ 2 * c₀ * (A₀ * M ^ 2) := by
          have := mul_le_mul_of_nonneg_left k1 (by positivity : (0 : ℝ) ≤ 2 * c₀)
          have := mul_le_mul_of_nonneg_left k2 (by positivity : (0 : ℝ) ≤ 2 * c₀)
          nlinarith
        have e2 : 2 * c₀ * (A₀ * M ^ 2) ≤ M * (2 * (2 * t₀ ^ 2 * η * X)) := by
          have := mul_le_mul_of_nonneg_left hsm' (by positivity : (0 : ℝ) ≤ 2 * M)
          nlinarith
        have e3 : 2 * c₀ * y.1 * ((η * X) * (2 * t₀) ^ 2) ≤ M * ((η * X) * (2 * t₀) ^ 2) := by
          nlinarith
        exact le_of_mul_le_mul_right e3 (by positivity)
      have hadj : G.Adj (c₀, d₀, u₀) y := ⟨hx₀, hyD, fun h => hy h.symm, k3.trans k4⟩
      exact hadj.reachable.trans hyx.reachable
  have hC : (D.filter (fun y => G.Reachable (c₀, d₀, u₀) y)).card ≤ CDcount 1 S X M := by
    unfold CDcount
    exact Finset.le_sup (f := fun x => (D.filter fun y => G.Reachable x y).card) hx₀
  have hV : D.filter (fun x => ∃ y, G.Adj x y) ⊆
      A.filter (fun x => ∃ y, G.Adj x y) ∪ (D \ A) := by
    intro x hx
    rw [mem_filter] at hx
    by_cases hxA : x ∈ A
    · exact mem_union_left _ (mem_filter.2 ⟨hxA, hx.2⟩)
    · exact mem_union_right _ (mem_sdiff.2 ⟨hx.1, hxA⟩)
  have hcardV : VDcount 1 S X M ≤
      (A.filter (fun x => ∃ y, G.Adj x y)).card + (D \ A).card := by
    unfold VDcount
    exact (Finset.card_le_card hV).trans (card_union_le _ _)
  have hsd := card_sdiff_add_card_eq_card hA
  have r1 : (VDcount 1 S X M : ℝ) ≤ CDcount 1 S X M + (D \ A).card := by
    have := (Finset.card_le_card hreach).trans hC
    have : VDcount 1 S X M ≤ CDcount 1 S X M + (D \ A).card := by omega
    exact_mod_cast this
  have r2 : ((D \ A).card : ℝ) + A.card = D.card := by exact_mod_cast hsd
  linarith


/-! ### Corollary 5.2 for the largest components -/

lemma VJcount_eq (S : ℤ) (X K μ : ℝ) :
    VJcount S X K μ = (open Classical in ((departures 1 S X).filter fun w =>
      (∃ y, (graphK 1 S X K).Adj w y) ∧ ∃ y, (graphD 1 S X μ).Adj w y).card) := by
  unfold VJcount; rfl

lemma Vcount_eq (S : ℤ) (X K : ℝ) :
    Vcount 1 S X K = (open Classical in ((departures 1 S X).filter fun w =>
      ∃ y, (graphK 1 S X K).Adj w y).card) := by
  unfold Vcount; rfl

lemma VDcount_eq (S : ℤ) (X μ : ℝ) :
    VDcount 1 S X μ = (open Classical in ((departures 1 S X).filter fun w =>
      ∃ y, (graphD 1 S X μ).Adj w y).card) := by
  unfold VDcount; rfl

open Classical in
/-- **Corollary 5.2 (the `30°` frontier), components**: for `0 < r < 1` with `F₊(z) = r`,
`λ = z/ν_S`, and any choice of largest components `C₁` of `G_K` at `K = K_r(X)` and `C_D` of
`G^D_μ` at `μ = Q_D(r)`, `|C₁ ∩ C_D|/N_S(X) → I_r = (r + 3B_r)/2`, with `A = β_S λ`,
`P(ϑ) = 1 - E₂(A/cos ϑ)` and `B_r = (2/π)∫₀^{π/6} P`. -/
theorem tendsto_inter_components {S c₀ d₀ u₀ : ℤ} (hS : Squarefree S) (hS0 : 0 < S)
    (h0 : IsDeparture 1 S c₀ d₀ u₀) {r z : ℝ} (hz : 0 < z) (hFz : Fsigma 1 z = r)
    {x₁ x₂ : ℝ → ℤ × ℤ × ℤ}
    (h₁ : ∀ᶠ X in atTop, ((departures 1 S X).filter fun y =>
      (graphK 1 S X (Kthr 1 S X r)).Reachable (x₁ X) y).card = Ccount 1 S X (Kthr 1 S X r))
    (h₂ : ∀ᶠ X in atTop, ((departures 1 S X).filter fun y =>
      (graphD 1 S X (QD S X r)).Reachable (x₂ X) y).card = CDcount 1 S X (QD S X r)) :
    Tendsto (fun X : ℝ => ((((departures 1 S X).filter fun y =>
        (graphK 1 S X (Kthr 1 S X r)).Reachable (x₁ X) y) ∩
        ((departures 1 S X).filter fun y =>
          (graphD 1 S X (QD S X r)).Reachable (x₂ X) y)).card : ℝ) /
        (departures 1 S X).card) atTop
      (𝓝 ((r + 3 * (2 / π * ∫ ϑ in (0 : ℝ)..π / 6,
        Pfront (betaS c₀ d₀ * (z / nuS 1 c₀ d₀)) ϑ)) / 2)) := by
  have hσ : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := Or.inl rfl
  have hν := nuS_pos hσ hS0 h0
  have hs2 : (0 : ℝ) < √2 := by positivity
  set lam := z / nuS 1 c₀ d₀ with hlamdef
  have hlam : 0 < lam := div_pos hz hν
  have hr : r = HS c₀ d₀ lam := by
    rw [← hFz, ← Fplus_eq_HS c₀ d₀ (lam := lam) (by positivity), hlamdef]
    congr 1
    field_simp
  set I := (r + 3 * (2 / π * ∫ ϑ in (0 : ℝ)..π / 6, Pfront (betaS c₀ d₀ * lam) ϑ)) / 2 with hI
  have hFJ : FJ c₀ d₀ lam (√2 * lam) = I := by
    rw [FJ_frontier c₀ d₀ hlam.le hν.le, ← hr]
  have hscale := tendsto_FJ_scale c₀ d₀ hlam.le (by positivity : (0 : ℝ) ≤ √2 * lam) hν.le
  rw [hFJ] at hscale
  have hN := tendsto_card_departures hσ hS hS0 h0
  have hK := tendsto_threshold hσ hS hS0 h0 hz hFz
  rw [← hlamdef] at hK
  have hQ := tendsto_QD hS hS0 h0 hz hFz
  have hQ' : √2 * z / nuS 1 c₀ d₀ = √2 * lam := by rw [hlamdef]; ring
  rw [hQ'] at hQ
  have hKo : Tendsto (fun X => (Kthr 1 S X r : ℝ) / X) atTop (𝓝 0) := by
    have h := hK.mul Real.tendsto_log_atTop.inv_tendsto_atTop
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with X hX
    have hL : 0 < Real.log X := Real.log_pos hX
    simp only [Pi.inv_apply]
    field_simp
  have hVC := tendsto_V_sub_C hσ hS hS0 h0 hKo
  -- the upper bound for `Q_D`, used for `V_D - C_D`
  have hQup : ∀ᶠ X in atTop, QD S X r * Real.log X / X < 2 * (√2 * lam) :=
    (tendsto_order.1 hQ).2 _ (by nlinarith [mul_pos hs2 hlam])
  have hQlow : ∀ᶠ X in atTop, √2 * lam / 2 < QD S X r * Real.log X / X :=
    (tendsto_order.1 hQ).1 _ (by nlinarith [mul_pos hs2 hlam])
  have hMf : ∀ᶠ X in atTop, 0 < QD S X r ∧ QD S X r ≤ 2 * (√2 * lam) * X / Real.log X := by
    filter_upwards [hQup, hQlow, eventually_gt_atTop 1] with X h1 h2 hX
    have hL := Real.log_pos hX
    have hX0 : 0 < X := by linarith
    rw [lt_div_iff₀ hX0] at h2
    rw [div_lt_iff₀ hX0] at h1
    constructor
    · have : 0 < √2 * lam / 2 * X := by positivity
      by_contra hc
      have hq := not_lt.1 hc
      nlinarith
    · rw [le_div_iff₀ hL]; linarith
  rw [tendsto_order]
  constructor
  · intro a ha
    set δ := (I - a) / 5 with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    have hev := hscale.eventually (Ioi_mem_nhds (show I - δ < I by linarith))
    have hev' : ∀ᶠ t in 𝓝[<] (1 : ℝ),
        I - δ < FJ c₀ d₀ (t * lam) (t * (√2 * lam)) ∧ 1 / 2 < t :=
      (hev.and (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ := (hev'.and self_mem_nhdsWithin).exists
    have ht3' : t < 1 := ht3
    have ht0 : 0 < t := by linarith
    have htl : t * lam < lam := by nlinarith
    have htm : t * (√2 * lam) < √2 * lam := by nlinarith [mul_pos hs2 hlam]
    have hJ := tendsto_VJ hS hS0 h0 (lam := t * lam) (μ := t * (√2 * lam)) (by positivity)
      (by positivity)
    have hVD := VD_sub_CD_le_gen hS hS0 h0 (μ := 2 * (√2 * lam)) (by positivity) hMf hδ0
    filter_upwards [h₁, h₂, (tendsto_order.1 hJ).1 (FJ c₀ d₀ (t * lam) (t * (√2 * lam)) - δ)
      (by linarith), (tendsto_order.1 hVC).2 δ hδ0, hVD, hN.eventually_ge_atTop (2 / δ),
      (tendsto_order.1 hK).1 _ htl, (tendsto_order.1 hQ).1 _ htm, eventually_gt_atTop 1]
      with X e1 e2 eJ eVC eVD eN eK eQ hX
    have hL := Real.log_pos hX
    have hX0 : 0 < X := by linarith
    have hNpos : (0 : ℝ) < (departures 1 S X).card := lt_of_lt_of_le (by positivity) eN
    have hδN : 2 ≤ δ * (departures 1 S X).card := by
      rw [div_le_iff₀ hδ0] at eN; linarith
    -- monotonicity
    have hKm : ((⌊t * lam * X / Real.log X⌋₊ : ℕ) : ℝ) ≤ (Kthr 1 S X r : ℝ) := by
      refine (Nat.floor_le (by positivity)).trans ?_
      rw [lt_div_iff₀ hX0] at eK
      rw [div_le_iff₀ hL]; linarith
    have hQm : t * (√2 * lam) * X / Real.log X ≤ QD S X r := by
      rw [lt_div_iff₀ hX0] at eQ
      rw [div_le_iff₀ hL]; linarith
    have hmono := VJcount_mono S X hKm hQm
    have hge := inter_comp_ge (graphK 1 S X (Kthr 1 S X r)) (graphD 1 S X (QD S X r))
      (departures 1 S X) (x₁ X) (x₂ X)
    rw [e1, e2, ← VJcount_eq, ← Vcount_eq, ← VDcount_eq] at hge
    have hmono' : (VJcount S X ⌊t * lam * X / Real.log X⌋₊ (t * (√2 * lam) * X / Real.log X) : ℝ) ≤
        VJcount S X (Kthr 1 S X r) (QD S X r) := by exact_mod_cast hmono
    rw [lt_div_iff₀ hNpos] at eJ
    rw [div_lt_iff₀ hNpos] at eVC
    rw [lt_div_iff₀ hNpos]
    have hI2 : (I - 2 * δ) * (departures 1 S X).card ≤
        (FJ c₀ d₀ (t * lam) (t * (√2 * lam)) - δ) * (departures 1 S X).card :=
      mul_le_mul_of_nonneg_right (by linarith) hNpos.le
    have ha' : a = I - 5 * δ := by rw [hδ]; ring
    rw [ha']
    nlinarith
  · intro b hb
    set δ := (b - I) / 4 with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    have hev := hscale.eventually (Iio_mem_nhds (show I < I + δ by linarith))
    have hev' : ∀ᶠ t in 𝓝[>] (1 : ℝ),
        FJ c₀ d₀ (t * lam) (t * (√2 * lam)) < I + δ :=
      hev.filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ht1, ht3⟩ := (hev'.and self_mem_nhdsWithin).exists
    have ht3' : 1 < t := ht3
    have ht0 : 0 < t := by linarith
    have htl : lam < t * lam := by nlinarith
    have htm : √2 * lam < t * (√2 * lam) := by nlinarith [mul_pos hs2 hlam]
    have hJ := tendsto_VJ hS hS0 h0 (lam := t * lam) (μ := t * (√2 * lam)) (by positivity)
      (by positivity)
    filter_upwards [(tendsto_order.1 hJ).2 (FJ c₀ d₀ (t * lam) (t * (√2 * lam)) + δ)
      (by linarith), hN.eventually_ge_atTop (2 / δ),
      (tendsto_order.1 hK).2 _ htl, (tendsto_order.1 hQ).2 _ htm, eventually_gt_atTop 1]
      with X eJ eN eK eQ hX
    have hL := Real.log_pos hX
    have hX0 : 0 < X := by linarith
    have hNpos : (0 : ℝ) < (departures 1 S X).card := lt_of_lt_of_le (by positivity) eN
    have hδN : 2 ≤ δ * (departures 1 S X).card := by
      rw [div_le_iff₀ hδ0] at eN; linarith
    have hKm : (Kthr 1 S X r : ℝ) ≤ ((⌊t * lam * X / Real.log X⌋₊ : ℕ) : ℝ) := by
      have : (Kthr 1 S X r : ℝ) ≤ t * lam * X / Real.log X := by
        rw [div_lt_iff₀ hX0] at eK
        rw [le_div_iff₀ hL]; linarith
      exact_mod_cast Nat.le_floor this
    have hQm : QD S X r ≤ t * (√2 * lam) * X / Real.log X := by
      rw [div_lt_iff₀ hX0] at eQ
      rw [le_div_iff₀ hL]; linarith
    have hmono := VJcount_mono S X hKm hQm
    have hle := inter_comp_le (graphK 1 S X (Kthr 1 S X r)) (graphD 1 S X (QD S X r))
      (departures 1 S X) (x₁ X) (x₂ X)
    rw [← VJcount_eq] at hle
    have hle' : ((((departures 1 S X).filter fun y =>
        (graphK 1 S X (Kthr 1 S X r)).Reachable (x₁ X) y) ∩
        ((departures 1 S X).filter fun y =>
          (graphD 1 S X (QD S X r)).Reachable (x₂ X) y)).card : ℝ) ≤
        VJcount S X ⌊t * lam * X / Real.log X⌋₊ (t * (√2 * lam) * X / Real.log X) + 2 := by
      exact_mod_cast hle.trans (Nat.add_le_add_right hmono 2)
    rw [div_lt_iff₀ hNpos] at eJ
    rw [div_lt_iff₀ hNpos]
    have hI2 : (FJ c₀ d₀ (t * lam) (t * (√2 * lam)) + δ) * (departures 1 S X).card ≤
        (I + 2 * δ) * (departures 1 S X).card :=
      mul_le_mul_of_nonneg_right (by linarith) hNpos.le
    have hb' : b = I + 4 * δ := by rw [hδ]; ring
    rw [hb']
    nlinarith

/-! ### The sizes of the two components and their symmetric difference -/

lemma tendsto_Fsigma_scale {z : ℝ} (hz : 0 < z) :
    Tendsto (fun t : ℝ => Fsigma 1 (t * z)) (𝓝 1) (𝓝 (Fsigma 1 z)) := by
  have hc : ContinuousAt (Fsigma 1) z :=
    (continuousOn_Fsigma (Or.inl rfl)).continuousAt (Ici_mem_nhds hz)
  have h : Tendsto (fun t : ℝ => t * z) (𝓝 1) (𝓝 z) := by
    have := (tendsto_id (x := (𝓝 (1 : ℝ)))).mul_const z
    rwa [one_mul] at this
  exact hc.tendsto.comp h

/-- `∃ t < 1` (resp. `t > 1`) with `F₊(tz)` on the right side of a bound `≠ r`. -/
lemma exists_scale_lt {z a : ℝ} (hz : 0 < z) (ha : a < Fsigma 1 z) :
    ∃ t, 1 / 2 < t ∧ t < 1 ∧ a < Fsigma 1 (t * z) := by
  have hev := (tendsto_Fsigma_scale hz).eventually (Ioi_mem_nhds ha)
  have hev' : ∀ᶠ t in 𝓝[<] (1 : ℝ), a < Fsigma 1 (t * z) ∧ 1 / 2 < t :=
    (hev.and (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ⟨h1, h2⟩, h3⟩ := (hev'.and self_mem_nhdsWithin).exists
  exact ⟨t, h2, h3, h1⟩

lemma exists_scale_gt {z b : ℝ} (hz : 0 < z) (hb : Fsigma 1 z < b) :
    ∃ t, 1 < t ∧ Fsigma 1 (t * z) < b := by
  have hev := (tendsto_Fsigma_scale hz).eventually (Iio_mem_nhds hb)
  have hev' : ∀ᶠ t in 𝓝[>] (1 : ℝ), Fsigma 1 (t * z) < b := hev.filter_mono nhdsWithin_le_nhds
  obtain ⟨t, h1, h3⟩ := (hev'.and self_mem_nhdsWithin).exists
  exact ⟨t, h3, h1⟩

/-- **The largest component at `K_r`**: `C(K_r(X))/N_S(X) → r` (`σ = +`). -/
theorem tendsto_C_Kthr {S c₀ d₀ u₀ : ℤ} (hS : Squarefree S) (hS0 : 0 < S)
    (h0 : IsDeparture 1 S c₀ d₀ u₀) {r z : ℝ} (hz : 0 < z) (hFz : Fsigma 1 z = r) :
    Tendsto (fun X : ℝ => (Ccount 1 S X (Kthr 1 S X r) : ℝ) / (departures 1 S X).card) atTop
      (𝓝 r) := by
  have hσ : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := Or.inl rfl
  have hν := nuS_pos hσ hS0 h0
  set lam := z / nuS 1 c₀ d₀ with hlamdef
  have hlam : 0 < lam := div_pos hz hν
  have hνl : ∀ t : ℝ, nuS 1 c₀ d₀ * (t * lam) = t * z := fun t => by
    rw [hlamdef]; field_simp
  have hN := tendsto_card_departures hσ hS hS0 h0
  have hK := tendsto_threshold hσ hS hS0 h0 hz hFz
  rw [← hlamdef] at hK
  rw [tendsto_order]
  constructor
  · intro a ha
    rw [← hFz] at ha
    obtain ⟨t, ht0, ht1, hta⟩ := exists_scale_lt hz ha
    have hC := tendsto_C_of_degreeLaw hσ hS hS0 h0 (degreeLawV hσ hS hS0 h0)
      (lam := t * lam) (by positivity)
    rw [hνl] at hC
    filter_upwards [(tendsto_order.1 hC).1 a hta, (tendsto_order.1 hK).1 (t * lam)
      (by nlinarith), hN.eventually_gt_atTop 0, eventually_gt_atTop 1] with X e1 e2 hNX hX
    have hL := Real.log_pos hX
    have hX0 : 0 < X := by linarith
    have hm : ((⌊t * lam * X / Real.log X⌋₊ : ℕ) : ℝ) ≤ (Kthr 1 S X r : ℝ) := by
      refine (Nat.floor_le (by positivity)).trans ?_
      rw [lt_div_iff₀ hX0] at e2
      rw [div_le_iff₀ hL]; linarith
    have := Ccount_mono 1 S X hm
    have h' : (Ccount 1 S X (⌊t * lam * X / Real.log X⌋₊ : ℕ) : ℝ) ≤
        Ccount 1 S X (Kthr 1 S X r) := by exact_mod_cast this
    exact lt_of_lt_of_le e1 (div_le_div_of_nonneg_right h' hNX.le)
  · intro b hb
    rw [← hFz] at hb
    obtain ⟨t, ht1, htb⟩ := exists_scale_gt hz hb
    have hC := tendsto_C_of_degreeLaw hσ hS hS0 h0 (degreeLawV hσ hS hS0 h0)
      (lam := t * lam) (by positivity)
    rw [hνl] at hC
    filter_upwards [(tendsto_order.1 hC).2 b htb, (tendsto_order.1 hK).2 (t * lam)
      (by nlinarith), hN.eventually_gt_atTop 0, eventually_gt_atTop 1] with X e1 e2 hNX hX
    have hL := Real.log_pos hX
    have hX0 : 0 < X := by linarith
    have hm : (Kthr 1 S X r : ℝ) ≤ ((⌊t * lam * X / Real.log X⌋₊ : ℕ) : ℝ) := by
      have : (Kthr 1 S X r : ℝ) ≤ t * lam * X / Real.log X := by
        rw [div_lt_iff₀ hX0] at e2
        rw [le_div_iff₀ hL]; linarith
      exact_mod_cast Nat.le_floor this
    have := Ccount_mono 1 S X hm
    have h' : (Ccount 1 S X (Kthr 1 S X r) : ℝ) ≤
        Ccount 1 S X (⌊t * lam * X / Real.log X⌋₊ : ℕ) := by exact_mod_cast this
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right h' hNX.le) e1

/-- **The largest component of `G^D` at `Q_D(r)`**: `C_D(Q_D(r))/N_S(X) → r` (`σ = +`). -/
theorem tendsto_CD_QD {S c₀ d₀ u₀ : ℤ} (hS : Squarefree S) (hS0 : 0 < S)
    (h0 : IsDeparture 1 S c₀ d₀ u₀) {r z : ℝ} (hz : 0 < z) (hFz : Fsigma 1 z = r) :
    Tendsto (fun X : ℝ => (CDcount 1 S X (QD S X r) : ℝ) / (departures 1 S X).card) atTop
      (𝓝 r) := by
  have hσ : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := Or.inl rfl
  have hν := nuS_pos hσ hS0 h0
  have hs2 : (0 : ℝ) < √2 := by positivity
  set lam := z / nuS 1 c₀ d₀ with hlamdef
  have hlam : 0 < lam := div_pos hz hν
  have hH : ∀ t : ℝ, 0 < t → HS c₀ d₀ (t * (√2 * lam) / √2) = Fsigma 1 (t * z) := fun t ht => by
    rw [show t * (√2 * lam) / √2 = t * lam by field_simp,
      ← Fplus_eq_HS c₀ d₀ (lam := t * lam) (by positivity)]
    congr 1
    rw [hlamdef]; field_simp
  have hN := tendsto_card_departures hσ hS hS0 h0
  have hQ := tendsto_QD hS hS0 h0 hz hFz
  have hQ' : √2 * z / nuS 1 c₀ d₀ = √2 * lam := by rw [hlamdef]; ring
  rw [hQ'] at hQ
  rw [tendsto_order]
  constructor
  · intro a ha
    rw [← hFz] at ha
    obtain ⟨t, ht0, ht1, hta⟩ := exists_scale_lt hz ha
    have hC := tendsto_CD_HS hS hS0 h0 (μ := t * (√2 * lam)) (by positivity)
    rw [hH t (by linarith)] at hC
    filter_upwards [(tendsto_order.1 hC).1 a hta, (tendsto_order.1 hQ).1 (t * (√2 * lam))
      (by nlinarith [mul_pos hs2 hlam]), hN.eventually_gt_atTop 0, eventually_gt_atTop 1]
      with X e1 e2 hNX hX
    have hL := Real.log_pos hX
    have hX0 : 0 < X := by linarith
    have hm : t * (√2 * lam) * X / Real.log X ≤ QD S X r := by
      rw [lt_div_iff₀ hX0] at e2
      rw [div_le_iff₀ hL]; linarith
    have := CDcount_mono 1 S X hm
    have h' : (CDcount 1 S X (t * (√2 * lam) * X / Real.log X) : ℝ) ≤
        CDcount 1 S X (QD S X r) := by exact_mod_cast this
    exact lt_of_lt_of_le e1 (div_le_div_of_nonneg_right h' hNX.le)
  · intro b hb
    rw [← hFz] at hb
    obtain ⟨t, ht1, htb⟩ := exists_scale_gt hz hb
    have hC := tendsto_CD_HS hS hS0 h0 (μ := t * (√2 * lam)) (by positivity)
    rw [hH t (by linarith)] at hC
    filter_upwards [(tendsto_order.1 hC).2 b htb, (tendsto_order.1 hQ).2 (t * (√2 * lam))
      (by nlinarith [mul_pos hs2 hlam]), hN.eventually_gt_atTop 0, eventually_gt_atTop 1]
      with X e1 e2 hNX hX
    have hL := Real.log_pos hX
    have hX0 : 0 < X := by linarith
    have hm : QD S X r ≤ t * (√2 * lam) * X / Real.log X := by
      rw [div_lt_iff₀ hX0] at e2
      rw [le_div_iff₀ hL]; linarith
    have := CDcount_mono 1 S X hm
    have h' : (CDcount 1 S X (QD S X r) : ℝ) ≤
        CDcount 1 S X (t * (√2 * lam) * X / Real.log X) := by exact_mod_cast this
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right h' hNX.le) e1

open Classical in
/-- **Corollary 5.2, the two components differ**: for any largest components `C₁` (at `K_r`)
and `C_D` (at `Q_D(r)`), `|C₁ Δ C_D|/N_S(X) = (|C₁ \ C_D| + |C_D \ C₁|)/N_S(X) → 2(r - I_r) > 0`. -/
theorem tendsto_symmDiff_components {S c₀ d₀ u₀ : ℤ} (hS : Squarefree S) (hS0 : 0 < S)
    (h0 : IsDeparture 1 S c₀ d₀ u₀) {r z : ℝ} (hz : 0 < z) (hFz : Fsigma 1 z = r)
    {x₁ x₂ : ℝ → ℤ × ℤ × ℤ}
    (h₁ : ∀ᶠ X in atTop, ((departures 1 S X).filter fun y =>
      (graphK 1 S X (Kthr 1 S X r)).Reachable (x₁ X) y).card = Ccount 1 S X (Kthr 1 S X r))
    (h₂ : ∀ᶠ X in atTop, ((departures 1 S X).filter fun y =>
      (graphD 1 S X (QD S X r)).Reachable (x₂ X) y).card = CDcount 1 S X (QD S X r)) :
    Tendsto (fun X : ℝ => ((((departures 1 S X).filter fun y =>
        (graphK 1 S X (Kthr 1 S X r)).Reachable (x₁ X) y) \
        ((departures 1 S X).filter fun y =>
          (graphD 1 S X (QD S X r)).Reachable (x₂ X) y)).card +
        (((departures 1 S X).filter fun y =>
          (graphD 1 S X (QD S X r)).Reachable (x₂ X) y) \
        ((departures 1 S X).filter fun y =>
          (graphK 1 S X (Kthr 1 S X r)).Reachable (x₁ X) y)).card : ℝ) /
        (departures 1 S X).card) atTop
      (𝓝 (2 * (r - (r + 3 * (2 / π * ∫ ϑ in (0 : ℝ)..π / 6,
        Pfront (betaS c₀ d₀ * (z / nuS 1 c₀ d₀)) ϑ)) / 2))) ∧
    0 < 2 * (r - (r + 3 * (2 / π * ∫ ϑ in (0 : ℝ)..π / 6,
        Pfront (betaS c₀ d₀ * (z / nuS 1 c₀ d₀)) ϑ)) / 2) := by
  have hσ : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := Or.inl rfl
  have hν := nuS_pos hσ hS0 h0
  have hpi := Real.pi_pos
  have hβ : 0 < betaS c₀ d₀ := by unfold betaS; positivity
  have hlam : 0 < z / nuS 1 c₀ d₀ := div_pos hz hν
  have hr : r = HS c₀ d₀ (z / nuS 1 c₀ d₀) := by
    rw [← hFz, ← Fplus_eq_HS c₀ d₀ (lam := z / nuS 1 c₀ d₀) (by positivity)]
    congr 1
    field_simp
  refine ⟨?_, ?_⟩
  · have hC1 := tendsto_C_Kthr hS hS0 h0 hz hFz
    have hC2 := tendsto_CD_QD hS hS0 h0 hz hFz
    have hI := tendsto_inter_components hS hS0 h0 hz hFz h₁ h₂
    have h := (hC1.add hC2).sub (hI.const_mul 2)
    have e : r + r - 2 * ((r + 3 * (2 / π * ∫ ϑ in (0 : ℝ)..π / 6,
        Pfront (betaS c₀ d₀ * (z / nuS 1 c₀ d₀)) ϑ)) / 2) =
        2 * (r - (r + 3 * (2 / π * ∫ ϑ in (0 : ℝ)..π / 6,
          Pfront (betaS c₀ d₀ * (z / nuS 1 c₀ d₀)) ϑ)) / 2) := by ring
    rw [e] at h
    refine h.congr' ?_
    filter_upwards [h₁, h₂] with X e1 e2
    set A := (departures 1 S X).filter fun y => (graphK 1 S X (Kthr 1 S X r)).Reachable (x₁ X) y
    set B := (departures 1 S X).filter fun y => (graphD 1 S X (QD S X r)).Reachable (x₂ X) y
    have k1 := Finset.card_sdiff_add_card_inter A B
    have k2 := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm B A] at k2
    have k1' : ((A \ B).card : ℝ) + (A ∩ B).card = A.card := by exact_mod_cast k1
    have k2' : ((B \ A).card : ℝ) + (A ∩ B).card = B.card := by exact_mod_cast k2
    rw [← e1, ← e2]
    have hAB : ((A \ B).card : ℝ) + (B \ A).card = A.card + B.card - 2 * (A ∩ B).card := by
      linarith
    rw [hAB]
    ring
  · rw [hr]
    have := frontier_symmDiff_pos (mul_pos hβ hlam)
    rw [HS_eq_integral_Pfront c₀ d₀ (mul_pos hβ hlam).le]
    exact this

end ConicFarey
