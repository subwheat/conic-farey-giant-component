import ConicFarey.FPlus

/-!
# Brick Q20: the graph `G^D_μ` of §5 (positive traces), vertex sandwich and limit function

`D(x, x') = |d²c'² - d'²c²|/(cc') = 2K₁(x, x')(τ + τ')`, `τ = d/c`.  The graph `G^D_μ` has the
edges `D ≤ μ`; `V_D(μ)` counts its non-isolated departures.

* `Dist_eq_K1`, `tau_sub_tau`: `D = 2K₁(τ + τ')` and `|τ - τ'| = 2K₁/(cc')`;
* `K1_le_of_Dist_le`, `Dist_le_of_K1_le`: the two deterministic inclusions between `D`-edges
  and `K₁`-edges at a vertex of large `c` (the neighbours have `τ' = τ + O(1/log X)`);
* `tauOf_lt`: for `σ = +`, `τ(θ)` is increasing on `Θ`;
* `tau_param`, `c_param_ge`: `d/c = τ(p/q)` and `c ≥ q² C₀(p/q)/(2|Δ|)` for `param(q, p)`;
* `FD`: the limit function `F_D(μ) = ∫_{I₊} f₊(x)(1 - E₂(2ν_S μ f₊(x)/(4(1 - 2x)))) dx`;
  `nu_mul_FD`, `nu_mul_one_sub_FD`: its integral over `Θ`; `FD_eq_HD`, `FD_eq_HS`:
  `F_D(μ) = H_D(μ) = H_S(μ/√2)` (Corollary 5.1).
-/

open Set Filter Topology Real MeasureTheory

namespace ConicFarey

/-! ### The distance `D` and the graph `G^D_μ` -/

/-- `D(x, x') = |d²c'² - d'²c²|/(cc')`. -/
noncomputable def Dist (x y : ℤ × ℤ × ℤ) : ℝ :=
  |((x.2.1 ^ 2 * y.1 ^ 2 - y.2.1 ^ 2 * x.1 ^ 2 : ℤ) : ℝ)| / ((x.1 : ℝ) * y.1)

lemma Dist_comm (x y : ℤ × ℤ × ℤ) : Dist x y = Dist y x := by
  unfold Dist
  push_cast
  rw [abs_sub_comm, mul_comm (y.1 : ℝ)]

/-- The graph `G^D_μ` on the departures with `c ≤ X`. -/
noncomputable def graphD (σ S : ℤ) (X μ : ℝ) : SimpleGraph (ℤ × ℤ × ℤ) where
  Adj x y := x ∈ departures σ S X ∧ y ∈ departures σ S X ∧ x ≠ y ∧ Dist x y ≤ μ
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.1.symm, by rw [Dist_comm]; exact h.2.2.2⟩⟩
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

/-- The degree of `x` in `G^D_μ`. -/
noncomputable def degD (σ S : ℤ) (X μ : ℝ) (x : ℤ × ℤ × ℤ) : ℕ := by
  classical
  exact ((departures σ S X).filter fun y => (graphD σ S X μ).Adj x y).card

/-- `V_D(μ)`: the number of non-isolated departures of `G^D_μ`. -/
noncomputable def VDcount (σ S : ℤ) (X μ : ℝ) : ℕ := by
  classical
  exact ((departures σ S X).filter fun x => ∃ y, (graphD σ S X μ).Adj x y).card

lemma degD_eq_zero_iff (σ S : ℤ) (X μ : ℝ) (x : ℤ × ℤ × ℤ) :
    degD σ S X μ x = 0 ↔ ¬∃ y, (graphD σ S X μ).Adj x y := by
  classical
  unfold degD
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · rintro h ⟨y, hy⟩; exact h hy.2.1 hy
  · intro h y _ hy; exact h ⟨y, hy⟩

/-- `V_D` counted on the parameters. -/
lemma VDcount_eq_paramSet {σ S c₀ d₀ u₀ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : Squarefree S)
    (hS0 : 0 < S) (h0 : IsDeparture σ S c₀ d₀ u₀) {m : ℝ} (hm : 0 < m)
    (hg : ∀ θ ∈ Set.Icc (sInf (Theta c₀ d₀)) (sSup (Theta c₀ d₀)), m ≤ C0 c₀ d₀ θ)
    {X : ℝ} (hX : 1 ≤ m * X) (μ : ℝ) :
    VDcount σ S X μ = ((paramSet c₀ d₀ X).filter
      (fun t => degD σ S X μ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) ≠ 0)).card := by
  classical
  have hb := paramSet_bijOn hσ hS hS0 h0 hm hg hX
  unfold VDcount
  symm
  apply Finset.card_nbij (fun x : ℕ × ℤ => param c₀ d₀ u₀ ((x.1 : ℤ), x.2))
  · intro t ht
    rw [Finset.mem_coe, Finset.mem_filter] at ht ⊢
    refine ⟨hb.mapsTo ht.1, ?_⟩
    by_contra hne
    exact ht.2 ((degD_eq_zero_iff _ _ _ _ _).2 hne)
  · exact hb.injOn.mono (fun t ht => (Finset.mem_filter.1 ht).1)
  · intro y hy
    rw [Finset.mem_coe, Finset.mem_filter] at hy
    obtain ⟨t, ht, rfl⟩ := hb.surjOn hy.1
    refine ⟨t, ?_, rfl⟩
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨ht, fun h0' => ((degD_eq_zero_iff _ _ _ _ _).1 h0') hy.2⟩

/-! ### `D = 2K₁(τ + τ')` and the vertex sandwich -/

lemma K1_nonneg (x y : ℤ × ℤ × ℤ) : 0 ≤ K1 x y := by
  unfold K1; positivity

/-- `D = 2K₁(τ + τ')`. -/
lemma Dist_eq_K1 {x y : ℤ × ℤ × ℤ} (hc : 0 < x.1) (hc' : 0 < y.1) (hd : 0 ≤ x.2.1)
    (hd' : 0 ≤ y.2.1) :
    Dist x y = 2 * K1 x y * ((x.2.1 : ℝ) / x.1 + (y.2.1 : ℝ) / y.1) := by
  have h1 : (0 : ℝ) < x.1 := by exact_mod_cast hc
  have h2 : (0 : ℝ) < y.1 := by exact_mod_cast hc'
  have h3 : (0 : ℝ) ≤ x.2.1 := by exact_mod_cast hd
  have h4 : (0 : ℝ) ≤ y.2.1 := by exact_mod_cast hd'
  unfold Dist
  push_cast
  apply D_eq h1 h2 h3 h4
  unfold K1; push_cast; ring

/-- `|τ - τ'| = 2K₁/(cc')`. -/
lemma tau_sub_tau {x y : ℤ × ℤ × ℤ} (hc : 0 < x.1) (hc' : 0 < y.1) :
    |(x.2.1 : ℝ) / x.1 - (y.2.1 : ℝ) / y.1| = 2 * K1 x y / ((x.1 : ℝ) * y.1) := by
  have h1 : (0 : ℝ) < x.1 := by exact_mod_cast hc
  have h2 : (0 : ℝ) < y.1 := by exact_mod_cast hc'
  have e : (x.2.1 : ℝ) / x.1 - (y.2.1 : ℝ) / y.1 =
      ((x.2.1 : ℝ) * y.1 - y.2.1 * x.1) / ((x.1 : ℝ) * y.1) := by
    field_simp
  rw [e, abs_div, abs_of_pos (mul_pos h1 h2)]
  unfold K1; push_cast; ring

/-- **A `D`-edge is a `K₁`-edge** at a vertex with `τ ≥ t` and `c` large:
if `D ≤ M`, `M/(tc) ≤ η` and `2t > η`, then `K₁ ≤ M/(2(2t - η))`. -/
lemma K1_le_of_Dist_le {x y : ℤ × ℤ × ℤ} (hc : 0 < x.1) (hc' : 0 < y.1) (hd : 0 ≤ x.2.1)
    (hd' : 0 ≤ y.2.1) {M t η : ℝ} (hM : Dist x y ≤ M) (ht : 0 < t)
    (htx : t ≤ (x.2.1 : ℝ) / x.1) (hη : M / (t * x.1) ≤ η) (h2 : 0 < 2 * t - η) :
    K1 x y ≤ M / (2 * (2 * t - η)) := by
  have h1 : (0 : ℝ) < x.1 := by exact_mod_cast hc
  have h1' : (1 : ℝ) ≤ y.1 := by exact_mod_cast hc'
  have h4 : (0 : ℝ) ≤ y.2.1 / y.1 := by
    have : (0 : ℝ) ≤ y.2.1 := by exact_mod_cast hd'
    positivity
  have hK := K1_nonneg x y
  set τ := (x.2.1 : ℝ) / x.1 with hτ
  set τ' := (y.2.1 : ℝ) / y.1 with hτ'
  set K := K1 x y with hKdef
  have hD := Dist_eq_K1 hc hc' hd hd'
  rw [← hτ, ← hτ', ← hKdef] at hD
  -- `2Kt ≤ M`
  have hKt : 2 * K * t ≤ M := by
    have : 2 * K * t ≤ 2 * K * (τ + τ') :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  -- `|τ - τ'| ≤ η`
  have hdiff : |τ - τ'| ≤ η := by
    rw [hτ, hτ', tau_sub_tau hc hc']
    have k1 : 2 * K / ((x.1 : ℝ) * y.1) ≤ 2 * K / x.1 := by
      apply div_le_div_of_nonneg_left (by positivity) h1
      nlinarith
    have k2 : 2 * K / x.1 ≤ M / (t * x.1) := by
      rw [div_le_div_iff₀ h1 (by positivity)]
      nlinarith
    linarith
  have hsum : 2 * t - η ≤ τ + τ' := by
    have := (abs_le.1 hdiff).2
    linarith
  have hK2 : 2 * K * (2 * t - η) ≤ M := by
    have : 2 * K * (2 * t - η) ≤ 2 * K * (τ + τ') :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    linarith
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **A `K₁`-edge is a `D`-edge** at a vertex with `τ ≤ t` and `c` large:
if `K₁ ≤ K` and `2K/c ≤ η`, then `D ≤ 2K(2t + η)`. -/
lemma Dist_le_of_K1_le {x y : ℤ × ℤ × ℤ} (hc : 0 < x.1) (hc' : 0 < y.1) (hd : 0 ≤ x.2.1)
    (hd' : 0 ≤ y.2.1) {K t η : ℝ} (hK : K1 x y ≤ K) (htx : (x.2.1 : ℝ) / x.1 ≤ t)
    (hη : 2 * K / x.1 ≤ η) : Dist x y ≤ 2 * K * (2 * t + η) := by
  have h1 : (0 : ℝ) < x.1 := by exact_mod_cast hc
  have h1' : (1 : ℝ) ≤ y.1 := by exact_mod_cast hc'
  have h3 : (0 : ℝ) ≤ x.2.1 / x.1 := by
    have : (0 : ℝ) ≤ x.2.1 := by exact_mod_cast hd
    positivity
  have h4 : (0 : ℝ) ≤ y.2.1 / y.1 := by
    have : (0 : ℝ) ≤ y.2.1 := by exact_mod_cast hd'
    positivity
  have hK0 := K1_nonneg x y
  have hD := Dist_eq_K1 hc hc' hd hd'
  set τ := (x.2.1 : ℝ) / x.1 with hτ
  set τ' := (y.2.1 : ℝ) / y.1 with hτ'
  have hdiff : |τ - τ'| ≤ η := by
    rw [hτ, hτ', tau_sub_tau hc hc']
    have k1 : 2 * K1 x y / ((x.1 : ℝ) * y.1) ≤ 2 * K1 x y / x.1 := by
      apply div_le_div_of_nonneg_left (by positivity) h1
      nlinarith
    have k2 : 2 * K1 x y / x.1 ≤ 2 * K / x.1 :=
      div_le_div_of_nonneg_right (by linarith) h1.le
    linarith
  have hsum : τ + τ' ≤ 2 * t + η := by
    have := (abs_le.1 hdiff).1
    linarith
  rw [hD]
  have hK' : 0 ≤ K := hK0.trans hK
  calc 2 * K1 x y * (τ + τ') ≤ 2 * K * (τ + τ') :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ 2 * K * (2 * t + η) := mul_le_mul_of_nonneg_left hsum (by positivity)

/-! ### `τ` along `Θ` and on the parametrisation -/

/-- For `σ = +` (`Δ > 0`), `τ(θ)` is increasing on `Θ`. -/
lemma tauOf_lt {c₀ d₀ θ θ' : ℝ} (hΔ : 0 < c₀ ^ 2 - 2 * d₀ ^ 2) (hθ : θ ∈ Theta c₀ d₀)
    (hθ' : θ' ∈ Theta c₀ d₀) (hlt : θ < θ') : tauOf c₀ d₀ θ < tauOf c₀ d₀ θ' := by
  obtain ⟨a1, a2, a3⟩ := hθ
  obtain ⟨b1, b2, b3⟩ := hθ'
  have hC : 0 < C0 c₀ d₀ θ := by linarith
  have hC' : 0 < C0 c₀ d₀ θ' := by linarith
  have h12 : 0 < 1 - 2 * θ * θ' := by nlinarith [sq_nonneg (θ - θ')]
  have hx := cross_real c₀ d₀ θ θ'
  have hneg : D0 c₀ d₀ θ * C0 c₀ d₀ θ' - D0 c₀ d₀ θ' * C0 c₀ d₀ θ < 0 := by
    rw [hx]
    have : 0 < 2 * (c₀ ^ 2 - 2 * d₀ ^ 2) * (1 - 2 * θ * θ') := by positivity
    nlinarith
  unfold tauOf
  rw [div_lt_div_iff₀ hC hC']
  linarith

lemma tauOf_le {c₀ d₀ θ θ' : ℝ} (hΔ : 0 < c₀ ^ 2 - 2 * d₀ ^ 2) (hθ : θ ∈ Theta c₀ d₀)
    (hθ' : θ' ∈ Theta c₀ d₀) (hle : θ ≤ θ') : tauOf c₀ d₀ θ ≤ tauOf c₀ d₀ θ' := by
  rcases hle.lt_or_eq with h | h
  · exact (tauOf_lt hΔ hθ hθ' h).le
  · rw [h]

lemma tauOf_pos {c₀ d₀ θ : ℝ} (hθ : θ ∈ Theta c₀ d₀) : 0 < tauOf c₀ d₀ θ := by
  obtain ⟨-, a2, a3⟩ := hθ
  unfold tauOf
  exact div_pos a2 (by linarith)

/-- `d/c = τ(p/q)` for `param(q, p)`. -/
lemma tau_param {c₀ d₀ u₀ q p : ℤ} (hq : 0 < q) (hC : 0 < Cof c₀ d₀ q p) :
    ((param c₀ d₀ u₀ (q, p)).2.1 : ℝ) / (param c₀ d₀ u₀ (q, p)).1 =
      tauOf c₀ d₀ ((p : ℝ) / q) := by
  have hx := xcoord_param (u₀ := u₀) hq hC
  unfold xcoord xOf at hx
  have hh := hOf_pos hC.ne'
  obtain ⟨c, hc⟩ := hOf_dvd_C c₀ d₀ q p
  have hcpos : 0 < c := by rw [hc] at hC; exact pos_of_mul_pos_right hC hh.le
  have hc1 : (param c₀ d₀ u₀ (q, p)).1 = c := by
    unfold param; simp only; rw [hc, Int.mul_ediv_cancel_left _ hh.ne']
  have hc' : (0 : ℝ) < (param c₀ d₀ u₀ (q, p)).1 := by rw [hc1]; exact_mod_cast hcpos
  have e : ((param c₀ d₀ u₀ (q, p)).2.1 : ℝ) / (param c₀ d₀ u₀ (q, p)).1 =
      1 - 2 * ((((param c₀ d₀ u₀ (q, p)).1 : ℝ) - (param c₀ d₀ u₀ (q, p)).2.1) /
        (2 * (param c₀ d₀ u₀ (q, p)).1)) := by
    field_simp; ring
  rw [e, hx]; ring

/-- `c ≥ q² C₀(p/q)/(2|Δ|)` for `param(q, p)`. -/
lemma c_param_ge {c₀ d₀ u₀ q p : ℤ} (hΔ : c₀ ^ 2 - 2 * d₀ ^ 2 ≠ 0) (hq : 0 < q)
    (hcop : IsCoprime q p) (hC : 0 < Cof c₀ d₀ q p) :
    (q : ℝ) ^ 2 * C0 c₀ d₀ ((p : ℝ) / q) / (2 * |((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ)|) ≤
      (param c₀ d₀ u₀ (q, p)).1 := by
  have hh := hOf_pos hC.ne'
  obtain ⟨c, hc⟩ := hOf_dvd_C c₀ d₀ q p
  have hcpos : 0 < c := by rw [hc] at hC; exact pos_of_mul_pos_right hC hh.le
  have hc1 : (param c₀ d₀ u₀ (q, p)).1 = c := by
    unfold param; simp only; rw [hc, Int.mul_ediv_cancel_left _ hh.ne']
  have hCr := Cof_eq_C0 c₀ d₀ q p hq.ne'
  rw [hc] at hCr
  push_cast at hCr
  have hle := hOf_le hΔ hcop
  have hh' : (0 : ℝ) < hOf c₀ d₀ q p := by exact_mod_cast hh
  have hc' : (0 : ℝ) < c := by exact_mod_cast hcpos
  have hD : 0 < |((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ)| := abs_pos.2 (by exact_mod_cast hΔ)
  rw [hc1, ← hCr, div_le_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left hle hc'.le
  linarith

/-! ### The limit function `F_D` -/

/-- `F_D(μ) = ∫_{I₊} f₊(x) (1 - E₂(2 ν_S μ f₊(x)/(4(1 - 2x)))) dx`. -/
noncomputable def FD (c₀ d₀ : ℤ) (μ : ℝ) : ℝ :=
  ∫ x in xi..1 / 2, fsigma 1 x * (1 - E2 (2 * (nuS 1 c₀ d₀ * (μ / (4 * (1 - 2 * x)))) *
    fsigma 1 x))

/-- `λ(θ) = μ/(4τ(θ))`, the `K₁`-threshold seen by a vertex of angle `θ`. -/
noncomputable def lamD (c₀ d₀ : ℤ) (μ θ : ℝ) : ℝ := μ / (4 * tauOf c₀ d₀ θ)

lemma measurable_lamD (c₀ d₀ : ℤ) (μ : ℝ) : Measurable (lamD c₀ d₀ μ) := by
  unfold lamD tauOf
  have h1 : Measurable (D0 (c₀ : ℝ) d₀) := by unfold D0; fun_prop
  exact measurable_const.div (measurable_const.mul (h1.div (continuous_C0 _ _).measurable))

lemma measurable_betaOf_lamD (c₀ d₀ : ℤ) (μ W : ℝ) :
    Measurable fun θ => betaOf c₀ d₀ (lamD c₀ d₀ μ θ) W θ := by
  unfold betaOf
  have hmC : Measurable (C0 (c₀ : ℝ) d₀) := (continuous_C0 _ _).measurable
  exact (((measurable_lamD c₀ d₀ μ).mul measurable_const).mul hmC).div (measurable_const.mul
    (measurable_const.sub ((measurable_id.pow_const 2).const_mul 2)))

/-- **`F_D` as an integral over `Θ`**:
`ν_S F_D(μ) = W*/2 ∫_Θ (1 - E₂(β(λ(θ), θ)))/C₀(θ) dθ`, `λ(θ) = μ/(4τ(θ))`. -/
theorem nu_mul_FD {S c₀ d₀ u₀ : ℤ} (hS0 : 0 < S) (h0 : IsDeparture 1 S c₀ d₀ u₀) {μ : ℝ}
    (hμ : 0 ≤ μ) :
    nuS 1 c₀ d₀ * FD c₀ d₀ μ =
      Wstar c₀ d₀ / 2 * ∫ θ in sInf (Theta (c₀ : ℝ) d₀)..sSup (Theta (c₀ : ℝ) d₀),
        (1 - E2c (betaOf c₀ d₀ (lamD c₀ d₀ μ θ) (Wstar c₀ d₀) θ)) / C0 c₀ d₀ θ := by
  have hσ : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := Or.inl rfl
  have hd' : (0 : ℝ) < d₀ := by exact_mod_cast h0.pos_d
  have hdc' : (d₀ : ℝ) < c₀ := by exact_mod_cast h0.lt_c
  have htr : (c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2 = 1 * S * u₀ ^ 2 := by exact_mod_cast h0.trace
  have hu : (0 : ℝ) < u₀ := by exact_mod_cast h0.pos_u
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS0
  have hJ := Jsigma_pos hσ
  set D : ℝ := ((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ) with hD
  have hD' : D = (c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2 := by rw [hD]; push_cast; ring
  have hDp : 0 < D := by rw [hD', htr]; positivity
  have hΔ : D ≠ 0 := hDp.ne'
  have hΔr : (c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2 ≠ 0 := by rwa [← hD']
  have hpos : 0 < (c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2 := by rwa [← hD']
  obtain ⟨hΘ, h1, h2, -, -⟩ := Theta_eq_Ioo hd' hdc' hΔr
  have hle : sInf (Theta (c₀ : ℝ) d₀) ≤ sSup (Theta (c₀ : ℝ) d₀) := by linarith
  have hsD : 0 < √|D| := Real.sqrt_pos.2 (abs_pos.2 hΔ)
  have hss : √|D| * √|D| = |D| := Real.mul_self_sqrt (abs_nonneg _)
  have hν : 0 < nuS 1 c₀ d₀ := by
    unfold nuS; have := Wstar_pos hσ hS0 h0; positivity
  set g : ℝ → ℝ := fun x => fsigma 1 x * (1 - E2 (2 * (nuS 1 c₀ d₀ * (μ / (4 * (1 - 2 * x)))) *
    fsigma 1 x)) with hg
  have key := integral_comp_xOf hd' hdc' hΔr g
  set I := ∫ θ in sInf (Theta (c₀ : ℝ) d₀)..sSup (Theta (c₀ : ℝ) d₀),
    (1 - E2c (betaOf c₀ d₀ (lamD c₀ d₀ μ θ) (Wstar c₀ d₀) θ)) / C0 c₀ d₀ θ with hI
  have hL : ∫ θ in sInf (Theta (c₀ : ℝ) d₀)..sSup (Theta (c₀ : ℝ) d₀),
      (g ∘ xOf c₀ d₀) θ * xOfDeriv c₀ d₀ θ = -D / (Jsigma 1 * √|D|) * I := by
    rw [hI, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_Ioo_of_le hle (fun θ hθ => ?_)
    have hθ' : θ ∈ Theta (c₀ : ℝ) d₀ := by rw [hΘ]; exact hθ
    obtain ⟨e1, e2⟩ := fsigma_xOf hσ hΔ hθ' (lamD c₀ d₀ μ θ)
    have htau : 1 - 2 * xOf c₀ d₀ θ = tauOf c₀ d₀ θ := by unfold xOf; ring
    have hτ := tauOf_pos hθ'
    have hβ : 0 ≤ betaOf c₀ d₀ (lamD c₀ d₀ μ θ) (Wstar c₀ d₀) θ := by
      rw [← e1]
      have : 0 ≤ lamD c₀ d₀ μ θ := by unfold lamD; positivity
      exact mul_nonneg (by positivity) (fsigma_nonneg hσ _)
    simp only [Function.comp, hg]
    rw [htau, show μ / (4 * tauOf c₀ d₀ θ) = lamD c₀ d₀ μ θ from rfl, e1, E2_eq_E2c hβ,
      mul_comm, ← mul_assoc, mul_comm _ (fsigma 1 _), e2]
    ring
  rw [hL] at key
  obtain ⟨x1, x2⟩ := xOf_ends_pos hd' hdc' hpos
  rw [x1, x2, intervalIntegral.integral_symm] at key
  have key' : ∫ x in xi..1 / 2, g x = D / (Jsigma 1 * √|D|) * I := by
    rw [neg_div, neg_mul] at key; linarith
  have hF : FD c₀ d₀ μ = ∫ x in xi..1 / 2, g x := rfl
  rw [hF, key']
  unfold nuS; rw [abs_of_pos hDp] at hss ⊢
  field_simp
  rw [sq, hss]

/-- **`1 - F_D` as an integral over `Θ`**. -/
theorem nu_mul_one_sub_FD {S c₀ d₀ u₀ : ℤ} (hS0 : 0 < S) (h0 : IsDeparture 1 S c₀ d₀ u₀)
    {μ : ℝ} (hμ : 0 ≤ μ) :
    nuS 1 c₀ d₀ * (1 - FD c₀ d₀ μ) =
      Wstar c₀ d₀ / 2 * ∫ θ in sInf (Theta (c₀ : ℝ) d₀)..sSup (Theta (c₀ : ℝ) d₀),
        E2c (betaOf c₀ d₀ (lamD c₀ d₀ μ θ) (Wstar c₀ d₀) θ) / C0 c₀ d₀ θ := by
  have hσ : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := Or.inl rfl
  have hd' : (0 : ℝ) < d₀ := by exact_mod_cast h0.pos_d
  have hdc' : (d₀ : ℝ) < c₀ := by exact_mod_cast h0.lt_c
  have hΔ := h0.delta_ne_zero hσ hS0
  have hΔr : (c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2 ≠ 0 := by exact_mod_cast hΔ
  have hJ := Jsigma_pos hσ
  have hDne : ((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hΔ
  have hsD : 0 < √|((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ)| := Real.sqrt_pos.2 (abs_pos.2 hDne)
  have hm1 := measurable_betaOf_lamD c₀ d₀ μ (Wstar c₀ d₀)
  have hi1 := intervalIntegrable_div_C0 hd' hdc' hΔr (φ := fun _ => 1) measurable_const
    (fun _ => zero_le_one) (fun _ => le_rfl)
  have hi2 := intervalIntegrable_div_C0 hd' hdc' hΔr
    (φ := fun θ => 1 - E2c (betaOf c₀ d₀ (lamD c₀ d₀ μ θ) (Wstar c₀ d₀) θ))
    (measurable_const.sub (continuous_E2c.measurable.comp hm1))
    (fun θ => by linarith [E2c_le_one (betaOf c₀ d₀ (lamD c₀ d₀ μ θ) (Wstar c₀ d₀) θ)])
    (fun θ => by linarith [E2c_nonneg (betaOf c₀ d₀ (lamD c₀ d₀ μ θ) (Wstar c₀ d₀) θ)])
  have hsplit : ∫ θ in sInf (Theta (c₀ : ℝ) d₀)..sSup (Theta (c₀ : ℝ) d₀),
      E2c (betaOf c₀ d₀ (lamD c₀ d₀ μ θ) (Wstar c₀ d₀) θ) / C0 c₀ d₀ θ =
      (∫ θ in sInf (Theta (c₀ : ℝ) d₀)..sSup (Theta (c₀ : ℝ) d₀), 1 / C0 c₀ d₀ θ) -
      ∫ θ in sInf (Theta (c₀ : ℝ) d₀)..sSup (Theta (c₀ : ℝ) d₀),
        (1 - E2c (betaOf c₀ d₀ (lamD c₀ d₀ μ θ) (Wstar c₀ d₀) θ)) / C0 c₀ d₀ θ := by
    rw [← intervalIntegral.integral_sub hi1 hi2]
    congr 1; ext θ; ring
  have hT := integral_Theta_eq hσ hS0 h0
  rw [hsplit, mul_sub (Wstar c₀ d₀ / 2), ← nu_mul_FD hS0 h0 hμ, mul_one_sub, hT]
  congr 1
  unfold nuS
  field_simp

/-- **`F_D = H_D`** (the substitution `x = (1 - sin φ/√2)/2`). -/
theorem FD_eq_HD (c₀ d₀ : ℤ) {μ : ℝ} (hμ : 0 ≤ μ) (hν : 0 ≤ nuS 1 c₀ d₀) :
    FD c₀ d₀ μ = HD c₀ d₀ μ := by
  have hpi := Real.pi_pos
  have hs2 : (0 : ℝ) < √2 := by positivity
  have hs2' : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hle : (0 : ℝ) ≤ π / 2 := by positivity
  unfold FD HD
  rw [← integral_comp_xPhi]
  have key : ∀ φ ∈ Ioo (0 : ℝ) (π / 2),
      fsigma 1 (xPhi φ) * (1 - E2 (2 * (nuS 1 c₀ d₀ * (μ / (4 * (1 - 2 * xPhi φ)))) *
        fsigma 1 (xPhi φ))) * (cos φ / (2 * √2)) =
        2 / π * (1 - E2c (betaS c₀ d₀ * μ / (√2 * sin (2 * φ)))) := by
    intro φ hφ
    have hc : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], hφ.2⟩
    have hs : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [hφ.2])
    have hf : fsigma 1 (xPhi φ) = 4 * √2 / (π * cos φ) := by
      unfold fsigma; rw [Bfun_xPhi, abs_of_pos hc, Jsigma_one]; field_simp
    have hx : 1 - 2 * xPhi φ = sin φ / √2 := by unfold xPhi; ring
    rw [hf, hx]
    have e : 2 * (nuS 1 c₀ d₀ * (μ / (4 * (sin φ / √2)))) * (4 * √2 / (π * cos φ)) =
        betaS c₀ d₀ * μ / (√2 * sin (2 * φ)) := by
      unfold betaS
      rw [sin_two_mul]
      field_simp
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    have h0 : 0 ≤ betaS c₀ d₀ * μ / (√2 * sin (2 * φ)) := by
      have : 0 < sin (2 * φ) := by rw [sin_two_mul]; positivity
      unfold betaS; positivity
    rw [e, E2_eq_E2c h0]
    field_simp
    ring
  rw [intervalIntegral.integral_congr_Ioo_of_le hle key]
  have key2 : ∀ φ ∈ Ioo (0 : ℝ) (π / 2),
      E2 (betaS c₀ d₀ * μ / (√2 * sin (2 * φ))) =
        E2c (betaS c₀ d₀ * μ / (√2 * sin (2 * φ))) := fun φ hφ => by
    have hs : 0 < sin (2 * φ) :=
      sin_pos_of_pos_of_lt_pi (by linarith [hφ.1]) (by linarith [hφ.2])
    unfold betaS
    exact E2_eq_E2c (by positivity)
  rw [intervalIntegral.integral_congr_Ioo_of_le hle key2]
  have hint : IntervalIntegrable (fun φ => E2c (betaS c₀ d₀ * μ / (√2 * sin (2 * φ)))) volume 0
      (π / 2) :=
    intervalIntegrable_of_unit
      (measurable_E2c_div _ (measurable_const.mul (continuous_sin.comp
        (continuous_const.mul continuous_id)).measurable))
      (fun _ => E2c_nonneg _) (fun _ => E2c_le_one _) _ _
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const hint, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul, mul_one]
  field_simp

/-- **`F_D(μ) = H_S(μ/√2)`** (Corollary 5.1, the limit function). -/
theorem FD_eq_HS (c₀ d₀ : ℤ) {μ : ℝ} (hμ : 0 ≤ μ) (hν : 0 ≤ nuS 1 c₀ d₀) :
    FD c₀ d₀ μ = HS c₀ d₀ (μ / √2) := by
  rw [FD_eq_HD c₀ d₀ hμ hν, HD_eq c₀ d₀]
  have : 0 ≤ betaS c₀ d₀ := by unfold betaS; have := Real.pi_pos; positivity
  positivity

end ConicFarey
