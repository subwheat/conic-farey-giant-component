import ConicFarey.XCoord

/-!
# Brick Q10c: the joint law of `(x, c/X)` (Theorem 1.1 and Proposition 2.4, main terms)

For a departure `(c, d, u)` put `x = a/c = (c - d)/(2c)` (`xcoord`).  For a rectangle
`[x₁, x₂] × (y₁, y₂]` with `x₁ ≤ x₂` in `Ī_σ` and `0 ≤ y₁ ≤ y₂ ≤ 1`:

* `tendsto_strip`: `#{c ≤ X, x ∈ [x₁, x₂]}/X → ν_S ∫_{x₁}^{x₂} f_σ(x) dx`;
* `tendsto_rect` (**Proposition 2.4, main term**):
  `#{c ≤ X, x ∈ [x₁, x₂], c/X ∈ (y₁, y₂]}/X → ν_S (y₂ - y₁) ∫_{x₁}^{x₂} f_σ(x) dx`;
* `tendsto_rect_prob` (**Theorem 1.1, the law**): for `x` uniform among the departures with
  `c ≤ X` and `y = c/X`, `P((x, y) ∈ [x₁, x₂] × (y₁, y₂]) → (y₂ - y₁) ∫_{x₁}^{x₂} f_σ(x) dx`,
  i.e. `(x, y)` converges in law to `f_σ(x) dx dy` on `I_σ × (0, 1)`.

Proof: through the parametrisation, `x = x(θ)` with `θ = p/q` (`xcoord_param`); the strip is a
sub-arc `[a, b]` of `Θ̄` (`rect_arc`), counted by `tendsto_arcSet`; the change of variables (2.4)
turns `W*/2 ∫_a^b dθ/C₀` into `ν_S ∫ f_σ`.  The `y`-direction is a difference of two strips at
heights `y₂X` and `y₁X`.
-/

open Set Filter Topology Finset

namespace ConicFarey

/-- The coordinate `x = a/c = (c - d)/(2c)` of a departure `(c, d, u)`. -/
noncomputable def xcoord (v : ℤ × ℤ × ℤ) : ℝ := ((v.1 : ℝ) - v.2.1) / (2 * v.1)

/-- Departures with `c ≤ X` and `x ∈ [x₁, x₂]`. -/
noncomputable def stripSet (σ S : ℤ) (x₁ x₂ X : ℝ) : Finset (ℤ × ℤ × ℤ) :=
  (departures σ S X).filter fun v => x₁ ≤ xcoord v ∧ xcoord v ≤ x₂

/-- Departures with `c ≤ X`, `x ∈ [x₁, x₂]` and `c/X ∈ (y₁, y₂]`. -/
noncomputable def rectSet (σ S : ℤ) (x₁ x₂ y₁ y₂ X : ℝ) : Finset (ℤ × ℤ × ℤ) :=
  (departures σ S X).filter fun v =>
    x₁ ≤ xcoord v ∧ xcoord v ≤ x₂ ∧ y₁ * X < v.1 ∧ (v.1 : ℝ) ≤ y₂ * X

/-- `x(param(q, p)) = x(θ)` with `θ = p/q`. -/
lemma xcoord_param {c₀ d₀ u₀ q p : ℤ} (hq : 0 < q) (hC : 0 < Cof c₀ d₀ q p) :
    xcoord (param c₀ d₀ u₀ (q, p)) = xOf c₀ d₀ ((p : ℝ) / q) := by
  have hh := hOf_pos hC.ne'
  obtain ⟨c, hc⟩ := hOf_dvd_C c₀ d₀ q p
  obtain ⟨d, hd⟩ := hOf_dvd_D c₀ d₀ q p
  have hCr := Cof_eq_C0 c₀ d₀ q p hq.ne'
  have hDr := Dof_eq_D0 c₀ d₀ q p hq.ne'
  have hc' : (c : ℤ) = Cof c₀ d₀ q p / hOf c₀ d₀ q p := by
    rw [hc, Int.mul_ediv_cancel_left _ hh.ne']
  have hd' : (d : ℤ) = Dof c₀ d₀ q p / hOf c₀ d₀ q p := by
    rw [hd, Int.mul_ediv_cancel_left _ hh.ne']
  have hcpos : 0 < c := by
    rw [hc] at hC
    exact pos_of_mul_pos_right hC hh.le
  unfold xcoord param xOf tauOf
  simp only
  rw [← hc', ← hd']
  rw [hc] at hCr
  rw [hd] at hDr
  push_cast at hCr hDr
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hh' : (0 : ℝ) < hOf c₀ d₀ q p := by exact_mod_cast hh
  have hc'' : (0 : ℝ) < c := by exact_mod_cast hcpos
  have eC : C0 c₀ d₀ ((p : ℝ) / q) = hOf c₀ d₀ q p * c / (q : ℝ) ^ 2 := by
    rw [hCr]; field_simp
  have eD : D0 c₀ d₀ ((p : ℝ) / q) = hOf c₀ d₀ q p * d / (q : ℝ) ^ 2 := by
    rw [hDr]; field_simp
  rw [eC, eD]
  field_simp

/-- On `paramSet`, the slope lies in `Θ̄`, `q > 0` and `C > 0`. -/
lemma paramSet_facts {c₀ d₀ : ℤ} (hd : 0 < d₀) (hdc : d₀ < c₀) (hΔ : c₀ ^ 2 - 2 * d₀ ^ 2 ≠ 0)
    {m : ℝ} (hm : 0 < m)
    (hg : ∀ θ ∈ Set.Icc (sInf (Theta c₀ d₀)) (sSup (Theta c₀ d₀)), m ≤ C0 c₀ d₀ θ)
    {X : ℝ} (hX : 1 ≤ m * X) {x : ℕ × ℤ} (hx : x ∈ paramSet c₀ d₀ X) :
    (0 : ℤ) < x.1 ∧ 0 < Cof c₀ d₀ x.1 x.2 ∧
      (x.2 : ℝ) / x.1 ∈ Set.Icc (sInf (Theta (c₀ : ℝ) d₀)) (sSup (Theta (c₀ : ℝ) d₀)) := by
  have hd' : (0 : ℝ) < d₀ := by exact_mod_cast hd
  have hdc' : (d₀ : ℝ) < c₀ := by exact_mod_cast hdc
  have hΔ' : (c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2 ≠ 0 := by exact_mod_cast hΔ
  obtain ⟨hΘ, -, -, -, -⟩ := Theta_eq_Ioo hd' hdc' hΔ'
  obtain ⟨hadm, -⟩ := (mem_paramSet hd hdc hΔ hm hg hX x).1 hx
  have hq : (0 : ℤ) < x.1 := hadm.1
  have hq1 : 1 ≤ x.1 := by exact_mod_cast hq
  refine ⟨hq, hadm.2.2.2.1.trans hadm.2.2.2.2.1, ?_⟩
  have hmem : (x.2 : ℝ) / x.1 ∈ Theta (c₀ : ℝ) d₀ :=
    (mem_Theta_iff hq1 x.2).2 ⟨hadm.2.2.1, hadm.2.2.2.1, hadm.2.2.2.2.1⟩
  rw [Set.ext_iff.1 hΘ _] at hmem
  exact Set.Ioo_subset_Icc_self hmem

/-- The strip `x ∈ [x₁, x₂]` corresponds to the sub-arc `θ ∈ [a, b]`. -/
lemma card_stripSet_eq {σ S c₀ d₀ u₀ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : Squarefree S)
    (hS0 : 0 < S) (h0 : IsDeparture σ S c₀ d₀ u₀) {m : ℝ} (hm : 0 < m)
    (hg : ∀ θ ∈ Set.Icc (sInf (Theta c₀ d₀)) (sSup (Theta c₀ d₀)), m ≤ C0 c₀ d₀ θ)
    {X : ℝ} (hX : 1 ≤ m * X) {x₁ x₂ a b : ℝ}
    (hiff : ∀ θ ∈ Set.Icc (sInf (Theta (c₀ : ℝ) d₀)) (sSup (Theta (c₀ : ℝ) d₀)),
        (x₁ ≤ xOf c₀ d₀ θ ∧ xOf c₀ d₀ θ ≤ x₂ ↔ a ≤ θ ∧ θ ≤ b)) :
    (stripSet σ S x₁ x₂ X).card = (arcSet c₀ d₀ a b X).card := by
  have hd := h0.pos_d
  have hdc := h0.lt_c
  have hΔ := h0.delta_ne_zero hσ hS0
  have hbij := paramSet_bijOn hσ hS hS0 h0 hm hg hX
  have hfacts := fun x (hx : x ∈ paramSet c₀ d₀ X) => paramSet_facts hd hdc hΔ hm hg hX hx
  have hx' : ∀ x ∈ paramSet c₀ d₀ X,
      xcoord (param c₀ d₀ u₀ ((x.1 : ℤ), x.2)) = xOf c₀ d₀ ((x.2 : ℝ) / x.1) := by
    intro x hx
    obtain ⟨hq, hC, -⟩ := hfacts x hx
    rw [xcoord_param hq hC, Int.cast_natCast]
  symm
  apply card_nbij (fun x : ℕ × ℤ => param c₀ d₀ u₀ ((x.1 : ℤ), x.2))
  · intro x hx
    obtain ⟨hxP, hθ⟩ := mem_filter.1 hx
    refine mem_filter.2 ⟨mem_coe.1 (hbij.mapsTo (mem_coe.2 hxP)), ?_⟩
    rw [hx' x hxP]
    exact (hiff _ (hfacts x hxP).2.2).2 hθ
  · intro x hx y hy hxy
    have hx2 : x ∈ paramSet c₀ d₀ X := (mem_filter.1 (mem_coe.1 hx)).1
    have hy2 : y ∈ paramSet c₀ d₀ X := (mem_filter.1 (mem_coe.1 hy)).1
    exact hbij.injOn (mem_coe.2 hx2) (mem_coe.2 hy2) hxy
  · intro y hy
    obtain ⟨hyD, hyx⟩ := mem_filter.1 (mem_coe.1 hy)
    obtain ⟨x, hxP, rfl⟩ := hbij.surjOn (mem_coe.2 hyD)
    have hxP' : x ∈ paramSet c₀ d₀ X := mem_coe.1 hxP
    refine ⟨x, mem_coe.2 (mem_filter.2 ⟨hxP', ?_⟩), rfl⟩
    rw [hx' x hxP'] at hyx
    exact (hiff _ (hfacts x hxP').2.2).1 hyx

/-- **Strips**: `#{c ≤ X, x ∈ [x₁, x₂]}/X → ν_S ∫_{x₁}^{x₂} f_σ`. -/
theorem tendsto_strip {σ S c₀ d₀ u₀ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : Squarefree S)
    (hS0 : 0 < S) (h0 : IsDeparture σ S c₀ d₀ u₀) {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂)
    (h1 : x₁ ∈ Ibar σ) (h2 : x₂ ∈ Ibar σ) :
    Tendsto (fun X : ℝ => ((stripSet σ S x₁ x₂ X).card : ℝ) / X) atTop
      (𝓝 (nuS σ c₀ d₀ * ∫ x in x₁..x₂, fsigma σ x)) := by
  have hd' : (0 : ℝ) < d₀ := by exact_mod_cast h0.pos_d
  have hdc' : (d₀ : ℝ) < c₀ := by exact_mod_cast h0.lt_c
  have hΔ' : (c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2 ≠ 0 := by
    exact_mod_cast h0.delta_ne_zero hσ hS0
  obtain ⟨m, hm, hg⟩ := Theta_C0_lower hd' hdc' hΔ'
  obtain ⟨a, b, ha, hab, hb, hiff, hval⟩ := rect_arc hσ hS0 h0 hx h1 h2
  have h := tendsto_arcSet hσ hS hS0 h0 hab ha hb
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 / m)] with X hX
  have hmX : 1 ≤ m * X := by
    rw [div_le_iff₀ hm] at hX; linarith
  rw [card_stripSet_eq hσ hS hS0 h0 hm hg hmX hiff]

lemma stripSet_zero {σ S : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS0 : 0 < S) (x₁ x₂ : ℝ) :
    stripSet σ S x₁ x₂ 0 = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro v hv
  simp only [stripSet, mem_filter, mem_departures hσ hS0] at hv
  have hc : (0 : ℤ) < v.1 := hv.1.1.pos_d.trans hv.1.1.lt_c
  have hc' : (0 : ℝ) < v.1 := by exact_mod_cast hc
  linarith [hv.1.2]

/-- Strips at height `yX`: `#strip(yX)/X → y ν_S ∫ f_σ`. -/
lemma tendsto_strip_scaled {σ S c₀ d₀ u₀ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : Squarefree S)
    (hS0 : 0 < S) (h0 : IsDeparture σ S c₀ d₀ u₀) {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂)
    (h1 : x₁ ∈ Ibar σ) (h2 : x₂ ∈ Ibar σ) {y : ℝ} (hy : 0 ≤ y) :
    Tendsto (fun X : ℝ => ((stripSet σ S x₁ x₂ (y * X)).card : ℝ) / X) atTop
      (𝓝 (y * (nuS σ c₀ d₀ * ∫ x in x₁..x₂, fsigma σ x))) := by
  rcases eq_or_lt_of_le hy with h | h
  · subst h
    simp only [zero_mul, stripSet_zero hσ hS0, Finset.card_empty, Nat.cast_zero, zero_div]
    exact tendsto_const_nhds
  · have hF := (tendsto_strip hσ hS hS0 h0 hx h1 h2).comp (tendsto_id.const_mul_atTop h)
    refine (hF.const_mul y).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with X hX
    simp only [Function.comp, id]
    field_simp

lemma card_rectSet_eq {σ S : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS0 : 0 < S) {x₁ x₂ y₁ y₂ X : ℝ}
    (hy : y₁ ≤ y₂) (hy₂ : y₂ ≤ 1) (hX : 0 ≤ X) :
    ((rectSet σ S x₁ x₂ y₁ y₂ X).card : ℝ) =
      ((stripSet σ S x₁ x₂ (y₂ * X)).card : ℝ) - ((stripSet σ S x₁ x₂ (y₁ * X)).card : ℝ) := by
  have hyX : y₁ * X ≤ y₂ * X := mul_le_mul_of_nonneg_right hy hX
  have hy2X : y₂ * X ≤ X := by nlinarith
  have e := card_filter_add_card_filter_not (s := stripSet σ S x₁ x₂ (y₂ * X))
    (fun v : ℤ × ℤ × ℤ => (v.1 : ℝ) ≤ y₁ * X)
  have e1 : (stripSet σ S x₁ x₂ (y₂ * X)).filter (fun v : ℤ × ℤ × ℤ => (v.1 : ℝ) ≤ y₁ * X) =
      stripSet σ S x₁ x₂ (y₁ * X) := by
    ext v
    simp only [stripSet, mem_filter, mem_departures hσ hS0]
    constructor
    · rintro ⟨⟨⟨hD, -⟩, hx⟩, hc⟩
      exact ⟨⟨hD, hc⟩, hx⟩
    · rintro ⟨⟨hD, hc⟩, hx⟩
      exact ⟨⟨⟨hD, hc.trans hyX⟩, hx⟩, hc⟩
  have e2 : (stripSet σ S x₁ x₂ (y₂ * X)).filter (fun v : ℤ × ℤ × ℤ => ¬ (v.1 : ℝ) ≤ y₁ * X) =
      rectSet σ S x₁ x₂ y₁ y₂ X := by
    ext v
    simp only [stripSet, rectSet, mem_filter, mem_departures hσ hS0, not_le]
    constructor
    · rintro ⟨⟨⟨hD, hc⟩, hx1, hx2⟩, hc'⟩
      exact ⟨⟨hD, hc.trans hy2X⟩, hx1, hx2, hc', hc⟩
    · rintro ⟨⟨hD, -⟩, hx1, hx2, hc', hc⟩
      exact ⟨⟨⟨hD, hc⟩, hx1, hx2⟩, hc'⟩
  rw [e1, e2] at e
  have e' : ((stripSet σ S x₁ x₂ (y₁ * X)).card : ℝ) + ((rectSet σ S x₁ x₂ y₁ y₂ X).card : ℝ) =
      ((stripSet σ S x₁ x₂ (y₂ * X)).card : ℝ) := by exact_mod_cast e
  linarith

/-- **Proposition 2.4 (main term)**: for `x₁ ≤ x₂` in `Ī_σ` and `0 ≤ y₁ ≤ y₂ ≤ 1`,
`#{c ≤ X : (x, c/X) ∈ [x₁, x₂] × (y₁, y₂]}/X → ν_S (y₂ - y₁) ∫_{x₁}^{x₂} f_σ(x) dx`. -/
theorem tendsto_rect {σ S c₀ d₀ u₀ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : Squarefree S)
    (hS0 : 0 < S) (h0 : IsDeparture σ S c₀ d₀ u₀) {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂)
    (h1 : x₁ ∈ Ibar σ) (h2 : x₂ ∈ Ibar σ) (hy₁ : 0 ≤ y₁) (hy : y₁ ≤ y₂) (hy₂ : y₂ ≤ 1) :
    Tendsto (fun X : ℝ => ((rectSet σ S x₁ x₂ y₁ y₂ X).card : ℝ) / X) atTop
      (𝓝 (nuS σ c₀ d₀ * ((y₂ - y₁) * ∫ x in x₁..x₂, fsigma σ x))) := by
  have hA := tendsto_strip_scaled hσ hS hS0 h0 hx h1 h2 (hy₁.trans hy)
  have hB := tendsto_strip_scaled hσ hS hS0 h0 hx h1 h2 hy₁
  have h := hA.sub hB
  rw [show y₂ * (nuS σ c₀ d₀ * ∫ x in x₁..x₂, fsigma σ x) -
      y₁ * (nuS σ c₀ d₀ * ∫ x in x₁..x₂, fsigma σ x) =
      nuS σ c₀ d₀ * ((y₂ - y₁) * ∫ x in x₁..x₂, fsigma σ x) by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with X hX
  rw [card_rectSet_eq hσ hS0 hy hy₂ hX, sub_div]

/-- **Theorem 1.1 (the joint law)**: if `x` is uniform among the departures with `c ≤ X` and
`y = c/X`, then `P((x, y) ∈ [x₁, x₂] × (y₁, y₂]) → (y₂ - y₁) ∫_{x₁}^{x₂} f_σ(x) dx`: `(x, y)`
converges in law to `f_σ(x) dx dy` on `I_σ × (0, 1)`. -/
theorem tendsto_rect_prob {σ S c₀ d₀ u₀ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : Squarefree S)
    (hS0 : 0 < S) (h0 : IsDeparture σ S c₀ d₀ u₀) {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂)
    (h1 : x₁ ∈ Ibar σ) (h2 : x₂ ∈ Ibar σ) (hy₁ : 0 ≤ y₁) (hy : y₁ ≤ y₂) (hy₂ : y₂ ≤ 1) :
    Tendsto (fun X : ℝ => ((rectSet σ S x₁ x₂ y₁ y₂ X).card : ℝ) / (departures σ S X).card)
      atTop (𝓝 ((y₂ - y₁) * ∫ x in x₁..x₂, fsigma σ x)) := by
  have hν := nuS_pos hσ hS0 h0
  have h := (tendsto_rect hσ hS hS0 h0 hx h1 h2 hy₁ hy hy₂).div
    (tendsto_departures_nu hσ hS hS0 h0) hν.ne'
  rw [mul_div_cancel_left₀ _ hν.ne'] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with X hX
  show (_ / X) / (_ / X) = _
  rw [div_div_div_cancel_right₀ hX.ne']

end ConicFarey
