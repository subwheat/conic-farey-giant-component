import ConicFarey.NeighbourContacts

/-!
# Brick Q14: the degree law on a box (Theorem 4.2, second step)

On a box of targets of Lemma 3.1 — the primitive `(q, p)` of an admitted class `κ₀` mod `M` with
`b√X ≤ q < b'√X` and `θ = p/q ∈ J`, inside the region `c ≤ X` — the contact parameter
`A(t) = λ h X/(|Δ| q² (1 - 2θ²))` lies between two constants `a₋ ≤ (1 - ε) A(t)` and
`(1 + ε) A(t) ≤ a₊`. Since `Z` is non-decreasing in `a`, `deg_sandwich` and Lemma 3.1 give

* `box_isolated`: the proportion of isolated departures among the targets of the box is
  eventually between `e^{-a₊W*} - ε'` and `e^{-a₋W*} + ε'`.
-/

open Finset Filter Topology

namespace ConicFarey

/-- The targets of a box are admitted departures with `c ≤ X`, of weight `w₀`. -/
lemma box_target_facts {c₀ d₀ : ℤ} (hd : 0 < d₀) (hdc : d₀ < c₀)
    (hΔ : c₀ ^ 2 - 2 * d₀ ^ 2 ≠ 0) {m : ℝ} (hm : 0 < m)
    (hg : ∀ θ ∈ Set.Icc (sInf (Theta c₀ d₀)) (sSup (Theta c₀ d₀)), m ≤ C0 c₀ d₀ θ)
    {α β : ℝ} (hα : sInf (Theta c₀ d₀) < α) (hβ : β < sSup (Theta c₀ d₀)) {J : Set ℝ}
    (hJ2 : J ⊆ Set.Icc α β) {a₀ b₀ : ℕ} (hab : (a₀, b₀) ∈ primClasses (modulus c₀ d₀))
    (hw0 : 0 < classWeight c₀ d₀ (modulus c₀ d₀) (a₀, b₀)) {b b' : ℝ} (hb : 0 < b)
    (hbb : b < b')
    (hbox : ∀ θ ∈ Set.Icc α β, b' ^ 2 * C0 c₀ d₀ θ ≤ classWeight c₀ d₀ (modulus c₀ d₀) (a₀, b₀))
    {X : ℝ} (hX : 1 ≤ m * X) (hX0 : 0 < X) {t : ℕ × ℤ}
    (ht : t ∈ targetsJ J α β (modulus c₀ d₀) a₀ b₀ b b' √X) :
    t ∈ paramSet c₀ d₀ X ∧ b * √X ≤ t.1 ∧ (t.1 : ℝ) < b' * √X ∧ (t.2 : ℝ) / t.1 ∈ J ∧
      (hOf c₀ d₀ t.1 t.2 : ℝ) = classWeight c₀ d₀ (modulus c₀ d₀) (a₀, b₀) := by
  set M := modulus c₀ d₀ with hMdef
  have hMpos := modulus_pos hΔ
  have hR : 0 < √X := Real.sqrt_pos.2 hX0
  obtain ⟨q, p⟩ := t
  obtain ⟨⟨hbq, hqb', hJ⟩, ⟨hcq, hcp⟩, hgcd⟩ :=
    (mem_targetsJ hJ2 (by positivity) (by nlinarith) (t := (q, p))).1 ht
  simp only at hbq hqb' hJ hcq hcp hgcd
  have hq1 : 1 ≤ q := by
    have : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) hbq
    exact_mod_cast this
  have hcop : IsCoprime (q : ℤ) p := coprime_iff_gcd.2 hgcd
  have hab' := (mem_primClasses_iff.1 hab).1
  have hres : resN M ((q : ℤ), p) = (a₀, b₀) :=
    resN_eq_of_modEq hab'.1 hab'.2 (Int.natCast_modEq_iff.2 hcq) hcp
  have hwpos : 0 < classWeight c₀ d₀ M (resN M ((q : ℤ), p)) := by rw [hres]; exact hw0
  obtain ⟨har, hweq⟩ := arith_of_classWeight_pos hΔ hcop hwpos
  rw [hres] at hweq
  -- `θ ∈ Θ`
  have hd' : (0 : ℝ) < d₀ := by exact_mod_cast hd
  have hdc' : (d₀ : ℝ) < c₀ := by exact_mod_cast hdc
  have hΔ' : (c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2 ≠ 0 := by exact_mod_cast hΔ
  obtain ⟨hΘ, -, -, -, -⟩ := Theta_eq_Ioo hd' hdc' hΔ'
  have hθI := hJ2 hJ
  have hθΘ : (p : ℝ) / q ∈ Theta c₀ d₀ := by
    rw [hΘ]; exact ⟨by linarith [hθI.1], by linarith [hθI.2]⟩
  obtain ⟨hU, hD, hDC⟩ := (mem_Theta_iff hq1 p).1 hθΘ
  have hadm : Admitted c₀ d₀ ((q : ℤ), p) :=
    ⟨show (0 : ℤ) < (q : ℤ) by exact_mod_cast hq1, hcop, hU, hD, hDC, har⟩
  have hh : 0 < hOf c₀ d₀ q p := hOf_pos (by linarith)
  -- `c ≤ X`
  have hC0 : 0 < C0 c₀ d₀ ((p : ℝ) / q) := by
    have := hg _ ⟨(Set.ext_iff.1 hΘ _).1 hθΘ |>.1.le, (Set.ext_iff.1 hΘ _).1 hθΘ |>.2.le⟩
    linarith
  have hcX : ((Cof c₀ d₀ q p / hOf c₀ d₀ q p : ℤ) : ℝ) ≤ X := by
    rw [c_le_iff hq1 hh rfl X]
    have hq2 : (q : ℝ) ^ 2 ≤ b' ^ 2 * X := by
      have : (q : ℝ) ^ 2 ≤ (b' * √X) ^ 2 := pow_le_pow_left₀ (by positivity) hqb'.le 2
      rwa [mul_pow, Real.sq_sqrt hX0.le] at this
    calc (q : ℝ) ^ 2 * C0 c₀ d₀ ((p : ℝ) / q) ≤ b' ^ 2 * X * C0 c₀ d₀ ((p : ℝ) / q) :=
          mul_le_mul_of_nonneg_right hq2 hC0.le
      _ = X * (b' ^ 2 * C0 c₀ d₀ ((p : ℝ) / q)) := by ring
      _ ≤ X * classWeight c₀ d₀ M (a₀, b₀) := mul_le_mul_of_nonneg_left (hbox _ hθI) hX0.le
      _ = (hOf c₀ d₀ q p : ℝ) * X := by rw [← hweq]; ring
  refine ⟨(mem_paramSet hd hdc hΔ hm hg hX (q, p)).2 ⟨hadm, hcX⟩, hbq, hqb', hJ, ?_⟩
  exact hweq.symm

/-- **Theorem 4.2 on a box.** For a box of targets of Lemma 3.1 (an admitted class `κ₀` of
weight `w₀`, `b√X ≤ q < b'√X`, `θ ∈ J ⊆ [α, β]`) inside the region `c ≤ X`, and constants
`a₋ ≤ (1 - ε) λ w₀/(|Δ| b'² (1 - 2θ²))`, `(1 + ε) λ w₀/(|Δ| b² (1 - 2θ²)) ≤ a₊` on `[α, β]`, the
proportion of isolated departures among the targets is eventually between `e^{-a₊W*} - ε'` and
`e^{-a₋W*} + ε'`, in `G_K`, `K = ⌊λX/log X⌋`. -/
theorem box_isolated {σ S c₀ d₀ u₀ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : Squarefree S)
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
    {ε' : ℝ} (hε' : 0 < ε') :
    ∀ᶠ X in atTop,
      Real.exp (-(aHi * WStar (modulus c₀ d₀) (classWeight c₀ d₀ (modulus c₀ d₀)))) - ε' ≤
        (((targetsJ J α β (modulus c₀ d₀) a₀ b₀ b b' √X).filter (fun t =>
          degK σ S X ⌊lam * X / Real.log X⌋₊ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0)).card : ℝ) /
          (targetsJ J α β (modulus c₀ d₀) a₀ b₀ b b' √X).card ∧
      (((targetsJ J α β (modulus c₀ d₀) a₀ b₀ b b' √X).filter (fun t =>
          degK σ S X ⌊lam * X / Real.log X⌋₊ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0)).card : ℝ) /
          (targetsJ J α β (modulus c₀ d₀) a₀ b₀ b b' √X).card ≤
        Real.exp (-(aLo * WStar (modulus c₀ d₀) (classWeight c₀ d₀ (modulus c₀ d₀)))) + ε' := by
  have hd := h0.pos_d
  have hdc := h0.lt_c
  have hΔ := h0.delta_ne_zero hσ hS0
  have hd' : (0 : ℝ) < d₀ := by exact_mod_cast hd
  have hdc' : (d₀ : ℝ) < c₀ := by exact_mod_cast hdc
  have hΔ' : (c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2 ≠ 0 := by exact_mod_cast hΔ
  obtain ⟨hΘ, -, -, -, -⟩ := Theta_eq_Ioo hd' hdc' hΔ'
  obtain ⟨m, hm, hg⟩ := Theta_C0_lower hd' hdc' hΔ'
  set M := modulus c₀ d₀ with hMdef
  set w := classWeight c₀ d₀ M with hwdef
  set w₀ := w (a₀, b₀) with hw₀def
  set Δr : ℝ := |((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ)| with hΔr
  have hΔ0 : 0 < Δr := abs_pos.2 (by exact_mod_cast hΔ)
  have hMpos := modulus_pos hΔ
  have hwnn : ∀ κ ∈ primClasses M, 0 ≤ w κ := fun κ _ => classWeight_nonneg _ _ _ _
  -- `1 - 2θ² > 0` on `[α, β]`
  have hg1 : ∀ θ ∈ Set.Icc α β, 0 < 1 - 2 * θ ^ 2 := by
    intro θ hθ
    have : θ ∈ Theta c₀ d₀ := by
      rw [hΘ]; exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    linarith [this.1]
  have haHi : 0 < aHi := by
    have hmid : α ∈ Set.Icc α β := ⟨le_rfl, hαβ.le⟩
    have h1 := hhi α hmid
    have h2 : 0 < (1 + ε) * lam * w₀ := by positivity
    have h3 : 0 < Δr * b ^ 2 * (1 - 2 * α ^ 2) := by
      have := hg1 α hmid; positivity
    exact pos_of_mul_pos_left (h2.trans_le h1) h3.le
  -- Lemma 3.1 at `aLo` and `aHi`, along `R = √X`
  obtain ⟨-, Llo⟩ := weighted_poisson_law hαβ J hJ1 hJ2 hMpos hab w hwnn haLo hb hbb
  obtain ⟨-, Lhi⟩ := weighted_poisson_law hαβ J hJ1 hJ2 hMpos hab w hwnn haHi hb hbb
  have Tlo := (Llo 0).comp Real.tendsto_sqrt_atTop
  have Thi := (Lhi 0).comp Real.tendsto_sqrt_atTop
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
    Function.comp_def] at Tlo Thi
  have Blo := Tlo.eventually_le_const (lt_add_of_pos_right (Real.exp (-(aLo * WStar M w))) hε')
  have Bhi := Thi.eventually_const_le (sub_lt_self (Real.exp (-(aHi * WStar M w))) hε')
  have hDS := deg_sandwich (u₀ := u₀) hσ hS hS0 h0 hαβ.le hα hβ hlam hb hε0 hε1
  have hLbig : ∀ᶠ X : ℝ in atTop, aHi * (2 * Δr) ≤ Real.log X :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  filter_upwards [Blo, Bhi, hDS, hLbig, eventually_gt_atTop 1, eventually_ge_atTop (1 / m)] with
    X blo bhi hds hL hX1 hXm
  have hX0 : 0 < X := by linarith
  have hmX : 1 ≤ m * X := by rwa [div_le_iff₀ hm, mul_comm] at hXm
  have hlog : 0 < Real.log X := Real.log_pos hX1
  have hLs : LOf √X = Real.log X := LOf_sqrt hX0.le
  set T := targetsJ J α β M a₀ b₀ b b' √X with hT
  set K := ⌊lam * X / Real.log X⌋₊ with hK
  have hw01 : ∀ (Q : ℕ) (P : ℤ), 0 ≤ wPair M w Q P ∧ wPair M w Q P ≤ 2 * Δr := fun Q P =>
    ⟨classWeight_nonneg _ _ _ _, classWeight_le hΔ _ _⟩
  -- pointwise sandwich between the two constants
  have key : ∀ t ∈ T, Zpaper M w aLo √X t ≤
      degK σ S X K (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) ∧
      degK σ S X K (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) ≤ Zpaper M w aHi √X t := by
    intro t ht
    obtain ⟨hP, hbq, hqb', hJt, hhw⟩ :=
      box_target_facts hd hdc hΔ hm hg hα hβ hJ2 hab hw0 hb hbb hbox hmX hX0 ht
    obtain ⟨A1, A2⟩ := hds t hP hbq (hJ2 hJt).1 (hJ2 hJt).2
    obtain ⟨q, p⟩ := t
    simp only at hbq hqb' hJt hhw A1 A2 ⊢
    have hθI := hJ2 hJt
    set θ := (p : ℝ) / q with hθdef
    have hgθ := hg1 θ hθI
    have hq0 : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) hbq
    have hq : 0 < q := by exact_mod_cast hq0
    have hq2lo : b ^ 2 * X ≤ (q : ℝ) ^ 2 := by
      have : (b * √X) ^ 2 ≤ (q : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hbq 2
      rwa [mul_pow, Real.sq_sqrt hX0.le] at this
    have hq2hi : (q : ℝ) ^ 2 ≤ b' ^ 2 * X := by
      have : (q : ℝ) ^ 2 ≤ (b' * √X) ^ 2 := pow_le_pow_left₀ (by positivity) hqb'.le 2
      rwa [mul_pow, Real.sq_sqrt hX0.le] at this
    set A := Apar c₀ d₀ lam X (q, p) with hA
    have hAeq : A = lam * w₀ * X / (Δr * (q : ℝ) ^ 2 * (1 - 2 * θ ^ 2)) := by
      rw [hA]; unfold Apar; simp only; rw [hhw]
    have hb' : 0 < b' := hb.trans hbb
    have hD1 : 0 < Δr * b' ^ 2 * (1 - 2 * θ ^ 2) := mul_pos (mul_pos hΔ0 (pow_pos hb' 2)) hgθ
    have hD2 : 0 < Δr * (b' ^ 2 * X) * (1 - 2 * θ ^ 2) :=
      mul_pos (mul_pos hΔ0 (mul_pos (pow_pos hb' 2) hX0)) hgθ
    have hD3 : 0 < Δr * (q : ℝ) ^ 2 * (1 - 2 * θ ^ 2) := mul_pos (by positivity) hgθ
    have hD4 : 0 < Δr * b ^ 2 * (1 - 2 * θ ^ 2) := mul_pos (by positivity) hgθ
    have hD5 : 0 < Δr * (b ^ 2 * X) * (1 - 2 * θ ^ 2) := mul_pos (by positivity) hgθ
    have hA0 : 0 ≤ A := by rw [hAeq]; exact div_nonneg (by positivity) hD3.le
    -- `aLo ≤ (1 - ε) A` and `(1 + ε) A ≤ aHi`
    have hlo' : aLo ≤ (1 - ε) * A := by
      have e1 : aLo ≤ (1 - ε) * lam * w₀ / (Δr * b' ^ 2 * (1 - 2 * θ ^ 2)) := by
        rw [le_div_iff₀ hD1]; exact hlo θ hθI
      refine e1.trans ?_
      have h1ε : 0 ≤ 1 - ε := by linarith
      calc (1 - ε) * lam * w₀ / (Δr * b' ^ 2 * (1 - 2 * θ ^ 2)) =
            (1 - ε) * lam * w₀ * X / (Δr * (b' ^ 2 * X) * (1 - 2 * θ ^ 2)) := by
            field_simp
        _ ≤ (1 - ε) * lam * w₀ * X / (Δr * (q : ℝ) ^ 2 * (1 - 2 * θ ^ 2)) := by
            apply div_le_div_of_nonneg_left (by positivity) hD3
            have := mul_le_mul_of_nonneg_left hq2hi hΔ0.le
            exact mul_le_mul_of_nonneg_right (by linarith) hgθ.le
        _ = (1 - ε) * A := by rw [hAeq]; ring
    have hhi' : (1 + ε) * A ≤ aHi := by
      have e1 : (1 + ε) * lam * w₀ / (Δr * b ^ 2 * (1 - 2 * θ ^ 2)) ≤ aHi := by
        rw [div_le_iff₀ hD4]; exact hhi θ hθI
      refine le_trans ?_ e1
      calc (1 + ε) * A = (1 + ε) * lam * w₀ * X / (Δr * (q : ℝ) ^ 2 * (1 - 2 * θ ^ 2)) := by
            rw [hAeq]; ring
        _ ≤ (1 + ε) * lam * w₀ * X / (Δr * (b ^ 2 * X) * (1 - 2 * θ ^ 2)) := by
            apply div_le_div_of_nonneg_left (by positivity) hD5
            have := mul_le_mul_of_nonneg_left hq2lo hΔ0.le
            exact mul_le_mul_of_nonneg_right (by linarith) hgθ.le
        _ = (1 + ε) * lam * w₀ / (Δr * b ^ 2 * (1 - 2 * θ ^ 2)) := by field_simp
    have hcw : aHi / Real.log X * (2 * Δr) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hlog]; exact hL
    have hmA : (1 - ε) * A ≤ aHi := le_trans (by nlinarith) hhi'
    unfold Zpaper at A1 A2 ⊢
    simp only at A1 A2 ⊢
    rw [hLs] at A1 A2 ⊢
    refine ⟨le_trans ?_ A1, le_trans A2 ?_⟩
    · apply ncard_contactSet_mono (by positivity)
        (div_le_div_of_nonneg_right hlo' hlog.le) hw01 _ hq
      refine le_trans ?_ hcw
      apply mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmA hlog.le) (by positivity)
    · apply ncard_contactSet_mono (by positivity)
        (div_le_div_of_nonneg_right hhi' hlog.le) hw01 hcw hq
  -- the filters
  have inclo : T.filter (fun t => degK σ S X K (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0) ⊆
      T.filter (fun t => Zpaper M w aLo √X t = 0) := by
    intro t ht
    rw [mem_filter] at ht ⊢
    exact ⟨ht.1, by have := (key t ht.1).1; omega⟩
  have inchi : T.filter (fun t => Zpaper M w aHi √X t = 0) ⊆
      T.filter (fun t => degK σ S X K (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) = 0) := by
    intro t ht
    rw [mem_filter] at ht ⊢
    exact ⟨ht.1, by have := (key t ht.1).2; omega⟩
  have hTc : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
  constructor
  · refine bhi.trans ?_
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card inchi) hTc
  · refine le_trans ?_ blo
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card inclo) hTc

end ConicFarey
