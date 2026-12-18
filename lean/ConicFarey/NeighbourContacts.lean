import ConicFarey.Threshold
import ConicFarey.Lemma31Interval

/-!
# Brick Q13: the neighbours of a departure are its weighted contacts (Theorem 4.2, first step)

For a departure `x = param(q, p)` with `θ = p/q` in a compact sub-interval of `Θ`, `q ≥ b√X` and
`c ≤ X`, the neighbours of `x` in `G_K`, `K = ⌊λX/log X⌋`, are the contacts of `θ` in the sense of
§3, with the weight `w` of the classes (`classWeight`) and with
`a = A(t) (1 ± ε)`, `A(t) = λ h X/(|Δ| q² (1 - 2θ²))`, for `X` large, uniformly in `t`:

* `classWeight_resN`: for an admitted vector, the weight of its class is its `h`;
* `arith_of_classWeight_pos`: a primitive vector of a class of positive weight passes the
  arithmetic test, and its `h` is the weight;
* `K1_param_mul`: `K₁(param t, param s) h h' = |Δ| |qQ - 2pP| |pQ - qP|` (from (4.1));
* `nbr_contact`, `contact_nbr`: the two deterministic inclusions;
* `deg_sandwich`: `Z_{(1-ε)A(t)}(t) ≤ deg(param t) ≤ Z_{(1+ε)A(t)}(t)` for `X` large, uniformly.
-/

open Finset Filter Topology

namespace ConicFarey

/-- For an admitted vector `v`, the weight of its class is `h(v)`. -/
lemma classWeight_resN {c₀ d₀ : ℤ} (hΔ : c₀ ^ 2 - 2 * d₀ ^ 2 ≠ 0) {v : ℤ × ℤ}
    (hv : Admitted c₀ d₀ v) :
    classWeight c₀ d₀ (modulus c₀ d₀) (resN (modulus c₀ d₀) v) = hOf c₀ d₀ v.1 v.2 := by
  set M := modulus c₀ d₀ with hMdef
  have hMpos := modulus_pos hΔ
  have hM := modulus_dvd c₀ d₀
  have hM2 : 2 * (c₀ ^ 2 - 2 * d₀ ^ 2) ∣ (M : ℤ) := (Dvd.intro_left 10 (by ring)).trans hM
  obtain ⟨e1, e2⟩ := resN_cast_modEq hMpos v
  have hex : ∃ w : ℤ × ℤ, InClass M (resN M v) w ∧ IsCoprime w.1 w.2 ∧ ArithAdm c₀ d₀ w :=
    ⟨v, ⟨e1.symm, e2.symm⟩, hv.2.1, hv.2.2.2.2.2⟩
  have hw : classWeight c₀ d₀ M (resN M v) = (hOf c₀ d₀ hex.choose.1 hex.choose.2 : ℝ) := by
    unfold classWeight; exact dite_eq_left_of_eq_true (eq_true hex)
  obtain ⟨hcl, hcop, -⟩ := hex.choose_spec
  rw [hw]
  have := hOf_congr hM2 (e1.symm.trans hcl.1.symm) (e2.symm.trans hcl.2.symm) hv.2.1 hcop
  rw [this]

/-- A primitive vector in a class of positive weight passes the arithmetic test, and the weight
is its `h`. -/
lemma arith_of_classWeight_pos {c₀ d₀ : ℤ} (hΔ : c₀ ^ 2 - 2 * d₀ ^ 2 ≠ 0) {v : ℤ × ℤ}
    (hcop : IsCoprime v.1 v.2)
    (hw : 0 < classWeight c₀ d₀ (modulus c₀ d₀) (resN (modulus c₀ d₀) v)) :
    ArithAdm c₀ d₀ v ∧
      classWeight c₀ d₀ (modulus c₀ d₀) (resN (modulus c₀ d₀) v) = hOf c₀ d₀ v.1 v.2 := by
  set M := modulus c₀ d₀ with hMdef
  have hMpos := modulus_pos hΔ
  have hM := modulus_dvd c₀ d₀
  have hM2 : 2 * (c₀ ^ 2 - 2 * d₀ ^ 2) ∣ (M : ℤ) := (Dvd.intro_left 10 (by ring)).trans hM
  obtain ⟨e1, e2⟩ := resN_cast_modEq hMpos v
  by_cases hex : ∃ w : ℤ × ℤ, InClass M (resN M v) w ∧ IsCoprime w.1 w.2 ∧ ArithAdm c₀ d₀ w
  swap
  · have : classWeight c₀ d₀ M (resN M v) = 0 := by
      unfold classWeight; exact dite_eq_right_of_eq_false (eq_false hex)
    rw [this] at hw
    exact absurd hw (lt_irrefl 0)
  have hw' : classWeight c₀ d₀ M (resN M v) = (hOf c₀ d₀ hex.choose.1 hex.choose.2 : ℝ) := by
    unfold classWeight; exact dite_eq_left_of_eq_true (eq_true hex)
  obtain ⟨hcl, hcop', har⟩ := hex.choose_spec
  have h1 : v.1 ≡ hex.choose.1 [ZMOD M] := e1.symm.trans hcl.1.symm
  have h2 : v.2 ≡ hex.choose.2 [ZMOD M] := e2.symm.trans hcl.2.symm
  refine ⟨?_, ?_⟩
  · obtain ⟨f1, f2, f3⟩ := admit_arith_congr hM h1 h2 hcop hcop'
    unfold ArithAdm at har ⊢
    rw [f1, f2, f3]
    exact har
  · rw [hw', hOf_congr hM2 h1 h2 hcop hcop']

/-- The weights are at most `2|Δ|`. -/
lemma classWeight_le {c₀ d₀ : ℤ} (hΔ : c₀ ^ 2 - 2 * d₀ ^ 2 ≠ 0) (M : ℕ) (κ : ℕ × ℕ) :
    classWeight c₀ d₀ M κ ≤ 2 * |((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ)| := by
  have h0 : (0 : ℝ) ≤ 2 * |((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ)| := by positivity
  unfold classWeight
  split_ifs with hex
  · obtain ⟨-, hcop, -⟩ := hex.choose_spec
    have hA : 0 < |2 * (c₀ ^ 2 - 2 * d₀ ^ 2)| := abs_pos.2 (mul_ne_zero two_ne_zero hΔ)
    have hle : hOf c₀ d₀ hex.choose.1 hex.choose.2 ≤ |2 * (c₀ ^ 2 - 2 * d₀ ^ 2)| :=
      Int.le_of_dvd hA ((dvd_two_Delta hcop (hOf_dvd_C _ _ _ _) (hOf_dvd_D _ _ _ _)).trans
        (self_dvd_abs _))
    have e : ((|2 * (c₀ ^ 2 - 2 * d₀ ^ 2)| : ℤ) : ℝ) = 2 * |((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ)| := by
      push_cast; rw [abs_mul, abs_two]
    rw [← e]; exact_mod_cast hle
  · exact h0

/-- `h ≤ 2|Δ|` for a primitive vector. -/
lemma hOf_le {c₀ d₀ q p : ℤ} (hΔ : c₀ ^ 2 - 2 * d₀ ^ 2 ≠ 0) (hcop : IsCoprime q p) :
    (hOf c₀ d₀ q p : ℝ) ≤ 2 * |((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ)| := by
  have hA : 0 < |2 * (c₀ ^ 2 - 2 * d₀ ^ 2)| := abs_pos.2 (mul_ne_zero two_ne_zero hΔ)
  have hle : hOf c₀ d₀ q p ≤ |2 * (c₀ ^ 2 - 2 * d₀ ^ 2)| :=
    Int.le_of_dvd hA ((dvd_two_Delta hcop (hOf_dvd_C _ _ _ _) (hOf_dvd_D _ _ _ _)).trans
      (self_dvd_abs _))
  have e : ((|2 * (c₀ ^ 2 - 2 * d₀ ^ 2)| : ℤ) : ℝ) = 2 * |((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ)| := by
    push_cast; rw [abs_mul, abs_two]
  rw [← e]; exact_mod_cast hle

/-- **(4.1) for two parametrised departures**:
`K₁(param t, param s) h h' = |Δ| |qQ - 2pP| |pQ - qP|`. -/
lemma K1_param_mul (c₀ d₀ u₀ q p Q P : ℤ) :
    K1 (param c₀ d₀ u₀ (q, p)) (param c₀ d₀ u₀ (Q, P)) *
        ((hOf c₀ d₀ q p : ℝ) * hOf c₀ d₀ Q P) =
      |((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ)| * |((q * Q - 2 * p * P : ℤ) : ℝ)| *
        |((p * Q - q * P : ℤ) : ℝ)| := by
  have eC := Int.mul_ediv_cancel' (hOf_dvd_C c₀ d₀ q p)
  have eD := Int.mul_ediv_cancel' (hOf_dvd_D c₀ d₀ q p)
  have eC' := Int.mul_ediv_cancel' (hOf_dvd_C c₀ d₀ Q P)
  have eD' := Int.mul_ediv_cancel' (hOf_dvd_D c₀ d₀ Q P)
  have hK := K1_formula eC.symm eD.symm eC'.symm eD'.symm
  have hh : (0 : ℝ) ≤ hOf c₀ d₀ q p := by unfold hOf; positivity
  have hh' : (0 : ℝ) ≤ hOf c₀ d₀ Q P := by unfold hOf; positivity
  unfold K1 param
  simp only
  have hKr : ((hOf c₀ d₀ q p * hOf c₀ d₀ Q P *
      (Dof c₀ d₀ q p / hOf c₀ d₀ q p * (Cof c₀ d₀ Q P / hOf c₀ d₀ Q P) -
        Dof c₀ d₀ Q P / hOf c₀ d₀ Q P * (Cof c₀ d₀ q p / hOf c₀ d₀ q p)) : ℤ) : ℝ) =
      ((2 * (c₀ ^ 2 - 2 * d₀ ^ 2) * (q * Q - 2 * p * P) * (p * Q - q * P) : ℤ) : ℝ) := by
    rw [hK]
  push_cast at hKr ⊢
  have := congrArg abs hKr
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg hh,
    abs_of_nonneg hh'] at this
  linear_combination this / 2

/-- The slopes in reals: `qQ - 2pP = qQ(1 - 2θs)` and `pQ - qP = qQ(θ - s)`. -/
lemma slopes_real {q p Q P : ℤ} (hq : 0 < q) (hQ : 0 < Q) :
    ((q * Q - 2 * p * P : ℤ) : ℝ) = (q : ℝ) * Q * (1 - 2 * ((p : ℝ) / q) * ((P : ℝ) / Q)) ∧
      ((p * Q - q * P : ℤ) : ℝ) = (q : ℝ) * Q * ((p : ℝ) / q - (P : ℝ) / Q) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hQ' : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  push_cast
  constructor <;> field_simp

/-- **Neighbour ⇒ contact** (deterministic): if `K₁(param t, param s) ≤ Λ` and `Λ` is small
against `q²`, then `|θ - s| ≤ (1 + ε) (Λ h/(|Δ| q² (1 - 2θ²))) h'/Q²`. -/
lemma nbr_contact {c₀ d₀ u₀ q p Q P : ℤ} (hΔ : c₀ ^ 2 - 2 * d₀ ^ 2 ≠ 0)
    (ht : Admitted c₀ d₀ (q, p)) (hs : Admitted c₀ d₀ (Q, P)) {κ ε Λ : ℝ} (hκ0 : 0 < κ)
    (hκ1 : κ ≤ 1) (hε0 : 0 < ε)
    (hθ : 2 * (p : ℝ) ^ 2 ≤ (1 - κ) * (q : ℝ) ^ 2)
    (hK : K1 (param c₀ d₀ u₀ (q, p)) (param c₀ d₀ u₀ (Q, P)) ≤ Λ)
    (hsmall : 8 * |((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ)| * Λ / (κ * (q : ℝ) ^ 2) ≤ ε * κ / 4) :
    |(p : ℝ) / q - (P : ℝ) / Q| ≤
      (1 + ε) * (Λ * hOf c₀ d₀ q p / (|((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ)| * (q : ℝ) ^ 2 *
        (1 - 2 * ((p : ℝ) / q) ^ 2))) * hOf c₀ d₀ Q P / (Q : ℝ) ^ 2 := by
  obtain ⟨hq, hcop, hU, hD, hDC, -⟩ := ht
  obtain ⟨hQ, hcop', hU', hD', hDC', -⟩ := hs
  simp only at hq hcop hU hD hDC hQ hcop' hU' hD' hDC'
  set Δr : ℝ := |((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ)| with hΔr
  have hΔ0 : 0 < Δr := abs_pos.2 (by exact_mod_cast hΔ)
  have hh : (0 : ℝ) < hOf c₀ d₀ q p := by exact_mod_cast hOf_pos (by linarith)
  have hh' : (0 : ℝ) < hOf c₀ d₀ Q P := by exact_mod_cast hOf_pos (by linarith)
  have hhle := hOf_le (c₀ := c₀) (d₀ := d₀) hΔ hcop
  have hhle' := hOf_le (c₀ := c₀) (d₀ := d₀) hΔ hcop'
  set h : ℝ := (hOf c₀ d₀ q p : ℝ) with hhdef
  set h' : ℝ := (hOf c₀ d₀ Q P : ℝ) with hh'def
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hPr : 2 * (P : ℝ) ^ 2 < (Q : ℝ) ^ 2 := by
    unfold Uof at hU'; exact_mod_cast (by linarith : 2 * P ^ 2 < Q ^ 2)
  have hlow := cross_lower hqr hQr hκ1 hθ hPr
  obtain ⟨e1, e2⟩ := slopes_real hq hQ
  set θ : ℝ := (p : ℝ) / q with hθdef
  set s : ℝ := (P : ℝ) / Q with hsdef
  set x : ℝ := |θ - s| with hx
  have hx0 : 0 ≤ x := abs_nonneg _
  -- `1 - 2θs ≥ κ/2`
  have hqQ : 0 < (q : ℝ) * Q := mul_pos hqr hQr
  have hts : κ / 2 ≤ 1 - 2 * θ * s := by
    have : (q : ℝ) * Q * (κ / 2) ≤ (q : ℝ) * Q * (1 - 2 * θ * s) := by
      rw [← e1]; push_cast; linarith
    exact le_of_mul_le_mul_left this hqQ
  -- `1 - 2θ² ≥ κ` and `|θ| ≤ 1`
  have hθ2 : 2 * θ ^ 2 ≤ 1 - κ := by
    rw [hθdef, div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
  have hθ1 : |θ| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith
  -- the main identity
  have hE := K1_param_mul c₀ d₀ u₀ q p Q P
  have hpos1 : 0 < (q : ℝ) * Q * (1 - 2 * θ * s) := mul_pos hqQ (by linarith)
  rw [e1, e2, abs_of_pos hpos1, abs_mul, abs_of_pos hqQ] at hE
  have hmain : Δr * ((q : ℝ) * Q) ^ 2 * (1 - 2 * θ * s) * x ≤ Λ * (h * h') := by
    have : K1 (param c₀ d₀ u₀ (q, p)) (param c₀ d₀ u₀ (Q, P)) * (h * h') ≤ Λ * (h * h') :=
      mul_le_mul_of_nonneg_right hK (by positivity)
    rw [hE] at this
    linarith
  -- step 1: `x ≤ εκ/4`
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hx1 : x ≤ ε * κ / 4 := by
    refine le_trans ?_ hsmall
    rw [le_div_iff₀ (mul_pos hκ0 (by positivity))]
    have k1 : Δr * ((q : ℝ) * Q) ^ 2 * (κ / 2) * x ≤ Λ * (h * h') :=
      le_trans (by gcongr) hmain
    have k2 : Λ * (h * h') ≤ Λ * ((2 * Δr) * (2 * Δr)) := by
      have hΛ : 0 ≤ Λ := by
        have : 0 ≤ Λ * (h * h') :=
          le_trans (mul_nonneg (mul_nonneg (by positivity) (by linarith)) hx0) hmain
        exact nonneg_of_mul_nonneg_left this (by positivity)
      gcongr
    have k3 : Δr * (q : ℝ) ^ 2 * (κ / 2) * x ≤ Δr * ((q : ℝ) * Q) ^ 2 * (κ / 2) * x := by
      have : (q : ℝ) ^ 2 ≤ ((q : ℝ) * Q) ^ 2 := by
        have hQ2 : (1 : ℝ) ≤ (Q : ℝ) ^ 2 := one_le_pow₀ hQ1
        calc (q : ℝ) ^ 2 = (q : ℝ) ^ 2 * 1 := by ring
          _ ≤ (q : ℝ) ^ 2 * (Q : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hQ2 (sq_nonneg _)
          _ = ((q : ℝ) * Q) ^ 2 := by ring
      gcongr
    nlinarith
  -- step 2: `1 - 2θ² ≤ (1 + ε)(1 - 2θs)`
  have hfac : 1 - 2 * θ ^ 2 ≤ (1 + ε) * (1 - 2 * θ * s) := by
    have a1 : 1 - 2 * θ * s = (1 - 2 * θ ^ 2) + 2 * θ * (θ - s) := by ring
    have a2 : -(2 * x) ≤ 2 * θ * (θ - s) := by
      have : |2 * θ * (θ - s)| ≤ 2 * x := by
        rw [abs_mul, abs_mul, abs_two]
        have := mul_le_mul_of_nonneg_right hθ1 hx0
        linarith
      linarith [neg_abs_le (2 * θ * (θ - s))]
    nlinarith
  -- step 3
  have hden : 0 < Δr * (q : ℝ) ^ 2 * (1 - 2 * θ ^ 2) := by
    have : 0 < 1 - 2 * θ ^ 2 := by linarith
    positivity
  rw [mul_div_assoc', div_mul_eq_mul_div, div_div, le_div_iff₀ (by positivity)]
  have k4 : Δr * ((q : ℝ) * Q) ^ 2 * (1 - 2 * θ ^ 2) * x ≤
      Δr * ((q : ℝ) * Q) ^ 2 * ((1 + ε) * (1 - 2 * θ * s)) * x := by gcongr
  have k5 : Δr * ((q : ℝ) * Q) ^ 2 * ((1 + ε) * (1 - 2 * θ * s)) * x ≤ (1 + ε) * (Λ * (h * h')) := by
    have := mul_le_mul_of_nonneg_left hmain (by linarith : (0 : ℝ) ≤ 1 + ε)
    linarith
  nlinarith

/-- **Contact ⇒ neighbour** (deterministic): if `|θ - s| ≤ (1 - ε) (Λ h/(|Δ| q² (1 - 2θ²))) h'/Q²`
and `|θ - s| ≤ εκ/4`, then `K₁(param t, param s) ≤ (1 - ε/2) Λ`. -/
lemma contact_nbr {c₀ d₀ u₀ q p Q P : ℤ} (hΔ : c₀ ^ 2 - 2 * d₀ ^ 2 ≠ 0)
    (ht : Admitted c₀ d₀ (q, p)) (hs : Admitted c₀ d₀ (Q, P)) {κ ε Λ : ℝ} (hκ0 : 0 < κ)
    (hκ1 : κ ≤ 1) (hε0 : 0 < ε) (hΛ : 0 ≤ Λ)
    (hθ : 2 * (p : ℝ) ^ 2 ≤ (1 - κ) * (q : ℝ) ^ 2)
    (hc : |(p : ℝ) / q - (P : ℝ) / Q| ≤
      (1 - ε) * (Λ * hOf c₀ d₀ q p / (|((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ)| * (q : ℝ) ^ 2 *
        (1 - 2 * ((p : ℝ) / q) ^ 2))) * hOf c₀ d₀ Q P / (Q : ℝ) ^ 2)
    (hclose : |(p : ℝ) / q - (P : ℝ) / Q| ≤ ε * κ / 4) :
    K1 (param c₀ d₀ u₀ (q, p)) (param c₀ d₀ u₀ (Q, P)) ≤ (1 - ε / 2) * Λ := by
  obtain ⟨hq, hcop, hU, hD, hDC, -⟩ := ht
  obtain ⟨hQ, hcop', hU', hD', hDC', -⟩ := hs
  simp only at hq hcop hU hD hDC hQ hcop' hU' hD' hDC'
  set Δr : ℝ := |((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ)| with hΔr
  have hΔ0 : 0 < Δr := abs_pos.2 (by exact_mod_cast hΔ)
  have hh : (0 : ℝ) < hOf c₀ d₀ q p := by exact_mod_cast hOf_pos (by linarith)
  have hh' : (0 : ℝ) < hOf c₀ d₀ Q P := by exact_mod_cast hOf_pos (by linarith)
  set h : ℝ := (hOf c₀ d₀ q p : ℝ) with hhdef
  set h' : ℝ := (hOf c₀ d₀ Q P : ℝ) with hh'def
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hPr : 2 * (P : ℝ) ^ 2 < (Q : ℝ) ^ 2 := by
    unfold Uof at hU'; exact_mod_cast (by linarith : 2 * P ^ 2 < Q ^ 2)
  have hlow := cross_lower hqr hQr hκ1 hθ hPr
  obtain ⟨e1, e2⟩ := slopes_real hq hQ
  set θ : ℝ := (p : ℝ) / q with hθdef
  set s : ℝ := (P : ℝ) / Q with hsdef
  set x : ℝ := |θ - s| with hx
  have hx0 : 0 ≤ x := abs_nonneg _
  have hqQ : 0 < (q : ℝ) * Q := mul_pos hqr hQr
  have hts : κ / 2 ≤ 1 - 2 * θ * s := by
    have : (q : ℝ) * Q * (κ / 2) ≤ (q : ℝ) * Q * (1 - 2 * θ * s) := by
      rw [← e1]; push_cast; linarith
    exact le_of_mul_le_mul_left this hqQ
  have hθ2 : 2 * θ ^ 2 ≤ 1 - κ := by
    rw [hθdef, div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
  have hθ1 : |θ| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith
  have hE := K1_param_mul c₀ d₀ u₀ q p Q P
  have hpos1 : 0 < (q : ℝ) * Q * (1 - 2 * θ * s) := mul_pos hqQ (by linarith)
  rw [e1, e2, abs_of_pos hpos1, abs_mul, abs_of_pos hqQ] at hE
  -- `1 - 2θs ≤ (1 - 2θ²)(1 + ε/2)`
  have hfac : 1 - 2 * θ * s ≤ (1 - 2 * θ ^ 2) * (1 + ε / 2) := by
    have a1 : 1 - 2 * θ * s = (1 - 2 * θ ^ 2) + 2 * θ * (θ - s) := by ring
    have a2 : 2 * θ * (θ - s) ≤ 2 * x := by
      have : |2 * θ * (θ - s)| ≤ 2 * x := by
        rw [abs_mul, abs_mul, abs_two]
        have := mul_le_mul_of_nonneg_right hθ1 hx0
        linarith
      linarith [le_abs_self (2 * θ * (θ - s))]
    nlinarith
  -- the contact inequality, cleared
  have hden : 0 < Δr * (q : ℝ) ^ 2 * (1 - 2 * θ ^ 2) := by
    have : 0 < 1 - 2 * θ ^ 2 := by linarith
    positivity
  rw [mul_div_assoc', div_mul_eq_mul_div, div_div, le_div_iff₀ (by positivity)] at hc
  have key : K1 (param c₀ d₀ u₀ (q, p)) (param c₀ d₀ u₀ (Q, P)) * (h * h') ≤
      (1 - ε / 2) * Λ * (h * h') := by
    rw [hE]
    have k1 : Δr * ((q : ℝ) * Q * (1 - 2 * θ * s)) * ((q : ℝ) * Q * x) ≤
        (1 + ε / 2) * (x * (Δr * (q : ℝ) ^ 2 * (1 - 2 * θ ^ 2) * (Q : ℝ) ^ 2)) := by
      have : Δr * ((q : ℝ) * Q * (1 - 2 * θ * s)) * ((q : ℝ) * Q * x) =
          Δr * ((q : ℝ) * Q) ^ 2 * x * (1 - 2 * θ * s) := by ring
      rw [this]
      have : Δr * ((q : ℝ) * Q) ^ 2 * x * (1 - 2 * θ * s) ≤
          Δr * ((q : ℝ) * Q) ^ 2 * x * ((1 - 2 * θ ^ 2) * (1 + ε / 2)) := by gcongr
      linarith
    have k2 : (1 + ε / 2) * (x * (Δr * (q : ℝ) ^ 2 * (1 - 2 * θ ^ 2) * (Q : ℝ) ^ 2)) ≤
        (1 + ε / 2) * ((1 - ε) * (Λ * h) * h') :=
      mul_le_mul_of_nonneg_left hc (by linarith)
    have k3 : (1 + ε / 2) * ((1 - ε) * (Λ * h) * h') ≤ (1 - ε / 2) * Λ * (h * h') := by
      have h0 : 0 ≤ Λ * (h * h') := by positivity
      have e : (1 + ε / 2) * ((1 - ε) * (Λ * h) * h') =
          (1 - ε / 2) * Λ * (h * h') - ε ^ 2 / 2 * (Λ * (h * h')) := by ring
      rw [e]
      have : 0 ≤ ε ^ 2 / 2 * (Λ * (h * h')) := by positivity
      linarith
    linarith
  exact le_of_mul_le_mul_right key (by positivity)

/-- The degree of `x` in `G_K`. -/
noncomputable def degK (σ S : ℤ) (X K : ℝ) (x : ℤ × ℤ × ℤ) : ℕ := by
  classical
  exact ((departures σ S X).filter fun y => (graphK σ S X K).Adj x y).card

/-- **The deterministic sandwich**: under explicit smallness conditions, the contacts of radius
`(1 - ε) r` inject into the neighbours of `param t` in `G_⌊Λ⌋`, which inject into the contacts of
radius `(1 + ε) r`, where `r = Λ h/(|Δ| q² (1 - 2θ²))`. -/
theorem deg_sandwich_of {σ S c₀ d₀ u₀ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : Squarefree S)
    (hS0 : 0 < S) (h0 : IsDeparture σ S c₀ d₀ u₀) {m : ℝ} (hm : 0 < m)
    (hg : ∀ θ ∈ Set.Icc (sInf (Theta c₀ d₀)) (sSup (Theta c₀ d₀)), m ≤ C0 c₀ d₀ θ)
    {X : ℝ} (hX : 1 ≤ m * X) {q : ℕ} {p : ℤ} (ht : (q, p) ∈ paramSet c₀ d₀ X)
    {κ ε η Λ r : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hΛ : 0 ≤ Λ)
    (hθ : 2 * (p : ℝ) ^ 2 ≤ (1 - κ) * (q : ℝ) ^ 2)
    (hr : r = Λ * hOf c₀ d₀ q p / (|((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ)| * (q : ℝ) ^ 2 *
      (1 - 2 * ((p : ℝ) / q) ^ 2)))
    (hsmall : 8 * |((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ)| * Λ / (κ * (q : ℝ) ^ 2) ≤ ε * κ / 4)
    (hfin : 2 * r * (2 * |((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ)|) ≤ 1)
    (hη : r * (2 * |((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ)|) ≤ η) (hηε : η ≤ ε * κ / 4)
    (hΘη : ∀ s : ℝ, |(p : ℝ) / q - s| ≤ η → s ∈ Theta c₀ d₀)
    (hcX : (2 * c₀ + 4 * d₀) * (r * (2 * |((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ)|)) ^ 2 *
      (2 * |((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ)|) / m ≤ 1)
    (hfl : (1 - ε / 2) * Λ ≤ ⌊Λ⌋₊) :
    (contactSet ((p : ℝ) / q) ((1 - ε) * r)
        (wPair (modulus c₀ d₀) (classWeight c₀ d₀ (modulus c₀ d₀)))).ncard ≤
      degK σ S X ⌊Λ⌋₊ (param c₀ d₀ u₀ ((q : ℤ), p)) ∧
    degK σ S X ⌊Λ⌋₊ (param c₀ d₀ u₀ ((q : ℤ), p)) ≤
      (contactSet ((p : ℝ) / q) ((1 + ε) * r)
        (wPair (modulus c₀ d₀) (classWeight c₀ d₀ (modulus c₀ d₀)))).ncard := by
  classical
  have hd := h0.pos_d
  have hdc := h0.lt_c
  have hΔ := h0.delta_ne_zero hσ hS0
  set M := modulus c₀ d₀ with hMdef
  set Δr : ℝ := |((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ)| with hΔr
  have hΔ0 : 0 < Δr := abs_pos.2 (by exact_mod_cast hΔ)
  have hmem := mem_paramSet hd hdc hΔ hm hg hX
  have hbij := paramSet_bijOn hσ hS hS0 h0 hm hg hX
  obtain ⟨hadm, hcle⟩ := (hmem (q, p)).1 ht
  simp only at hadm hcle
  have hq1 : 1 ≤ q := by have : (0 : ℤ) < q := hadm.1; omega
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq1
  set θ : ℝ := (p : ℝ) / q with hθdef
  have hθ2 : 2 * θ ^ 2 ≤ 1 - κ := by
    rw [hθdef, div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
  have hh : 0 < hOf c₀ d₀ q p := hOf_pos (by linarith [hadm.2.2.2.1, hadm.2.2.2.2.1])
  have hhr : (0 : ℝ) < hOf c₀ d₀ q p := by exact_mod_cast hh
  have hr0 : 0 ≤ r := by
    rw [hr]
    have : 0 < 1 - 2 * θ ^ 2 := by linarith
    positivity
  -- the weights
  have hw01 : ∀ (Q : ℕ) (P : ℤ), 0 ≤ wPair M (classWeight c₀ d₀ M) Q P ∧
      wPair M (classWeight c₀ d₀ M) Q P ≤ 2 * Δr := fun Q P =>
    ⟨classWeight_nonneg _ _ _ _, classWeight_le hΔ _ _⟩
  set x := param c₀ d₀ u₀ ((q : ℤ), p) with hx
  have hxdep : x ∈ departures σ S X := hbij.mapsTo ht
  set G := graphK σ S X (⌊Λ⌋₊ : ℝ) with hG
  have hdeg : degK σ S X ⌊Λ⌋₊ x = ((departures σ S X).filter fun y => G.Adj x y).card := by
    unfold degK; rfl
  rw [hdeg]
  constructor
  · -- contacts of radius `(1 - ε) r` ⟶ neighbours
    have key : ∀ s ∈ contactSet θ ((1 - ε) * r) (wPair M (classWeight c₀ d₀ M)),
        s ∈ paramSet c₀ d₀ X ∧ G.Adj x (param c₀ d₀ u₀ ((s.1 : ℤ), s.2)) := by
      rintro ⟨Q, P⟩ hs
      obtain ⟨hQ, hcop, hne, hbd⟩ := hs
      simp only at hQ hcop hne hbd
      have hcop' : IsCoprime (Q : ℤ) P := coprime_iff_gcd.2 hcop
      have hQ1 : 1 ≤ Q := hQ
      have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
      obtain ⟨hw0, hw1⟩ := hw01 Q P
      set wQ := wPair M (classWeight c₀ d₀ M) Q P with hwQ
      have hwpos : 0 < wQ := by
        rcases hw0.lt_or_eq with h | h
        · exact h
        · rw [← h, mul_zero, zero_div] at hbd
          exact absurd (sub_eq_zero.1 (abs_nonpos_iff.1 hbd)).symm hne
      obtain ⟨har, hweq⟩ := arith_of_classWeight_pos hΔ hcop' hwpos
      -- `s` is close to `θ`
      have hclose : |θ - (P : ℝ) / Q| ≤ η := by
        refine hbd.trans (le_trans ?_ hη)
        rw [div_le_iff₀ (by positivity)]
        have hQ2 : (1 : ℝ) ≤ (Q : ℝ) ^ 2 := one_le_pow₀ hQr
        have e1 : (1 - ε) * r ≤ r := by nlinarith
        calc (1 - ε) * r * wQ ≤ r * (2 * Δr) := by
              apply mul_le_mul e1 hw1 hw0 hr0
          _ = r * (2 * Δr) * 1 := by ring
          _ ≤ r * (2 * Δr) * (Q : ℝ) ^ 2 := by
              apply mul_le_mul_of_nonneg_left hQ2; positivity
      have hΘs := hΘη _ hclose
      obtain ⟨hU', hD', hDC'⟩ := (mem_Theta_iff hQ1 P).1 hΘs
      have hsadm : Admitted c₀ d₀ ((Q : ℤ), P) :=
        ⟨show (0 : ℤ) < (Q : ℤ) by exact_mod_cast hQ, hcop', hU', hD', hDC', har⟩
      have hh' : 0 < hOf c₀ d₀ Q P := hOf_pos (by linarith)
      -- `c' ≤ X`
      have hc'X : ((Cof c₀ d₀ Q P / hOf c₀ d₀ Q P : ℤ) : ℝ) ≤ X := by
        have hQle : (Q : ℝ) ≤ (1 - ε) * r * wQ * q :=
          contact_height (c := (1 - ε) * r * wQ) hq1 hQ (fun h => hne h.symm) hbd
        have hζ : (1 - ε) * r * wQ ≤ r * (2 * Δr) := by
          have e1 : (1 - ε) * r ≤ r := by nlinarith
          exact mul_le_mul e1 hw1 hw0 hr0
        have hQζ : (Q : ℝ) ≤ r * (2 * Δr) * q :=
          hQle.trans (mul_le_mul_of_nonneg_right hζ hqr.le)
        -- `m q² ≤ 2|Δ| X`
        have hθΘ : θ ∈ Theta c₀ d₀ :=
          (mem_Theta_iff hq1 p).2 ⟨hadm.2.2.1, hadm.2.2.2.1, hadm.2.2.2.2.1⟩
        have hd' : (0 : ℝ) < d₀ := by exact_mod_cast hd
        have hdc' : (d₀ : ℝ) < c₀ := by exact_mod_cast hdc
        have hΔ' : (c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2 ≠ 0 := by exact_mod_cast hΔ
        obtain ⟨hΘ, -, -, -, -⟩ := Theta_eq_Ioo hd' hdc' hΔ'
        have hθI : θ ∈ Set.Icc (sInf (Theta c₀ d₀)) (sSup (Theta c₀ d₀)) := by
          have := Set.ext_iff.1 hΘ θ
          have h2 := this.1 hθΘ
          exact ⟨h2.1.le, h2.2.le⟩
        have hC0 := hg θ hθI
        have hcq := (c_le_iff hq1 hh rfl X).1 hcle
        have hhle : (hOf c₀ d₀ q p : ℝ) ≤ 2 * Δr := hOf_le hΔ hadm.2.1
        have hX0 : 0 ≤ X := by
          by_contra hneg
          have : m * X < 0 := mul_neg_of_pos_of_neg hm (by linarith)
          linarith
        have hmq : m * (q : ℝ) ^ 2 ≤ 2 * Δr * X := by
          calc m * (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 * C0 c₀ d₀ θ := by
                rw [mul_comm]; exact mul_le_mul_of_nonneg_left hC0 (by positivity)
            _ ≤ (hOf c₀ d₀ q p : ℝ) * X := hcq
            _ ≤ 2 * Δr * X := mul_le_mul_of_nonneg_right hhle hX0
        -- `c' ≤ C' ≤ (2c₀ + 4d₀) Q²`
        have hC'pos : 0 < Cof c₀ d₀ Q P := by linarith
        have hc1 : Cof c₀ d₀ Q P / hOf c₀ d₀ Q P ≤ Cof c₀ d₀ Q P :=
          Int.ediv_le_self _ hC'pos.le
        have hc2 := Cof_le (c₀ := c₀) (by linarith) hd.le (show (0 : ℤ) < Q by exact_mod_cast hQ1) hU'
        have hc3 : ((Cof c₀ d₀ Q P / hOf c₀ d₀ Q P : ℤ) : ℝ) ≤
            (2 * c₀ + 4 * d₀) * (Q : ℝ) ^ 2 := by
          have : Cof c₀ d₀ Q P / hOf c₀ d₀ Q P ≤ (2 * c₀ + 4 * d₀) * (Q : ℤ) ^ 2 := hc1.trans hc2
          exact_mod_cast this
        have hCm : (0 : ℝ) ≤ 2 * c₀ + 4 * d₀ := by
          have : (0 : ℤ) ≤ 2 * c₀ + 4 * d₀ := by linarith
          exact_mod_cast this
        have hQ0 : (0 : ℝ) ≤ Q := by positivity
        calc ((Cof c₀ d₀ Q P / hOf c₀ d₀ Q P : ℤ) : ℝ) ≤ (2 * c₀ + 4 * d₀) * (Q : ℝ) ^ 2 := hc3
          _ ≤ (2 * c₀ + 4 * d₀) * (r * (2 * Δr) * q) ^ 2 := by gcongr
          _ = (2 * c₀ + 4 * d₀) * (r * (2 * Δr)) ^ 2 * (q : ℝ) ^ 2 := by ring
          _ ≤ (2 * c₀ + 4 * d₀) * (r * (2 * Δr)) ^ 2 * (2 * Δr * X / m) := by
              gcongr
              rw [le_div_iff₀ hm]; linarith
          _ = (2 * c₀ + 4 * d₀) * (r * (2 * Δr)) ^ 2 * (2 * Δr) / m * X := by ring
          _ ≤ 1 * X := mul_le_mul_of_nonneg_right hcX hX0
          _ = X := one_mul X
      have hsmem : ((Q, P) : ℕ × ℤ) ∈ paramSet c₀ d₀ X := (hmem (Q, P)).2 ⟨hsadm, hc'X⟩
      refine ⟨hsmem, hxdep, hbij.mapsTo hsmem, ?_, ?_⟩
      · intro hxy
        have := hbij.injOn ht hsmem hxy
        simp only [Prod.mk.injEq] at this
        obtain ⟨rfl, rfl⟩ := this
        exact hne rfl
      · have hwQ' : wQ = (hOf c₀ d₀ Q P : ℝ) := hweq
        have hbd' := hbd
        rw [hwQ', hr] at hbd'
        have hK := contact_nbr (u₀ := u₀) hΔ hadm hsadm hκ0 hκ1 hε0 hΛ
          (by simpa only [Int.cast_natCast] using hθ) (by simpa only [Int.cast_natCast] using hbd')
          (by simpa only [Int.cast_natCast] using hclose.trans hηε)
        exact hK.trans hfl
    calc (contactSet θ ((1 - ε) * r) (wPair M (classWeight c₀ d₀ M))).ncard
        ≤ (((departures σ S X).filter fun y => G.Adj x y : Finset _) :
            Set (ℤ × ℤ × ℤ)).ncard := by
          apply Set.ncard_le_ncard_of_injOn (fun s : ℕ × ℤ => param c₀ d₀ u₀ ((s.1 : ℤ), s.2))
          · intro s hs
            obtain ⟨-, h2⟩ := key s hs
            rw [Finset.mem_coe, Finset.mem_filter]
            exact ⟨h2.2.1, h2⟩
          · intro s hs s' hs' hss
            exact hbij.injOn (key s hs).1 (key s' hs').1 hss
      _ = _ := Set.ncard_coe_finset _
  · -- neighbours ⟶ contacts of radius `(1 + ε) r`
    set T := (paramSet c₀ d₀ X).filter
      fun s : ℕ × ℤ => G.Adj x (param c₀ d₀ u₀ ((s.1 : ℤ), s.2)) with hT
    have hsub : ((departures σ S X).filter fun y => G.Adj x y) ⊆
        T.image (fun s : ℕ × ℤ => param c₀ d₀ u₀ ((s.1 : ℤ), s.2)) := by
      intro y hy
      rw [Finset.mem_filter] at hy
      obtain ⟨s, hs, rfl⟩ := hbij.surjOn (Finset.mem_coe.2 hy.1)
      exact Finset.mem_image.2 ⟨s, Finset.mem_filter.2 ⟨hs, hy.2⟩, rfl⟩
    have hTc : (T : Set (ℕ × ℤ)) ⊆
        contactSet θ ((1 + ε) * r) (wPair M (classWeight c₀ d₀ M)) := by
      rintro ⟨Q, P⟩ hs
      rw [Finset.mem_coe, Finset.mem_filter] at hs
      obtain ⟨hsP, hadj⟩ := hs
      obtain ⟨hsadm, -⟩ := (hmem (Q, P)).1 hsP
      simp only at hsadm hadj
      have hQ0 : (0 : ℤ) < Q := hsadm.1
      have hQ : 0 < Q := by exact_mod_cast hQ0
      obtain ⟨-, -, hne, hK⟩ := hadj
      have hKΛ : K1 x (param c₀ d₀ u₀ ((Q : ℤ), P)) ≤ Λ := hK.trans (Nat.floor_le hΛ)
      have hsm : 8 * Δr * Λ / (κ * (((q : ℤ)) : ℝ) ^ 2) ≤ ε * κ / 4 := by
        simpa only [Int.cast_natCast] using hsmall
      have hb := nbr_contact hΔ hadm hsadm hκ0 hκ1 hε0
        (by simpa only [Int.cast_natCast] using hθ) hKΛ hsm
      have hwQ' : wPair M (classWeight c₀ d₀ M) Q P = (hOf c₀ d₀ Q P : ℝ) :=
        classWeight_resN hΔ hsadm
      refine ⟨hQ, coprime_iff_gcd.1 hsadm.2.1, ?_, ?_⟩
      · intro heq
        have := prim_eq_of_slope_eq (x := (Q, P)) (y := (q, p)) hQ hq1
          (coprime_iff_gcd.1 hsadm.2.1) (coprime_iff_gcd.1 hadm.2.1) heq
        simp only [Prod.mk.injEq] at this
        obtain ⟨rfl, rfl⟩ := this
        exact hne rfl
      · simp only
        rw [hwQ', hr]
        simpa only [Int.cast_natCast] using hb
    have hfinC : (contactSet θ ((1 + ε) * r) (wPair M (classWeight c₀ d₀ M))).Finite := by
      have hcw : (1 + ε) * r * (2 * Δr) ≤ 1 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : 1 + ε ≤ 2) hr0)
          (by positivity : (0 : ℝ) ≤ 2 * Δr)).trans hfin
      have hc0' : 0 ≤ (1 + ε) * r := mul_nonneg (by linarith) hr0
      have heq := contactSet_eq_contacts (θ := θ) (c := (1 + ε) * r) (w₁ := 2 * Δr)
        (w := wPair M (classWeight c₀ d₀ M)) hc0' hw01 hcw (q := q) (p := p) (by omega) hθdef
        (Qmax := ⌈(1 + ε) * r * (2 * Δr) * q⌉₊) (Nat.le_ceil _)
      rw [heq]
      exact Finset.finite_toSet _
    calc ((departures σ S X).filter fun y => G.Adj x y).card ≤ (T.image _).card :=
          Finset.card_le_card hsub
      _ ≤ T.card := Finset.card_image_le
      _ = (T : Set (ℕ × ℤ)).ncard := (Set.ncard_coe_finset T).symm
      _ ≤ _ := Set.ncard_le_ncard hTc hfinC

/-- `A(t) = λ h X/(|Δ| q² (1 - 2θ²))`, the contact parameter of the target `t = (q, p)`. -/
noncomputable def Apar (c₀ d₀ : ℤ) (lam X : ℝ) (t : ℕ × ℤ) : ℝ :=
  lam * hOf c₀ d₀ t.1 t.2 * X /
    (|((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ)| * (t.1 : ℝ) ^ 2 * (1 - 2 * ((t.2 : ℝ) / t.1) ^ 2))

lemma LOf_sqrt {X : ℝ} (hX : 0 ≤ X) : LOf (√X) = Real.log X := by
  unfold LOf; rw [Real.log_sqrt hX]; ring

/-- **Theorem 4.2, first step: the neighbours are the contacts.** For `θ` in a compact
sub-interval `[α, β]` of `Θ`, `q ≥ b√X` and `c ≤ X`, and for `X` large uniformly in `t`,
`Z_{(1-ε)A(t)}(t) ≤ deg(param t) ≤ Z_{(1+ε)A(t)}(t)` in `G_K`, `K = ⌊λX/log X⌋`, where `Z` is the
`Z` of Lemma 3.1 with `R = √X` (so `L = log X`) and the weights of the classes. -/
theorem deg_sandwich {σ S c₀ d₀ u₀ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : Squarefree S)
    (hS0 : 0 < S) (h0 : IsDeparture σ S c₀ d₀ u₀) {α β : ℝ} (hαβ : α ≤ β)
    (hα : sInf (Theta c₀ d₀) < α) (hβ : β < sSup (Theta c₀ d₀)) {lam b ε : ℝ}
    (hlam : 0 < lam) (hb : 0 < b) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᶠ X in atTop, ∀ t ∈ paramSet c₀ d₀ X, b * √X ≤ t.1 → α ≤ (t.2 : ℝ) / t.1 →
      (t.2 : ℝ) / t.1 ≤ β →
      Zpaper (modulus c₀ d₀) (classWeight c₀ d₀ (modulus c₀ d₀))
          ((1 - ε) * Apar c₀ d₀ lam X t) √X t ≤
        degK σ S X ⌊lam * X / Real.log X⌋₊ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) ∧
      degK σ S X ⌊lam * X / Real.log X⌋₊ (param c₀ d₀ u₀ ((t.1 : ℤ), t.2)) ≤
        Zpaper (modulus c₀ d₀) (classWeight c₀ d₀ (modulus c₀ d₀))
          ((1 + ε) * Apar c₀ d₀ lam X t) √X t := by
  have hd := h0.pos_d
  have hdc := h0.lt_c
  have hΔ := h0.delta_ne_zero hσ hS0
  have hd' : (0 : ℝ) < d₀ := by exact_mod_cast hd
  have hdc' : (d₀ : ℝ) < c₀ := by exact_mod_cast hdc
  have hΔ' : (c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2 ≠ 0 := by exact_mod_cast hΔ
  obtain ⟨hΘ, -, -, -, -⟩ := Theta_eq_Ioo hd' hdc' hΔ'
  obtain ⟨m, hm, hg⟩ := Theta_C0_lower hd' hdc' hΔ'
  set θ₁ := sInf (Theta c₀ d₀) with hθ₁
  set θ₂ := sSup (Theta c₀ d₀) with hθ₂
  have hαΘ : α ∈ Theta c₀ d₀ := by rw [hΘ]; exact ⟨hα, by linarith⟩
  have hβΘ : β ∈ Theta c₀ d₀ := by rw [hΘ]; exact ⟨by linarith, hβ⟩
  set κ := 1 - max (2 * α ^ 2) (2 * β ^ 2) with hκ
  have hκ0 : 0 < κ := by
    have h1 := hαΘ.1
    have h2 := hβΘ.1
    rw [hκ, sub_pos]; exact max_lt h1 h2
  have hκ1 : κ ≤ 1 := by
    rw [hκ]; have : 0 ≤ 2 * α ^ 2 := by positivity
    linarith [le_max_left (2 * α ^ 2) (2 * β ^ 2)]
  set δ₀ := min (α - θ₁) (θ₂ - β) with hδ₀
  have hδ₀0 : 0 < δ₀ := lt_min (by linarith) (by linarith)
  set η := min (δ₀ / 2) (ε * κ / 4) with hηdef
  have hη0 : 0 < η := lt_min (by linarith) (by positivity)
  set Δr : ℝ := |((c₀ ^ 2 - 2 * d₀ ^ 2 : ℤ) : ℝ)| with hΔr
  have hΔ0 : 0 < Δr := abs_pos.2 (by exact_mod_cast hΔ)
  set Cm : ℝ := 2 * c₀ + 4 * d₀ with hCm
  have hCm0 : 0 ≤ Cm := by rw [hCm]; linarith
  set B := 2 * lam / (b ^ 2 * κ) with hB
  have hB0 : 0 ≤ B := by positivity
  -- the smallness conditions, as `log X → ∞`
  have hτ : Tendsto (fun X : ℝ => (Real.log X)⁻¹) atTop (𝓝 0) :=
    Real.tendsto_log_atTop.inv_tendsto_atTop
  have E1 : ∀ᶠ X : ℝ in atTop, 8 * Δr * lam / (κ * b ^ 2) * (Real.log X)⁻¹ ≤ ε * κ / 4 := by
    have := hτ.const_mul (8 * Δr * lam / (κ * b ^ 2))
    rw [mul_zero] at this
    exact this.eventually_le_const (by positivity)
  have E2 : ∀ᶠ X : ℝ in atTop, 2 * (B * (Real.log X)⁻¹) * (2 * Δr) ≤ 1 := by
    have := (hτ.const_mul (2 * B * (2 * Δr)))
    rw [mul_zero] at this
    filter_upwards [this.eventually_le_const one_pos] with X hX
    linarith
  have E3 : ∀ᶠ X : ℝ in atTop, B * (Real.log X)⁻¹ * (2 * Δr) ≤ η := by
    have := (hτ.const_mul (B * (2 * Δr)))
    rw [mul_zero] at this
    filter_upwards [this.eventually_le_const hη0] with X hX
    linarith
  have E4 : ∀ᶠ X : ℝ in atTop,
      Cm * (B * (Real.log X)⁻¹ * (2 * Δr)) ^ 2 * (2 * Δr) / m ≤ 1 := by
    have := ((hτ.pow 2).const_mul (Cm * (B * (2 * Δr)) ^ 2 * (2 * Δr) / m))
    rw [zero_pow two_ne_zero, mul_zero] at this
    filter_upwards [this.eventually_le_const one_pos] with X hX
    have e : Cm * (B * (Real.log X)⁻¹ * (2 * Δr)) ^ 2 * (2 * Δr) / m =
        Cm * (B * (2 * Δr)) ^ 2 * (2 * Δr) / m * (Real.log X)⁻¹ ^ 2 := by ring
    rw [e]; exact hX
  have E5 : ∀ᶠ X : ℝ in atTop, Real.log X ≤ ε * lam / 2 * X := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simp only [pow_one, one_mul, add_zero] at h
    filter_upwards [h.eventually_le_const (by positivity : (0 : ℝ) < ε * lam / 2),
      eventually_gt_atTop 0] with X hX hX0
    rwa [div_le_iff₀ hX0] at hX
  filter_upwards [E1, E2, E3, E4, E5, eventually_gt_atTop 1, eventually_ge_atTop (1 / m)] with
    X e1 e2 e3 e4 e5 hX1 hXm
  rintro ⟨q, p⟩ ht hbq hαθ hθβ
  simp only at hbq hαθ hθβ ⊢
  have hL : 0 < Real.log X := Real.log_pos hX1
  have hX0 : 0 < X := by linarith
  have hmX : 1 ≤ m * X := by rwa [div_le_iff₀ hm, mul_comm] at hXm
  set Λ := lam * X / Real.log X with hΛdef
  have hΛ0 : 0 ≤ Λ := by positivity
  have hmem := mem_paramSet hd hdc hΔ hm hg hmX
  obtain ⟨hadm, -⟩ := (hmem (q, p)).1 ht
  simp only at hadm
  have hq1 : 1 ≤ q := by have : (0 : ℤ) < q := hadm.1; omega
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq1
  set θ := (p : ℝ) / q with hθdef
  -- `2θ² ≤ 1 - κ`
  have hθ2 : 2 * θ ^ 2 ≤ 1 - κ := by
    rw [hκ]; simpa using sq_le_max_of_mem hαθ hθβ
  have hθ : 2 * (p : ℝ) ^ 2 ≤ (1 - κ) * (q : ℝ) ^ 2 := by
    have e : (p : ℝ) = θ * q := by rw [hθdef]; field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_right hθ2 (sq_nonneg (q : ℝ))
    nlinarith
  -- `q² ≥ b² X`
  have hq2 : b ^ 2 * X ≤ (q : ℝ) ^ 2 := by
    have : (b * √X) ^ 2 ≤ (q : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hbq 2
    rwa [mul_pow, Real.sq_sqrt hX0.le] at this
  have hbX : 0 < b ^ 2 * X := by positivity
  -- the radius
  set r := Λ * hOf c₀ d₀ q p / (Δr * (q : ℝ) ^ 2 * (1 - 2 * θ ^ 2)) with hr
  have h1θ : κ ≤ 1 - 2 * θ ^ 2 := by linarith
  have hh : (hOf c₀ d₀ q p : ℝ) ≤ 2 * Δr := hOf_le hΔ hadm.2.1
  have hh0 : (0 : ℝ) ≤ hOf c₀ d₀ q p := by unfold hOf; positivity
  have hrB : r ≤ B * (Real.log X)⁻¹ := by
    have hden : Δr * (b ^ 2 * X) * κ ≤ Δr * (q : ℝ) ^ 2 * (1 - 2 * θ ^ 2) := by
      have := mul_le_mul hq2 h1θ hκ0.le (sq_nonneg _)
      calc Δr * (b ^ 2 * X) * κ = Δr * (b ^ 2 * X * κ) := by ring
        _ ≤ Δr * ((q : ℝ) ^ 2 * (1 - 2 * θ ^ 2)) := mul_le_mul_of_nonneg_left this hΔ0.le
        _ = _ := by ring
    calc r ≤ Λ * (2 * Δr) / (Δr * (b ^ 2 * X) * κ) := by
          rw [hr]
          apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hh hΛ0) (by positivity)
            hden
      _ = B * (Real.log X)⁻¹ := by
          rw [hΛdef, hB]; field_simp
  have hr0 : 0 ≤ r := by
    rw [hr]; have : 0 < 1 - 2 * θ ^ 2 := by linarith
    positivity
  have hrW : r * (2 * Δr) ≤ B * (Real.log X)⁻¹ * (2 * Δr) :=
    mul_le_mul_of_nonneg_right hrB (by positivity)
  -- the hypotheses of `deg_sandwich_of`
  have hsmall : 8 * Δr * Λ / (κ * (q : ℝ) ^ 2) ≤ ε * κ / 4 := by
    refine le_trans ?_ e1
    calc 8 * Δr * Λ / (κ * (q : ℝ) ^ 2) ≤ 8 * Δr * Λ / (κ * (b ^ 2 * X)) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hq2 hκ0.le
      _ = 8 * Δr * lam / (κ * b ^ 2) * (Real.log X)⁻¹ := by
          rw [hΛdef]; field_simp
  have hfin : 2 * r * (2 * Δr) ≤ 1 := by nlinarith
  have hη : r * (2 * Δr) ≤ η := hrW.trans e3
  have hcX : Cm * (r * (2 * Δr)) ^ 2 * (2 * Δr) / m ≤ 1 := by
    refine le_trans ?_ e4
    gcongr
  have hfl : (1 - ε / 2) * Λ ≤ ⌊Λ⌋₊ := by
    have h1 := Nat.lt_floor_add_one Λ
    have h2 : 1 ≤ ε / 2 * Λ := by
      rw [hΛdef, mul_div_assoc', le_div_iff₀ hL]
      have e : ε / 2 * (lam * X) = ε * lam / 2 * X := by ring
      rw [e, one_mul]; exact e5
    linarith
  have hΘη : ∀ s : ℝ, |θ - s| ≤ η → s ∈ Theta c₀ d₀ := by
    intro s hs
    rw [hΘ]
    have h1 : η ≤ δ₀ / 2 := min_le_left _ _
    have h2 : δ₀ ≤ α - θ₁ := min_le_left _ _
    have h3 : δ₀ ≤ θ₂ - β := min_le_right _ _
    rw [abs_le] at hs
    constructor <;> linarith [hs.1, hs.2]
  obtain ⟨A1, A2⟩ := deg_sandwich_of (u₀ := u₀) hσ hS hS0 h0 hm hg hmX ht hκ0 hκ1 hε0 hε1 hΛ0
    hθ hr hsmall hfin hη (min_le_right _ _) hΘη hcX hfl
  have hrad : ∀ e : ℝ, e * Apar c₀ d₀ lam X (q, p) / LOf √X = e * r := by
    intro e
    rw [LOf_sqrt hX0.le, hr, hΛdef]
    unfold Apar
    simp only
    ring
  unfold Zpaper
  simp only
  rw [hrad, hrad]
  exact ⟨A1, A2⟩

end ConicFarey
