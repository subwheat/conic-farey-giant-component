import ConicFarey.ParamAlgebra

/-!
# Brick Q2: the parametrisation of the departures (Proposition 2.2, bijection)

A departure `x = a/c` (`c = a + b`, `0 < a < b`, `gcd(a, b) = 1`, `c` odd, `5 ∤ abc`) is written
with `(c, d) = (a + b, b - a)`: `c, d` odd and coprime, `0 < d < c`, `5 ∤ c(c - d)(c + d)`; its
first trace is `(σ, S)` with `c² - 2d² = σ S u²` (`IsDeparture`).

Fix a departure `(c₀, d₀, u₀)` of trace `(σ, S)`, `S ≥ 1` squarefree.  `param_bijOn`: the map
`(q, p) ↦ (C, D, u₀U)/h`, `h = gcd(C, D)`, is a bijection from the admitted vectors
(`Admitted`: `q > 0`, primitive, `U > 0`, `0 < D < C`, `(C, D)/h` odd with the condition at `5`)
onto the departures of trace `(σ, S)`.

The inverse is explicit: `θ = B/(A + k)` with `A = cc₀ - 2dd₀`, `B = dc₀ - cd₀`, `k = σSu₀u`
(`surj_identities`).
-/

namespace ConicFarey

/-- A departure in the coordinates `(c, d) = (a + b, b - a)`, of first trace `(σ, S)`. -/
structure IsDeparture (σ S c d u : ℤ) : Prop where
  odd_c : Odd c
  odd_d : Odd d
  pos_d : 0 < d
  lt_c : d < c
  cop : IsCoprime c d
  five : ¬ (5 : ℤ) ∣ c * (c - d) * (c + d)
  pos_u : 0 < u
  trace : c ^ 2 - 2 * d ^ 2 = σ * S * u ^ 2

/-- `h = gcd(C, D)`. -/
def hOf (c₀ d₀ q p : ℤ) : ℤ := (Int.gcd (Cof c₀ d₀ q p) (Dof c₀ d₀ q p) : ℤ)

/-- The parametrisation `(q, p) ↦ (c, d, u) = (C, D, u₀U)/h`. -/
def param (c₀ d₀ u₀ : ℤ) (v : ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (Cof c₀ d₀ v.1 v.2 / hOf c₀ d₀ v.1 v.2, Dof c₀ d₀ v.1 v.2 / hOf c₀ d₀ v.1 v.2,
    u₀ * Uof v.1 v.2 / hOf c₀ d₀ v.1 v.2)

/-- Admitted vectors: `q > 0`, primitive, `|θ| < 1/√2` (`U > 0`), `θ ∈ Θ` (`0 < D < C`), and
`(c, d) = (C, D)/h` odd with `5 ∤ c(c - d)(c + d)`. -/
def Admitted (c₀ d₀ : ℤ) (v : ℤ × ℤ) : Prop :=
  0 < v.1 ∧ IsCoprime v.1 v.2 ∧ 0 < Uof v.1 v.2 ∧ 0 < Dof c₀ d₀ v.1 v.2 ∧
    Dof c₀ d₀ v.1 v.2 < Cof c₀ d₀ v.1 v.2 ∧
    Odd (Cof c₀ d₀ v.1 v.2 / hOf c₀ d₀ v.1 v.2) ∧ Odd (Dof c₀ d₀ v.1 v.2 / hOf c₀ d₀ v.1 v.2) ∧
    ¬ (5 : ℤ) ∣ (Cof c₀ d₀ v.1 v.2 / hOf c₀ d₀ v.1 v.2) *
      (Cof c₀ d₀ v.1 v.2 / hOf c₀ d₀ v.1 v.2 - Dof c₀ d₀ v.1 v.2 / hOf c₀ d₀ v.1 v.2) *
      (Cof c₀ d₀ v.1 v.2 / hOf c₀ d₀ v.1 v.2 + Dof c₀ d₀ v.1 v.2 / hOf c₀ d₀ v.1 v.2)

lemma hOf_dvd_C (c₀ d₀ q p : ℤ) : hOf c₀ d₀ q p ∣ Cof c₀ d₀ q p := Int.gcd_dvd_left _ _

lemma hOf_dvd_D (c₀ d₀ q p : ℤ) : hOf c₀ d₀ q p ∣ Dof c₀ d₀ q p := Int.gcd_dvd_right _ _

lemma hOf_pos {c₀ d₀ q p : ℤ} (hC : Cof c₀ d₀ q p ≠ 0) : 0 < hOf c₀ d₀ q p := by
  unfold hOf
  exact_mod_cast Int.gcd_pos_of_ne_zero_left _ hC

/-- The explicit inverse: at `(q₁, p₁) = σ(A + k, B)`, `uC = u₀cU`, `uD = u₀dU` and
`U = 2k(A + k)`. -/
lemma surj_identities {σ S c d u c₀ d₀ u₀ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hc : c ^ 2 - 2 * d ^ 2 = σ * S * u ^ 2) (hc₀ : c₀ ^ 2 - 2 * d₀ ^ 2 = σ * S * u₀ ^ 2) :
    u * Cof c₀ d₀ (σ * (c * c₀ - 2 * d * d₀ + σ * S * u₀ * u)) (σ * (d * c₀ - c * d₀)) =
        u₀ * c * Uof (σ * (c * c₀ - 2 * d * d₀ + σ * S * u₀ * u)) (σ * (d * c₀ - c * d₀)) ∧
      u * Dof c₀ d₀ (σ * (c * c₀ - 2 * d * d₀ + σ * S * u₀ * u)) (σ * (d * c₀ - c * d₀)) =
        u₀ * d * Uof (σ * (c * c₀ - 2 * d * d₀ + σ * S * u₀ * u)) (σ * (d * c₀ - c * d₀)) ∧
      Uof (σ * (c * c₀ - 2 * d * d₀ + σ * S * u₀ * u)) (σ * (d * c₀ - c * d₀)) =
        2 * (σ * S * u₀ * u) * (c * c₀ - 2 * d * d₀ + σ * S * u₀ * u) := by
  unfold Cof Dof Uof
  rcases hσ with rfl | rfl
  · refine ⟨?_, ?_, ?_⟩
    · linear_combination (-2*S*c₀*u*u₀^2 - c*c₀^2*u₀ + 2*c*d₀^2*u₀ + c₀^3*u - 2*c₀*d₀^2*u) * hc
        + (u*(S*c*u*u₀ + S*c₀*u^2 - 4*c*d*d₀ + 4*c₀*d^2)) * hc₀
    · linear_combination (-(c₀^2 - 2*d₀^2)*(d*u₀ + d₀*u)) * hc
        + (-u*(-S*d*u*u₀ + S*d₀*u^2 - 2*c*c₀*d + 4*d^2*d₀)) * hc₀
    · linear_combination (c₀^2 - 2*d₀^2) * hc + (S*u^2) * hc₀
  · refine ⟨?_, ?_, ?_⟩
    · linear_combination (2*S*c₀*u*u₀^2 - c*c₀^2*u₀ + 2*c*d₀^2*u₀ + c₀^3*u - 2*c₀*d₀^2*u) * hc
        + (-u*(S*c*u*u₀ + S*c₀*u^2 + 4*c*d*d₀ - 4*c₀*d^2)) * hc₀
    · linear_combination (-(c₀^2 - 2*d₀^2)*(d*u₀ + d₀*u)) * hc
        + (u*(-S*d*u*u₀ + S*d₀*u^2 + 2*c*c₀*d - 4*d^2*d₀)) * hc₀
    · linear_combination (c₀^2 - 2*d₀^2) * hc + (-S*u^2) * hc₀

/-- The sign of `A = cc₀ - 2dd₀` is `σ`, and `σ(A + k) > 0`, `k(A + k) > 0`. -/
lemma sign_facts {σ S c d u c₀ d₀ u₀ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : 0 < S)
    (hx : IsDeparture σ S c d u) (h0 : IsDeparture σ S c₀ d₀ u₀) :
    0 < σ * (c * c₀ - 2 * d * d₀ + σ * S * u₀ * u) ∧
      0 < (σ * S * u₀ * u) * (c * c₀ - 2 * d * d₀ + σ * S * u₀ * u) := by
  have hc := hx.trace
  have hc₀ := h0.trace
  have hd := hx.pos_d
  have hd₀ := h0.pos_d
  have hcp : 0 < c := hd.trans hx.lt_c
  have hcp₀ : 0 < c₀ := hd₀.trans h0.lt_c
  have hu := hx.pos_u
  have hu₀ := h0.pos_u
  have hk : 0 < S * u₀ * u := by positivity
  rcases hσ with rfl | rfl
  · have h1 : 0 < c ^ 2 - 2 * d ^ 2 := by rw [hc]; positivity
    have h2 : 0 < c₀ ^ 2 - 2 * d₀ ^ 2 := by rw [hc₀]; positivity
    have h3 : (2 * d * d₀) ^ 2 < (c * c₀) ^ 2 := by
      nlinarith [mul_pos h1 (pow_pos hcp₀ 2), mul_pos (pow_pos hd 2) h2]
    have h4 : 2 * d * d₀ < c * c₀ :=
      lt_of_le_of_lt (le_abs_self _) (abs_lt_of_sq_lt_sq h3 (by positivity))
    constructor <;> nlinarith
  · have h1 : 0 < 2 * d ^ 2 - c ^ 2 := by nlinarith
    have h2 : 0 < 2 * d₀ ^ 2 - c₀ ^ 2 := by nlinarith
    have h3 : (c * c₀) ^ 2 < (2 * d * d₀) ^ 2 := by
      nlinarith [mul_pos h1 (pow_pos hd₀ 2), mul_pos (pow_pos hcp 2) h2]
    have h4 : c * c₀ < 2 * d * d₀ :=
      lt_of_le_of_lt (le_abs_self _) (abs_lt_of_sq_lt_sq h3 (by positivity))
    constructor <;> nlinarith

/-- The departure `(c, d, u)` comes from the admitted vector `(q, p)` as soon as
`uC = u₀cU`, `uD = u₀dU`, `U > 0`, `q > 0`, `(q, p)` primitive. -/
lemma param_of_proportional {σ S c d u c₀ d₀ u₀ q p : ℤ} (hx : IsDeparture σ S c d u)
    (hu₀ : 0 < u₀) (hq : 0 < q) (hcop : IsCoprime q p) (hU : 0 < Uof q p)
    (e1 : u * Cof c₀ d₀ q p = u₀ * c * Uof q p) (e2 : u * Dof c₀ d₀ q p = u₀ * d * Uof q p) :
    Admitted c₀ d₀ (q, p) ∧ param c₀ d₀ u₀ (q, p) = (c, d, u) := by
  obtain ⟨x, y, hxy⟩ := hx.cop
  have hu := hx.pos_u
  set m := u₀ * Uof q p with hm
  -- `λ = xC + yD` and `m = uλ`
  set lam := x * Cof c₀ d₀ q p + y * Dof c₀ d₀ q p with hlam
  have hmlam : m = u * lam := by
    have : u * lam = x * (u * Cof c₀ d₀ q p) + y * (u * Dof c₀ d₀ q p) := by ring
    rw [this, e1, e2]
    linear_combination (-m) * hxy
  have hm0 : 0 < m := mul_pos hu₀ hU
  have hlam0 : 0 < lam := by
    rcases lt_trichotomy lam 0 with h | h | h
    · nlinarith
    · rw [h, mul_zero] at hmlam; omega
    · exact h
  have eC : Cof c₀ d₀ q p = lam * c := by
    have : u * Cof c₀ d₀ q p = u * (lam * c) := by linear_combination e1 + c * hmlam - c * hm
    exact mul_left_cancel₀ hu.ne' this
  have eD : Dof c₀ d₀ q p = lam * d := by
    have : u * Dof c₀ d₀ q p = u * (lam * d) := by linear_combination e2 + d * hmlam - d * hm
    exact mul_left_cancel₀ hu.ne' this
  have hh : hOf c₀ d₀ q p = lam := by
    unfold hOf
    rw [eC, eD, Int.gcd_mul_left, Int.isCoprime_iff_gcd_eq_one.1 ⟨x, y, hxy⟩, mul_one,
      Int.natAbs_of_nonneg hlam0.le]
  have hc' : Cof c₀ d₀ q p / hOf c₀ d₀ q p = c := by
    rw [hh, eC, Int.mul_ediv_cancel_left _ hlam0.ne']
  have hd' : Dof c₀ d₀ q p / hOf c₀ d₀ q p = d := by
    rw [hh, eD, Int.mul_ediv_cancel_left _ hlam0.ne']
  have hu' : u₀ * Uof q p / hOf c₀ d₀ q p = u := by
    rw [hh, ← hm, hmlam, Int.mul_ediv_cancel _ hlam0.ne']
  refine ⟨⟨hq, hcop, hU, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [eD]; exact mul_pos hlam0 hx.pos_d
  · rw [eC, eD]; exact mul_lt_mul_of_pos_left hx.lt_c hlam0
  · simp only; rw [hc']; exact hx.odd_c
  · simp only; rw [hd']; exact hx.odd_d
  · simp only; rw [hc', hd']; exact hx.five
  · simp only [param]; rw [hc', hd', hu']

/-- **Proposition 2.2 (bijection)**: `(q, p) ↦ (C, D, u₀U)/h` is a bijection from the admitted
vectors onto the departures of trace `(σ, S)`. -/
theorem param_bijOn {σ S c₀ d₀ u₀ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : Squarefree S) (hS0 : 0 < S)
    (h0 : IsDeparture σ S c₀ d₀ u₀) :
    Set.BijOn (param c₀ d₀ u₀) {v | Admitted c₀ d₀ v}
      {x | IsDeparture σ S x.1 x.2.1 x.2.2} := by
  have hΔ0 : c₀ ^ 2 - 2 * d₀ ^ 2 ≠ 0 := by
    rw [h0.trace]
    have := h0.pos_u
    rcases hσ with rfl | rfl
    · positivity
    · have : 0 < S * u₀ ^ 2 := by positivity
      linarith
  refine ⟨?_, ?_, ?_⟩
  · -- maps to
    rintro ⟨q, p⟩ ⟨hq, hcop, hU, hD0, hDC, hoc, hod, h5⟩
    simp only at hq hcop hU hD0 hDC hoc hod h5
    have hh : 0 < hOf c₀ d₀ q p := hOf_pos (by linarith)
    have eC : Cof c₀ d₀ q p = hOf c₀ d₀ q p * (Cof c₀ d₀ q p / hOf c₀ d₀ q p) :=
      (Int.mul_ediv_cancel' (hOf_dvd_C _ _ _ _)).symm
    have eD : Dof c₀ d₀ q p = hOf c₀ d₀ q p * (Dof c₀ d₀ q p / hOf c₀ d₀ q p) :=
      (Int.mul_ediv_cancel' (hOf_dvd_D _ _ _ _)).symm
    have hdu : hOf c₀ d₀ q p ∣ u₀ * Uof q p :=
      dvd_u0U hσ hS h0.trace (hOf_dvd_C _ _ _ _) (hOf_dvd_D _ _ _ _)
    have eU : u₀ * Uof q p = hOf c₀ d₀ q p * (u₀ * Uof q p / hOf c₀ d₀ q p) :=
      (Int.mul_ediv_cancel' hdu).symm
    show IsDeparture σ S _ _ _
    refine ⟨hoc, hod, ?_, ?_, ?_, h5, ?_, ?_⟩
    · exact Int.ediv_pos_of_pos_of_dvd hD0 hh.le (hOf_dvd_D _ _ _ _)
    · have : hOf c₀ d₀ q p * (Dof c₀ d₀ q p / hOf c₀ d₀ q p) <
          hOf c₀ d₀ q p * (Cof c₀ d₀ q p / hOf c₀ d₀ q p) := by rw [← eC, ← eD]; exact hDC
      exact lt_of_mul_lt_mul_left this hh.le
    · have hg : 0 < Int.gcd (Cof c₀ d₀ q p) (Dof c₀ d₀ q p) :=
        Int.gcd_pos_of_ne_zero_left _ (by linarith)
      exact Int.isCoprime_iff_gcd_eq_one.2 (Int.gcd_div_gcd_div_gcd hg)
    · exact Int.ediv_pos_of_pos_of_dvd (mul_pos h0.pos_u hU) hh.le hdu
    · have key : hOf c₀ d₀ q p ^ 2 * ((Cof c₀ d₀ q p / hOf c₀ d₀ q p) ^ 2 -
          2 * (Dof c₀ d₀ q p / hOf c₀ d₀ q p) ^ 2) =
          hOf c₀ d₀ q p ^ 2 * (σ * S * (u₀ * Uof q p / hOf c₀ d₀ q p) ^ 2) := by
        have e1 := norm_CD c₀ d₀ q p
        rw [h0.trace] at e1
        calc hOf c₀ d₀ q p ^ 2 * ((Cof c₀ d₀ q p / hOf c₀ d₀ q p) ^ 2 -
              2 * (Dof c₀ d₀ q p / hOf c₀ d₀ q p) ^ 2)
            = (hOf c₀ d₀ q p * (Cof c₀ d₀ q p / hOf c₀ d₀ q p)) ^ 2 -
              2 * (hOf c₀ d₀ q p * (Dof c₀ d₀ q p / hOf c₀ d₀ q p)) ^ 2 := by ring
          _ = Cof c₀ d₀ q p ^ 2 - 2 * Dof c₀ d₀ q p ^ 2 := by rw [← eC, ← eD]
          _ = σ * S * (u₀ * Uof q p) ^ 2 := by rw [e1]; ring
          _ = σ * S * (hOf c₀ d₀ q p * (u₀ * Uof q p / hOf c₀ d₀ q p)) ^ 2 := by rw [← eU]
          _ = _ := by ring
      exact mul_left_cancel₀ (pow_ne_zero 2 hh.ne') key
  · -- injective
    rintro ⟨q, p⟩ ⟨hq, hcop, hU, hD0, hDC, -⟩ ⟨Q, P⟩ ⟨hQ, hcop', hU', hD0', hDC', -⟩ heq
    simp only at hq hcop hU hD0 hDC hQ hcop' hU' hD0' hDC'
    have hc : Cof c₀ d₀ q p / hOf c₀ d₀ q p = Cof c₀ d₀ Q P / hOf c₀ d₀ Q P :=
      congrArg Prod.fst heq
    have hd : Dof c₀ d₀ q p / hOf c₀ d₀ q p = Dof c₀ d₀ Q P / hOf c₀ d₀ Q P :=
      congrArg (fun x => x.2.1) heq
    have hK := K1_formula (c₀ := c₀) (d₀ := d₀) (q := q) (p := p) (Q := Q) (P := P)
      (Int.mul_ediv_cancel' (hOf_dvd_C _ _ _ _)).symm
      (Int.mul_ediv_cancel' (hOf_dvd_D _ _ _ _)).symm
      (Int.mul_ediv_cancel' (hOf_dvd_C _ _ _ _)).symm
      (Int.mul_ediv_cancel' (hOf_dvd_D _ _ _ _)).symm
    rw [hc, hd, show Dof c₀ d₀ Q P / hOf c₀ d₀ Q P * (Cof c₀ d₀ Q P / hOf c₀ d₀ Q P) -
      Dof c₀ d₀ Q P / hOf c₀ d₀ Q P * (Cof c₀ d₀ Q P / hOf c₀ d₀ Q P) = 0 by ring,
      mul_zero] at hK
    have hpos : 0 < q * Q - 2 * p * P := by
      unfold Uof at hU hU'
      have h3 : (2 * p * P) ^ 2 < (q * Q) ^ 2 := by
        have := mul_lt_mul'' hU hU' (by positivity) (by positivity)
        nlinarith
      have := lt_of_le_of_lt (le_abs_self _) (abs_lt_of_sq_lt_sq h3 (by positivity))
      linarith
    have hpq : p * Q - q * P = 0 := by
      rcases mul_eq_zero.1 hK.symm with h | h
      · rcases mul_eq_zero.1 h with h' | h'
        · rcases mul_eq_zero.1 h' with h'' | h''
          · norm_num at h''
          · exact absurd h'' hΔ0
        · exact absurd h' hpos.ne'
      · exact h
    have h1 : q ∣ Q := by
      have : q ∣ p * Q := ⟨P, by linarith⟩
      exact hcop.dvd_of_dvd_mul_left this
    have h2 : Q ∣ q := by
      have : Q ∣ P * q := ⟨p, by linarith⟩
      exact hcop'.dvd_of_dvd_mul_left this
    have hqQ : q = Q := Int.dvd_antisymm hq.le hQ.le h1 h2
    subst hqQ
    have : p = P := by
      have : q * (p - P) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hq.ne'
      · linarith
    rw [this]
  · -- surjective
    rintro ⟨c, d, u⟩ hx
    change IsDeparture σ S c d u at hx
    obtain ⟨e1, e2, e3⟩ := surj_identities (c := c) (d := d) (u := u) (c₀ := c₀) (d₀ := d₀)
      (u₀ := u₀) hσ hx.trace h0.trace
    obtain ⟨hq1, hkA⟩ := sign_facts hσ hS0 hx h0
    set q₁ := σ * (c * c₀ - 2 * d * d₀ + σ * S * u₀ * u) with hq₁
    set p₁ := σ * (d * c₀ - c * d₀) with hp₁
    have hg : 0 < Int.gcd q₁ p₁ := Int.gcd_pos_of_ne_zero_left _ hq1.ne'
    obtain ⟨q, p, hqp, eq, ep⟩ := Int.exists_gcd_one hg
    set g : ℤ := (Int.gcd q₁ p₁ : ℤ) with hgdef
    have hg' : (0 : ℤ) < g := by rw [hgdef]; exact_mod_cast hg
    have hq : 0 < q := by
      rw [eq] at hq1
      exact pos_of_mul_pos_left hq1 hg'.le
    have hU1 : 0 < Uof q₁ p₁ := by rw [e3, mul_assoc]; exact mul_pos two_pos hkA
    have sC : Cof c₀ d₀ q₁ p₁ = g ^ 2 * Cof c₀ d₀ q p := by rw [eq, ep]; unfold Cof; ring
    have sD : Dof c₀ d₀ q₁ p₁ = g ^ 2 * Dof c₀ d₀ q p := by rw [eq, ep]; unfold Dof; ring
    have sU : Uof q₁ p₁ = g ^ 2 * Uof q p := by rw [eq, ep]; unfold Uof; ring
    have hg2 : g ^ 2 ≠ 0 := pow_ne_zero 2 hg'.ne'
    have hU : 0 < Uof q p := by
      rw [sU] at hU1
      exact pos_of_mul_pos_right hU1 (by positivity)
    have f1 : u * Cof c₀ d₀ q p = u₀ * c * Uof q p := by
      rw [sC, sU] at e1
      exact mul_left_cancel₀ hg2 (by linear_combination e1)
    have f2 : u * Dof c₀ d₀ q p = u₀ * d * Uof q p := by
      rw [sD, sU] at e2
      exact mul_left_cancel₀ hg2 (by linear_combination e2)
    obtain ⟨hadm, hpar⟩ := param_of_proportional hx h0.pos_u hq
      (Int.isCoprime_iff_gcd_eq_one.2 hqp) hU f1 f2
    exact ⟨(q, p), hadm, hpar⟩

end ConicFarey
