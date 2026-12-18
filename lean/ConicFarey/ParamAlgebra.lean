import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Brick Q1: the algebra of the parametrisation (§2 of the paper)

`Z₀ = c₀ + d₀√2` is a fixed departure, `Δ = c₀² - 2d₀²`.  For `(q, p)` put
`C + D√2 = Z₀ (q + p√2)²`, i.e. `C = c₀(q² + 2p²) + 4d₀qp`, `D = d₀(q² + 2p²) + 2c₀qp`, and
`U = q² - 2p²`.

* `norm_CD`: `C² - 2D² = Δ U²`;
* `cross_CD`: `DC' - D'C = 2Δ(qQ - 2pP)(pQ - qP)` (equation (4.1) of the paper);
* `dvd_two_Delta` (Lemma 2.1, first half): for primitive `(q, p)`, a common divisor `h` of `C`
  and `D` divides `2Δ`;
* `dvd_u0U` (Lemma 2.1, second half): if `Δ = ±S u₀²` with `S` squarefree, then `h ∣ u₀U`;
* `K1_formula`: with `(c, d) = (C, D)/h`, `(c', d') = (C', D')/h'`:
  `h h' (dc' - d'c) = 2Δ(qQ - 2pP)(pQ - qP)`.
-/

namespace ConicFarey

/-- `C` of the paper: `C + D√2 = Z₀ (q + p√2)²`. -/
def Cof (c₀ d₀ q p : ℤ) : ℤ := c₀ * (q ^ 2 + 2 * p ^ 2) + 4 * d₀ * q * p

/-- `D` of the paper. -/
def Dof (c₀ d₀ q p : ℤ) : ℤ := d₀ * (q ^ 2 + 2 * p ^ 2) + 2 * c₀ * q * p

/-- `U = q² - 2p²`. -/
def Uof (q p : ℤ) : ℤ := q ^ 2 - 2 * p ^ 2

lemma norm_CD (c₀ d₀ q p : ℤ) :
    Cof c₀ d₀ q p ^ 2 - 2 * Dof c₀ d₀ q p ^ 2 = (c₀ ^ 2 - 2 * d₀ ^ 2) * Uof q p ^ 2 := by
  unfold Cof Dof Uof; ring

/-- The determinant between two parameters (the first form of (4.1)). -/
lemma cross_CD (c₀ d₀ q p Q P : ℤ) :
    Dof c₀ d₀ q p * Cof c₀ d₀ Q P - Dof c₀ d₀ Q P * Cof c₀ d₀ q p =
      2 * (c₀ ^ 2 - 2 * d₀ ^ 2) * (q * Q - 2 * p * P) * (p * Q - q * P) := by
  unfold Cof Dof; ring

/-- The adjugate of multiplication by `Z₀`. -/
lemma adj_CD (c₀ d₀ q p : ℤ) :
    c₀ * Cof c₀ d₀ q p - 2 * d₀ * Dof c₀ d₀ q p = (c₀ ^ 2 - 2 * d₀ ^ 2) * (q ^ 2 + 2 * p ^ 2) ∧
      c₀ * Dof c₀ d₀ q p - d₀ * Cof c₀ d₀ q p = (c₀ ^ 2 - 2 * d₀ ^ 2) * (2 * q * p) := by
  unfold Cof Dof; constructor <;> ring

/-- **Lemma 2.1, first half**: for primitive `(q, p)`, `h ∣ C` and `h ∣ D` imply `h ∣ 2Δ`. -/
lemma dvd_two_Delta {c₀ d₀ q p h : ℤ} (hcop : IsCoprime q p) (hC : h ∣ Cof c₀ d₀ q p)
    (hD : h ∣ Dof c₀ d₀ q p) : h ∣ 2 * (c₀ ^ 2 - 2 * d₀ ^ 2) := by
  set Δ := c₀ ^ 2 - 2 * d₀ ^ 2 with hΔ
  obtain ⟨e1, e2⟩ := adj_CD c₀ d₀ q p
  have hA : h ∣ Δ * (q ^ 2 + 2 * p ^ 2) := by
    rw [← e1]; exact dvd_sub (dvd_mul_of_dvd_right hC _) (dvd_mul_of_dvd_right hD _)
  have hB : h ∣ Δ * (2 * q * p) := by
    rw [← e2]; exact dvd_sub (dvd_mul_of_dvd_right hD _) (dvd_mul_of_dvd_right hC _)
  -- `Δq³ = q·ΔA - p·ΔB` and `4Δp³ = 2p·ΔA - q·ΔB`
  have hq3 : h ∣ Δ * q ^ 3 := by
    have : Δ * q ^ 3 = q * (Δ * (q ^ 2 + 2 * p ^ 2)) - p * (Δ * (2 * q * p)) := by ring
    rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hA _) (dvd_mul_of_dvd_right hB _)
  have hp3 : h ∣ Δ * (4 * p ^ 3) := by
    have : Δ * (4 * p ^ 3) = 2 * p * (Δ * (q ^ 2 + 2 * p ^ 2)) - q * (Δ * (2 * q * p)) := by
      ring
    rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hA _) (dvd_mul_of_dvd_right hB _)
  rcases Int.even_or_odd q with ⟨r, hr⟩ | hqodd
  · -- `q` even, so `p` odd and `A ≡ 2 mod 4`
    have hpodd : Odd p := by
      rcases Int.even_or_odd p with ⟨s, hs⟩ | hp
      · exfalso
        obtain ⟨u, v, huv⟩ := hcop
        have : (2 : ℤ) ∣ 1 := ⟨u * r + v * s, by rw [← huv, hr, hs]; ring⟩
        omega
      · exact hp
    obtain ⟨s, hs⟩ := hpodd
    obtain ⟨u, v, huv⟩ := (IsCoprime.pow (m := 3) (n := 3) hcop)
    -- `4Δ ∈ (Δq³, 4Δp³)`
    have h4 : h ∣ 4 * Δ := by
      have : 4 * Δ = (4 * u) * (Δ * q ^ 3) + v * (Δ * (4 * p ^ 3)) := by
        rw [show 4 * Δ = 4 * Δ * 1 by ring, ← huv]; ring
      rw [this]; exact dvd_add (dvd_mul_of_dvd_right hq3 _) (dvd_mul_of_dvd_right hp3 _)
    have : 2 * Δ = Δ * (q ^ 2 + 2 * p ^ 2) - (r ^ 2 + 2 * s ^ 2 + 2 * s) * (4 * Δ) := by
      rw [hr, hs]; ring
    rw [this]; exact dvd_sub hA (dvd_mul_of_dvd_right h4 _)
  · -- `q` odd: `q³` and `4p³` are coprime, so `h ∣ Δ`
    have hc2 : IsCoprime (q ^ 3) (4 * p ^ 3) := by
      refine IsCoprime.mul_right ?_ (IsCoprime.pow hcop)
      have : IsCoprime q 2 := by
        obtain ⟨k, hk⟩ := hqodd
        exact ⟨1, -k, by rw [hk]; ring⟩
      have h4 : IsCoprime q 4 := by
        have := this.mul_right this; norm_num at this; exact this
      exact h4.pow_left
    obtain ⟨u, v, huv⟩ := hc2
    have hΔd : h ∣ Δ := by
      have : Δ = u * (Δ * q ^ 3) + v * (Δ * (4 * p ^ 3)) := by
        linear_combination (-Δ) * huv
      rw [this]; exact dvd_add (dvd_mul_of_dvd_right hq3 _) (dvd_mul_of_dvd_right hp3 _)
    exact dvd_mul_of_dvd_right hΔd _

/-- `a² ∣ S b²` with `S` squarefree implies `a ∣ b`. -/
lemma dvd_of_sq_dvd_squarefree_mul {a b S : ℤ} (hS : Squarefree S) (h : a ^ 2 ∣ S * b ^ 2) :
    a ∣ b := by
  by_cases h0 : Int.gcd a b = 0
  · obtain ⟨ha, hb⟩ := Int.gcd_eq_zero_iff.1 h0
    rw [ha, hb]
  obtain ⟨g, a', b', hg, hcop, rfl, rfl⟩ := Int.exists_gcd_one' (Nat.pos_of_ne_zero h0)
  have hg0 : ((g : ℤ) ^ 2) ≠ 0 := by positivity
  have h' : a' ^ 2 ∣ S * b' ^ 2 := by
    have : a' ^ 2 * (g : ℤ) ^ 2 ∣ S * b' ^ 2 * (g : ℤ) ^ 2 := by
      have e1 : (a' * (g : ℤ)) ^ 2 = a' ^ 2 * (g : ℤ) ^ 2 := by ring
      have e2 : S * (b' * (g : ℤ)) ^ 2 = S * b' ^ 2 * (g : ℤ) ^ 2 := by ring
      rwa [e1, e2] at h
    exact (mul_dvd_mul_iff_right hg0).1 this
  have hc : IsCoprime (a' ^ 2) (b' ^ 2) :=
    (Int.isCoprime_iff_gcd_eq_one.2 hcop).pow
  have hS' : a' * a' ∣ S := by
    rw [← sq]; exact hc.dvd_of_dvd_mul_right h'
  have hu : IsUnit a' := hS a' hS'
  exact mul_dvd_mul_right (hu.dvd) _

/-- **Lemma 2.1, second half**: if `Δ = σ S u₀²` with `σ = ±1` and `S` squarefree, a common
divisor `h` of `C` and `D` divides `u₀ U`, so `u = u₀U/h` is an integer. -/
lemma dvd_u0U {c₀ d₀ q p h σ S u₀ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : Squarefree S)
    (hΔ : c₀ ^ 2 - 2 * d₀ ^ 2 = σ * S * u₀ ^ 2) (hC : h ∣ Cof c₀ d₀ q p)
    (hD : h ∣ Dof c₀ d₀ q p) : h ∣ u₀ * Uof q p := by
  apply dvd_of_sq_dvd_squarefree_mul hS
  have h2 : h ^ 2 ∣ Cof c₀ d₀ q p ^ 2 - 2 * Dof c₀ d₀ q p ^ 2 :=
    dvd_sub (pow_dvd_pow_of_dvd hC 2) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hD 2) _)
  rw [norm_CD, hΔ] at h2
  rcases hσ with rfl | rfl
  · convert h2 using 1; ring
  · have : h ^ 2 ∣ -(-1 * S * u₀ ^ 2 * Uof q p ^ 2) := (dvd_neg).2 h2
    convert this using 1; ring

/-- **The determinant formula (4.1)**: with `C = hc`, `D = hd`, `C' = h'c'`, `D' = h'd'`,
`h h' (dc' - d'c) = 2Δ(qQ - 2pP)(pQ - qP)`. -/
lemma K1_formula {c₀ d₀ q p Q P h h' c d c' d' : ℤ} (hC : Cof c₀ d₀ q p = h * c)
    (hD : Dof c₀ d₀ q p = h * d) (hC' : Cof c₀ d₀ Q P = h' * c')
    (hD' : Dof c₀ d₀ Q P = h' * d') :
    h * h' * (d * c' - d' * c) =
      2 * (c₀ ^ 2 - 2 * d₀ ^ 2) * (q * Q - 2 * p * P) * (p * Q - q * P) := by
  rw [← cross_CD, hC, hD, hC', hD']; ring

/-- The real form: `C₀(θ)² - 2D₀(θ)² = Δ(1 - 2θ²)²` (first identity of (2.2)). -/
lemma norm_CD_real (c₀ d₀ θ : ℝ) :
    (c₀ * (1 + 2 * θ ^ 2) + 4 * d₀ * θ) ^ 2 - 2 * (d₀ * (1 + 2 * θ ^ 2) + 2 * c₀ * θ) ^ 2 =
      (c₀ ^ 2 - 2 * d₀ ^ 2) * (1 - 2 * θ ^ 2) ^ 2 := by ring

end ConicFarey
