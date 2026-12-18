import ConicFarey.ConicRegion
import ConicFarey.AdmitClass

/-!
# Brick Q5: the interval `Θ` (Proposition 2.2, "the interval")

`C₀(θ) = c₀(1 + 2θ²) + 4d₀θ`, `D₀(θ) = d₀(1 + 2θ²) + 2c₀θ`, so that `C = q²C₀(p/q)`,
`D = q²D₀(p/q)`.  `Θ = {θ : 2θ² < 1, 0 < D₀(θ) < C₀(θ)}`.

* `cross_real`: `D₀(θ)C₀(θ') - D₀(θ')C₀(θ) = 2Δ(1 - 2θθ')(θ - θ')`, so `τ = D₀/C₀` is monotone
  on `|θ| < 1/√2` without derivatives;
* `Theta_eq_Ioo`: `Θ` is an open interval `(θ₁, θ₂)` containing `0`;
* `Theta_C0_lower`: `C₀ ≥ m > 0` on `[θ₁, θ₂]` (`m = Δ/c₀` if `Δ > 0`, `m = -Δ/(2d₀)` if `Δ < 0`);
* `C0_lipschitz`: `|C₀(s) - C₀(t)| ≤ 4(c₀ + d₀)|s - t|` on `[-1, 1]`.
-/

open Set Filter Topology

namespace ConicFarey

/-- `C₀(θ)`: `C = q² C₀(p/q)`. -/
def C0 (c₀ d₀ θ : ℝ) : ℝ := c₀ * (1 + 2 * θ ^ 2) + 4 * d₀ * θ

/-- `D₀(θ)`: `D = q² D₀(p/q)`. -/
def D0 (c₀ d₀ θ : ℝ) : ℝ := d₀ * (1 + 2 * θ ^ 2) + 2 * c₀ * θ

/-- The interval `Θ` of the paper (with `|θ| < 1/√2`). -/
def Theta (c₀ d₀ : ℝ) : Set ℝ := {θ | 2 * θ ^ 2 < 1 ∧ 0 < D0 c₀ d₀ θ ∧ D0 c₀ d₀ θ < C0 c₀ d₀ θ}

lemma Cof_eq_C0 (c₀ d₀ q p : ℤ) (hq : q ≠ 0) :
    (Cof c₀ d₀ q p : ℝ) = (q : ℝ) ^ 2 * C0 c₀ d₀ ((p : ℝ) / q) := by
  have : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  unfold Cof C0; push_cast; field_simp

lemma Dof_eq_D0 (c₀ d₀ q p : ℤ) (hq : q ≠ 0) :
    (Dof c₀ d₀ q p : ℝ) = (q : ℝ) ^ 2 * D0 c₀ d₀ ((p : ℝ) / q) := by
  have : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  unfold Dof D0; push_cast; field_simp

lemma cross_real (c₀ d₀ θ θ' : ℝ) :
    D0 c₀ d₀ θ * C0 c₀ d₀ θ' - D0 c₀ d₀ θ' * C0 c₀ d₀ θ =
      2 * (c₀ ^ 2 - 2 * d₀ ^ 2) * (1 - 2 * θ * θ') * (θ - θ') := by
  unfold C0 D0; ring

lemma C0_sq_form (c₀ d₀ θ : ℝ) (hc : c₀ ≠ 0) :
    C0 c₀ d₀ θ = 2 * c₀ * (θ + d₀ / c₀) ^ 2 + (c₀ ^ 2 - 2 * d₀ ^ 2) / c₀ := by
  unfold C0; field_simp; ring

lemma D0_sq_form (c₀ d₀ θ : ℝ) (hd : d₀ ≠ 0) :
    D0 c₀ d₀ θ = 2 * d₀ * (θ + c₀ / (2 * d₀)) ^ 2 - (c₀ ^ 2 - 2 * d₀ ^ 2) / (2 * d₀) := by
  unfold D0; field_simp; ring

lemma one_sub_two_mul_pos {θ θ' : ℝ} (h : 2 * θ ^ 2 < 1) (h' : 2 * θ' ^ 2 < 1) :
    0 < 1 - 2 * θ * θ' := by nlinarith [sq_nonneg (θ - θ')]

lemma Theta_ordConnected {c₀ d₀ : ℝ} (hd : 0 < d₀) (hdc : d₀ < c₀)
    (hΔ : c₀ ^ 2 - 2 * d₀ ^ 2 ≠ 0) : (Theta c₀ d₀).OrdConnected := by
  refine ⟨fun a ha b hb θ hθ => ?_⟩
  obtain ⟨ha1, ha2, ha3⟩ := ha
  obtain ⟨hb1, hb2, hb3⟩ := hb
  obtain ⟨h1, h2⟩ := hθ
  have hθ1 : 2 * θ ^ 2 < 1 := by
    rcases le_or_gt 0 θ with h0 | h0
    · nlinarith
    · nlinarith
  refine ⟨hθ1, ?_⟩
  have hc : 0 < c₀ := hd.trans hdc
  have pa := one_sub_two_mul_pos hθ1 ha1
  have pb := one_sub_two_mul_pos hb1 hθ1
  have ca := cross_real c₀ d₀ θ a
  have cb := cross_real c₀ d₀ b θ
  rcases lt_or_gt_of_ne hΔ with hneg | hpos
  · -- `Δ < 0`: `D₀ > 0` everywhere
    have hD : 0 < D0 c₀ d₀ θ := by
      rw [D0_sq_form _ _ _ hd.ne']
      have : 0 < -(c₀ ^ 2 - 2 * d₀ ^ 2) / (2 * d₀) := div_pos (by linarith) (by positivity)
      have : 0 ≤ 2 * d₀ * (θ + c₀ / (2 * d₀)) ^ 2 := by positivity
      rw [neg_div] at *
      linarith
    refine ⟨hD, ?_⟩
    have hx : 2 * (c₀ ^ 2 - 2 * d₀ ^ 2) * (1 - 2 * θ * a) * (θ - a) ≤ 0 := by
      have : 0 ≤ (1 - 2 * θ * a) * (θ - a) := mul_nonneg pa.le (by linarith)
      nlinarith
    -- `D₀(a) C₀(θ) ≥ D₀(θ) C₀(a) > D₀(θ) D₀(a)`
    have : D0 c₀ d₀ θ * D0 c₀ d₀ a < D0 c₀ d₀ a * C0 c₀ d₀ θ := by
      have := mul_lt_mul_of_pos_left ha3 hD
      nlinarith
    nlinarith
  · -- `Δ > 0`: `C₀ > 0` everywhere
    have hC : ∀ x, 0 < C0 c₀ d₀ x := by
      intro x
      rw [C0_sq_form _ _ _ hc.ne']
      have : 0 < (c₀ ^ 2 - 2 * d₀ ^ 2) / c₀ := div_pos hpos hc
      have : 0 ≤ 2 * c₀ * (x + d₀ / c₀) ^ 2 := by positivity
      linarith
    have hx : 0 ≤ 2 * (c₀ ^ 2 - 2 * d₀ ^ 2) * (1 - 2 * θ * a) * (θ - a) := by
      have : 0 ≤ (1 - 2 * θ * a) * (θ - a) := mul_nonneg pa.le (by linarith)
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * (c₀ ^ 2 - 2 * d₀ ^ 2)) this
      nlinarith
    have hy : 0 ≤ 2 * (c₀ ^ 2 - 2 * d₀ ^ 2) * (1 - 2 * b * θ) * (b - θ) := by
      have : 0 ≤ (1 - 2 * b * θ) * (b - θ) := mul_nonneg pb.le (by linarith)
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * (c₀ ^ 2 - 2 * d₀ ^ 2)) this
      nlinarith
    have hCa := hC a
    have hCb := hC b
    have hCθ := hC θ
    constructor
    · -- `D₀(θ) C₀(a) ≥ D₀(a) C₀(θ) > 0`
      have : 0 < D0 c₀ d₀ a * C0 c₀ d₀ θ := mul_pos ha2 hCθ
      have h3 : 0 < D0 c₀ d₀ θ * C0 c₀ d₀ a := by linarith
      exact pos_of_mul_pos_left h3 hCa.le
    · -- `D₀(θ) C₀(b) ≤ D₀(b) C₀(θ) < C₀(b) C₀(θ)`
      have : D0 c₀ d₀ b * C0 c₀ d₀ θ < C0 c₀ d₀ b * C0 c₀ d₀ θ :=
        mul_lt_mul_of_pos_right hb3 hCθ
      have h3 : D0 c₀ d₀ θ * C0 c₀ d₀ b < C0 c₀ d₀ θ * C0 c₀ d₀ b := by linarith
      exact lt_of_mul_lt_mul_right h3 hCb.le

lemma continuous_C0 (c₀ d₀ : ℝ) : Continuous (C0 c₀ d₀) := by
  unfold C0; fun_prop

lemma continuous_D0 (c₀ d₀ : ℝ) : Continuous (D0 c₀ d₀) := by
  unfold D0; fun_prop

lemma Theta_isOpen (c₀ d₀ : ℝ) : IsOpen (Theta c₀ d₀) := by
  have h1 : IsOpen {θ : ℝ | 2 * θ ^ 2 < 1} := isOpen_lt (by fun_prop) continuous_const
  have h2 : IsOpen {θ : ℝ | 0 < D0 c₀ d₀ θ} := isOpen_lt continuous_const (continuous_D0 c₀ d₀)
  have h3 : IsOpen {θ : ℝ | D0 c₀ d₀ θ < C0 c₀ d₀ θ} :=
    isOpen_lt (continuous_D0 c₀ d₀) (continuous_C0 c₀ d₀)
  exact h1.inter (h2.inter h3)

lemma zero_mem_Theta {c₀ d₀ : ℝ} (hd : 0 < d₀) (hdc : d₀ < c₀) : (0 : ℝ) ∈ Theta c₀ d₀ := by
  refine ⟨by norm_num, ?_, ?_⟩
  · simp only [D0]; nlinarith
  · simp only [D0, C0]; nlinarith

lemma Theta_subset {c₀ d₀ : ℝ} : Theta c₀ d₀ ⊆ Icc (-1) 1 := by
  intro θ hθ
  have := hθ.1
  constructor <;> nlinarith

/-- **`Θ` is an open interval** `(θ₁, θ₂) ⊆ [-1, 1]`, `θ₁ < 0 < θ₂`. -/
theorem Theta_eq_Ioo {c₀ d₀ : ℝ} (hd : 0 < d₀) (hdc : d₀ < c₀)
    (hΔ : c₀ ^ 2 - 2 * d₀ ^ 2 ≠ 0) :
    Theta c₀ d₀ = Ioo (sInf (Theta c₀ d₀)) (sSup (Theta c₀ d₀)) ∧
      sInf (Theta c₀ d₀) < 0 ∧ 0 < sSup (Theta c₀ d₀) ∧
      -1 ≤ sInf (Theta c₀ d₀) ∧ sSup (Theta c₀ d₀) ≤ 1 := by
  set Θ := Theta c₀ d₀ with hΘ
  have hne : Θ.Nonempty := ⟨0, zero_mem_Theta hd hdc⟩
  have hbb : BddBelow Θ := ⟨-1, fun θ hθ => (Theta_subset hθ).1⟩
  have hba : BddAbove Θ := ⟨1, fun θ hθ => (Theta_subset hθ).2⟩
  have hopen := Theta_isOpen c₀ d₀
  -- every point of `Θ` has points of `Θ` on both sides
  have hside : ∀ θ ∈ Θ, ∃ ε > 0, θ - ε ∈ Θ ∧ θ + ε ∈ Θ := by
    intro θ hθ
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen θ hθ
    refine ⟨ε / 2, by positivity, hball ?_, hball ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  have hsub : Θ ⊆ Ioo (sInf Θ) (sSup Θ) := by
    intro θ hθ
    obtain ⟨ε, hε, h1, h2⟩ := hside θ hθ
    exact ⟨lt_of_le_of_lt (csInf_le hbb h1) (by linarith),
      lt_of_lt_of_le (by linarith) (le_csSup hba h2)⟩
  have hsup : Ioo (sInf Θ) (sSup Θ) ⊆ Θ := by
    intro θ hθ
    obtain ⟨a, ha, hat⟩ := exists_lt_of_csInf_lt hne hθ.1
    obtain ⟨b, hb, htb⟩ := exists_lt_of_lt_csSup hne hθ.2
    exact (Theta_ordConnected hd hdc hΔ).out ha hb ⟨hat.le, htb.le⟩
  have h0 := hsub (zero_mem_Theta hd hdc)
  refine ⟨Subset.antisymm hsub hsup, h0.1, h0.2, ?_, ?_⟩
  · exact le_csInf hne fun θ hθ => (Theta_subset hθ).1
  · exact csSup_le hne fun θ hθ => (Theta_subset hθ).2

/-- **`C₀` is bounded below by a positive constant on the closure of `Θ`.** -/
theorem Theta_C0_lower {c₀ d₀ : ℝ} (hd : 0 < d₀) (hdc : d₀ < c₀)
    (hΔ : c₀ ^ 2 - 2 * d₀ ^ 2 ≠ 0) :
    ∃ m > 0, ∀ θ ∈ Icc (sInf (Theta c₀ d₀)) (sSup (Theta c₀ d₀)), m ≤ C0 c₀ d₀ θ := by
  obtain ⟨hΘ, h1, h2, -, -⟩ := Theta_eq_Ioo hd hdc hΔ
  have hc : 0 < c₀ := hd.trans hdc
  -- `D₀ ≤ C₀` on the closure
  have hcl : ∀ θ ∈ Icc (sInf (Theta c₀ d₀)) (sSup (Theta c₀ d₀)),
      D0 c₀ d₀ θ ≤ C0 c₀ d₀ θ := by
    have hclosed : IsClosed {θ : ℝ | D0 c₀ d₀ θ ≤ C0 c₀ d₀ θ} :=
      isClosed_le (continuous_D0 c₀ d₀) (continuous_C0 c₀ d₀)
    have hsub : Ioo (sInf (Theta c₀ d₀)) (sSup (Theta c₀ d₀)) ⊆
        {θ : ℝ | D0 c₀ d₀ θ ≤ C0 c₀ d₀ θ} := by
      intro θ hθ
      rw [← hΘ] at hθ
      exact hθ.2.2.le
    intro θ hθ
    have := hclosed.closure_subset_iff.2 hsub
    rw [closure_Ioo (by linarith)] at this
    exact this hθ
  rcases lt_or_gt_of_ne hΔ with hneg | hpos
  · refine ⟨-(c₀ ^ 2 - 2 * d₀ ^ 2) / (2 * d₀), div_pos (by linarith) (by positivity), ?_⟩
    intro θ hθ
    refine le_trans ?_ (hcl θ hθ)
    rw [D0_sq_form _ _ _ hd.ne', neg_div]
    have : 0 ≤ 2 * d₀ * (θ + c₀ / (2 * d₀)) ^ 2 := by positivity
    linarith
  · refine ⟨(c₀ ^ 2 - 2 * d₀ ^ 2) / c₀, div_pos hpos hc, ?_⟩
    intro θ _
    rw [C0_sq_form _ _ _ hc.ne']
    have : 0 ≤ 2 * c₀ * (θ + d₀ / c₀) ^ 2 := by positivity
    linarith

/-- `C₀` is Lipschitz on `[-1, 1]`. -/
lemma C0_lipschitz {c₀ d₀ : ℝ} (hc : 0 ≤ c₀) (hd : 0 ≤ d₀) :
    ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
      |C0 c₀ d₀ s - C0 c₀ d₀ t| ≤ 4 * (c₀ + d₀) * |s - t| := by
  intro s hs t ht
  have e : C0 c₀ d₀ s - C0 c₀ d₀ t = (s - t) * (2 * c₀ * (s + t) + 4 * d₀) := by
    unfold C0; ring
  rw [e, abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_le]
  obtain ⟨hs1, hs2⟩ := hs
  obtain ⟨ht1, ht2⟩ := ht
  constructor <;> nlinarith

end ConicFarey
