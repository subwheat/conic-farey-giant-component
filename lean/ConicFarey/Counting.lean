import ConicFarey.ThetaInterval

/-!
# Brick Q6: the counting theorem `N_S(X) ~ ν_S X` (Theorem 1.1, Proposition 2.4)

`departures σ S X` is the set of departures `(c, d, u)` of trace `(σ, S)` with `c ≤ X`.
Fix one departure `(c₀, d₀, u₀)` of that trace and `M = 20|Δ|`, `Δ = c₀² - 2d₀²`.

* `classWeight`: the weight `w(κ)` of a primitive class `κ` modulo `M`, `h = gcd(C, D)` if the
  class is admitted and `0` otherwise (`h` and admission depend only on the class: brick Q3);
* `card_departures_eq`: by the parametrisation (brick Q2), the departures with `c ≤ X` are in
  bijection with the union over the classes `κ` of the primitive vectors of class `κ` with
  `θ = p/q ∈ Θ` and `q² C₀(θ) ≤ w(κ) X`;
* `tendsto_departures` (**Theorem 1.1**, main term): `N_S(X)/X → W*/2 · ∫_Θ dθ/C₀(θ)` with
  `W* = (6/π²)/#classes · ∑_κ w(κ)` (`Wstar`), from brick Q4 applied to `g = C₀` on the closure
  of `Θ` (brick Q5).  The endpoint `θ₁` of `Θ` carries at most one primitive vector.
-/

open Finset Filter Topology

namespace ConicFarey

/-! ### Departures with `c ≤ X` -/

/-- The departures of trace `(σ, S)` with `c ≤ X`, as triples `(c, d, u)`. -/
noncomputable def departures (σ S : ℤ) (X : ℝ) : Finset (ℤ × ℤ × ℤ) := by
  classical
  exact (Icc 1 ⌊X⌋ ×ˢ Icc 1 ⌊X⌋ ×ˢ Icc 1 ⌊X⌋).filter fun x => IsDeparture σ S x.1 x.2.1 x.2.2

lemma IsDeparture.u_lt_c {σ S c d u : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : 0 < S)
    (hx : IsDeparture σ S c d u) : u < c := by
  have h1 := hx.trace
  have h2 := hx.pos_u
  have h3 := hx.pos_d
  have h4 := hx.lt_c
  have hSu : u ^ 2 ≤ S * u ^ 2 := le_mul_of_one_le_left (sq_nonneg u) hS
  have hc : 0 < c := h3.trans h4
  have : u ^ 2 < c ^ 2 := by
    rcases hσ with rfl | rfl
    · nlinarith
    · nlinarith
  nlinarith

lemma IsDeparture.delta_ne_zero {σ S c d u : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : 0 < S)
    (hx : IsDeparture σ S c d u) : c ^ 2 - 2 * d ^ 2 ≠ 0 := by
  rw [hx.trace]
  have := hx.pos_u
  have : 0 < S * u ^ 2 := by positivity
  intro h
  rcases hσ with rfl | rfl <;> nlinarith

lemma mem_departures {σ S : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : 0 < S) {X : ℝ}
    {x : ℤ × ℤ × ℤ} :
    x ∈ departures σ S X ↔ IsDeparture σ S x.1 x.2.1 x.2.2 ∧ (x.1 : ℝ) ≤ X := by
  unfold departures
  simp only [mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨⟨-, hc⟩, -⟩, hx⟩
    exact ⟨hx, Int.le_floor.1 hc⟩
  · rintro ⟨hx, hX⟩
    have hc := Int.le_floor.2 hX
    have hd := hx.pos_d
    have hdc := hx.lt_c
    have hu := hx.pos_u
    have huc := hx.u_lt_c hσ hS
    exact ⟨⟨⟨by omega, hc⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hx⟩

/-! ### Classes and weights -/

/-- `v` lies in the class `κ` modulo `M`. -/
def InClass (M : ℕ) (κ : ℕ × ℕ) (v : ℤ × ℤ) : Prop :=
  v.1 ≡ κ.1 [ZMOD M] ∧ v.2 ≡ κ.2 [ZMOD M]

/-- The arithmetic part of admission: `(c, d) = (C, D)/h` odd, `5 ∤ c(c - d)(c + d)`. -/
def ArithAdm (c₀ d₀ : ℤ) (v : ℤ × ℤ) : Prop :=
  Odd (Cof c₀ d₀ v.1 v.2 / hOf c₀ d₀ v.1 v.2) ∧ Odd (Dof c₀ d₀ v.1 v.2 / hOf c₀ d₀ v.1 v.2) ∧
    ¬ (5 : ℤ) ∣ (Cof c₀ d₀ v.1 v.2 / hOf c₀ d₀ v.1 v.2) *
      (Cof c₀ d₀ v.1 v.2 / hOf c₀ d₀ v.1 v.2 - Dof c₀ d₀ v.1 v.2 / hOf c₀ d₀ v.1 v.2) *
      (Cof c₀ d₀ v.1 v.2 / hOf c₀ d₀ v.1 v.2 + Dof c₀ d₀ v.1 v.2 / hOf c₀ d₀ v.1 v.2)

/-- The weight `w(κ)` of the paper: `h` if the class `κ` is admitted, `0` otherwise.  (A class
is admitted when one, hence every, primitive vector of the class passes the arithmetic test.) -/
noncomputable def classWeight (c₀ d₀ : ℤ) (M : ℕ) (κ : ℕ × ℕ) : ℝ := by
  classical
  exact if h : ∃ v : ℤ × ℤ, InClass M κ v ∧ IsCoprime v.1 v.2 ∧ ArithAdm c₀ d₀ v then
    (hOf c₀ d₀ h.choose.1 h.choose.2 : ℝ) else 0

/-- The modulus `M = 20|Δ|`. -/
def modulus (c₀ d₀ : ℤ) : ℕ := 20 * (c₀ ^ 2 - 2 * d₀ ^ 2).natAbs

lemma classWeight_nonneg (c₀ d₀ : ℤ) (M : ℕ) (κ : ℕ × ℕ) : 0 ≤ classWeight c₀ d₀ M κ := by
  unfold classWeight
  split_ifs
  · unfold hOf; positivity
  · exact le_rfl

/-- `W* = (6/π²)/#classes · ∑_κ w(κ)`. -/
noncomputable def Wstar (c₀ d₀ : ℤ) : ℝ :=
  6 / Real.pi ^ 2 / (primClasses (modulus c₀ d₀)).card *
    ∑ κ ∈ primClasses (modulus c₀ d₀), classWeight c₀ d₀ (modulus c₀ d₀) κ

/-- The primitive vectors of class `κ` with `θ ∈ Θ` and `q² C₀(θ) ≤ w(κ) X`. -/
noncomputable def classRegion (c₀ d₀ : ℤ) (M : ℕ) (κ : ℕ × ℕ) (X : ℝ) : Finset (ℕ × ℤ) :=
  (conicRegion (C0 c₀ d₀) (sInf (Theta c₀ d₀)) (sSup (Theta c₀ d₀)) (classWeight c₀ d₀ M κ * X)
    M κ.1 κ.2).filter fun x => sInf (Theta c₀ d₀) < (x.2 : ℝ) / x.1

/-! ### Elementary facts -/

lemma coprime_iff_gcd {q : ℕ} {p : ℤ} : IsCoprime (q : ℤ) p ↔ Nat.gcd p.natAbs q = 1 := by
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast, Nat.gcd_comm]

lemma prim_eq_of_slope_eq {x y : ℕ × ℤ} (hx : 1 ≤ x.1) (hy : 1 ≤ y.1)
    (hxg : Nat.gcd x.2.natAbs x.1 = 1) (hyg : Nat.gcd y.2.natAbs y.1 = 1)
    (h : (x.2 : ℝ) / x.1 = (y.2 : ℝ) / y.1) : x = y := by
  have hx' : (x.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hy' : (y.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have e : x.2 * (y.1 : ℤ) = y.2 * x.1 := by
    rw [div_eq_div_iff hx' hy'] at h
    exact_mod_cast h
  have cx : IsCoprime (x.1 : ℤ) x.2 := coprime_iff_gcd.2 hxg
  have cy : IsCoprime (y.1 : ℤ) y.2 := coprime_iff_gcd.2 hyg
  have d1 : (x.1 : ℤ) ∣ y.1 := cx.dvd_of_dvd_mul_right ⟨y.2, by linarith⟩
  have d2 : (y.1 : ℤ) ∣ x.1 := cy.dvd_of_dvd_mul_right ⟨x.2, by linarith⟩
  have e1 : (x.1 : ℤ) = y.1 := Int.dvd_antisymm (by positivity) (by positivity) d1 d2
  have e1' : x.1 = y.1 := by exact_mod_cast e1
  have e2 : x.2 = y.2 := by
    rw [e1] at e
    exact mul_right_cancel₀ (by exact_mod_cast (show y.1 ≠ 0 by omega)) e
  exact Prod.ext e1' e2

lemma Uof_eq (q p : ℤ) (hq : q ≠ 0) :
    (Uof q p : ℝ) = (q : ℝ) ^ 2 * (1 - 2 * ((p : ℝ) / q) ^ 2) := by
  have : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  unfold Uof; push_cast; field_simp

/-- `θ = p/q ∈ Θ` iff `U > 0` and `0 < D < C`. -/
lemma mem_Theta_iff {c₀ d₀ : ℤ} {q : ℕ} (hq : 1 ≤ q) (p : ℤ) :
    (p : ℝ) / q ∈ Theta c₀ d₀ ↔
      0 < Uof q p ∧ 0 < Dof c₀ d₀ q p ∧ Dof c₀ d₀ q p < Cof c₀ d₀ q p := by
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hq2 : (0 : ℝ) < (q : ℝ) ^ 2 := by
    have : (0 : ℝ) < q := by exact_mod_cast hq
    positivity
  have eU := Uof_eq q p hq0
  have eD := Dof_eq_D0 c₀ d₀ q p hq0
  have eC := Cof_eq_C0 c₀ d₀ q p hq0
  push_cast at eU eD eC
  have k1 : 0 < Uof q p ↔ (0 : ℝ) < (Uof q p : ℝ) := Int.cast_pos.symm
  have k2 : 0 < Dof c₀ d₀ q p ↔ (0 : ℝ) < (Dof c₀ d₀ q p : ℝ) := Int.cast_pos.symm
  have k3 : Dof c₀ d₀ q p < Cof c₀ d₀ q p ↔ (Dof c₀ d₀ q p : ℝ) < (Cof c₀ d₀ q p : ℝ) :=
    Int.cast_lt.symm
  rw [k1, k2, k3, eU, eD, eC]
  simp only [Theta, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨mul_pos hq2 (by linarith), mul_pos hq2 h2, mul_lt_mul_of_pos_left h3 hq2⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, pos_of_mul_pos_right h2 hq2.le, lt_of_mul_lt_mul_left h3 hq2.le⟩
    have := pos_of_mul_pos_right h1 hq2.le
    linarith

/-- `c ≤ X` reads `q² C₀(θ) ≤ h X`. -/
lemma c_le_iff {c₀ d₀ : ℤ} {q : ℕ} (hq : 1 ≤ q) {p h : ℤ} (hh : 0 < h)
    (hE : hOf c₀ d₀ q p = h) (X : ℝ) :
    ((Cof c₀ d₀ q p / hOf c₀ d₀ q p : ℤ) : ℝ) ≤ X ↔
      (q : ℝ) ^ 2 * C0 c₀ d₀ ((p : ℝ) / q) ≤ (h : ℝ) * X := by
  have hdvd := hOf_dvd_C c₀ d₀ q p
  rw [hE] at hdvd ⊢
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have eC := Cof_eq_C0 c₀ d₀ q p hq0
  push_cast at eC
  rw [Int.cast_div hdvd hh'.ne', div_le_iff₀ hh', eC, mul_comm X]

lemma conicRegion_zero (g : ℝ → ℝ) (α β : ℝ) (M a : ℕ) (b : ℤ) :
    conicRegion g α β 0 M a b = ∅ := by
  ext x
  simp only [conicRegion, mem_filter, mem_primClassSector, Nat.floor_zero,
    Finset.notMem_empty, iff_false]
  rintro ⟨⟨⟨h1, h2, -⟩, -⟩, -⟩
  omega

/-- **Membership in a class region**: the admitted vectors of the class with `c ≤ X`. -/
lemma mem_classRegion {c₀ d₀ : ℤ} (hd : 0 < d₀) (hdc : d₀ < c₀) (hΔ : c₀ ^ 2 - 2 * d₀ ^ 2 ≠ 0)
    {M : ℕ} (hM : 20 * (c₀ ^ 2 - 2 * d₀ ^ 2) ∣ (M : ℤ)) {m : ℝ} (hm : 0 < m)
    (hg : ∀ θ ∈ Set.Icc (sInf (Theta c₀ d₀)) (sSup (Theta c₀ d₀)), m ≤ C0 c₀ d₀ θ)
    {X : ℝ} (hX : 1 ≤ m * X) (κ : ℕ × ℕ) (x : ℕ × ℤ) :
    x ∈ classRegion c₀ d₀ M κ X ↔
      Admitted c₀ d₀ ((x.1 : ℤ), x.2) ∧ InClass M κ ((x.1 : ℤ), x.2) ∧
        ((Cof c₀ d₀ x.1 x.2 / hOf c₀ d₀ x.1 x.2 : ℤ) : ℝ) ≤ X := by
  have hd' : (0 : ℝ) < d₀ := by exact_mod_cast hd
  have hdc' : (d₀ : ℝ) < c₀ := by exact_mod_cast hdc
  have hΔ' : (c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2 ≠ 0 := by exact_mod_cast hΔ
  obtain ⟨hΘ, -, -, -, -⟩ := Theta_eq_Ioo hd' hdc' hΔ'
  have hM2 : 2 * (c₀ ^ 2 - 2 * d₀ ^ 2) ∣ (M : ℤ) := (Dvd.intro_left 10 (by ring)).trans hM
  -- the slope conditions
  have key : ∀ q : ℕ, ∀ p : ℤ, 1 ≤ q →
      ((sInf (Theta c₀ d₀) < (p : ℝ) / q ∧ sInf (Theta c₀ d₀) * q ≤ p ∧
          (p : ℝ) < sSup (Theta c₀ d₀) * q) ↔
        0 < Uof q p ∧ 0 < Dof c₀ d₀ q p ∧ Dof c₀ d₀ q p < Cof c₀ d₀ q p) := by
    intro q p hq
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    rw [← mem_Theta_iff hq p, Set.ext_iff.1 hΘ, Set.mem_Ioo]
    constructor
    · rintro ⟨h1, -, h3⟩
      exact ⟨h1, (div_lt_iff₀ hq').2 h3⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, ((lt_div_iff₀ hq').1 h1).le, (div_lt_iff₀ hq').1 h2⟩
  by_cases hex : ∃ v : ℤ × ℤ, InClass M κ v ∧ IsCoprime v.1 v.2 ∧ ArithAdm c₀ d₀ v
  swap
  · have hw : classWeight c₀ d₀ M κ = 0 := by
      unfold classWeight; exact dite_eq_right_of_eq_false (eq_false hex)
    rw [classRegion, hw, zero_mul, conicRegion_zero]
    simp only [Finset.filter_empty, Finset.notMem_empty, false_iff]
    rintro ⟨hadm, hcl, -⟩
    exact hex ⟨_, hcl, hadm.2.1, hadm.2.2.2.2.2⟩
  set v := hex.choose with hv
  obtain ⟨hvcl, hvcop, hvar⟩ := hex.choose_spec
  have hw : classWeight c₀ d₀ M κ = (hOf c₀ d₀ v.1 v.2 : ℝ) := by
    unfold classWeight; exact dite_eq_left_of_eq_true (eq_true hex)
  have hC : Cof c₀ d₀ v.1 v.2 ≠ 0 := by
    intro h0
    have := hvar.1
    rw [h0, Int.zero_ediv, Int.odd_iff] at this
    simp at this
  have hh : 0 < hOf c₀ d₀ v.1 v.2 := hOf_pos hC
  have hh1 : (1 : ℝ) ≤ hOf c₀ d₀ v.1 v.2 := by exact_mod_cast hh
  have hT : 1 ≤ m * ((hOf c₀ d₀ v.1 v.2 : ℝ) * X) := by
    have : 0 ≤ m * X := by linarith
    nlinarith
  have hcongr : ∀ w : ℤ × ℤ, InClass M κ w → IsCoprime w.1 w.2 →
      hOf c₀ d₀ w.1 w.2 = hOf c₀ d₀ v.1 v.2 ∧ (ArithAdm c₀ d₀ w ↔ ArithAdm c₀ d₀ v) := by
    intro w hwc hwcop
    have h1 : w.1 ≡ v.1 [ZMOD M] := hwc.1.trans hvcl.1.symm
    have h2 : w.2 ≡ v.2 [ZMOD M] := hwc.2.trans hvcl.2.symm
    refine ⟨hOf_congr hM2 h1 h2 hwcop hvcop, ?_⟩
    obtain ⟨e1, e2, e3⟩ := admit_arith_congr hM h1 h2 hwcop hvcop
    unfold ArithAdm
    rw [e1, e2, e3]
  rw [classRegion, hw, mem_filter, mem_conicRegion hm hg hT]
  constructor
  · rintro ⟨⟨⟨h1, h3, h4, h5⟩, ⟨hca, hcb⟩, hp⟩, h0⟩
    have hcop : IsCoprime (x.1 : ℤ) x.2 := coprime_iff_gcd.2 hp
    have hcl : InClass M κ ((x.1 : ℤ), x.2) := ⟨Int.natCast_modEq_iff.2 hca, hcb⟩
    obtain ⟨hE, hAr⟩ := hcongr _ hcl hcop
    obtain ⟨hU, hD, hDC⟩ := (key x.1 x.2 h1).1 ⟨h0, h3, h4⟩
    exact ⟨⟨show (0 : ℤ) < x.1 by exact_mod_cast h1, hcop, hU, hD, hDC, hAr.2 hvar⟩, hcl,
      (c_le_iff h1 hh hE X).2 h5⟩
  · rintro ⟨⟨hq, hcop, hU, hD, hDC, -⟩, hcl, hX'⟩
    have h1 : 1 ≤ x.1 := by
      have : (0 : ℤ) < x.1 := hq
      omega
    obtain ⟨hE, -⟩ := hcongr _ hcl hcop
    obtain ⟨h0, h3, h4⟩ := (key x.1 x.2 h1).2 ⟨hU, hD, hDC⟩
    exact ⟨⟨⟨h1, h3, h4, (c_le_iff h1 hh hE X).1 hX'⟩,
      ⟨Int.natCast_modEq_iff.1 hcl.1, hcl.2⟩, coprime_iff_gcd.1 hcop⟩, h0⟩

lemma modulus_dvd (c₀ d₀ : ℤ) : 20 * (c₀ ^ 2 - 2 * d₀ ^ 2) ∣ (modulus c₀ d₀ : ℤ) := by
  unfold modulus
  push_cast
  exact mul_dvd_mul_left 20 (self_dvd_abs _)

lemma modulus_pos {c₀ d₀ : ℤ} (hΔ : c₀ ^ 2 - 2 * d₀ ^ 2 ≠ 0) : 0 < modulus c₀ d₀ := by
  unfold modulus
  have := Int.natAbs_pos.2 hΔ
  omega

/-- The admitted vectors with `c ≤ X`, all classes together. -/
noncomputable def paramSet (c₀ d₀ : ℤ) (X : ℝ) : Finset (ℕ × ℤ) :=
  (primClasses (modulus c₀ d₀)).biUnion fun κ => classRegion c₀ d₀ (modulus c₀ d₀) κ X

lemma mem_paramSet {c₀ d₀ : ℤ} (hd : 0 < d₀) (hdc : d₀ < c₀) (hΔ : c₀ ^ 2 - 2 * d₀ ^ 2 ≠ 0)
    {m : ℝ} (hm : 0 < m)
    (hg : ∀ θ ∈ Set.Icc (sInf (Theta c₀ d₀)) (sSup (Theta c₀ d₀)), m ≤ C0 c₀ d₀ θ)
    {X : ℝ} (hX : 1 ≤ m * X) (x : ℕ × ℤ) :
    x ∈ paramSet c₀ d₀ X ↔
      Admitted c₀ d₀ ((x.1 : ℤ), x.2) ∧ ((Cof c₀ d₀ x.1 x.2 / hOf c₀ d₀ x.1 x.2 : ℤ) : ℝ) ≤ X := by
  set M := modulus c₀ d₀ with hMdef
  have hM := modulus_dvd c₀ d₀
  have hMpos := modulus_pos hΔ
  have hmem := fun κ x => mem_classRegion hd hdc hΔ hM hm hg hX κ x
  rw [paramSet, mem_biUnion]
  constructor
  · rintro ⟨κ, -, hx⟩
    obtain ⟨hadm, -, hX'⟩ := (hmem κ x).1 hx
    exact ⟨hadm, hX'⟩
  · rintro ⟨hadm, hX'⟩
    refine ⟨residues M x, residues_mem hMpos (coprime_iff_gcd.1 hadm.2.1), ?_⟩
    rw [hmem]
    refine ⟨hadm, ⟨?_, ?_⟩, hX'⟩
    · simp only [residues]
      rw [Int.natCast_emod]
      exact (Int.mod_modEq _ _).symm
    · simp only [residues]
      have h0' : 0 ≤ x.2 % (M : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hMpos.ne')
      rw [Int.toNat_of_nonneg h0']
      exact (Int.mod_modEq _ _).symm

/-- **Proposition 2.2 with heights**: `(q, p) ↦ param(q, p)` is a bijection from `paramSet X`
onto the departures with `c ≤ X`. -/
theorem paramSet_bijOn {σ S c₀ d₀ u₀ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : Squarefree S)
    (hS0 : 0 < S) (h0 : IsDeparture σ S c₀ d₀ u₀) {m : ℝ} (hm : 0 < m)
    (hg : ∀ θ ∈ Set.Icc (sInf (Theta c₀ d₀)) (sSup (Theta c₀ d₀)), m ≤ C0 c₀ d₀ θ)
    {X : ℝ} (hX : 1 ≤ m * X) :
    Set.BijOn (fun x : ℕ × ℤ => param c₀ d₀ u₀ ((x.1 : ℤ), x.2)) (paramSet c₀ d₀ X)
      (departures σ S X) := by
  have hmem := mem_paramSet h0.pos_d h0.lt_c (h0.delta_ne_zero hσ hS0) hm hg hX
  have hbij := param_bijOn hσ hS hS0 h0
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hadm, hX'⟩ := (hmem x).1 hx
    rw [mem_coe, mem_departures hσ hS0]
    exact ⟨hbij.mapsTo hadm, hX'⟩
  · intro x hx y hy hxy
    have := hbij.injOn ((hmem x).1 hx).1 ((hmem y).1 hy).1 hxy
    simp only [Prod.mk.injEq, Nat.cast_inj] at this
    exact Prod.ext this.1 this.2
  · intro y hy
    rw [mem_coe, mem_departures hσ hS0] at hy
    obtain ⟨v, hv, rfl⟩ := hbij.surjOn hy.1
    have hq : 0 < v.1 := hv.1
    have e : ((v.1.toNat : ℕ) : ℤ) = v.1 := Int.toNat_of_nonneg hq.le
    refine ⟨(v.1.toNat, v.2), ?_, ?_⟩
    · rw [mem_coe, hmem]
      simp only [e]
      exact ⟨hv, hy.2⟩
    · simp only [e]

lemma card_departures_eq_paramSet {σ S c₀ d₀ u₀ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : Squarefree S)
    (hS0 : 0 < S) (h0 : IsDeparture σ S c₀ d₀ u₀) {m : ℝ} (hm : 0 < m)
    (hg : ∀ θ ∈ Set.Icc (sInf (Theta c₀ d₀)) (sSup (Theta c₀ d₀)), m ≤ C0 c₀ d₀ θ)
    {X : ℝ} (hX : 1 ≤ m * X) :
    (departures σ S X).card = (paramSet c₀ d₀ X).card := by
  have h := paramSet_bijOn hσ hS hS0 h0 hm hg hX
  exact (card_nbij _ h.mapsTo h.injOn h.surjOn).symm

/-- **Proposition 2.2 + classes**: the departures with `c ≤ X` are counted class by class. -/
theorem card_departures_eq {σ S c₀ d₀ u₀ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : Squarefree S)
    (hS0 : 0 < S) (h0 : IsDeparture σ S c₀ d₀ u₀) {m : ℝ} (hm : 0 < m)
    (hg : ∀ θ ∈ Set.Icc (sInf (Theta c₀ d₀)) (sSup (Theta c₀ d₀)), m ≤ C0 c₀ d₀ θ)
    {X : ℝ} (hX : 1 ≤ m * X) :
    (departures σ S X).card =
      ∑ κ ∈ primClasses (modulus c₀ d₀), (classRegion c₀ d₀ (modulus c₀ d₀) κ X).card := by
  classical
  have hd := h0.pos_d
  have hdc := h0.lt_c
  have hΔ := h0.delta_ne_zero hσ hS0
  set M := modulus c₀ d₀ with hMdef
  have hM := modulus_dvd c₀ d₀
  have hmem := fun κ x => mem_classRegion hd hdc hΔ hM hm hg hX κ x
  rw [card_departures_eq_paramSet hσ hS hS0 h0 hm hg hX, paramSet, card_biUnion]
  intro κ hκ κ' hκ' hne
  rw [Function.onFun, Finset.disjoint_left]
  intro x hx hx'
  apply hne
  obtain ⟨-, hc, -⟩ := (hmem κ x).1 hx
  obtain ⟨-, hc', -⟩ := (hmem κ' x).1 hx'
  simp only [mem_coe, primClasses, mem_filter, mem_product, mem_range] at hκ hκ'
  have e1 : (κ.1 : ℤ) ≡ κ'.1 [ZMOD M] := hc.1.symm.trans hc'.1
  have e2 : (κ.2 : ℤ) ≡ κ'.2 [ZMOD M] := hc.2.symm.trans hc'.2
  rw [Int.natCast_modEq_iff] at e1 e2
  exact Prod.ext (e1.eq_of_lt_of_lt hκ.1.1 hκ'.1.1) (e2.eq_of_lt_of_lt hκ.1.2 hκ'.1.2)

/-- The endpoint `θ₁` carries at most one primitive vector. -/
lemma card_conicRegion_le_classRegion (c₀ d₀ : ℤ) (M : ℕ) (κ : ℕ × ℕ) (X : ℝ) :
    (conicRegion (C0 c₀ d₀) (sInf (Theta c₀ d₀)) (sSup (Theta c₀ d₀)) (classWeight c₀ d₀ M κ * X)
      M κ.1 κ.2).card ≤ (classRegion c₀ d₀ M κ X).card + 1 := by
  classical
  set s := conicRegion (C0 c₀ d₀) (sInf (Theta c₀ d₀)) (sSup (Theta c₀ d₀))
    (classWeight c₀ d₀ M κ * X) M κ.1 κ.2
  set θ₁ := sInf (Theta (c₀ : ℝ) d₀)
  rw [← card_filter_add_card_filter_not (s := s) (fun x : ℕ × ℤ => θ₁ < (x.2 : ℝ) / x.1)]
  have e : classRegion c₀ d₀ M κ X = s.filter (fun x : ℕ × ℤ => θ₁ < (x.2 : ℝ) / x.1) := rfl
  rw [e]
  gcongr
  apply card_le_one.2
  intro x hx y hy
  rw [mem_filter] at hx hy
  have hx' := (mem_filter.1 hx.1).1
  have hy' := (mem_filter.1 hy.1).1
  rw [mem_primClassSector] at hx' hy'
  obtain ⟨⟨hx1, -, hx3, -⟩, -, hxg⟩ := hx'
  obtain ⟨⟨hy1, -, hy3, -⟩, -, hyg⟩ := hy'
  have hq : (0 : ℝ) < x.1 := by exact_mod_cast hx1
  have hq' : (0 : ℝ) < y.1 := by exact_mod_cast hy1
  have ex : (x.2 : ℝ) / x.1 = θ₁ := le_antisymm (not_lt.1 hx.2) ((le_div_iff₀ hq).2 hx3)
  have ey : (y.2 : ℝ) / y.1 = θ₁ := le_antisymm (not_lt.1 hy.2) ((le_div_iff₀ hq').2 hy3)
  exact prim_eq_of_slope_eq hx1 hy1 hxg hyg (ex.trans ey.symm)

/-! ### The counting theorem -/

/-- **Theorem 1.1 (counting), main term**: `N_S(X)/X → ν_S = W*/2 · ∫_Θ dθ/C₀(θ)`. -/
theorem tendsto_departures {σ S c₀ d₀ u₀ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : Squarefree S)
    (hS0 : 0 < S) (h0 : IsDeparture σ S c₀ d₀ u₀) :
    Tendsto (fun X : ℝ => ((departures σ S X).card : ℝ) / X) atTop
      (𝓝 (Wstar c₀ d₀ / 2 * ∫ θ in sInf (Theta c₀ d₀)..sSup (Theta c₀ d₀), 1 / C0 c₀ d₀ θ)) := by
  have hd := h0.pos_d
  have hdc := h0.lt_c
  have hΔ := h0.delta_ne_zero hσ hS0
  have hd' : (0 : ℝ) < d₀ := by exact_mod_cast hd
  have hdc' : (d₀ : ℝ) < c₀ := by exact_mod_cast hdc
  have hΔ' : (c₀ : ℝ) ^ 2 - 2 * (d₀ : ℝ) ^ 2 ≠ 0 := by exact_mod_cast hΔ
  obtain ⟨-, hθ₁, hθ₂, hθ₁', hθ₂'⟩ := Theta_eq_Ioo hd' hdc' hΔ'
  obtain ⟨m, hm, hg⟩ := Theta_C0_lower hd' hdc' hΔ'
  set θ₁ := sInf (Theta (c₀ : ℝ) d₀) with hθ₁def
  set θ₂ := sSup (Theta (c₀ : ℝ) d₀) with hθ₂def
  set M := modulus c₀ d₀ with hMdef
  have hMpos := modulus_pos hΔ
  set I := ∫ θ in θ₁..θ₂, 1 / C0 c₀ d₀ θ with hI
  set L := 6 / Real.pi ^ 2 / (2 * (primClasses M).card) * I with hL
  have hLip : ∀ s ∈ Set.Icc θ₁ θ₂, ∀ t ∈ Set.Icc θ₁ θ₂,
      |C0 c₀ d₀ s - C0 c₀ d₀ t| ≤ 4 * ((c₀ : ℝ) + d₀) * |s - t| :=
    fun s hs t ht => C0_lipschitz (by linarith) hd'.le s ⟨by linarith [hs.1], by linarith [hs.2]⟩
      t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hK : (0 : ℝ) ≤ 4 * ((c₀ : ℝ) + d₀) := by linarith
  have hclass : ∀ κ ∈ primClasses M, Tendsto
      (fun X : ℝ => ((classRegion c₀ d₀ M κ X).card : ℝ) / X) atTop
      (𝓝 (classWeight c₀ d₀ M κ * L)) := by
    intro κ hκ
    have hab : Nat.Coprime (Nat.gcd κ.1 (κ.2 : ℤ).natAbs) M := by
      simp only [primClasses, mem_filter] at hκ
      simpa using hκ.2
    have hF := tendsto_conicRegion (g := C0 c₀ d₀) (by linarith : θ₁ < θ₂) hm hK
      (continuous_C0 _ _).continuousOn hg hLip hMpos hab
    by_cases hw : classWeight c₀ d₀ M κ = 0
    · have h' : ∀ X, classRegion c₀ d₀ M κ X = ∅ := by
        intro X
        rw [classRegion, hw, zero_mul, conicRegion_zero, filter_empty]
      simp only [h', card_empty, Nat.cast_zero, zero_div, hw, zero_mul]
      exact tendsto_const_nhds
    have hpos : 0 < classWeight c₀ d₀ M κ := (classWeight_nonneg _ _ _ _).lt_of_ne' hw
    set w := classWeight c₀ d₀ M κ with hwdef
    set F := fun X : ℝ => ((conicRegion (C0 c₀ d₀) θ₁ θ₂ (w * X) M κ.1 κ.2).card : ℝ) with hFdef
    have hG : Tendsto (fun X => F X / X) atTop (𝓝 (w * L)) := by
      have := (hF.comp (tendsto_id.const_mul_atTop hpos)).const_mul w
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with X hX
      simp only [Function.comp, id, hFdef]
      field_simp
      rfl
    have hlow : Tendsto (fun X => F X / X - 1 / X) atTop (𝓝 (w * L)) := by
      simpa using hG.sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hG ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with X hX
      rw [← sub_div, div_le_div_iff_of_pos_right hX]
      have h1 := card_conicRegion_le_classRegion c₀ d₀ M κ X
      have h2 : F X ≤ ((classRegion c₀ d₀ M κ X).card : ℝ) + 1 := by
        simp only [hFdef]; exact_mod_cast h1
      linarith
    · filter_upwards [eventually_gt_atTop 0] with X hX
      apply div_le_div_of_nonneg_right _ hX.le
      simp only [hFdef]
      exact_mod_cast card_le_card (filter_subset _ _)
  have hsum := tendsto_finsetSum (primClasses M) hclass
  have hval : ∑ κ ∈ primClasses M, classWeight c₀ d₀ M κ * L = Wstar c₀ d₀ / 2 * I := by
    rw [← Finset.sum_mul, Wstar, hL]
    ring
  rw [← hval]
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (1 / m)] with X hX
  have hmX : 1 ≤ m * X := by
    rw [div_le_iff₀ hm] at hX; linarith
  rw [card_departures_eq hσ hS hS0 h0 hm hg hmX]
  push_cast
  rw [Finset.sum_div]

end ConicFarey
