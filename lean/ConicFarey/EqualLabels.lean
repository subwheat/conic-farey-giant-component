import ConicFarey.LabelExists

/-!
# Brick Q31: §6, `K_min(X, X) = 3S` or `5S` for every label (Corollary 6.2, equal labels)

`equal_labels_upper`: for every label `X = (e, R)` of a trace `S` there are two distinct departures
with label `X` and `K₁ = 5S` if `S ≡ ±1 mod 5`, `K₁ = 3S` otherwise.  With `equal_labels_lower`
(`K₁ ≥ 3S`, resp. `≥ 5S`, for any two distinct departures with equal labels) this gives
`K_min(X, X) = 5S` if `S ≡ ±1 mod 5` and `3S` otherwise (`Kmin_equal_labels`).

Construction (proof of Theorem 6.1, sufficiency, for `g = S`): start from a departure `Z` of depth
`1` with label `X` (`label_exists`) and put `Z' = ZW²` with `W = 3 ± √2` (`W² = 11 ± 6√2`, norm `7`)
or `W = 5 ± √2` (`W² = 27 ± 10√2`, norm `23`), the sign chosen so that `Z'` stays primitive; then
`K₁(Z, Z') = 3S` (resp. `5S`), `Z'` has depth `7` (resp. `23`) and the same label.  Multiplying both
by `P^j` (`j` even) keeps `K₁` and the labels, makes `Z'` positive with `d' < c'`, and one of three
consecutive even `j` passes the condition at `5` for both (`zmod5_joint`).
-/

open Real

namespace ConicFarey

/-- Multiplication by `a + b√2`. -/
def mulW (a b : ℤ) (v : ℤ × ℤ) : ℤ × ℤ := (a * v.1 + 2 * b * v.2, b * v.1 + a * v.2)

lemma stepP_mulW (a b : ℤ) : ∀ (k : ℕ) (v : ℤ × ℤ),
    stepP^[k] (mulW a b v) = mulW a b (stepP^[k] v) := by
  intro k
  induction k with
  | zero => intro v; rfl
  | succ k ih =>
    intro v
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih v]
    simp only [stepP, mulW, Prod.mk.injEq]
    constructor <;> ring

lemma stepP_cross : ∀ (k : ℕ) (v w : ℤ × ℤ),
    (stepP^[k] v).2 * (stepP^[k] w).1 - (stepP^[k] w).2 * (stepP^[k] v).1 =
      v.2 * w.1 - w.2 * v.1 := by
  intro k
  induction k with
  | zero => intro v w; rfl
  | succ k ih =>
    intro v w
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih v w]
    simp only [stepP]
    ring

lemma stepP_coprime : ∀ (k : ℕ) (v : ℤ × ℤ), IsCoprime v.1 v.2 →
    IsCoprime (stepP^[k] v).1 (stepP^[k] v).2 := by
  intro k
  induction k with
  | zero => intro v h; exact h
  | succ k ih =>
    intro v h
    rw [Function.iterate_succ_apply']
    obtain ⟨α, β, hab⟩ := ih v h
    exact ⟨3 * α - 2 * β, -4 * α + 3 * β, by simp only [stepP]; linear_combination hab⟩

lemma mulW_coprime {a b c d : ℤ} {ℓ : ℕ} (hℓ : ℓ.Prime) (hdet : a ^ 2 - 2 * b ^ 2 = (ℓ : ℤ) ^ 2)
    (hcd : IsCoprime c d) (hbad : ¬ ((ℓ : ℤ) ∣ a * c + 2 * b * d ∧ (ℓ : ℤ) ∣ b * c + a * d)) :
    IsCoprime (a * c + 2 * b * d) (b * c + a * d) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  have hg1 : (Int.gcd (a * c + 2 * b * d) (b * c + a * d) : ℤ) ∣ a * c + 2 * b * d :=
    Int.gcd_dvd_left _ _
  have hg2 : (Int.gcd (a * c + 2 * b * d) (b * c + a * d) : ℤ) ∣ b * c + a * d :=
    Int.gcd_dvd_right _ _
  generalize Int.gcd (a * c + 2 * b * d) (b * c + a * d) = g at hg1 hg2 ⊢
  have hc : (g : ℤ) ∣ (ℓ : ℤ) ^ 2 * c := by
    have : (ℓ : ℤ) ^ 2 * c = a * (a * c + 2 * b * d) - 2 * b * (b * c + a * d) := by
      rw [← hdet]; ring
    rw [this]; exact dvd_sub (Dvd.dvd.mul_left hg1 _) (Dvd.dvd.mul_left hg2 _)
  have hd : (g : ℤ) ∣ (ℓ : ℤ) ^ 2 * d := by
    have : (ℓ : ℤ) ^ 2 * d = -b * (a * c + 2 * b * d) + a * (b * c + a * d) := by
      rw [← hdet]; ring
    rw [this]; exact dvd_add (Dvd.dvd.mul_left hg1 _) (Dvd.dvd.mul_left hg2 _)
  have hl : (g : ℤ) ∣ (ℓ : ℤ) ^ 2 := by
    obtain ⟨α, β, hab⟩ := hcd
    have : (ℓ : ℤ) ^ 2 = α * ((ℓ : ℤ) ^ 2 * c) + β * ((ℓ : ℤ) ^ 2 * d) := by
      linear_combination -(ℓ : ℤ) ^ 2 * hab
    rw [this]; exact dvd_add (Dvd.dvd.mul_left hc _) (Dvd.dvd.mul_left hd _)
  have hl' : g ∣ ℓ ^ 2 := by exact_mod_cast hl
  obtain ⟨i, hi, hgi⟩ := (Nat.dvd_prime_pow hℓ).1 hl'
  rcases i with _ | i
  · simpa using hgi
  · exfalso
    apply hbad
    have : (ℓ : ℤ) ∣ g := by rw [hgi]; push_cast; exact dvd_pow_self _ (Nat.succ_ne_zero i)
    exact ⟨this.trans hg1, this.trans hg2⟩

/-- Multiplication by `a + b√2` modulo `5`. -/
def mul5 (a b : ZMod 5) (v : ZMod 5 × ZMod 5) : ZMod 5 × ZMod 5 :=
  (a * v.1 + 2 * b * v.2, b * v.1 + a * v.2)

lemma zmod5_joint : ∀ v : ZMod 5 × ZMod 5, ∀ a b : ZMod 5,
    ((a = 1 ∧ (b = 1 ∨ b = 4) ∧ (v.1 ^ 2 - 2 * v.2 ^ 2 = 2 ∨ v.1 ^ 2 - 2 * v.2 ^ 2 = 3)) ∨
      (a = 2 ∧ b = 0 ∧ (v.1 ^ 2 - 2 * v.2 ^ 2 = 1 ∨ v.1 ^ 2 - 2 * v.2 ^ 2 = 4))) →
    (adm5 v ∧ adm5 (mul5 a b v)) ∨ (adm5 (step5^[2] v) ∧ adm5 (mul5 a b (step5^[2] v))) ∨
      (adm5 (step5^[4] v) ∧ adm5 (mul5 a b (step5^[4] v))) := by
  decide

lemma mulW_mod5 (a b : ℤ) (v : ℤ × ℤ) :
    (((mulW a b v).1 : ZMod 5), ((mulW a b v).2 : ZMod 5)) =
      mul5 (a : ZMod 5) (b : ZMod 5) ((v.1 : ZMod 5), (v.2 : ZMod 5)) := by
  simp only [mulW, mul5]
  push_cast
  rfl

/-- The pair `(Z, ZW²)` moved by an even power of `P`, for `W² = a + b√2` of norm `ℓ²`. -/
lemma pair_of_W {σ S R e c d a b : ℤ} {ℓ : ℕ} (hσ : σ = 1 ∨ σ = -1) (hS : 0 < S)
    (hdep : IsDeparture σ S c d 1) (hor : S ∣ c - R * d) (hbit : c ≡ e [ZMOD 4])
    (hR : S ∣ R ^ 2 - 2) (hℓ : ℓ.Prime) (hdet : a ^ 2 - 2 * b ^ 2 = (ℓ : ℤ) ^ 2)
    (hℓ8 : (ℓ : ℤ) ^ 2 % 8 = 1) (ha4 : (a : ZMod 4) = 3) (hℓ4 : (ℓ : ZMod 4) = 3) (hb2 : 2 ∣ b)
    (hb0 : b ≠ 0) (hW : 0 < (a : ℝ) + b * √2)
    (hbad : ¬ ((ℓ : ℤ) ∣ a * c + 2 * b * d ∧ (ℓ : ℤ) ∣ b * c + a * d))
    (h5 : ((a : ZMod 5) = 1 ∧ ((b : ZMod 5) = 1 ∨ (b : ZMod 5) = 4) ∧
        ((c : ZMod 5) ^ 2 - 2 * (d : ZMod 5) ^ 2 = 2 ∨ (c : ZMod 5) ^ 2 - 2 * (d : ZMod 5) ^ 2 = 3)) ∨
      ((a : ZMod 5) = 2 ∧ (b : ZMod 5) = 0 ∧
        ((c : ZMod 5) ^ 2 - 2 * (d : ZMod 5) ^ 2 = 1 ∨ (c : ZMod 5) ^ 2 - 2 * (d : ZMod 5) ^ 2 = 4))) :
    ∃ c₁ d₁ c₂ d₂ : ℤ, IsDeparture σ S c₁ d₁ 1 ∧ IsDeparture σ S c₂ d₂ ℓ ∧
      (c₁, d₁) ≠ (c₂, d₂) ∧ S ∣ c₁ - R * d₁ ∧ S ∣ c₂ - R * d₂ ∧ c₁ ≡ e [ZMOD 4] ∧
      c₂ * ℓ ≡ e [ZMOD 4] ∧ K1 (c₁, d₁, 1) (c₂, d₂, ℓ) = ((|b| * S / 2 : ℤ) : ℝ) := by
  have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hc0 := hdep.pos_d.trans hdep.lt_c
  have h7 := trace_mod_eight hdep
  set v : ℤ × ℤ := (c, d) with hv
  set w : ℤ × ℤ := mulW a b v with hw
  -- facts on `w`
  have ev : v.1 ^ 2 - 2 * v.2 ^ 2 = σ * S := by simp only [hv]; rw [hdep.trace]; ring
  have ew : w.1 ^ 2 - 2 * w.2 ^ 2 = σ * S * (ℓ : ℤ) ^ 2 := by
    simp only [hw, mulW, hv]; rw [← hdet]; linear_combination (a ^ 2 - 2 * b ^ 2) * hdep.trace
  have ow : S ∣ w.1 - R * w.2 := by
    have := orient_mul (z := a) (w := b) hor hR
    simp only [hw, mulW, hv]
    rw [show a * c + 2 * b * d - R * (b * c + a * d) = c * a + 2 * d * b - R * (c * b + d * a) by ring]
    exact this
  have copw : IsCoprime w.1 w.2 := mulW_coprime hℓ hdet hdep.cop hbad
  have posw : 0 < (w.1 : ℝ) + w.2 * √2 := by
    have : (w.1 : ℝ) + w.2 * √2 = ((a : ℝ) + b * √2) * ((c : ℝ) + d * √2) := by
      simp only [hw, mulW, hv]; push_cast; linear_combination (-(b : ℝ) * d) * hsq2
    rw [this]
    exact mul_pos hW (by have := hdep.pos_d; positivity)
  have hcross : v.2 * w.1 - w.2 * v.1 = -b * (σ * S) := by
    rw [← ev]; simp only [hw, mulW, hv]; ring
  obtain ⟨k, hk1, hk2⟩ := exists_iter_pos posw
  -- the even steps `j = 2(k + 1) + 2i`
  have key : ∀ j : ℕ, k + 1 ≤ j → Even j →
      adm5 (step5^[j] ((c : ZMod 5), (d : ZMod 5))) →
      adm5 (mul5 (a : ZMod 5) (b : ZMod 5) (step5^[j] ((c : ZMod 5), (d : ZMod 5)))) →
      ∃ c₁ d₁ c₂ d₂ : ℤ, IsDeparture σ S c₁ d₁ 1 ∧ IsDeparture σ S c₂ d₂ ℓ ∧
        (c₁, d₁) ≠ (c₂, d₂) ∧ S ∣ c₁ - R * d₁ ∧ S ∣ c₂ - R * d₂ ∧ c₁ ≡ e [ZMOD 4] ∧
        c₂ * ℓ ≡ e [ZMOD 4] ∧ K1 (c₁, d₁, 1) (c₂, d₂, ℓ) = ((|b| * S / 2 : ℤ) : ℝ) := by
    intro j hj hje hadm1 hadm2
    obtain ⟨ev', ov'⟩ := stepP_props hR j v ev hor
    obtain ⟨ew', ow'⟩ := stepP_props hR j w ew ow
    obtain ⟨pv1, pv2⟩ := stepP_pos j v hc0 hdep.pos_d
    have hjk : j = (j - (k + 1)) + 1 + k := by omega
    have posw' : 0 < (stepP^[j] w).1 ∧ 0 < (stepP^[j] w).2 ∧ (stepP^[j] w).2 < (stepP^[j] w).1 := by
      rw [hjk, Function.iterate_add_apply, Function.iterate_add_apply]
      obtain ⟨q1, q2⟩ := stepP_pos (j - (k + 1)) (stepP^[1] (stepP^[k] w))
        (stepP_pos 1 _ hk1 hk2).1 (stepP_pos 1 _ hk1 hk2).2
      refine ⟨q1, q2, ?_⟩
      rcases Nat.eq_zero_or_pos (j - (k + 1)) with h0 | h0
      · rw [h0]
        simp only [Function.iterate_zero, id, Function.iterate_one, stepP]
        omega
      · obtain ⟨m, hm⟩ : ∃ m, j - (k + 1) = m + 1 := ⟨j - (k + 1) - 1, by omega⟩
        rw [hm, Function.iterate_succ_apply']
        have := stepP_pos m (stepP^[1] (stepP^[k] w))
          (stepP_pos 1 _ hk1 hk2).1 (stepP_pos 1 _ hk1 hk2).2
        simp only [stepP]
        omega
    have ltv : (stepP^[j] v).2 < (stepP^[j] v).1 := by
      obtain ⟨m, hm⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      rw [hm, Function.iterate_succ_apply']
      have := stepP_pos m v hc0 hdep.pos_d
      simp only [stepP]
      omega
    have hS8 : σ * S * (ℓ : ℤ) ^ 2 % 8 = 7 := by
      rw [Int.mul_emod, h7, hℓ8]; norm_num
    obtain ⟨hvo1, hvo2⟩ := odd_odd_of_norm ev' h7
    obtain ⟨hwo1, hwo2⟩ := odd_odd_of_norm ew' hS8
    have five_of : ∀ x y : ℤ, adm5 ((x : ZMod 5), (y : ZMod 5)) → ¬ (5 : ℤ) ∣ x * (x - y) * (x + y) :=
      fun x y hxy hd => hxy (by
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd (x * (x - y) * (x + y)) 5).2 (by exact_mod_cast hd)
        push_cast at this
        exact this)
    have hm5v : ((stepP^[j] v).1 : ZMod 5) = (step5^[j] ((c : ZMod 5), (d : ZMod 5))).1 ∧
        ((stepP^[j] v).2 : ZMod 5) = (step5^[j] ((c : ZMod 5), (d : ZMod 5))).2 := by
      have := stepP_mod5 j v
      simp only [hv] at this ⊢
      rw [← this]; exact ⟨rfl, rfl⟩
    have hm5w : (((stepP^[j] w).1 : ZMod 5), ((stepP^[j] w).2 : ZMod 5)) =
        mul5 (a : ZMod 5) (b : ZMod 5) (step5^[j] ((c : ZMod 5), (d : ZMod 5))) := by
      rw [hw, stepP_mulW, mulW_mod5, ← stepP_mod5 j v]
    have fv : ¬ (5 : ℤ) ∣ (stepP^[j] v).1 * ((stepP^[j] v).1 - (stepP^[j] v).2) *
        ((stepP^[j] v).1 + (stepP^[j] v).2) := by
      apply five_of
      rw [hm5v.1, hm5v.2]
      exact hadm1
    have fw : ¬ (5 : ℤ) ∣ (stepP^[j] w).1 * ((stepP^[j] w).1 - (stepP^[j] w).2) *
        ((stepP^[j] w).1 + (stepP^[j] w).2) := by
      apply five_of
      rw [hm5w]
      exact hadm2
    have depv : IsDeparture σ S (stepP^[j] v).1 (stepP^[j] v).2 1 :=
      ⟨hvo1, hvo2, pv2, ltv, stepP_coprime j v hdep.cop, fv, one_pos, by rw [ev']; ring⟩
    have depw : IsDeparture σ S (stepP^[j] w).1 (stepP^[j] w).2 ℓ :=
      ⟨hwo1, hwo2, posw'.2.1, posw'.2.2, stepP_coprime j w copw, fw, by exact_mod_cast hℓ.pos,
        by rw [ew']⟩
    have hcr := stepP_cross j v w
    rw [hcross] at hcr
    refine ⟨_, _, _, _, depv, depw, ?_, ov', ow', ?_, ?_, ?_⟩
    · intro heq
      simp only [Prod.mk.injEq] at heq
      rw [heq.1, heq.2] at hcr
      have : b * (σ * S) = 0 := by linarith
      rcases mul_eq_zero.1 this with h0 | h0
      · exact hb0 h0
      · rcases hσ with rfl | rfl <;> omega
    · apply (ZMod.intCast_eq_intCast_iff _ _ 4).1
      rw [stepP_mod4, hje.neg_one_pow, one_mul]
      exact (ZMod.intCast_eq_intCast_iff _ _ 4).2 hbit
    · apply (ZMod.intCast_eq_intCast_iff _ _ 4).1
      push_cast
      rw [stepP_mod4, hje.neg_one_pow, one_mul, hℓ4]
      simp only [hw, mulW, hv]
      push_cast
      have hbit' : (c : ZMod 4) = (e : ZMod 4) := (ZMod.intCast_eq_intCast_iff _ _ 4).2 hbit
      obtain ⟨b', hb'⟩ := hb2
      rw [ha4, hb', hbit']
      push_cast
      have h4 : (4 : ZMod 4) = 0 := rfl
      have hd' : (2 : ZMod 4) * (2 * (b' : ZMod 4)) * (d : ZMod 4) = 4 * ((b' : ZMod 4) * d) := by ring
      rw [hd', h4, zero_mul, add_zero]
      generalize (e : ZMod 4) = x
      revert x
      decide
    · unfold K1
      dsimp only
      have : (stepP^[j] v).2 * (stepP^[j] w).1 - (stepP^[j] w).2 * (stepP^[j] v).1 = -b * (σ * S) :=
        hcr
      rw [this]
      have hb2' : (2 : ℤ) ∣ |b| * S := Dvd.dvd.mul_right ((dvd_abs _ _).2 hb2) _
      have e1 : |(-b * (σ * S) : ℤ)| = |b| * S := by
        rw [abs_mul, abs_neg, abs_mul, abs_of_pos hS]
        rcases hσ with rfl | rfl <;> simp
      rw [← Int.cast_abs, e1]
      obtain ⟨t, ht⟩ := hb2'
      rw [ht, Int.mul_ediv_cancel_left _ two_ne_zero]
      push_cast
      ring
  -- choose `j` among three consecutive even values
  set j₀ := 2 * (k + 1) with hj₀
  have hev0 : Even j₀ := ⟨k + 1, by omega⟩
  have hvj := zmod5_joint (step5^[j₀] ((c : ZMod 5), (d : ZMod 5))) (a : ZMod 5) (b : ZMod 5) (by
    have hn : ((step5^[j₀] ((c : ZMod 5), (d : ZMod 5))).1) ^ 2 -
        2 * ((step5^[j₀] ((c : ZMod 5), (d : ZMod 5))).2) ^ 2 =
        (c : ZMod 5) ^ 2 - 2 * (d : ZMod 5) ^ 2 := by
      rw [← stepP_mod5 j₀ v]
      have := (stepP_props hR j₀ v ev hor).1
      have h1 : (((stepP^[j₀] v).1 ^ 2 - 2 * (stepP^[j₀] v).2 ^ 2 : ℤ) : ZMod 5) =
          ((c ^ 2 - 2 * d ^ 2 : ℤ) : ZMod 5) := by
        rw [this, ← ev]
      push_cast at h1
      exact h1
    rw [hn]
    exact h5)
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at hvj
  rcases hvj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key j₀ (by omega) hev0 h1 h2
  · exact key (2 + j₀) (by omega) (by rw [hj₀]; exact ⟨k + 2, by omega⟩) h1 h2
  · exact key (4 + j₀) (by omega) (by rw [hj₀]; exact ⟨k + 3, by omega⟩) h1 h2

lemma cast5_of_mod {Q r : ℤ} (h : Q % 5 = r) : (Q : ZMod 5) = (r : ZMod 5) := by
  have : Q = 5 * (Q / 5) + r := by omega
  rw [this]
  push_cast
  rw [show (5 : ZMod 5) = 0 from rfl, zero_mul, zero_add]

/-- Both signs of `W` cannot fail: `ℓ ∣ yc ± xd` for both signs forces `ℓ ∣ c, d`. -/
lemma not_both_dvd {ℓ c d x y : ℤ} (hℓ : Prime ℓ) (hcd : IsCoprime c d) (h2 : ¬ ℓ ∣ 2)
    (hx : ¬ ℓ ∣ x) (hy : ¬ ℓ ∣ y) (h1 : ℓ ∣ y * c + x * d) (h1' : ℓ ∣ y * c - x * d) : False := by
  have h3 : ℓ ∣ 2 * (x * d) := by
    have := dvd_sub h1 h1'
    rwa [show y * c + x * d - (y * c - x * d) = 2 * (x * d) by ring] at this
  have h4 : ℓ ∣ 2 * (y * c) := by
    have := dvd_add h1 h1'
    rwa [show y * c + x * d + (y * c - x * d) = 2 * (y * c) by ring] at this
  have hd : ℓ ∣ d := by
    rcases hℓ.dvd_or_dvd h3 with h | h
    · exact absurd h h2
    · rcases hℓ.dvd_or_dvd h with h' | h'
      · exact absurd h' hx
      · exact h'
  have hc : ℓ ∣ c := by
    rcases hℓ.dvd_or_dvd h4 with h | h
    · exact absurd h h2
    · rcases hℓ.dvd_or_dvd h with h' | h'
      · exact absurd h' hy
      · exact h'
  exact hℓ.not_isUnit (hcd.isUnit_of_dvd' hc hd)

/-- **Corollary 6.2, equal labels, upper bound**: every label `(e, R)` carries two distinct
departures with `K₁ = 5S` if `σS ≡ ±1 mod 5` and `K₁ = 3S` otherwise. -/
theorem equal_labels_upper {S R e : ℤ} (hS : 0 < S) (hsq : Squarefree S)
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ S → p % 8 = 1 ∨ p % 8 = 7)
    (hR : S ∣ R ^ 2 - 2) (he : Odd e) :
    ∃ σ c₁ d₁ c₂ d₂ u₂ : ℤ, (σ = 1 ∨ σ = -1) ∧ IsDeparture σ S c₁ d₁ 1 ∧
      IsDeparture σ S c₂ d₂ u₂ ∧ (c₁, d₁) ≠ (c₂, d₂) ∧ S ∣ c₁ - R * d₁ ∧ S ∣ c₂ - R * d₂ ∧
      c₁ * 1 ≡ e [ZMOD 4] ∧ c₂ * u₂ ≡ e [ZMOD 4] ∧
      K1 (c₁, d₁, 1) (c₂, d₂, u₂) =
        (((if σ * S % 5 = 1 ∨ σ * S % 5 = 4 then 5 else 3) * S : ℤ) : ℝ) := by
  obtain ⟨σ, c, d, hσ, hdep, hor, hbit⟩ := label_exists hS hsq h hR he
  have h5S : ¬ (5 : ℤ) ∣ S := fun h5 => by have := h 5 Nat.prime_five h5; norm_num at this
  have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hs2 : √2 < 3 / 2 := by nlinarith
  have hn5 : (c : ZMod 5) ^ 2 - 2 * (d : ZMod 5) ^ 2 = ((σ * S : ℤ) : ZMod 5) := by
    have := congrArg (Int.cast : ℤ → ZMod 5) hdep.trace
    push_cast at this ⊢
    rw [this]; ring
  have hnot5 : ¬ (5 : ℤ) ∣ σ * S := by
    intro h5; apply h5S
    rcases hσ with rfl | rfl
    · simpa using h5
    · rwa [neg_one_mul, dvd_neg] at h5
  have hbit1 : c * 1 ≡ e [ZMOD 4] := by rwa [mul_one]
  have hc1 : ∀ x : ℤ, x * 1 ≡ e [ZMOD 4] → x ≡ e [ZMOD 4] := fun x hx => by rwa [mul_one] at hx
  have hp7 : Prime (7 : ℤ) := Int.prime_ofNat_iff.2 (by decide)
  have hp23 : Prime (23 : ℤ) := Int.prime_ofNat_iff.2 (by decide)
  by_cases hcase : σ * S % 5 = 1 ∨ σ * S % 5 = 4
  · have h5' : (c : ZMod 5) ^ 2 - 2 * (d : ZMod 5) ^ 2 = 1 ∨
        (c : ZMod 5) ^ 2 - 2 * (d : ZMod 5) ^ 2 = 4 := by
      rw [hn5]
      rcases hcase with h1 | h1
      · left; rw [cast5_of_mod h1]; rfl
      · right; rw [cast5_of_mod h1]; rfl
    have fin : ∀ b : ℤ, (b = 10 ∨ b = -10) →
        ¬ ((((23 : ℕ) : ℤ)) ∣ 27 * c + 2 * b * d ∧ ((23 : ℕ) : ℤ) ∣ b * c + 27 * d) →
        ∃ σ c₁ d₁ c₂ d₂ u₂ : ℤ, (σ = 1 ∨ σ = -1) ∧ IsDeparture σ S c₁ d₁ 1 ∧
          IsDeparture σ S c₂ d₂ u₂ ∧ (c₁, d₁) ≠ (c₂, d₂) ∧ S ∣ c₁ - R * d₁ ∧ S ∣ c₂ - R * d₂ ∧
          c₁ * 1 ≡ e [ZMOD 4] ∧ c₂ * u₂ ≡ e [ZMOD 4] ∧
          K1 (c₁, d₁, 1) (c₂, d₂, u₂) =
            (((if σ * S % 5 = 1 ∨ σ * S % 5 = 4 then 5 else 3) * S : ℤ) : ℝ) := by
      intro b hb hbad
      obtain ⟨c₁, d₁, c₂, d₂, d1, d2, hne, o1, o2, b1, b2, hK⟩ :=
        pair_of_W (ℓ := 23) (a := 27) (b := b) hσ hS hdep hor hbit hR (by decide)
          (by rcases hb with rfl | rfl <;> norm_num) (by norm_num) (by rfl) (by rfl)
          (by rcases hb with rfl | rfl <;> norm_num) (by rcases hb with rfl | rfl <;> norm_num)
          (by rcases hb with rfl | rfl <;> push_cast <;> nlinarith) hbad
          (Or.inr ⟨by rfl, by rcases hb with rfl | rfl <;> rfl, h5'⟩)
      refine ⟨σ, c₁, d₁, c₂, d₂, ((23 : ℕ) : ℤ), hσ, d1, d2, hne, o1, o2, by rwa [mul_one], b2, ?_⟩
      rw [hK]; simp only [hcase, ↓reduceIte]
      congr 1
      have : |b| = 10 := by rcases hb with rfl | rfl <;> norm_num
      rw [this, show (10 : ℤ) * S = 2 * (5 * S) by ring, Int.mul_ediv_cancel_left _ two_ne_zero]
    by_cases hb10 : ((23 : ℕ) : ℤ) ∣ 27 * c + 2 * 10 * d ∧ ((23 : ℕ) : ℤ) ∣ 10 * c + 27 * d
    · apply fin (-10) (Or.inr rfl)
      rintro ⟨h1, -⟩
      exact not_both_dvd (x := 20) (y := 27) hp23 hdep.cop (by decide) (by decide) (by decide)
        (by have := hb10.1; push_cast at this; rwa [show 27 * c + 20 * d = 27 * c + 2 * 10 * d by ring])
        (by push_cast at h1; rwa [show 27 * c - 20 * d = 27 * c + 2 * -10 * d by ring])
    · exact fin 10 (Or.inl rfl) hb10
  · have h5' : (c : ZMod 5) ^ 2 - 2 * (d : ZMod 5) ^ 2 = 2 ∨
        (c : ZMod 5) ^ 2 - 2 * (d : ZMod 5) ^ 2 = 3 := by
      rw [hn5]
      have : σ * S % 5 = 2 ∨ σ * S % 5 = 3 := by
        generalize σ * S = Q at hcase hnot5 ⊢
        omega
      rcases this with h1 | h1
      · left; rw [cast5_of_mod h1]; rfl
      · right; rw [cast5_of_mod h1]; rfl
    have fin : ∀ b : ℤ, (b = 6 ∨ b = -6) →
        ¬ ((((7 : ℕ) : ℤ)) ∣ 11 * c + 2 * b * d ∧ ((7 : ℕ) : ℤ) ∣ b * c + 11 * d) →
        ∃ σ c₁ d₁ c₂ d₂ u₂ : ℤ, (σ = 1 ∨ σ = -1) ∧ IsDeparture σ S c₁ d₁ 1 ∧
          IsDeparture σ S c₂ d₂ u₂ ∧ (c₁, d₁) ≠ (c₂, d₂) ∧ S ∣ c₁ - R * d₁ ∧ S ∣ c₂ - R * d₂ ∧
          c₁ * 1 ≡ e [ZMOD 4] ∧ c₂ * u₂ ≡ e [ZMOD 4] ∧
          K1 (c₁, d₁, 1) (c₂, d₂, u₂) =
            (((if σ * S % 5 = 1 ∨ σ * S % 5 = 4 then 5 else 3) * S : ℤ) : ℝ) := by
      intro b hb hbad
      obtain ⟨c₁, d₁, c₂, d₂, d1, d2, hne, o1, o2, b1, b2, hK⟩ :=
        pair_of_W (ℓ := 7) (a := 11) (b := b) hσ hS hdep hor hbit hR (by decide)
          (by rcases hb with rfl | rfl <;> norm_num) (by norm_num) (by rfl) (by rfl)
          (by rcases hb with rfl | rfl <;> norm_num) (by rcases hb with rfl | rfl <;> norm_num)
          (by rcases hb with rfl | rfl <;> push_cast <;> nlinarith) hbad
          (Or.inl ⟨by rfl, by rcases hb with rfl | rfl <;> [left; right] <;> rfl, h5'⟩)
      refine ⟨σ, c₁, d₁, c₂, d₂, ((7 : ℕ) : ℤ), hσ, d1, d2, hne, o1, o2, by rwa [mul_one], b2, ?_⟩
      rw [hK]; simp only [hcase, ↓reduceIte]
      congr 1
      have : |b| = 6 := by rcases hb with rfl | rfl <;> norm_num
      rw [this, show (6 : ℤ) * S = 2 * (3 * S) by ring, Int.mul_ediv_cancel_left _ two_ne_zero]
    by_cases hb6 : ((7 : ℕ) : ℤ) ∣ 11 * c + 2 * 6 * d ∧ ((7 : ℕ) : ℤ) ∣ 6 * c + 11 * d
    · apply fin (-6) (Or.inr rfl)
      rintro ⟨h1, -⟩
      exact not_both_dvd (x := 12) (y := 11) hp7 hdep.cop (by decide) (by decide) (by decide)
        (by have := hb6.1; push_cast at this; rwa [show 11 * c + 12 * d = 11 * c + 2 * 6 * d by ring])
        (by push_cast at h1; rwa [show 11 * c - 12 * d = 11 * c + 2 * -6 * d by ring])
    · exact fin 6 (Or.inl rfl) hb6

/-- **Corollary 6.2 for equal labels**: for every label `(e, R)` of a trace `S`, the smallest `K₁`
between two distinct departures with that label is `5S` if `σS ≡ ±1 mod 5` and `3S` otherwise. -/
theorem Kmin_equal_labels {S R e : ℤ} (hS : 0 < S) (hsq : Squarefree S)
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ S → p % 8 = 1 ∨ p % 8 = 7)
    (hR : S ∣ R ^ 2 - 2) (he : Odd e) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      (∃ c₁ d₁ u₁ c₂ d₂ u₂ : ℤ, IsDeparture σ S c₁ d₁ u₁ ∧ IsDeparture σ S c₂ d₂ u₂ ∧
        (c₁, d₁) ≠ (c₂, d₂) ∧ S ∣ c₁ - R * d₁ ∧ S ∣ c₂ - R * d₂ ∧ c₁ * u₁ ≡ e [ZMOD 4] ∧
        c₂ * u₂ ≡ e [ZMOD 4] ∧ K1 (c₁, d₁, u₁) (c₂, d₂, u₂) =
          (((if σ * S % 5 = 1 ∨ σ * S % 5 = 4 then 5 else 3) * S : ℤ) : ℝ)) ∧
      (∀ c₁ d₁ u₁ c₂ d₂ u₂ : ℤ, IsDeparture σ S c₁ d₁ u₁ → IsDeparture σ S c₂ d₂ u₂ →
        (c₁, d₁) ≠ (c₂, d₂) → S ∣ c₁ - R * d₁ → S ∣ c₂ - R * d₂ → c₁ * u₁ ≡ e [ZMOD 4] →
        c₂ * u₂ ≡ e [ZMOD 4] →
        (((if σ * S % 5 = 1 ∨ σ * S % 5 = 4 then 5 else 3) * S : ℤ) : ℝ) ≤
          K1 (c₁, d₁, u₁) (c₂, d₂, u₂)) := by
  obtain ⟨σ, c₁, d₁, c₂, d₂, u₂, hσ, d1, d2, hne, o1, o2, b1, b2, hK⟩ :=
    equal_labels_upper hS hsq h hR he
  refine ⟨σ, hσ, ⟨c₁, d₁, 1, c₂, d₂, u₂, d1, d2, hne, o1, o2, b1, b2, hK⟩, ?_⟩
  intro x₁ y₁ v₁ x₂ y₂ v₂ e1 e2 hne' p1 p2 q1 q2
  have hρ : S ∣ x₁ * y₂ - x₂ * y₁ := by
    have := dvd_sub (Dvd.dvd.mul_right p1 y₂) (Dvd.dvd.mul_right p2 y₁)
    rwa [show (x₁ - R * y₁) * y₂ - (x₂ - R * y₂) * y₁ = x₁ * y₂ - x₂ * y₁ by ring] at this
  obtain ⟨l3, l5⟩ := equal_labels_lower hσ hS e1 e2 hne' hρ (q1.trans q2.symm)
  split_ifs with hc
  · push_cast; exact l5 hc
  · push_cast; exact l3

end ConicFarey
