import ConicFarey.Parametrisation

/-!
# Brick Q3: admission depends only on the class modulo `M = 20|Δ|` (Proposition 2.2, end)

`h = gcd(C, D)` divides `2Δ` (Lemma 2.1), so it depends only on `(q, p) mod 2Δ`
(`hOf_congr`); and since `10h ∣ 20Δ`, the residues of `c = C/h` and `d = D/h` modulo `10`
depend only on `(q, p) mod 20Δ` (`c_congr`, `d_congr`).  Hence the arithmetic conditions of
admission (`c, d` odd, `5 ∤ c(c - d)(c + d)`) depend only on the class (`admit_arith_congr`).
-/

namespace ConicFarey

lemma Cof_congr {c₀ d₀ q p q' p' M : ℤ} (hq : q ≡ q' [ZMOD M]) (hp : p ≡ p' [ZMOD M]) :
    Cof c₀ d₀ q p ≡ Cof c₀ d₀ q' p' [ZMOD M] := by
  unfold Cof
  exact (((hq.pow 2).add ((hp.pow 2).mul_left 2)).mul_left c₀).add
    ((hq.mul_left (4 * d₀)).mul hp)

lemma Dof_congr {c₀ d₀ q p q' p' M : ℤ} (hq : q ≡ q' [ZMOD M]) (hp : p ≡ p' [ZMOD M]) :
    Dof c₀ d₀ q p ≡ Dof c₀ d₀ q' p' [ZMOD M] := by
  unfold Dof
  exact (((hq.pow 2).add ((hp.pow 2).mul_left 2)).mul_left d₀).add
    ((hq.mul_left (2 * c₀)).mul hp)

lemma hOf_dvd_hOf {c₀ d₀ q p q' p' M : ℤ} (hM : 2 * (c₀ ^ 2 - 2 * d₀ ^ 2) ∣ M)
    (hq : q ≡ q' [ZMOD M]) (hp : p ≡ p' [ZMOD M]) (hcop : IsCoprime q p) :
    hOf c₀ d₀ q p ∣ hOf c₀ d₀ q' p' := by
  have h2 : hOf c₀ d₀ q p ∣ M :=
    (dvd_two_Delta hcop (hOf_dvd_C _ _ _ _) (hOf_dvd_D _ _ _ _)).trans hM
  have hC : hOf c₀ d₀ q p ∣ Cof c₀ d₀ q' p' := by
    have := (Int.ModEq.dvd (Cof_congr (c₀ := c₀) (d₀ := d₀) hq hp))
    have e : Cof c₀ d₀ q' p' = Cof c₀ d₀ q p + (Cof c₀ d₀ q' p' - Cof c₀ d₀ q p) := by ring
    rw [e]; exact dvd_add (hOf_dvd_C _ _ _ _) (h2.trans this)
  have hD : hOf c₀ d₀ q p ∣ Dof c₀ d₀ q' p' := by
    have := (Int.ModEq.dvd (Dof_congr (c₀ := c₀) (d₀ := d₀) hq hp))
    have e : Dof c₀ d₀ q' p' = Dof c₀ d₀ q p + (Dof c₀ d₀ q' p' - Dof c₀ d₀ q p) := by ring
    rw [e]; exact dvd_add (hOf_dvd_D _ _ _ _) (h2.trans this)
  exact Int.natCast_dvd_natCast.2 (Int.dvd_gcd hC hD)

/-- `h` depends only on `(q, p)` modulo `2Δ`. -/
lemma hOf_congr {c₀ d₀ q p q' p' M : ℤ} (hM : 2 * (c₀ ^ 2 - 2 * d₀ ^ 2) ∣ M)
    (hq : q ≡ q' [ZMOD M]) (hp : p ≡ p' [ZMOD M]) (hcop : IsCoprime q p)
    (hcop' : IsCoprime q' p') : hOf c₀ d₀ q p = hOf c₀ d₀ q' p' :=
  Int.dvd_antisymm (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (hOf_dvd_hOf hM hq hp hcop) (hOf_dvd_hOf hM hq.symm hp.symm hcop')

/-- `c = C/h` modulo `10` depends only on `(q, p)` modulo `20Δ`. -/
lemma c_congr {c₀ d₀ q p q' p' M : ℤ} (hM : 20 * (c₀ ^ 2 - 2 * d₀ ^ 2) ∣ M)
    (hq : q ≡ q' [ZMOD M]) (hp : p ≡ p' [ZMOD M]) (hcop : IsCoprime q p)
    (hcop' : IsCoprime q' p') :
    Cof c₀ d₀ q p / hOf c₀ d₀ q p ≡ Cof c₀ d₀ q' p' / hOf c₀ d₀ q' p' [ZMOD 10] := by
  have hM2 : 2 * (c₀ ^ 2 - 2 * d₀ ^ 2) ∣ M :=
    (Dvd.intro_left 10 (by ring)).trans hM
  rw [← hOf_congr hM2 hq hp hcop hcop']
  set h := hOf c₀ d₀ q p
  obtain ⟨s, hs⟩ := dvd_two_Delta hcop (hOf_dvd_C c₀ d₀ q p) (hOf_dvd_D c₀ d₀ q p)
  have hC' : h ∣ Cof c₀ d₀ q' p' := by
    rw [show h = hOf c₀ d₀ q' p' from hOf_congr hM2 hq hp hcop hcop']; exact hOf_dvd_C _ _ _ _
  obtain ⟨c, hc⟩ := hOf_dvd_C c₀ d₀ q p
  obtain ⟨c', hc'⟩ := hC'
  by_cases h0 : h = 0
  · have e1 : Cof c₀ d₀ q p / h = 0 := by rw [h0, Int.ediv_zero]
    have e2 : Cof c₀ d₀ q' p' / h = 0 := by rw [h0, Int.ediv_zero]
    rw [e1, e2]
  rw [hc, hc', Int.mul_ediv_cancel_left _ h0, Int.mul_ediv_cancel_left _ h0]
  -- `M ∣ h(c' - c)` and `M = 10 h s t`
  obtain ⟨t, ht⟩ := hM
  have hd := (Cof_congr (c₀ := c₀) (d₀ := d₀) hq hp).dvd
  rw [hc, hc', ht] at hd
  obtain ⟨r, hr⟩ := hd
  have : h * (c' - c) = h * (10 * (s * t * r)) := by
    have e : h * c' - h * c = h * (c' - c) := by ring
    rw [← e, hr]
    have : 20 * (c₀ ^ 2 - 2 * d₀ ^ 2) = 10 * (h * s) := by rw [← hs]; ring
    rw [this]; ring
  have := mul_left_cancel₀ h0 this
  exact (Int.modEq_iff_dvd.2 ⟨s * t * r, this⟩)

/-- `d = D/h` modulo `10` depends only on `(q, p)` modulo `20Δ`. -/
lemma d_congr {c₀ d₀ q p q' p' M : ℤ} (hM : 20 * (c₀ ^ 2 - 2 * d₀ ^ 2) ∣ M)
    (hq : q ≡ q' [ZMOD M]) (hp : p ≡ p' [ZMOD M]) (hcop : IsCoprime q p)
    (hcop' : IsCoprime q' p') :
    Dof c₀ d₀ q p / hOf c₀ d₀ q p ≡ Dof c₀ d₀ q' p' / hOf c₀ d₀ q' p' [ZMOD 10] := by
  have hM2 : 2 * (c₀ ^ 2 - 2 * d₀ ^ 2) ∣ M :=
    (Dvd.intro_left 10 (by ring)).trans hM
  rw [← hOf_congr hM2 hq hp hcop hcop']
  set h := hOf c₀ d₀ q p
  obtain ⟨s, hs⟩ := dvd_two_Delta hcop (hOf_dvd_C c₀ d₀ q p) (hOf_dvd_D c₀ d₀ q p)
  have hD' : h ∣ Dof c₀ d₀ q' p' := by
    rw [show h = hOf c₀ d₀ q' p' from hOf_congr hM2 hq hp hcop hcop']; exact hOf_dvd_D _ _ _ _
  obtain ⟨c, hc⟩ := hOf_dvd_D c₀ d₀ q p
  obtain ⟨c', hc'⟩ := hD'
  by_cases h0 : h = 0
  · have e1 : Dof c₀ d₀ q p / h = 0 := by rw [h0, Int.ediv_zero]
    have e2 : Dof c₀ d₀ q' p' / h = 0 := by rw [h0, Int.ediv_zero]
    rw [e1, e2]
  rw [hc, hc', Int.mul_ediv_cancel_left _ h0, Int.mul_ediv_cancel_left _ h0]
  obtain ⟨t, ht⟩ := hM
  have hd := (Dof_congr (c₀ := c₀) (d₀ := d₀) hq hp).dvd
  rw [hc, hc', ht] at hd
  obtain ⟨r, hr⟩ := hd
  have : h * (c' - c) = h * (10 * (s * t * r)) := by
    have e : h * c' - h * c = h * (c' - c) := by ring
    rw [← e, hr]
    have : 20 * (c₀ ^ 2 - 2 * d₀ ^ 2) = 10 * (h * s) := by rw [← hs]; ring
    rw [this]; ring
  have := mul_left_cancel₀ h0 this
  exact (Int.modEq_iff_dvd.2 ⟨s * t * r, this⟩)

lemma odd_congr10 {a b : ℤ} (h : a ≡ b [ZMOD 10]) : Odd a ↔ Odd b := by
  have := (Int.ModEq.of_mul_left 5 (show a ≡ b [ZMOD 5 * 2] by simpa using h))
  rw [Int.odd_iff, Int.odd_iff]
  exact ⟨fun ha => by rw [← ha]; exact this.symm, fun hb => by rw [← hb]; exact this⟩

lemma five_congr10 {a b a' b' : ℤ} (h : a ≡ a' [ZMOD 10]) (h' : b ≡ b' [ZMOD 10]) :
    (5 : ℤ) ∣ a * (a - b) * (a + b) ↔ (5 : ℤ) ∣ a' * (a' - b') * (a' + b') := by
  have h5 : a ≡ a' [ZMOD 5] := Int.ModEq.of_mul_right 2 (by simpa using h)
  have h5' : b ≡ b' [ZMOD 5] := Int.ModEq.of_mul_right 2 (by simpa using h')
  have e : a * (a - b) * (a + b) ≡ a' * (a' - b') * (a' + b') [ZMOD 5] :=
    (h5.mul (h5.sub h5')).mul (h5.add h5')
  rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero, e]

/-- **Admission depends only on the class modulo `20Δ`** (besides `θ`): the arithmetic
conditions (`c, d` odd, `5 ∤ c(c - d)(c + d)`) are the same for two primitive vectors with the
same residues modulo `M`, `20Δ ∣ M`. -/
theorem admit_arith_congr {c₀ d₀ q p q' p' M : ℤ} (hM : 20 * (c₀ ^ 2 - 2 * d₀ ^ 2) ∣ M)
    (hq : q ≡ q' [ZMOD M]) (hp : p ≡ p' [ZMOD M]) (hcop : IsCoprime q p)
    (hcop' : IsCoprime q' p') :
    (Odd (Cof c₀ d₀ q p / hOf c₀ d₀ q p) ↔ Odd (Cof c₀ d₀ q' p' / hOf c₀ d₀ q' p')) ∧
      (Odd (Dof c₀ d₀ q p / hOf c₀ d₀ q p) ↔ Odd (Dof c₀ d₀ q' p' / hOf c₀ d₀ q' p')) ∧
      ((5 : ℤ) ∣ (Cof c₀ d₀ q p / hOf c₀ d₀ q p) *
          (Cof c₀ d₀ q p / hOf c₀ d₀ q p - Dof c₀ d₀ q p / hOf c₀ d₀ q p) *
          (Cof c₀ d₀ q p / hOf c₀ d₀ q p + Dof c₀ d₀ q p / hOf c₀ d₀ q p) ↔
        (5 : ℤ) ∣ (Cof c₀ d₀ q' p' / hOf c₀ d₀ q' p') *
          (Cof c₀ d₀ q' p' / hOf c₀ d₀ q' p' - Dof c₀ d₀ q' p' / hOf c₀ d₀ q' p') *
          (Cof c₀ d₀ q' p' / hOf c₀ d₀ q' p' + Dof c₀ d₀ q' p' / hOf c₀ d₀ q' p')) := by
  have hc := c_congr hM hq hp hcop hcop'
  have hd := d_congr hM hq hp hcop hcop'
  exact ⟨odd_congr10 hc, odd_congr10 hd, five_congr10 hc hd⟩

end ConicFarey
