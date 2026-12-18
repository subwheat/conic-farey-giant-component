/-
Step 4f: back to the `(q', p')` coordinates.

With `γ = Q₀/Q`, the point `(m, n)` of the window maps to `y = (q', p') = toNew (m, n)`, and
`1/(m + γ n)² = Q²/q'²`. The change of basis permutes the primitive classes mod `M`
(`classPerm`, a bijection of `primClasses M`), so `∑_κ w(κ)` is unchanged. Hence (4.3) in the
original coordinates:

`|∑_κ w(φ κ) · Q² ∑_{y ∈ img κ} 1/q'² - W* · V · log(X₂/X₁)| ≤ (∑ w) · E`,

where `img κ` is the image of the window of class `κ`: primitive points of class `φ κ` with
`Q X₁ < q' ≤ Q X₂` (`mem_img`).
-/
import ConicFarey.ClassSum
import ConicFarey.Basis

open Finset

namespace ConicFarey

/-! ### Residues and gcd with `M` -/

/-- Residues in `[0, M)` of an integer point. -/
def resN (M : ℕ) (z : ℤ × ℤ) : ℕ × ℕ := ((z.1 % (M : ℤ)).toNat, (z.2 % (M : ℤ)).toNat)

lemma resN_cast_modEq {M : ℕ} (hM : 0 < M) (z : ℤ × ℤ) :
    ((resN M z).1 : ℤ) ≡ z.1 [ZMOD M] ∧ ((resN M z).2 : ℤ) ≡ z.2 [ZMOD M] := by
  have hMZ : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [resN]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hMZ), Int.toNat_of_nonneg (Int.emod_nonneg _ hMZ)]
  exact ⟨Int.mod_modEq _ _, Int.mod_modEq _ _⟩

lemma resN_lt {M : ℕ} (hM : 0 < M) (z : ℤ × ℤ) : (resN M z).1 < M ∧ (resN M z).2 < M := by
  have hMZ : (0 : ℤ) < M := by exact_mod_cast hM
  have h1 := Int.emod_lt_of_pos z.1 hMZ
  have h2 := Int.emod_lt_of_pos z.2 hMZ
  have h3 := Int.emod_nonneg z.1 hMZ.ne'
  have h4 := Int.emod_nonneg z.2 hMZ.ne'
  simp only [resN]; omega

/-- A point congruent to a residue pair has that pair as residues. -/
lemma resN_eq_of_modEq {M : ℕ} {z : ℤ × ℤ} {κ : ℕ × ℕ} (h1 : κ.1 < M) (h2 : κ.2 < M)
    (hz1 : z.1 ≡ κ.1 [ZMOD M]) (hz2 : z.2 ≡ κ.2 [ZMOD M]) : resN M z = κ := by
  have e1 : (κ.1 : ℤ) % M = κ.1 := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast h1)
  have e2 : (κ.2 : ℤ) % M = κ.2 := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast h2)
  simp only [resN, Int.ModEq] at hz1 hz2 ⊢
  rw [hz1, hz2, e1, e2]
  simp

/-- `gcd(z₁, z₂, M)` depends only on the residues. -/
lemma gcd_M_dvd {M : ℕ} {z z' : ℤ × ℤ} (h1 : z.1 ≡ z'.1 [ZMOD M]) (h2 : z.2 ≡ z'.2 [ZMOD M]) :
    Nat.gcd (Int.gcd z.1 z.2) M ∣ Nat.gcd (Int.gcd z'.1 z'.2) M := by
  set g := Nat.gcd (Int.gcd z.1 z.2) M
  have hgM : g ∣ M := Nat.gcd_dvd_right _ _
  have hgz : g ∣ Int.gcd z.1 z.2 := Nat.gcd_dvd_left _ _
  have hg1 : (g : ℤ) ∣ z.1 := (Int.natCast_dvd_natCast.2 hgz).trans (Int.gcd_dvd_left _ _)
  have hg2 : (g : ℤ) ∣ z.2 := (Int.natCast_dvd_natCast.2 hgz).trans (Int.gcd_dvd_right _ _)
  have hgMZ : (g : ℤ) ∣ M := Int.natCast_dvd_natCast.2 hgM
  have h1' : (g : ℤ) ∣ z'.1 := by
    have : z'.1 = z.1 + (z'.1 - z.1) := by ring
    rw [this]; exact dvd_add hg1 (hgMZ.trans h1.dvd)
  have h2' : (g : ℤ) ∣ z'.2 := by
    have : z'.2 = z.2 + (z'.2 - z.2) := by ring
    rw [this]; exact dvd_add hg2 (hgMZ.trans h2.dvd)
  exact Nat.dvd_gcd (Int.dvd_gcd h1' h2') hgM

lemma gcd_M_eq {M : ℕ} {z z' : ℤ × ℤ} (h1 : z.1 ≡ z'.1 [ZMOD M]) (h2 : z.2 ≡ z'.2 [ZMOD M]) :
    Nat.gcd (Int.gcd z.1 z.2) M = Nat.gcd (Int.gcd z'.1 z'.2) M :=
  Nat.dvd_antisymm (gcd_M_dvd h1 h2) (gcd_M_dvd h1.symm h2.symm)

lemma mem_primClasses_iff {M : ℕ} {κ : ℕ × ℕ} :
    κ ∈ primClasses M ↔ (κ.1 < M ∧ κ.2 < M) ∧
      Nat.gcd (Int.gcd (κ.1 : ℤ) (κ.2 : ℤ)) M = 1 := by
  simp [primClasses, Int.gcd_eq_natAbs_gcd_natAbs, Nat.Coprime]

/-! ### The change of basis permutes the primitive classes -/

variable {Q P Q₀ P₀ : ℤ}

/-- The class of `toNew κ`. -/
def classPerm (Q P Q₀ P₀ : ℤ) (M : ℕ) (κ : ℕ × ℕ) : ℕ × ℕ :=
  resN M (toNew Q P Q₀ P₀ ((κ.1 : ℤ), (κ.2 : ℤ)))

/-- The class of `toOld κ`. -/
def classPermInv (Q P Q₀ P₀ : ℤ) (M : ℕ) (κ : ℕ × ℕ) : ℕ × ℕ :=
  resN M (toOld Q P Q₀ P₀ ((κ.1 : ℤ), (κ.2 : ℤ)))

lemma gcd_toOld (h : Q * P₀ - P * Q₀ = 1) (y : ℤ × ℤ) :
    Int.gcd (toOld Q P Q₀ P₀ y).1 (toOld Q P Q₀ P₀ y).2 = Int.gcd y.1 y.2 := by
  have := gcd_toNew h (toOld Q P Q₀ P₀ y)
  rw [toNew_toOld h] at this
  exact this.symm

lemma classPerm_mem (h : Q * P₀ - P * Q₀ = 1) {M : ℕ} (hM : 0 < M) {κ : ℕ × ℕ}
    (hκ : κ ∈ primClasses M) : classPerm Q P Q₀ P₀ M κ ∈ primClasses M := by
  rw [mem_primClasses_iff] at hκ ⊢
  refine ⟨resN_lt hM _, ?_⟩
  set t := toNew Q P Q₀ P₀ ((κ.1 : ℤ), (κ.2 : ℤ)) with ht
  obtain ⟨r1, r2⟩ := resN_cast_modEq hM t
  have e := gcd_M_eq (z := (((resN M t).1 : ℤ), ((resN M t).2 : ℤ))) (z' := t) r1 r2
  have e2 := gcd_toNew h ((κ.1 : ℤ), (κ.2 : ℤ))
  simp only at e e2
  rw [classPerm, ← ht, e, ht, e2]
  exact hκ.2

lemma classPermInv_mem (h : Q * P₀ - P * Q₀ = 1) {M : ℕ} (hM : 0 < M) {κ : ℕ × ℕ}
    (hκ : κ ∈ primClasses M) : classPermInv Q P Q₀ P₀ M κ ∈ primClasses M := by
  rw [mem_primClasses_iff] at hκ ⊢
  refine ⟨resN_lt hM _, ?_⟩
  set t := toOld Q P Q₀ P₀ ((κ.1 : ℤ), (κ.2 : ℤ)) with ht
  obtain ⟨r1, r2⟩ := resN_cast_modEq hM t
  have e := gcd_M_eq (z := (((resN M t).1 : ℤ), ((resN M t).2 : ℤ))) (z' := t) r1 r2
  have e2 := gcd_toOld h ((κ.1 : ℤ), (κ.2 : ℤ))
  simp only at e e2
  rw [classPermInv, ← ht, e, ht, e2]
  exact hκ.2

lemma classPermInv_classPerm (h : Q * P₀ - P * Q₀ = 1) {M : ℕ} (hM : 0 < M) {κ : ℕ × ℕ}
    (hκ : κ ∈ primClasses M) : classPermInv Q P Q₀ P₀ M (classPerm Q P Q₀ P₀ M κ) = κ := by
  rw [mem_primClasses_iff] at hκ
  set t := toNew Q P Q₀ P₀ ((κ.1 : ℤ), (κ.2 : ℤ)) with ht
  obtain ⟨r1, r2⟩ := resN_cast_modEq hM t
  obtain ⟨t1, t2⟩ := toOld_modEq (Q := Q) (P := P) (Q₀ := Q₀) (P₀ := P₀)
    (y := (((resN M t).1 : ℤ), ((resN M t).2 : ℤ))) (y' := t) r1 r2
  rw [ht, toOld_toNew h] at t1 t2
  exact resN_eq_of_modEq hκ.1.1 hκ.1.2 t1 t2

lemma classPerm_classPermInv (h : Q * P₀ - P * Q₀ = 1) {M : ℕ} (hM : 0 < M) {κ : ℕ × ℕ}
    (hκ : κ ∈ primClasses M) : classPerm Q P Q₀ P₀ M (classPermInv Q P Q₀ P₀ M κ) = κ := by
  rw [mem_primClasses_iff] at hκ
  set t := toOld Q P Q₀ P₀ ((κ.1 : ℤ), (κ.2 : ℤ)) with ht
  obtain ⟨r1, r2⟩ := resN_cast_modEq hM t
  obtain ⟨t1, t2⟩ := toNew_modEq (Q := Q) (P := P) (Q₀ := Q₀) (P₀ := P₀)
    (x := (((resN M t).1 : ℤ), ((resN M t).2 : ℤ))) (x' := t) r1 r2
  rw [ht, toNew_toOld h] at t1 t2
  exact resN_eq_of_modEq hκ.1.1 hκ.1.2 t1 t2

/-- **The weights are unchanged**: `∑_κ w(φ κ) = ∑_κ w(κ)`. -/
theorem sum_classPerm (h : Q * P₀ - P * Q₀ = 1) {M : ℕ} (hM : 0 < M) (w : ℕ × ℕ → ℝ) :
    ∑ κ ∈ primClasses M, w (classPerm Q P Q₀ P₀ M κ) = ∑ κ ∈ primClasses M, w κ :=
  sum_nbij' (classPerm Q P Q₀ P₀ M) (classPermInv Q P Q₀ P₀ M)
    (fun _ hκ => classPerm_mem h hM hκ) (fun _ hκ => classPermInv_mem h hM hκ)
    (fun _ hκ => classPermInv_classPerm h hM hκ) (fun _ hκ => classPerm_classPermInv h hM hκ)
    (fun _ _ => rfl)

/-! ### The weights `Q²/q'²` and (4.3) in the original coordinates -/

/-- `(m, n) ∈ ℕ × ℤ` as an integer point. -/
def emb (x : ℕ × ℤ) : ℤ × ℤ := ((x.1 : ℤ), x.2)

lemma emb_injective : Function.Injective emb := by
  intro x x' hx
  simp only [emb, Prod.mk.injEq, Nat.cast_inj] at hx
  exact Prod.ext hx.1 hx.2

lemma q_toNew_emb (hQ : 0 < Q) (x : ℕ × ℤ) :
    (((toNew Q P Q₀ P₀ (emb x)).1 : ℤ) : ℝ) = Q * ((x.1 : ℝ) + ((Q₀ : ℝ) / Q) * x.2) := by
  have hQR : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  simp only [toNew, emb]
  push_cast
  field_simp

lemma wt_eq (hQ : 0 < Q) (x : ℕ × ℤ) :
    wt ((Q₀ : ℝ) / Q) x = (Q : ℝ) ^ 2 * (1 / ((((toNew Q P Q₀ P₀ (emb x)).1 : ℤ) : ℝ)) ^ 2) := by
  have hQR : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  rw [q_toNew_emb hQ, wt]
  by_cases hz : (x.1 : ℝ) + (Q₀ : ℝ) / Q * x.2 = 0
  · simp [hz]
  · field_simp

/-- The image in the `(q', p')` plane of the window of class `κ`. -/
noncomputable def img (Q P Q₀ P₀ : ℤ) (α β X₁ X₂ : ℝ) (M : ℕ) (κ : ℕ × ℕ) : Finset (ℤ × ℤ) :=
  (tilted α β ((Q₀ : ℝ) / Q) X₂ M κ.1 (κ.2 : ℤ) \
    tilted α β ((Q₀ : ℝ) / Q) X₁ M κ.1 (κ.2 : ℤ)).image (fun x => toNew Q P Q₀ P₀ (emb x))

lemma windowSum_eq (h : Q * P₀ - P * Q₀ = 1) (hQ : 0 < Q) (α β X₁ X₂ : ℝ) (M : ℕ)
    (κ : ℕ × ℕ) :
    windowSum α β ((Q₀ : ℝ) / Q) X₁ X₂ M κ =
      (Q : ℝ) ^ 2 * ∑ y ∈ img Q P Q₀ P₀ α β X₁ X₂ M κ, 1 / ((y.1 : ℤ) : ℝ) ^ 2 := by
  rw [img, sum_image (fun x _ x' _ hx => emb_injective (toNew_injective h hx)), mul_sum,
    windowSum]
  exact sum_congr rfl fun x _ => wt_eq hQ x

/-- What the points of `img κ` are: primitive, of class `toNew κ`, with `Q X₁ < q' ≤ Q X₂`. -/
lemma mem_img (h : Q * P₀ - P * Q₀ = 1) (hQ : 0 < Q) {α β X₁ X₂ : ℝ} (hγ : 0 ≤ (Q₀ : ℝ) / Q)
    (hα : 0 < 1 + (Q₀ : ℝ) / Q * α) {M : ℕ} {κ : ℕ × ℕ} {y : ℤ × ℤ}
    (hy : y ∈ img Q P Q₀ P₀ α β X₁ X₂ M κ) :
    Int.gcd y.1 y.2 = 1 ∧
      (y.1 ≡ (toNew Q P Q₀ P₀ ((κ.1 : ℤ), (κ.2 : ℤ))).1 [ZMOD M] ∧
        y.2 ≡ (toNew Q P Q₀ P₀ ((κ.1 : ℤ), (κ.2 : ℤ))).2 [ZMOD M]) ∧
      (Q : ℝ) * X₁ < (y.1 : ℝ) ∧ (y.1 : ℝ) ≤ Q * X₂ := by
  rw [img, mem_image] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  rw [mem_sdiff, mem_tilted hγ hα, mem_tilted hγ hα] at hx
  obtain ⟨⟨⟨h1, h2, h3, h4⟩, ⟨c1, c2⟩, hp⟩, hn⟩ := hx
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  refine ⟨?_, ?_, ?_⟩
  · rw [gcd_toNew h]
    simp only [emb, Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast]
    rw [Nat.gcd_comm]; exact hp
  · have c1' : (emb x).1 ≡ (κ.1 : ℤ) [ZMOD M] := by
      simp only [emb]; exact (Int.natCast_modEq_iff).2 c1
    exact toNew_modEq (Q := Q) (P := P) (Q₀ := Q₀) (P₀ := P₀) (x := emb x)
      (x' := ((κ.1 : ℤ), (κ.2 : ℤ))) c1' c2
  · rw [q_toNew_emb hQ]
    have hlt : X₁ < (x.1 : ℝ) + (Q₀ : ℝ) / Q * x.2 := by
      by_contra hcon
      exact hn ⟨⟨h1, h2, h3, not_lt.1 hcon⟩, ⟨c1, c2⟩, hp⟩
    constructor
    · exact mul_lt_mul_of_pos_left hlt hQR
    · exact mul_le_mul_of_nonneg_left h4 hQR.le

/-- **(4.3) in the original coordinates.** -/
theorem abs_weighted_q_sum_sub_le (h : Q * P₀ - P * Q₀ = 1) (hQ : 0 < Q) (hQ₀ : 0 ≤ Q₀)
    {α β X₁ X₂ : ℝ} (hα : 0 < 1 + (Q₀ : ℝ) / Q * α) (hαβ : α ≤ β)
    (hX₁ : 1 + (Q₀ : ℝ) / Q * β ≤ X₁) (hX₁₂ : X₁ ≤ X₂) {M : ℕ} (hM : 0 < M)
    {K J : ℕ} (hK : 0 < K) (hJ : 0 < J) (w : ℕ × ℕ → ℝ) (hw : ∀ κ, 0 ≤ w κ) :
    |∑ κ ∈ primClasses M, w (classPerm Q P Q₀ P₀ M κ) *
        ((Q : ℝ) ^ 2 * ∑ y ∈ img Q P Q₀ P₀ α β X₁ X₂ M κ, 1 / ((y.1 : ℤ) : ℝ) ^ 2) -
        6 / Real.pi ^ 2 * (∑ κ ∈ primClasses M, w κ) / (primClasses M).card *
          ((β - α) / ((1 + (Q₀ : ℝ) / Q * α) * (1 + (Q₀ : ℝ) / Q * β))) * Real.log (X₂ / X₁)| ≤
      (∑ κ ∈ primClasses M, w κ) * errW M K J α β ((Q₀ : ℝ) / Q) X₁ X₂ := by
  have hγ : 0 ≤ (Q₀ : ℝ) / Q := div_nonneg (by exact_mod_cast hQ₀) (by exact_mod_cast hQ.le)
  have := abs_classSum_sub_le hγ hα hαβ hX₁ hX₁₂ hM hK hJ
    (fun κ => w (classPerm Q P Q₀ P₀ M κ)) (fun κ => hw _)
  rw [sum_classPerm h hM] at this
  simp only [windowSum_eq h hQ] at this
  exact this

end ConicFarey
