/-
Step 4a: the change of basis.

Let `(Q, P)` be primitive with `Q ≥ 1`. Complete it to a basis `{(Q, P), (Q₀, P₀)}` of `ℤ²` with
`Q P₀ - P Q₀ = 1` and `0 ≤ Q₀ < Q`, and write `(q', p') = m (Q, P) + n (Q₀, P₀)`. Then
* the map `(m, n) ↦ (q', p')` is a bijection of `ℤ²` (inverse `(P₀ q' - Q₀ p', Q p' - P q')`);
* it preserves `gcd`, hence primitivity, and maps classes mod `M` to classes mod `M`;
* `Q p' - P q' = n`, i.e. `p'/q' - P/Q = n/(Q q')`;
* counts of primitive points of a class in a region equal counts of primitive points of the
  corresponding class in the preimage.
-/
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.ModEq
import Mathlib.Analysis.SpecialFunctions.Exponential

open Finset

namespace ConicFarey

/-- Completion of a primitive vector to a basis, with `0 ≤ Q₀ < Q`. -/
theorem exists_basis {Q P : ℤ} (hQ : 0 < Q) (hQP : Int.gcd Q P = 1) :
    ∃ Q₀ P₀ : ℤ, Q * P₀ - P * Q₀ = 1 ∧ 0 ≤ Q₀ ∧ Q₀ < Q := by
  have hb : (1 : ℤ) = Q * Int.gcdA Q P + P * Int.gcdB Q P := by
    rw [← Int.gcd_eq_gcd_ab, hQP]; rfl
  set a := Int.gcdA Q P
  set b := Int.gcdB Q P
  -- (Q₀, P₀) = (-b, a), then shift by a multiple of (Q, P)
  set k := (-b) / Q
  refine ⟨-b - Q * k, a - P * k, ?_, ?_, ?_⟩
  · linear_combination -hb
  · have := Int.emod_nonneg (-b) hQ.ne'
    rw [Int.emod_def] at this; linarith
  · have := Int.emod_lt_of_pos (-b) hQ
    rw [Int.emod_def] at this; linarith

variable {Q P Q₀ P₀ : ℤ}

/-- `(m, n) ↦ m (Q, P) + n (Q₀, P₀)`. -/
def toNew (Q P Q₀ P₀ : ℤ) (x : ℤ × ℤ) : ℤ × ℤ := (x.1 * Q + x.2 * Q₀, x.1 * P + x.2 * P₀)

/-- The inverse map `(q', p') ↦ (P₀ q' - Q₀ p', Q p' - P q')`. -/
def toOld (Q P Q₀ P₀ : ℤ) (y : ℤ × ℤ) : ℤ × ℤ := (P₀ * y.1 - Q₀ * y.2, Q * y.2 - P * y.1)

lemma toOld_toNew (h : Q * P₀ - P * Q₀ = 1) (x : ℤ × ℤ) : toOld Q P Q₀ P₀ (toNew Q P Q₀ P₀ x) = x := by
  obtain ⟨m, n⟩ := x
  simp only [toOld, toNew, Prod.mk.injEq]
  constructor
  · linear_combination m * h
  · linear_combination n * h

lemma toNew_toOld (h : Q * P₀ - P * Q₀ = 1) (y : ℤ × ℤ) : toNew Q P Q₀ P₀ (toOld Q P Q₀ P₀ y) = y := by
  obtain ⟨q, p⟩ := y
  simp only [toOld, toNew, Prod.mk.injEq]
  constructor
  · linear_combination q * h
  · linear_combination p * h

lemma toNew_injective (h : Q * P₀ - P * Q₀ = 1) : Function.Injective (toNew Q P Q₀ P₀) := by
  intro x x' hx
  rw [← toOld_toNew h x, ← toOld_toNew h x', hx]

/-- **The key identity**: `Q p' - P q' = n`. -/
lemma cross_toNew (h : Q * P₀ - P * Q₀ = 1) (x : ℤ × ℤ) :
    Q * (toNew Q P Q₀ P₀ x).2 - P * (toNew Q P Q₀ P₀ x).1 = x.2 := by
  simp only [toNew]; linear_combination x.2 * h

/-- `p'/q' - P/Q = n/(Q q')`. -/
lemma slope_toNew (h : Q * P₀ - P * Q₀ = 1) (hQ : Q ≠ 0) (x : ℤ × ℤ)
    (hq : (toNew Q P Q₀ P₀ x).1 ≠ 0) :
    ((toNew Q P Q₀ P₀ x).2 : ℝ) / (toNew Q P Q₀ P₀ x).1 - (P : ℝ) / Q =
      (x.2 : ℝ) / ((Q : ℝ) * (toNew Q P Q₀ P₀ x).1) := by
  have hc := cross_toNew h x
  have hc' : (Q : ℝ) * (toNew Q P Q₀ P₀ x).2 - (P : ℝ) * (toNew Q P Q₀ P₀ x).1 = x.2 := by
    exact_mod_cast hc
  have hQR : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ
  have hqR : ((toNew Q P Q₀ P₀ x).1 : ℝ) ≠ 0 := by exact_mod_cast hq
  rw [div_sub_div _ _ hqR hQR, ← hc']
  field_simp

/-- `|p'/q' - P/Q| ≤ u ↔ |n| ≤ u Q q'` (for `Q, q' > 0`). -/
lemma abs_slope_le_iff (h : Q * P₀ - P * Q₀ = 1) (hQ : 0 < Q) (x : ℤ × ℤ)
    (hq : 0 < (toNew Q P Q₀ P₀ x).1) (u : ℝ) :
    |((toNew Q P Q₀ P₀ x).2 : ℝ) / (toNew Q P Q₀ P₀ x).1 - (P : ℝ) / Q| ≤ u ↔
      |(x.2 : ℝ)| ≤ u * ((Q : ℝ) * (toNew Q P Q₀ P₀ x).1) := by
  rw [slope_toNew h hQ.ne' x hq.ne']
  have hpos : (0 : ℝ) < (Q : ℝ) * (toNew Q P Q₀ P₀ x).1 := by
    have : (0 : ℝ) < Q := by exact_mod_cast hQ
    have : (0 : ℝ) < (toNew Q P Q₀ P₀ x).1 := by exact_mod_cast hq
    positivity
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]

/-- The change of basis preserves `gcd`, hence primitivity. -/
lemma gcd_toNew (h : Q * P₀ - P * Q₀ = 1) (x : ℤ × ℤ) :
    Int.gcd (toNew Q P Q₀ P₀ x).1 (toNew Q P Q₀ P₀ x).2 = Int.gcd x.1 x.2 := by
  have h1 : ∀ y : ℤ × ℤ, (Int.gcd y.1 y.2 : ℤ) ∣ (toNew Q P Q₀ P₀ y).1 ∧
      (Int.gcd y.1 y.2 : ℤ) ∣ (toNew Q P Q₀ P₀ y).2 := by
    intro y
    have ha := Int.gcd_dvd_left (a := y.1) (b := y.2)
    have hb := Int.gcd_dvd_right (a := y.1) (b := y.2)
    exact ⟨dvd_add (ha.mul_right _) (hb.mul_right _), dvd_add (ha.mul_right _) (hb.mul_right _)⟩
  have h2 : ∀ y : ℤ × ℤ, (Int.gcd y.1 y.2 : ℤ) ∣ (toOld Q P Q₀ P₀ y).1 ∧
      (Int.gcd y.1 y.2 : ℤ) ∣ (toOld Q P Q₀ P₀ y).2 := by
    intro y
    have ha := Int.gcd_dvd_left (a := y.1) (b := y.2)
    have hb := Int.gcd_dvd_right (a := y.1) (b := y.2)
    exact ⟨dvd_sub (ha.mul_left _) (hb.mul_left _), dvd_sub (hb.mul_left _) (ha.mul_left _)⟩
  apply Nat.dvd_antisymm
  · have := h2 (toNew Q P Q₀ P₀ x)
    rw [toOld_toNew h] at this
    exact Int.dvd_gcd this.1 this.2
  · have := h1 x
    exact Int.dvd_gcd this.1 this.2

/-- The change of basis respects congruences modulo `M`. -/
lemma toNew_modEq {M : ℤ} {x x' : ℤ × ℤ} (h1 : x.1 ≡ x'.1 [ZMOD M]) (h2 : x.2 ≡ x'.2 [ZMOD M]) :
    (toNew Q P Q₀ P₀ x).1 ≡ (toNew Q P Q₀ P₀ x').1 [ZMOD M] ∧
      (toNew Q P Q₀ P₀ x).2 ≡ (toNew Q P Q₀ P₀ x').2 [ZMOD M] :=
  ⟨(h1.mul_right _).add (h2.mul_right _), (h1.mul_right _).add (h2.mul_right _)⟩

lemma toOld_modEq {M : ℤ} {y y' : ℤ × ℤ} (h1 : y.1 ≡ y'.1 [ZMOD M]) (h2 : y.2 ≡ y'.2 [ZMOD M]) :
    (toOld Q P Q₀ P₀ y).1 ≡ (toOld Q P Q₀ P₀ y').1 [ZMOD M] ∧
      (toOld Q P Q₀ P₀ y).2 ≡ (toOld Q P Q₀ P₀ y').2 [ZMOD M] :=
  ⟨(h1.mul_left _).sub (h2.mul_left _), (h2.mul_left _).sub (h1.mul_left _)⟩

/-- A point `y` is in the class `κ` iff its preimage is in the class `toOld κ`. -/
lemma class_toNew_iff (h : Q * P₀ - P * Q₀ = 1) {M : ℤ} (x κ : ℤ × ℤ) :
    ((toNew Q P Q₀ P₀ x).1 ≡ κ.1 [ZMOD M] ∧ (toNew Q P Q₀ P₀ x).2 ≡ κ.2 [ZMOD M]) ↔
      (x.1 ≡ (toOld Q P Q₀ P₀ κ).1 [ZMOD M] ∧ x.2 ≡ (toOld Q P Q₀ P₀ κ).2 [ZMOD M]) := by
  constructor
  · rintro ⟨h1, h2⟩
    have := toOld_modEq (Q := Q) (P := P) (Q₀ := Q₀) (P₀ := P₀) h1 h2
    rwa [toOld_toNew h] at this
  · rintro ⟨h1, h2⟩
    have := toNew_modEq (Q := Q) (P := P) (Q₀ := Q₀) (P₀ := P₀) h1 h2
    rwa [toNew_toOld h] at this

/-- **Transport of counts.** For a finite region `S` (in the `(q', p')` plane) and a class `κ`,
the primitive points of `S` in the class `κ` are in bijection with the primitive points of the
preimage `toOld S` in the class `toOld κ`. -/
theorem card_primitive_class_toOld (h : Q * P₀ - P * Q₀ = 1) (S : Finset (ℤ × ℤ)) (M : ℤ)
    (κ : ℤ × ℤ) :
    (S.filter fun y => Int.gcd y.1 y.2 = 1 ∧ y.1 ≡ κ.1 [ZMOD M] ∧ y.2 ≡ κ.2 [ZMOD M]).card =
      ((S.image (toOld Q P Q₀ P₀)).filter fun x => Int.gcd x.1 x.2 = 1 ∧
        x.1 ≡ (toOld Q P Q₀ P₀ κ).1 [ZMOD M] ∧ x.2 ≡ (toOld Q P Q₀ P₀ κ).2 [ZMOD M]).card := by
  have hinj : Function.Injective (toOld Q P Q₀ P₀) := by
    intro y y' hy; rw [← toNew_toOld h y, ← toNew_toOld h y', hy]
  rw [filter_image, card_image_of_injective _ hinj]
  congr 1
  refine filter_congr fun y _ => ?_
  have hy := toNew_toOld h y
  have hg := gcd_toNew h (toOld Q P Q₀ P₀ y)
  rw [hy] at hg
  have hc := class_toNew_iff h (M := M) (toOld Q P Q₀ P₀ y) κ
  rw [hy] at hc
  rw [hg, hc]

end ConicFarey
