/-
Step 2f: density of primitive vectors of a fixed class modulo `M` in a sector.

For a primitive class `(a, b)` modulo `M` (no prime of `M` divides `a` and `b`),
`#{(q, p) primitive in sector α β n, (q, p) ≡ (a, b) mod M} / n² → (β - α)/2 · (6/π²) / #{primitive classes}`.

Proof: Möbius inversion over the common divisors `d` (only `d` prime to `M` occur), the uniform
class count of `ClassCount.lean`, and a general "dilated sum" limit. The constant is identified
without any Euler product: every primitive class has the same limit, and the classes add up to
the full density `6/π²` of `MoebiusTwo.lean`.
-/
import ConicFarey.ClassCount
import ConicFarey.MoebiusTwo
import Mathlib.Data.ZMod.Basic

open Finset Filter Topology
open scoped ArithmeticFunction.Moebius

namespace ConicFarey

/-! ### A general limit for dilated sums -/

lemma summable_weight {w : ℕ → ℝ} (hw : ∀ d, |w d| ≤ 1) :
    Summable fun d : ℕ => w d / (d : ℝ) ^ 2 := by
  refine Summable.of_norm_bounded (g := fun d : ℕ => 1 / (d : ℝ) ^ 2)
    (Real.summable_one_div_nat_pow.2 (by norm_num)) fun d => ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 2)]
  exact div_le_div_of_nonneg_right (hw d) (by positivity)

lemma tendsto_partial_weight {w : ℕ → ℝ} (hw : ∀ d, |w d| ≤ 1) :
    Tendsto (fun n => ∑ d ∈ Icc 1 n, w d / (d : ℝ) ^ 2) atTop
      (𝓝 (∑' d : ℕ, w d / (d : ℝ) ^ 2)) := by
  have h := ((summable_weight hw).hasSum).tendsto_sum_nat
  have h' := h.comp (tendsto_add_atTop_nat 1)
  refine h'.congr fun n => ?_
  simp only [Function.comp, sum_range_succ', Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, div_zero, add_zero]
  rw [sum_Icc_eq_sum_range]

lemma err_dilate {G : ℕ → ℕ → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hG : ∀ d m, 0 < d → |G d m - A * (m : ℝ) ^ 2| ≤ B * (m + 1)) {n d : ℕ} (hd : 0 < d) :
    |G d (n / d) - A * ((n : ℝ) ^ 2 / (d : ℝ) ^ 2)| ≤ (B + 2 * A) * ((n : ℝ) / d) + B := by
  set m := n / d
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hm1 : (m : ℝ) ≤ n / d := Nat.cast_div_le
  have hm2 : (n : ℝ) / d < m + 1 := by
    rw [div_lt_iff₀ hdR]
    have := Nat.lt_mul_div_succ n hd
    have : (n : ℝ) < d * (m + 1) := by exact_mod_cast this
    linarith
  have hm0 : (0 : ℝ) ≤ m := by positivity
  set x : ℝ := n / d
  have hx : (n : ℝ) ^ 2 / (d : ℝ) ^ 2 = x ^ 2 := by simp only [x]; rw [div_pow]
  rw [hx]
  have hq : |(m : ℝ) ^ 2 - x ^ 2| ≤ 2 * x := by
    have h1 : (x - m) * (x + m) ≤ 1 * (x + m) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    rw [abs_le]; constructor <;> nlinarith
  have h1 := hG d m hd
  calc |G d m - A * x ^ 2| = |(G d m - A * (m : ℝ) ^ 2) + A * ((m : ℝ) ^ 2 - x ^ 2)| := by
        ring_nf
    _ ≤ |G d m - A * (m : ℝ) ^ 2| + |A * ((m : ℝ) ^ 2 - x ^ 2)| := abs_add_le _ _
    _ ≤ B * (m + 1) + A * (2 * x) := by
        rw [abs_mul, abs_of_nonneg hA]
        exact add_le_add h1 (mul_le_mul_of_nonneg_left hq hA)
    _ ≤ (B + 2 * A) * x + B := by nlinarith

/-- **Dilated sums.** If `|w| ≤ 1` and `G d m = A m² + O(m + 1)` uniformly in `d`, then
`(∑_{d ≤ n} w(d) G(d, ⌊n/d⌋)) / n² → A ∑ w(d)/d²`. -/
theorem tendsto_dilate_sum {w : ℕ → ℝ} (hw : ∀ d, |w d| ≤ 1) {G : ℕ → ℕ → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hG : ∀ d m, 0 < d → |G d m - A * (m : ℝ) ^ 2| ≤ B * (m + 1)) :
    Tendsto (fun n : ℕ => (∑ d ∈ Icc 1 n, w d * G d (n / d)) / (n : ℝ) ^ 2) atTop
      (𝓝 (A * ∑' d : ℕ, w d / (d : ℝ) ^ 2)) := by
  set K : ℝ := B + 2 * A
  have hmain : Tendsto (fun n => A * ∑ d ∈ Icc 1 n, w d / (d : ℝ) ^ 2) atTop
      (𝓝 (A * ∑' d : ℕ, w d / (d : ℝ) ^ 2)) := (tendsto_partial_weight hw).const_mul _
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have herr : Tendsto (fun n : ℕ => K * ((n : ℝ)⁻¹ * ∑ d ∈ Icc 1 n, 1 / (d : ℝ)) + B * (n : ℝ)⁻¹)
      atTop (𝓝 0) := by
    simpa using (tendsto_harmonic_div.const_mul K).add (hinv.const_mul B)
  have hbound : ∀ n : ℕ, 1 ≤ n →
      |(∑ d ∈ Icc 1 n, w d * G d (n / d)) / (n : ℝ) ^ 2 - A * ∑ d ∈ Icc 1 n, w d / (d : ℝ) ^ 2| ≤
        K * ((n : ℝ)⁻¹ * ∑ d ∈ Icc 1 n, 1 / (d : ℝ)) + B * (n : ℝ)⁻¹ := by
    intro n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hdiff : (∑ d ∈ Icc 1 n, w d * G d (n / d)) / (n : ℝ) ^ 2 -
        A * ∑ d ∈ Icc 1 n, w d / (d : ℝ) ^ 2 =
        (∑ d ∈ Icc 1 n, w d * (G d (n / d) - A * ((n : ℝ) ^ 2 / (d : ℝ) ^ 2))) / (n : ℝ) ^ 2 := by
      simp only [div_eq_mul_inv, sum_mul, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun d hd => ?_
      have hd0 : (d : ℝ) ≠ 0 := by
        have : 0 < d := by simp at hd; omega
        exact_mod_cast this.ne'
      have hn0 : (n : ℝ) ≠ 0 := hnR.ne'
      field_simp
    rw [hdiff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)]
    rw [div_le_iff₀ (by positivity)]
    calc |∑ d ∈ Icc 1 n, w d * (G d (n / d) - A * ((n : ℝ) ^ 2 / (d : ℝ) ^ 2))|
        ≤ ∑ d ∈ Icc 1 n, |w d * (G d (n / d) - A * ((n : ℝ) ^ 2 / (d : ℝ) ^ 2))| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Icc 1 n, (K * ((n : ℝ) / d) + B) := by
          refine sum_le_sum fun d hd => ?_
          have hd0 : 0 < d := by simp at hd; omega
          rw [abs_mul]
          calc |w d| * |G d (n / d) - A * ((n : ℝ) ^ 2 / (d : ℝ) ^ 2)|
              ≤ 1 * (K * ((n : ℝ) / d) + B) :=
                mul_le_mul (hw d) (err_dilate hA hB hG hd0) (abs_nonneg _) zero_le_one
            _ = K * ((n : ℝ) / d) + B := one_mul _
      _ = (K * ((n : ℝ)⁻¹ * ∑ d ∈ Icc 1 n, 1 / (d : ℝ)) + B * (n : ℝ)⁻¹) * (n : ℝ) ^ 2 := by
          rw [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc]
          have : ∑ d ∈ Icc 1 n, (n : ℝ) / d = n * ∑ d ∈ Icc 1 n, 1 / (d : ℝ) := by
            rw [mul_sum]; exact sum_congr rfl fun d _ => by ring
          rw [this]; simp only [nsmul_eq_mul, add_tsub_cancel_right]
          field_simp
  have hdist : Tendsto (fun n : ℕ =>
      (∑ d ∈ Icc 1 n, w d * G d (n / d)) / (n : ℝ) ^ 2 - A * ∑ d ∈ Icc 1 n, w d / (d : ℝ) ^ 2)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) ?_ herr
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact hbound n hn
  simpa using hdist.add hmain

/-! ### Inverses modulo `M` and dilated classes -/

lemma exists_inv_mod {M d : ℕ} (hM : 0 < M) (h : Nat.Coprime d M) : ∃ d', d * d' ≡ 1 [MOD M] := by
  have : NeZero M := ⟨hM.ne'⟩
  refine ⟨((d : ZMod M)⁻¹).val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val]
  exact ZMod.coe_mul_inv_eq_one d h

/-- An inverse of `d` modulo `M` (junk value `0` if `d` is not prime to `M`). -/
noncomputable def invMod (M d : ℕ) : ℕ :=
  if h : 0 < M ∧ Nat.Coprime d M then Classical.choose (exists_inv_mod h.1 h.2) else 0

lemma mul_invMod {M d : ℕ} (hM : 0 < M) (h : Nat.Coprime d M) : d * invMod M d ≡ 1 [MOD M] := by
  rw [invMod]
  split_ifs with h'
  · exact Classical.choose_spec (exists_inv_mod h'.1 h'.2)
  · exact absurd ⟨hM, h⟩ h'

lemma nat_mul_modEq_iff {M d d' q a : ℕ} (hdd : d * d' ≡ 1 [MOD M]) :
    d * q ≡ a [MOD M] ↔ q ≡ a * d' [MOD M] := by
  constructor
  · intro h
    calc q = 1 * q := (one_mul q).symm
      _ ≡ d * d' * q [MOD M] := hdd.symm.mul_right q
      _ = d' * (d * q) := by ring
      _ ≡ d' * a [MOD M] := h.mul_left d'
      _ = a * d' := by ring
  · intro h
    calc d * q ≡ d * (a * d') [MOD M] := h.mul_left d
      _ = a * (d * d') := by ring
      _ ≡ a * 1 [MOD M] := hdd.mul_left a
      _ = a := mul_one a

lemma int_mul_modEq_iff {M d d' : ℕ} {p b : ℤ} (hdd : d * d' ≡ 1 [MOD M]) :
    (d : ℤ) * p ≡ b [ZMOD M] ↔ p ≡ b * d' [ZMOD M] := by
  have hdd' : (d : ℤ) * d' ≡ 1 [ZMOD M] := by
    have := (Int.natCast_modEq_iff (a := d * d') (b := 1) (n := M)).2 hdd
    push_cast at this; exact this
  constructor
  · intro h
    calc p = 1 * p := (one_mul p).symm
      _ ≡ d * d' * p [ZMOD M] := hdd'.symm.mul_right p
      _ = d' * (d * p) := by ring
      _ ≡ d' * b [ZMOD M] := h.mul_left _
      _ = b * d' := by ring
  · intro h
    calc (d : ℤ) * p ≡ d * (b * d') [ZMOD M] := h.mul_left _
      _ = b * (d * d') := by ring
      _ ≡ b * 1 [ZMOD M] := hdd'.mul_left b
      _ = b := mul_one b

/-- Points of a class divisible by `d` (with `d` prime to `M`) are dilates of another class. -/
lemma card_filter_dvd_classSector {α β : ℝ} {n M a d d' : ℕ} {b : ℤ} (hd : 0 < d)
    (hdd : d * d' ≡ 1 [MOD M]) :
    ((classSector α β n M a b).filter (fun x => d ∣ x.1 ∧ (d : ℤ) ∣ x.2)).card =
      (classSector α β (n / d) M (a * d') (b * d')).card := by
  rw [classSector, filter_comm, filter_dvd_sector hd, filter_image, card_image_of_injective]
  · rw [classSector]
    congr 1
    refine filter_congr fun y _ => ?_
    simp only
    rw [nat_mul_modEq_iff hdd, int_mul_modEq_iff hdd]
  · intro y y' h
    simp only [Prod.mk.injEq] at h
    ext
    · exact Nat.eq_of_mul_eq_mul_left hd h.1
    · exact Int.eq_of_mul_eq_mul_left (by exact_mod_cast hd.ne') h.2

/-- A primitive class has no point divisible by a `d` sharing a prime with `M`. -/
lemma filter_dvd_classSector_eq_empty {α β : ℝ} {n M a d : ℕ} {b : ℤ}
    (hab : Nat.Coprime (Nat.gcd a b.natAbs) M) (hd : ¬ Nat.Coprime d M) :
    (classSector α β n M a b).filter (fun x => d ∣ x.1 ∧ (d : ℤ) ∣ x.2) = ∅ := by
  rw [filter_eq_empty_iff]
  rintro ⟨q, p⟩ hx ⟨hq, hp⟩
  simp only [classSector, mem_filter] at hx
  obtain ⟨-, h1, h2⟩ := hx
  apply hd
  set g := Nat.gcd d M
  have hgM : g ∣ M := Nat.gcd_dvd_right d M
  have hgd : g ∣ d := Nat.gcd_dvd_left d M
  have hga : g ∣ a := (h1.dvd_iff hgM).1 (hgd.trans hq)
  have hgp : (g : ℤ) ∣ p := (Int.natCast_dvd_natCast.2 hgd).trans hp
  have hgb : (g : ℤ) ∣ b := by
    have h3 : (M : ℤ) ∣ b - p := h2.dvd
    have h4 : (g : ℤ) ∣ b - p := (Int.natCast_dvd_natCast.2 hgM).trans h3
    have : b = (b - p) + p := by ring
    rw [this]; exact dvd_add h4 hgp
  have hgb' : g ∣ b.natAbs := Int.natCast_dvd.1 hgb
  have : g ∣ Nat.gcd (Nat.gcd a b.natAbs) M := Nat.dvd_gcd (Nat.dvd_gcd hga hgb') hgM
  rw [hab] at this
  exact Nat.dvd_one.1 this

/-! ### Möbius inversion in a class -/

/-- The weight `μ(d)` restricted to `d` prime to `M`. -/
noncomputable def wM (M d : ℕ) : ℝ := if Nat.Coprime d M then (μ d : ℝ) else 0

lemma abs_wM_le (M d : ℕ) : |wM M d| ≤ 1 := by
  unfold wM; split_ifs
  · exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  · simp

/-- The constant `∑_{(d, M) = 1} μ(d)/d²`. -/
noncomputable def cM (M : ℕ) : ℝ := ∑' d : ℕ, wM M d / (d : ℝ) ^ 2

/-- The primitive points of a class. -/
noncomputable def primClassSector (α β : ℝ) (n M a : ℕ) (b : ℤ) : Finset (ℕ × ℤ) :=
  (classSector α β n M a b).filter fun x => Nat.gcd x.2.natAbs x.1 = 1

theorem card_primClassSector {α β : ℝ} {n M a : ℕ} {b : ℤ} (hM : 0 < M)
    (hab : Nat.Coprime (Nat.gcd a b.natAbs) M) :
    ((primClassSector α β n M a b).card : ℝ) =
      ∑ d ∈ Icc 1 n, wM M d *
        ((classSector α β (n / d) M (a * invMod M d) (b * invMod M d)).card : ℝ) := by
  have h := card_primitive_eq (classSector α β n M a b) (D := n)
    (fun x hx => by
      have := mem_sector.1 (mem_filter.1 hx).1; exact ⟨this.1, this.2.1⟩)
  have h' : ((primClassSector α β n M a b).card : ℝ) =
      ∑ d ∈ Icc 1 n, (μ d : ℝ) *
        ((classSector α β n M a b).filter (fun x => d ∣ x.1 ∧ (d : ℤ) ∣ x.2)).card := by
    exact_mod_cast h
  rw [h']
  refine sum_congr rfl fun d hd => ?_
  have hd0 : 0 < d := by simp at hd; omega
  unfold wM
  split_ifs with hc
  · rw [card_filter_dvd_classSector hd0 (mul_invMod hM hc)]
  · rw [filter_dvd_classSector_eq_empty hab hc]; simp

/-- **Density in a class**, with the constant `cM M`. -/
theorem tendsto_primClassSector {α β : ℝ} (hαβ : α ≤ β) {M a : ℕ} {b : ℤ} (hM : 0 < M)
    (hab : Nat.Coprime (Nat.gcd a b.natAbs) M) :
    Tendsto (fun n : ℕ => ((primClassSector α β n M a b).card : ℝ) / (n : ℝ) ^ 2) atTop
      (𝓝 ((β - α) / (2 * (M : ℝ) ^ 2) * cM M)) := by
  have hba : 0 ≤ β - α := by linarith
  have := tendsto_dilate_sum (w := wM M) (abs_wM_le M)
    (G := fun d m => ((classSector α β m M (a * invMod M d) (b * invMod M d)).card : ℝ))
    (A := (β - α) / (2 * (M : ℝ) ^ 2)) (B := 1 + 3 * (β - α)) (by positivity) (by positivity)
    (fun d m _ => abs_card_classSector_sub_le hαβ m hM _ _)
  refine this.congr fun n => ?_
  rw [card_primClassSector hM hab]

/-! ### The constant: all primitive classes together give `6/π²` -/

/-- Primitive classes modulo `M`, as pairs of residues in `[0, M)`. -/
def primClasses (M : ℕ) : Finset (ℕ × ℕ) :=
  (range M ×ˢ range M).filter fun c => Nat.Coprime (Nat.gcd c.1 c.2) M

lemma card_primClasses_pos {M : ℕ} (hM : 0 < M) : 0 < (primClasses M).card := by
  refine card_pos.2 ⟨(1 % M, 0), ?_⟩
  simp only [primClasses, mem_filter, mem_product, mem_range, Nat.gcd_zero_right]
  refine ⟨⟨Nat.mod_lt _ hM, hM⟩, ?_⟩
  show Nat.gcd (1 % M) M = 1
  rw [← Nat.gcd_rec M 1, Nat.gcd_one_right]

/-- The residues of a point. -/
def residues (M : ℕ) (x : ℕ × ℤ) : ℕ × ℕ := (x.1 % M, (x.2 % (M : ℤ)).toNat)

lemma residues_mem {M : ℕ} (hM : 0 < M) {x : ℕ × ℤ} (hx : Nat.gcd x.2.natAbs x.1 = 1) :
    residues M x ∈ primClasses M := by
  have hMZ : (0 : ℤ) < M := by exact_mod_cast hM
  have h0 : 0 ≤ x.2 % (M : ℤ) := Int.emod_nonneg _ hMZ.ne'
  have h1 : x.2 % (M : ℤ) < M := Int.emod_lt_of_pos _ hMZ
  simp only [primClasses, residues, mem_filter, mem_product, mem_range]
  refine ⟨⟨Nat.mod_lt _ hM, by omega⟩, ?_⟩
  set g := Nat.gcd (Nat.gcd (x.1 % M) (x.2 % (M : ℤ)).toNat) M
  have hgM : g ∣ M := Nat.gcd_dvd_right _ _
  have hg1 : g ∣ x.1 % M := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hg2 : g ∣ (x.2 % (M : ℤ)).toNat := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have hq : g ∣ x.1 := (Nat.dvd_mod_iff hgM).1 hg1
  have hp : (g : ℤ) ∣ x.2 := by
    have e : ((x.2 % (M : ℤ)).toNat : ℤ) = x.2 % (M : ℤ) := Int.toNat_of_nonneg h0
    have h2 : (g : ℤ) ∣ x.2 % (M : ℤ) := by rw [← e]; exact Int.natCast_dvd_natCast.2 hg2
    have h3 : (g : ℤ) ∣ (M : ℤ) * (x.2 / M) := (Int.natCast_dvd_natCast.2 hgM).mul_right _
    rw [← Int.emod_add_mul_ediv x.2 M]
    exact dvd_add h2 h3
  have : g ∣ Nat.gcd x.2.natAbs x.1 := Nat.dvd_gcd (Int.natCast_dvd.1 hp) hq
  rw [hx] at this
  exact Nat.dvd_one.1 this

lemma fiber_eq {α β : ℝ} {n M : ℕ} (hM : 0 < M) {c : ℕ × ℕ} (hc : c ∈ primClasses M) :
    ((sector α β n).filter (fun x => Nat.gcd x.2.natAbs x.1 = 1)).filter
        (fun x => residues M x = c) =
      primClassSector α β n M c.1 (c.2 : ℤ) := by
  have hMZ : (0 : ℤ) < M := by exact_mod_cast hM
  simp only [primClasses, mem_filter, mem_product, mem_range] at hc
  obtain ⟨⟨hc1, hc2⟩, -⟩ := hc
  ext x
  simp only [primClassSector, classSector, mem_filter, residues, Prod.ext_iff, Nat.ModEq,
    Int.ModEq, Nat.mod_eq_of_lt hc1]
  have h0 : 0 ≤ x.2 % (M : ℤ) := Int.emod_nonneg _ hMZ.ne'
  have e2 : (c.2 : ℤ) % M = c.2 := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hc2)
  rw [e2]
  constructor
  · rintro ⟨⟨hs, hg⟩, h1, h2⟩; exact ⟨⟨hs, h1, by omega⟩, hg⟩
  · rintro ⟨⟨hs, h1, h2⟩, hg⟩; exact ⟨⟨hs, hg⟩, h1, by omega⟩

/-- **Density of primitive vectors of a class modulo `M` in a sector.** -/
theorem tendsto_primClassSector_six {α β : ℝ} (hαβ : α ≤ β) {M a : ℕ} {b : ℤ} (hM : 0 < M)
    (hab : Nat.Coprime (Nat.gcd a b.natAbs) M) :
    Tendsto (fun n : ℕ => ((primClassSector α β n M a b).card : ℝ) / (n : ℝ) ^ 2) atTop
      (𝓝 ((β - α) / 2 * (6 / Real.pi ^ 2) / (primClasses M).card)) := by
  set L := (β - α) / (2 * (M : ℝ) ^ 2) * cM M
  -- every class has limit `L`; summing over classes gives the full density
  have hsum : Tendsto (fun n : ℕ => ∑ c ∈ primClasses M,
      ((primClassSector α β n M c.1 (c.2 : ℤ)).card : ℝ) / (n : ℝ) ^ 2) atTop
      (𝓝 (∑ _c ∈ primClasses M, L)) := by
    refine tendsto_finsetSum _ fun c hc => tendsto_primClassSector hαβ hM ?_
    simp only [primClasses, mem_filter] at hc
    simpa using hc.2
  have hfull := tendsto_primitive_sector_six (α := α) (β := β) hαβ
  have heq : (fun n : ℕ => ∑ c ∈ primClasses M,
      ((primClassSector α β n M c.1 (c.2 : ℤ)).card : ℝ) / (n : ℝ) ^ 2) =
      fun n : ℕ => (((sector α β n).filter fun x => Nat.gcd x.2.natAbs x.1 = 1).card : ℝ) /
        (n : ℝ) ^ 2 := by
    funext n
    rw [card_eq_sum_card_fiberwise (f := residues M) (t := primClasses M)
      (fun x hx => residues_mem hM (mem_filter.1 hx).2)]
    push_cast
    simp only [div_eq_mul_inv, sum_mul]
    refine sum_congr rfl fun c hc => ?_
    rw [fiber_eq hM hc]
  rw [heq] at hsum
  have hL := tendsto_nhds_unique hsum hfull
  rw [sum_const, nsmul_eq_mul] at hL
  have hpos : (0 : ℝ) < (primClasses M).card := by exact_mod_cast card_primClasses_pos hM
  have hLval : L = (β - α) / 2 * (6 / Real.pi ^ 2) / (primClasses M).card := by
    rw [eq_div_iff hpos.ne', ← hL]; ring
  rw [← hLval]
  exact tendsto_primClassSector hαβ hM hab

end ConicFarey
