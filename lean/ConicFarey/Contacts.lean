/-
Step 1 of Lemma 3.1, combinatorial form.

Contacts of `θ` are reduced fractions `P/Q`, `1 ≤ Q ≤ Qmax`, `P/Q ≠ θ`, with
`|θ - P/Q| ≤ c * w Q P / Q^2` (in the paper `c = a / L`). We define the finite set of
contacts, `Z = #contacts`, and prove that when `c * w̄ < 1/4` the map
`(Q, P) ↦ Nat.log 2 Q` (dyadic block) is injective on contacts, so that
`Z.choose k` is the number of `k`-sets of dyadic blocks each containing a contact.
-/
import ConicFarey.Separation
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Finset.Powerset

open Finset

namespace ConicFarey

/-- The contact predicate. -/
def IsContact (θ c : ℝ) (w : ℕ → ℤ → ℝ) (x : ℕ × ℤ) : Prop :=
  0 < x.1 ∧ Nat.Coprime x.2.natAbs x.1 ∧ (x.2 : ℝ) / x.1 ≠ θ ∧
    |θ - (x.2 : ℝ) / x.1| ≤ c * w x.1 x.2 / (x.1 : ℝ) ^ 2

noncomputable instance (θ c : ℝ) (w : ℕ → ℤ → ℝ) : DecidablePred (IsContact θ c w) :=
  Classical.decPred _

/-- A box containing every contact with `Q ≤ Qmax` when `c * w ≤ 1`. -/
noncomputable def contactBox (θ : ℝ) (Qmax : ℕ) : Finset (ℕ × ℤ) :=
  Icc 1 Qmax ×ˢ Icc (-(⌈|θ|⌉ + 1) * Qmax) ((⌈|θ|⌉ + 1) * Qmax)

/-- The contacts of `θ` with denominator at most `Qmax`. -/
noncomputable def contacts (θ c : ℝ) (w : ℕ → ℤ → ℝ) (Qmax : ℕ) : Finset (ℕ × ℤ) :=
  (contactBox θ Qmax).filter (IsContact θ c w)

/-- The number of contacts. -/
noncomputable def Z (θ c : ℝ) (w : ℕ → ℤ → ℝ) (Qmax : ℕ) : ℕ := (contacts θ c w Qmax).card

/-- The box is large enough: when `c * w ≤ 1`, every contact with `Q ≤ Qmax` is counted. -/
theorem mem_contacts_iff {θ c : ℝ} {w : ℕ → ℤ → ℝ} (h1 : ∀ Q P, c * w Q P ≤ 1) {Qmax : ℕ}
    {x : ℕ × ℤ} : x ∈ contacts θ c w Qmax ↔ IsContact θ c w x ∧ x.1 ≤ Qmax := by
  simp only [contacts, contactBox, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨⟨-, hQ⟩, -⟩, hx⟩; exact ⟨hx, hQ⟩
  · rintro ⟨hx, hQ⟩
    refine ⟨⟨⟨hx.1, hQ⟩, ?_⟩, hx⟩
    obtain ⟨hpos, -, -, hd⟩ := hx
    have hQr : (1 : ℝ) ≤ x.1 := by exact_mod_cast hpos
    have hQm : (x.1 : ℝ) ≤ Qmax := by exact_mod_cast hQ
    -- |θ - P/Q| ≤ 1/Q^2 ≤ 1
    have hd1 : |θ - (x.2 : ℝ) / x.1| ≤ 1 := by
      refine hd.trans ?_
      rw [div_le_one (by positivity)]
      nlinarith [h1 x.1 x.2]
    have hP : |(x.2 : ℝ)| ≤ (|θ| + 1) * x.1 := by
      have : |(x.2 : ℝ) / x.1| ≤ |θ| + 1 := by
        have := abs_sub_abs_le_abs_sub ((x.2 : ℝ) / x.1) θ
        rw [abs_sub_comm] at hd1; linarith
      rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < x.1), div_le_iff₀ (by positivity)] at this
      exact this
    have hceil : |θ| + 1 ≤ ((⌈|θ|⌉ + 1 : ℤ) : ℝ) := by push_cast; linarith [Int.le_ceil |θ|]
    have hB : |(x.2 : ℝ)| ≤ ((⌈|θ|⌉ + 1 : ℤ) : ℝ) * Qmax :=
      hP.trans (mul_le_mul hceil hQm (by positivity) (by positivity))
    have hB' : |x.2| ≤ (⌈|θ|⌉ + 1) * (Qmax : ℤ) := by
      have : ((|x.2| : ℤ) : ℝ) ≤ (((⌈|θ|⌉ + 1) * (Qmax : ℤ) : ℤ) : ℝ) := by push_cast at hB ⊢; exact hB
      exact_mod_cast this
    constructor <;> (have := abs_le.mp hB'; linarith [this.1, this.2])

/-- Distinct reduced fractions with positive denominators are distinct reals. -/
lemma ne_of_reduced {x y : ℕ × ℤ} (hx : 0 < x.1) (hy : 0 < y.1)
    (hcx : Nat.Coprime x.2.natAbs x.1) (hcy : Nat.Coprime y.2.natAbs y.1) (hxy : x ≠ y) :
    (x.2 : ℝ) / x.1 ≠ (y.2 : ℝ) / y.1 := by
  intro h
  have hq : ((x.2 : ℚ) / (x.1 : ℤ)) = ((y.2 : ℚ) / (y.1 : ℤ)) := by
    have : ((x.2 : ℚ) / (x.1 : ℚ) : ℝ) = ((y.2 : ℚ) / (y.1 : ℚ) : ℚ) := by
      push_cast; exact h
    push_cast
    exact_mod_cast this
  obtain ⟨h1, h2⟩ := Rat.div_int_inj (by exact_mod_cast hx) (by exact_mod_cast hy)
    (by simpa using hcx) (by simpa using hcy) hq
  apply hxy
  ext
  · exact_mod_cast h2
  · exact h1

/-- **Step 1 (blocks).** If `c * w ≤ cbar < 1/4` on all pairs, the dyadic block
`Nat.log 2 Q` is injective on contacts. -/
theorem block_injOn {θ c cbar : ℝ} {w : ℕ → ℤ → ℝ}
    (hbar : ∀ Q P, c * w Q P ≤ cbar) (hcbar : cbar < 1 / 4) (Qmax : ℕ) :
    Set.InjOn (fun x : ℕ × ℤ => Nat.log 2 x.1) (contacts θ c w Qmax) := by
  intro x hx y hy hlog
  by_contra hne
  simp only [Finset.mem_coe, contacts, Finset.mem_filter] at hx hy
  obtain ⟨-, hx0, hxc, -, hxd⟩ := hx
  obtain ⟨-, hy0, hyc, -, hyd⟩ := hy
  have hx2 : |θ - (x.2 : ℝ) / x.1| ≤ cbar / (x.1 : ℝ) ^ 2 :=
    hxd.trans (div_le_div_of_nonneg_right (hbar _ _) (by positivity))
  have hy2 : |θ - (y.2 : ℝ) / y.1| ≤ cbar / (y.1 : ℝ) ^ 2 :=
    hyd.trans (div_le_div_of_nonneg_right (hbar _ _) (by positivity))
  exact contact_blocks_ne hcbar hx0 hy0 (ne_of_reduced hx0 hy0 hxc hyc hne) hx2 hy2 hlog

/-- **Step 1 (counting form).** Under the same hypotheses, `Z.choose k` equals the
number of `k`-sets of dyadic blocks each of which contains a contact. -/
theorem choose_Z_eq_card_blocks {θ c cbar : ℝ} {w : ℕ → ℤ → ℝ}
    (hbar : ∀ Q P, c * w Q P ≤ cbar) (hcbar : cbar < 1 / 4)
    (Qmax k : ℕ) :
    (Z θ c w Qmax).choose k =
      (((contacts θ c w Qmax).image (fun x => Nat.log 2 x.1)).powersetCard k).card := by
  rw [card_powersetCard, card_image_of_injOn (block_injOn hbar hcbar Qmax)]
  rfl

end ConicFarey
