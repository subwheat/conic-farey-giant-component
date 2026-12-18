import ConicFarey.Contacts
import ConicFarey.Lemma31True

/-!
# Brick P1: all the contacts of the true `θ` (Step 1 of the paper, exact form)

`contactSet θ c w` is the set of ALL the contacts of `θ` in the sense of the paper: primitive
`(Q, P)` with `Q ≥ 1`, `P/Q ≠ θ` and `|θ - P/Q| ≤ c w(Q, P)/Q²`, with no bound on `Q` and no box
for `P/Q`.  The paper's `Z` is its cardinal (`Set.ncard`), with `c = a/L` and
`w(Q, P) = w(class of (Q, P) mod M)` (`wPair`).

* `contactSet_eq_contacts`: for `θ = p/q`, every contact has `Q ≤ c w̄ q` (Step 1), so the set is
  the finite set `contacts θ c w Qmax` as soon as `c w̄ q ≤ Qmax`.
* `card_blocks_eq_ncard`: for a target `t = (q, p)` of `sample` (`n₁ < q`, `p/q ∈ [α, β)`) with
  `c w̄ < 1/4`, `c w̄ ≤ β - α` and `c w̄ n₂ < 2^N ≤ n₁ + 1`, the number of occupied blocks `b < N`
  (in the sense of `blocksOf`: candidates of `candBlock` in the box `[α - (β - α), β + (β - α)]`)
  equals the number of all contacts of `p/q`.  Only `0 ≤ w ≤ w̄` is used here.
* `ncard_contactSet_mono`: `Z` is non-decreasing in `c` (the remark after Lemma 3.1).
-/

open Finset

namespace ConicFarey

/-- The weight of the pair `(Q, P)`: the weight of its class mod `M`. -/
def wPair (M : ℕ) (w : ℕ × ℕ → ℝ) (Q : ℕ) (P : ℤ) : ℝ := w (resN M ((Q : ℤ), P))

/-- All the contacts of `θ` (the paper's definition). -/
def contactSet (θ c : ℝ) (w : ℕ → ℤ → ℝ) : Set (ℕ × ℤ) := {x | IsContact θ c w x}

/-- **Step 1**: the contacts of `θ = p/q` have `Q ≤ c w̄ q`, so they form a finite set. -/
theorem contactSet_eq_contacts {θ c w₁ : ℝ} {w : ℕ → ℤ → ℝ} (hc : 0 ≤ c)
    (hw : ∀ Q P, 0 ≤ w Q P ∧ w Q P ≤ w₁) (hcw : c * w₁ ≤ 1) {q : ℕ} {p : ℤ} (hq : 0 < q)
    (hθ : θ = (p : ℝ) / q) {Qmax : ℕ} (hQ : c * w₁ * q ≤ Qmax) :
    contactSet θ c w = ↑(contacts θ c w Qmax) := by
  have h1 : ∀ Q P, c * w Q P ≤ 1 := fun Q P => (mul_le_mul_of_nonneg_left (hw Q P).2 hc).trans hcw
  ext x
  simp only [contactSet, Set.mem_ofPred_eq, mem_coe, mem_contacts_iff h1]
  constructor
  · intro hx
    refine ⟨hx, ?_⟩
    obtain ⟨hpos, -, hne, hd⟩ := hx
    have hd' : |(p : ℝ) / q - (x.2 : ℝ) / x.1| ≤ c * w₁ / (x.1 : ℝ) ^ 2 := by
      rw [← hθ]
      exact hd.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hw _ _).2 hc)
        (by positivity))
    have h := contact_height hq hpos (by rw [← hθ]; exact Ne.symm hne) hd'
    exact_mod_cast h.trans hQ
  · exact fun h => h.1

/-- **All the contacts = the occupied blocks** of `blocksOf`, for a target of `sample`. -/
theorem card_blocks_eq_ncard {α β : ℝ} {M a₀ : ℕ} {b₀ : ℤ} {n₁ n₂ : ℕ} {t : ℕ × ℤ}
    (ht : t ∈ sample α β M a₀ b₀ n₁ n₂) (w : ℕ × ℕ → ℝ) {a w₁ : ℝ} (ha : 0 ≤ a)
    (hw : ∀ κ, 0 ≤ w κ ∧ w κ ≤ w₁) (h14 : a * w₁ < 1 / 4) (hbox : a * w₁ ≤ β - α) {N : ℕ}
    (hN1 : 2 ^ N ≤ n₁ + 1) (hN2 : a * w₁ * n₂ < 2 ^ N) :
    ((range N).filter (fun b : ℕ => ∃ y ∈ candBlock ((2 : ℤ) ^ b) (α - (β - α)) (β + (β - α)),
      |(t.2 : ℝ) / t.1 - sTrue ((α + β) / 2) y| ≤ radTrue M w a ((β - α) / 2) y)).card =
    (contactSet ((t.2 : ℝ) / t.1) a (wPair M w)).ncard := by
  obtain ⟨⟨hn₁q, hqn₂, -, -⟩, -, hgt⟩ := mem_sample.1 ht
  obtain ⟨hq0, hα, hβ⟩ := sample_slope ht
  have hq : 0 < t.1 := by omega
  set θ : ℝ := (t.2 : ℝ) / t.1 with hθ
  have hwP : ∀ Q P, 0 ≤ wPair M w Q P ∧ wPair M w Q P ≤ w₁ := fun Q P => hw _
  have hw₁ : 0 ≤ w₁ := (hw (0, 0)).1.trans (hw (0, 0)).2
  have haw0 : 0 ≤ a * w₁ := mul_nonneg ha hw₁
  have h1 : ∀ Q P, a * wPair M w Q P ≤ 1 := fun Q P =>
    (mul_le_mul_of_nonneg_left (hwP Q P).2 ha).trans (by linarith)
  have hbar : ∀ Q P, a * wPair M w Q P ≤ a * w₁ := fun Q P =>
    mul_le_mul_of_nonneg_left (hwP Q P).2 ha
  -- the height of a contact
  have hqle : a * w₁ * (t.1 : ℝ) ≤ a * w₁ * n₂ :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hqn₂) haw0
  have hheight : ∀ x, IsContact θ a (wPair M w) x → x.1 < 2 ^ N := by
    intro x hx
    obtain ⟨hpos, -, hne, hd⟩ := hx
    have hd' : |(t.2 : ℝ) / t.1 - (x.2 : ℝ) / x.1| ≤ a * w₁ / (x.1 : ℝ) ^ 2 :=
      hd.trans (div_le_div_of_nonneg_right (hbar _ _) (by positivity))
    have h := contact_height hq hpos (Ne.symm hne) hd'
    have : (x.1 : ℝ) < 2 ^ N := h.trans_lt (hqle.trans_lt hN2)
    exact_mod_cast this
  have hset : contactSet θ a (wPair M w) = ↑(contacts θ a (wPair M w) (2 ^ N)) := by
    ext x
    simp only [contactSet, Set.mem_ofPred_eq, mem_coe, mem_contacts_iff h1]
    exact ⟨fun h => ⟨h, (hheight x h).le⟩, fun h => h.1⟩
  rw [hset, Set.ncard_coe_finset,
    ← card_image_of_injOn (block_injOn (cbar := a * w₁) hbar h14 (2 ^ N))]
  congr 1
  ext b
  simp only [mem_filter, mem_range, mem_image]
  constructor
  · -- an occupied block carries a contact
    rintro ⟨hb, y, hy, hd⟩
    have hH : (0 : ℤ) < 2 ^ b := by positivity
    have hy0 : 0 < y.1 := candBlock_pos hH hy
    obtain ⟨⟨⟨hy1, hy2⟩, -, -⟩, hyg⟩ := (mem_candBlock hH).1 hy
    rw [sTrue_of_pos hy0, radTrue_of_pos hy0] at hd
    set Q : ℕ := y.1.toNat with hQdef
    have hQy : (Q : ℤ) = y.1 := Int.toNat_of_nonneg hy0.le
    have hQr : ((y.1 : ℤ) : ℝ) = (Q : ℝ) := by rw [← hQy, Int.cast_natCast]
    have hQ1 : 2 ^ b ≤ Q := by
      have : ((2 ^ b : ℕ) : ℤ) ≤ (Q : ℤ) := by push_cast; omega
      exact_mod_cast this
    have hQ2 : Q < 2 ^ (b + 1) := by
      have : (Q : ℤ) < ((2 ^ (b + 1) : ℕ) : ℤ) := by push_cast; rw [pow_succ]; omega
      exact_mod_cast this
    have hbN : 2 ^ (b + 1) ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hb
    have hQpos : 0 < Q := by omega
    have hcop : Nat.Coprime y.2.natAbs Q := by
      have hn : y.1.natAbs = Q := by omega
      have := hyg
      rw [Int.gcd_eq_natAbs, hn] at this
      exact Nat.Coprime.symm this
    refine ⟨(Q, y.2), ?_, ?_⟩
    · rw [mem_contacts_iff h1]
      refine ⟨⟨hQpos, hcop, ?_, ?_⟩, by omega⟩
      · exact ne_of_reduced (x := (Q, y.2)) (y := t) hQpos hq hcop hgt
          (fun h => by have := congrArg Prod.fst h; simp at this; omega)
      · simp only
        rw [hQr] at hd
        have e : wPair M w Q y.2 = w (resN M y) := by
          simp only [wPair, hQy]
        rw [e]
        exact hd
    · exact Nat.log_eq_of_pow_le_of_lt_pow hQ1 hQ2
  · -- a contact occupies its block
    rintro ⟨x, hx, rfl⟩
    rw [mem_contacts_iff h1] at hx
    obtain ⟨hcx, -⟩ := hx
    have hxN := hheight x hcx
    obtain ⟨hpos, hcop, -, hd⟩ := hcx
    refine ⟨Nat.log_lt_of_lt_pow (by omega) hxN, ((x.1 : ℤ), x.2), ?_, ?_⟩
    · have hH : (0 : ℤ) < 2 ^ Nat.log 2 x.1 := by positivity
      rw [mem_candBlock hH]
      have hl1 := Nat.pow_log_le_self 2 (show x.1 ≠ 0 by omega)
      have hl2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) x.1
      rw [Nat.pow_succ] at hl2
      have hQ1 : (1 : ℝ) ≤ x.1 := by exact_mod_cast hpos
      have hd1 : |θ - (x.2 : ℝ) / x.1| ≤ β - α := by
        refine hd.trans ((div_le_div_of_nonneg_right (hbar _ _) (by positivity)).trans ?_)
        refine (div_le_self haw0 (one_le_pow₀ hQ1)).trans hbox
      have hab := abs_le.1 hd1
      simp only [Int.cast_natCast]
      refine ⟨⟨⟨by exact_mod_cast hl1, by exact_mod_cast (by omega : x.1 < 2 * 2 ^ Nat.log 2 x.1)⟩,
        by linarith [hab.2], by linarith [hab.1]⟩, ?_⟩
      rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]
      exact Nat.Coprime.symm hcop
    · have hy0 : (0 : ℤ) < (x.1 : ℤ) := by exact_mod_cast hpos
      rw [sTrue_of_pos (y := ((x.1 : ℤ), x.2)) hy0, radTrue_of_pos (y := ((x.1 : ℤ), x.2)) hy0]
      simp only [Int.cast_natCast]
      exact hd

/-- A contact for `c` is a contact for every `c' ≥ c`. -/
lemma isContact_mono {θ c c' : ℝ} {w : ℕ → ℤ → ℝ} (hw : ∀ Q P, 0 ≤ w Q P) (hcc : c ≤ c')
    {x : ℕ × ℤ} (hx : IsContact θ c w x) : IsContact θ c' w x := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  refine ⟨h1, h2, h3, h4.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcc (hw _ _)) (by positivity))⟩

/-- **`Z` is non-decreasing in `a`** (the remark after Lemma 3.1). -/
theorem ncard_contactSet_mono {c c' w₁ : ℝ} {w : ℕ → ℤ → ℝ} (hc : 0 ≤ c) (hcc : c ≤ c')
    (hw : ∀ Q P, 0 ≤ w Q P ∧ w Q P ≤ w₁) (hcw : c' * w₁ ≤ 1) {q : ℕ} {p : ℤ} (hq : 0 < q) :
    (contactSet ((p : ℝ) / q) c w).ncard ≤ (contactSet ((p : ℝ) / q) c' w).ncard := by
  have hfin : (contactSet ((p : ℝ) / q) c' w).Finite := by
    rw [contactSet_eq_contacts (hc.trans hcc) hw hcw hq rfl (Nat.le_ceil _)]
    exact Finset.finite_toSet _
  exact Set.ncard_le_ncard (fun x hx => isContact_mono (fun Q P => (hw Q P).1) hcc hx) hfin

end ConicFarey
