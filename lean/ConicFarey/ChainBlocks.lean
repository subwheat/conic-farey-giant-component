import ConicFarey.Lemma31
import ConicFarey.ConcreteWindows
import ConicFarey.SpreadCount

/-!
# Brick 4d-iii-c: chains of contacts along the blocks of a spread set

For a set `B` of `k` blocks, `blk B hB i` is its `i`-th block in increasing order, and the
candidate windows are `candOf B hB u v (i + 1) = candBlock (2^(blk i)) u v`.  The event is
`B ⊆ img t`, where `img t` is the set of blocks where `θ_t` has a contact.

* `chain_of_contacts`: if the event is "a contact in each block", and the radii drop by `η` from
  one level to the next, the chains (`hchain`) and their converse (`hE`) of `SandwichData` hold.
* `subset_filter_iff_blk`: `B ⊆ {b < N : p b}` iff `p` holds at every block of `B`.
* `decay_of_spread`: for a spread set (gaps `≥ g`), the true radii `a w(class)/q²` drop by `η`
  from a block to the next as soon as `4 (w₁/w₀)/4^g ≤ η`, and below the root as soon as
  `a w₁/4^g ≤ η rad(root)`.
* `uniq_of_blocks`: one contact per block (`huniq`) when `a w₁ < 1/4` (`cand_unique`).
* `chain_data`: the four conditions `hchain`, `hdec`, `huniq`, `hE` of `SandwichData` for the
  true windows of a spread set.
-/

open Finset

namespace ConicFarey

variable {α β : Type*}

/-- **Chains of contacts.** -/
theorem chain_of_contacts (S : Finset β) (E : β → Prop) (cand : ℕ → Finset α) (s rad : α → ℝ)
    (θ : β → ℝ) (r : α) (k : ℕ) (η : ℝ)
    (hroot : ∀ t ∈ S, |θ t - s r| ≤ rad r)
    (hEiff : ∀ t ∈ S, E t ↔ ∀ i < k, ∃ y ∈ cand (i + 1), |θ t - s y| ≤ rad y)
    (hdecay : ∀ i < k, ∀ x ∈ reach cand r i, ∀ y ∈ cand (i + 1), rad y ≤ η * rad x) :
    (∀ t ∈ S, E t → ∃ f : ℕ → α, f 0 = r ∧ (∀ i ≤ k, |θ t - s (f i)| ≤ rad (f i)) ∧
      (∀ i < k, f (i + 1) ∈ cand (i + 1)) ∧ (∀ i < k, rad (f (i + 1)) ≤ η * rad (f i))) ∧
    (∀ t ∈ S, ∀ f : ℕ → α, f 0 = r → (∀ i ≤ k, |θ t - s (f i)| ≤ rad (f i)) →
      (∀ i < k, f (i + 1) ∈ cand (i + 1)) → E t) := by
  constructor
  · intro t ht hE
    have h := (hEiff t ht).1 hE
    have h' : ∀ i, ∃ y, i < k → y ∈ cand (i + 1) ∧ |θ t - s y| ≤ rad y := by
      intro i
      by_cases hi : i < k
      · obtain ⟨y, hy, hc⟩ := h i hi
        exact ⟨y, fun _ => ⟨hy, hc⟩⟩
      · exact ⟨r, fun h => absurd h hi⟩
    choose g hg using h'
    refine ⟨fun i => if i = 0 then r else g (i - 1), by simp, ?_, ?_, ?_⟩
    · intro i hi
      by_cases h0 : i = 0
      · simp only [h0, ite_true]; exact hroot t ht
      · simp only [h0, ite_false]; exact (hg (i - 1) (by omega)).2
    · intro i hi
      simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      exact (hg i hi).1
    · intro i hi
      simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      apply hdecay i hi _ _ _ (hg i hi).1
      by_cases h0 : i = 0
      · simp [h0, reach]
      · simp only [h0, ite_false, reach, Finset.mem_coe]
        have := (hg (i - 1) (by omega)).1
        rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h0)] at this
  · intro t ht f _ hfc hfm
    exact (hEiff t ht).2 (fun i hi => ⟨f (i + 1), hfm i hi, hfc (i + 1) (by omega)⟩)

/-- The `i`-th block of `B`, in increasing order. -/
noncomputable def blk (B : Finset ℕ) {k : ℕ} (hB : B.card = k) (i : ℕ) : ℕ :=
  if h : i < k then B.orderEmbOfFin hB ⟨i, h⟩ else 0

lemma blk_mem {B : Finset ℕ} {k : ℕ} (hB : B.card = k) {i : ℕ} (hi : i < k) :
    blk B hB i ∈ B := by
  simp only [blk, hi, ↓reduceDIte]; exact B.orderEmbOfFin_mem hB _

lemma exists_blk {B : Finset ℕ} {k : ℕ} (hB : B.card = k) {b : ℕ} (hb : b ∈ B) :
    ∃ i < k, blk B hB i = b := by
  have : b ∈ Set.range (B.orderEmbOfFin hB) := by rw [Finset.range_orderEmbOfFin]; exact hb
  obtain ⟨⟨i, hi⟩, h⟩ := this
  exact ⟨i, hi, by simp only [blk, hi, ↓reduceDIte]; exact h⟩

lemma blk_lt {B : Finset ℕ} {k : ℕ} (hB : B.card = k) {i j : ℕ} (hij : i < j) (hj : j < k) :
    blk B hB i < blk B hB j := by
  simp only [blk, hij.trans hj, hj, ↓reduceDIte]
  exact (B.orderEmbOfFin hB).strictMono (Fin.mk_lt_mk.2 hij)

lemma blk_spread {N g : ℕ} {B : Finset ℕ} {k : ℕ} (hB : B.card = k) (hsp : IsSpread N g B)
    {i : ℕ} (hi : i + 1 < k) : blk B hB i + g ≤ blk B hB (i + 1) :=
  hsp.2 _ (blk_mem hB (by omega)) _ (blk_mem hB hi) (blk_lt hB (by omega) hi)

lemma blk_ge {N g : ℕ} {B : Finset ℕ} {k : ℕ} (hB : B.card = k) (hsp : IsSpread N g B)
    {i : ℕ} (hi : i < k) : g ≤ blk B hB i :=
  (hsp.1 _ (blk_mem hB hi)).1

/-- `B ⊆ {b < N : p b}` iff `p` holds at every block of `B`. -/
lemma subset_filter_iff_blk {N : ℕ} {B : Finset ℕ} {k : ℕ} (hB : B.card = k)
    (hBN : B ⊆ range N) (p : ℕ → Prop) [DecidablePred p] :
    B ⊆ (range N).filter p ↔ ∀ i < k, p (blk B hB i) := by
  constructor
  · intro h i hi
    exact (mem_filter.1 (h (blk_mem hB hi))).2
  · intro h b hb
    obtain ⟨i, hi, rfl⟩ := exists_blk hB hb
    exact mem_filter.2 ⟨hBN (blk_mem hB hi), h i hi⟩

/-- The candidate windows of the blocks of `B`: level `i + 1 ≤ k` is the block `blk i`, the
other levels are empty. -/
noncomputable def candOf (B : Finset ℕ) {k : ℕ} (hB : B.card = k) (u v : ℝ) (i : ℕ) :
    Finset (ℤ × ℤ) :=
  if i = 0 ∨ k < i then ∅ else candBlock ((2 : ℤ) ^ blk B hB (i - 1)) u v

lemma candOf_succ (B : Finset ℕ) {k : ℕ} (hB : B.card = k) (u v : ℝ) {i : ℕ} (hi : i < k) :
    candOf B hB u v (i + 1) = candBlock ((2 : ℤ) ^ blk B hB i) u v := by
  simp only [candOf, show ¬(i + 1 = 0 ∨ k < i + 1) by omega, ↓reduceIte, Nat.add_sub_cancel]

lemma candOf_succ_of_le (B : Finset ℕ) {k : ℕ} (hB : B.card = k) (u v : ℝ) {i : ℕ}
    (hi : k ≤ i) : candOf B hB u v (i + 1) = ∅ := by
  simp only [candOf, show i + 1 = 0 ∨ k < i + 1 by omega, ↓reduceIte]

/-- **The radii drop by `η` along the blocks of a spread set.** -/
theorem decay_of_spread {N g : ℕ} {B : Finset ℕ} {k : ℕ} (hB : B.card = k)
    (hsp : IsSpread N g B) {u v : ℝ} (rad : ℤ × ℤ → ℝ) (r : ℤ × ℤ) (wt : ℤ × ℤ → ℝ)
    {a w₀ w₁ η : ℝ} (ha : 0 ≤ a) (hw₀ : 0 < w₀) (hwt : ∀ y, w₀ ≤ wt y ∧ wt y ≤ w₁)
    (hrad : ∀ i, ∀ y ∈ candOf B hB u v (i + 1), rad y = a * wt y / (y.1 : ℝ) ^ 2)
    (hη : 4 * (w₁ / w₀) / ((2 : ℝ) ^ g) ^ 2 ≤ η)
    (hroot : a * w₁ / ((2 : ℝ) ^ g) ^ 2 ≤ η * rad r) :
    ∀ i < k, ∀ x ∈ reach (candOf B hB u v) r i, ∀ y ∈ candOf B hB u v (i + 1),
      rad y ≤ η * rad x := by
  intro i hi x hx y hy
  rw [hrad i y hy]
  rw [candOf_succ B hB u v hi] at hy
  obtain ⟨hwy0, hwy1⟩ := hwt y
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · subst h0
    have hxr : x = r := by simpa [reach] using hx
    subst hxr
    have hH : (0 : ℤ) < 2 ^ blk B hB 0 := by positivity
    obtain ⟨⟨⟨hy1, -⟩, -, -⟩, -⟩ := (mem_candBlock hH).1 hy
    have hy1' : (2 : ℝ) ^ blk B hB 0 ≤ (y.1 : ℝ) := by exact_mod_cast hy1
    have hg : (2 : ℝ) ^ g ≤ 2 ^ blk B hB 0 :=
      pow_le_pow_right₀ (by norm_num) (blk_ge hB hsp hi)
    have hsq : ((2 : ℝ) ^ g) ^ 2 ≤ (y.1 : ℝ) ^ 2 := by
      have : (2 : ℝ) ^ g ≤ y.1 := hg.trans hy1'
      gcongr
    refine le_trans ?_ hroot
    exact div_le_div₀ (by nlinarith) (mul_le_mul_of_nonneg_left hwy1 ha) (by positivity) hsq
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hx' : x ∈ candOf B hB u v (j + 1) := by simpa [reach] using hx
    rw [hrad j x hx']
    rw [candOf_succ B hB u v (by omega)] at hx'
    exact cand_rad_dec (blk_spread hB hsp hi) hx' hy ha hw₀ (hwt x).1 (by linarith) hwy1 hη

/-- **One contact per block.** -/
theorem uniq_of_blocks {B : Finset ℕ} {k : ℕ} (hB : B.card = k) {u v : ℝ} (s rad : ℤ × ℤ → ℝ)
    (θ : β → ℝ) (S : Finset β) (wt : ℤ × ℤ → ℝ) {a w₁ : ℝ} (ha : 0 ≤ a)
    (hwt : ∀ y, wt y ≤ w₁) (hc : a * w₁ < 1 / 4)
    (hs : ∀ i, ∀ y ∈ candOf B hB u v (i + 1), s y = (y.2 : ℝ) / y.1)
    (hrad : ∀ i, ∀ y ∈ candOf B hB u v (i + 1), rad y = a * wt y / (y.1 : ℝ) ^ 2) :
    ∀ t ∈ S, ∀ j y y', y ∈ candOf B hB u v (j + 1) → y' ∈ candOf B hB u v (j + 1) →
      |θ t - s y| ≤ rad y → |θ t - s y'| ≤ rad y' → y = y' := by
  intro t _ j y y' hy hy' h1 h2
  rw [hs j y hy, hrad j y hy] at h1
  rw [hs j y' hy', hrad j y' hy'] at h2
  by_cases hj : j < k
  swap
  · rw [candOf_succ_of_le B hB u v (by omega)] at hy
    simp at hy
  rw [candOf_succ B hB u v hj] at hy hy'
  have hb : ∀ z : ℤ × ℤ, a * wt z / (z.1 : ℝ) ^ 2 ≤ a * w₁ / (z.1 : ℝ) ^ 2 := fun z =>
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hwt z) ha) (sq_nonneg _)
  exact cand_unique hc hy hy' (h1.trans (hb y)) (h2.trans (hb y'))

/-- **The chain conditions of `SandwichData` for the true windows of a spread set**: with
`img t` the blocks `b < N` where `θ_t` has a contact, the event `B ⊆ img t` gives `hchain`,
`hdec`, `huniq` and `hE`. -/
theorem chain_data {N g : ℕ} {B : Finset ℕ} {k : ℕ} (hB : B.card = k) (hBN : B ⊆ range N)
    (hsp : IsSpread N g B) {u v : ℝ} (S : Finset β) (θ : β → ℝ) (s rad : ℤ × ℤ → ℝ)
    (r : ℤ × ℤ) (wt : ℤ × ℤ → ℝ) {a w₀ w₁ η : ℝ} (ha : 0 ≤ a) (hw₀ : 0 < w₀)
    (hwt : ∀ y, w₀ ≤ wt y ∧ wt y ≤ w₁) (hc : a * w₁ < 1 / 4)
    (hs : ∀ i, ∀ y ∈ candOf B hB u v (i + 1), s y = (y.2 : ℝ) / y.1)
    (hrad : ∀ i, ∀ y ∈ candOf B hB u v (i + 1), rad y = a * wt y / (y.1 : ℝ) ^ 2)
    (hη : 4 * (w₁ / w₀) / ((2 : ℝ) ^ g) ^ 2 ≤ η)
    (hrootη : a * w₁ / ((2 : ℝ) ^ g) ^ 2 ≤ η * rad r)
    (hroot : ∀ t ∈ S, |θ t - s r| ≤ rad r) :
    let cand := candOf B hB u v
    let img : β → Finset ℕ := fun t => (range N).filter (fun b =>
      ∃ y ∈ candBlock ((2 : ℤ) ^ b) u v, |θ t - s y| ≤ rad y)
    let E : β → Prop := fun t => B ⊆ img t
    (∀ t ∈ S, E t → ∃ f : ℕ → ℤ × ℤ, f 0 = r ∧ (∀ i ≤ k, |θ t - s (f i)| ≤ rad (f i)) ∧
      (∀ i < k, f (i + 1) ∈ cand (i + 1)) ∧ (∀ i < k, rad (f (i + 1)) ≤ η * rad (f i))) ∧
    (∀ j x y, x ∈ reach cand r j → y ∈ cand (j + 1) → |s y - s x| ≤ (1 - η) * rad x →
      rad y ≤ η * rad x) ∧
    (∀ t ∈ S, ∀ j y y', y ∈ cand (j + 1) → y' ∈ cand (j + 1) → |θ t - s y| ≤ rad y →
      |θ t - s y'| ≤ rad y' → y = y') ∧
    (∀ t ∈ S, ∀ f : ℕ → ℤ × ℤ, f 0 = r → (∀ i ≤ k, |θ t - s (f i)| ≤ rad (f i)) →
      (∀ i < k, f (i + 1) ∈ cand (i + 1)) → E t) := by
  intro cand img E
  have hdecay := decay_of_spread hB hsp rad r wt ha hw₀ hwt hrad hη hrootη
  have hEiff : ∀ t ∈ S, E t ↔ ∀ i < k, ∃ y ∈ cand (i + 1), |θ t - s y| ≤ rad y := by
    intro t _
    show B ⊆ img t ↔ _
    rw [subset_filter_iff_blk hB hBN]
    refine forall_congr' fun i => imp_congr_right fun hi => ?_
    simp only [cand, candOf_succ B hB u v hi]
  obtain ⟨hch, hE⟩ := chain_of_contacts S E cand s rad θ r k η hroot hEiff hdecay
  refine ⟨hch, ?_, uniq_of_blocks hB s rad θ S wt ha (fun y => (hwt y).2) hc hs hrad, hE⟩
  intro j x y hx hy _
  by_cases hj : j < k
  · exact hdecay j hj x hx y hy
  · simp only [cand, candOf_succ_of_le B hB u v (not_lt.1 hj)] at hy
    simp at hy

end ConicFarey
