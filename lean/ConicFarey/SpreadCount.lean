/-
Glue, part 2b (i): the number of spread `k`-sets of blocks.

Blocks are indices `0 ≤ j < N` (`H = 2^j`). A `k`-set `B` is spread if every element is at distance
`≥ g` from both ends and any two elements are at distance `≥ g` (the paper's `L^4` gaps, `g ≍ log L`).

* `card_nonspread_le`: at most `3 g N^{k-1}` `k`-sets are not spread (an element in one of the two end
  zones, or two elements closer than `g`).
* `spread_count_tendsto`: if `N/L → λ`, `g/L → 0`, `L → ∞`, then `#spread · (c/L)^k → (λc)^k/k!`.
  With `λ = 1/(2 log 2)` and `c = 2aW log 2` this is `hcount` of `moment_tendsto_of_blocks`.
-/
import ConicFarey.Exchange
import Mathlib.Data.Nat.Choose.Bounds

open Finset Filter Topology

namespace ConicFarey

/-- Spread `k`-sets of blocks. -/
def IsSpread (N g : ℕ) (B : Finset ℕ) : Prop :=
  (∀ a ∈ B, g ≤ a ∧ a + g ≤ N) ∧ ∀ a ∈ B, ∀ b ∈ B, a < b → a + g ≤ b

instance (N g : ℕ) : DecidablePred (IsSpread N g) := fun B => by
  unfold IsSpread; infer_instance

lemma card_filter_mem_le (N k x : ℕ) :
    (((range N).powersetCard k).filter (x ∈ ·)).card ≤ N.choose (k - 1) := by
  rw [show N.choose (k - 1) = ((range N).powersetCard (k - 1)).card by
    rw [card_powersetCard, card_range]]
  apply card_le_card_of_injOn (fun B => B.erase x)
  · intro B hB
    rw [mem_coe, mem_filter, mem_powersetCard] at hB
    rw [mem_coe, mem_powersetCard]
    exact ⟨(erase_subset _ _).trans hB.1.1, by rw [card_erase_of_mem hB.2, hB.1.2]⟩
  · intro B₁ h₁ B₂ h₂ h
    rw [mem_coe, mem_filter] at h₁ h₂
    simp only at h
    rw [← insert_erase h₁.2, ← insert_erase h₂.2, h]

lemma card_filter_mem2_le (N k x y : ℕ) (hxy : x ≠ y) :
    (((range N).powersetCard k).filter (fun B => x ∈ B ∧ y ∈ B)).card ≤ N.choose (k - 2) := by
  rw [show N.choose (k - 2) = ((range N).powersetCard (k - 2)).card by
    rw [card_powersetCard, card_range]]
  apply card_le_card_of_injOn (fun B => (B.erase x).erase y)
  · intro B hB
    rw [mem_coe, mem_filter, mem_powersetCard] at hB
    rw [mem_coe, mem_powersetCard]
    refine ⟨(erase_subset _ _).trans ((erase_subset _ _).trans hB.1.1), ?_⟩
    rw [card_erase_of_mem (mem_erase.2 ⟨hxy.symm, hB.2.2⟩), card_erase_of_mem hB.2.1, hB.1.2]
    omega
  · intro B₁ h₁ B₂ h₂ h
    rw [mem_coe, mem_filter] at h₁ h₂
    simp only at h
    have e₁ := insert_erase (mem_erase.2 ⟨hxy.symm, h₁.2.2⟩)
    have e₂ := insert_erase (mem_erase.2 ⟨hxy.symm, h₂.2.2⟩)
    rw [← insert_erase h₁.2.1, ← insert_erase h₂.2.1, ← e₁, ← e₂, h]

lemma card_filter_mem2_zero (N k x y : ℕ) (hxy : x ≠ y) (hk : k < 2) :
    (((range N).powersetCard k).filter (fun B => x ∈ B ∧ y ∈ B)).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro B hB ⟨hx, hy⟩
  have h2 : 2 ≤ B.card := by
    have : ({x, y} : Finset ℕ) ⊆ B := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
    have := card_le_card this
    rwa [card_pair hxy] at this
  rw [(mem_powersetCard.1 hB).2] at h2
  omega

/-- **Non-spread `k`-sets**: at most `3 g N^{k-1}`. -/
theorem card_nonspread_le (N g k : ℕ) :
    (((range N).powersetCard k).filter (fun B => ¬ IsSpread N g B)).card ≤ 3 * g * N ^ (k - 1) := by
  set P := (range N).powersetCard k
  have hsub : P.filter (fun B => ¬ IsSpread N g B) ⊆
      ((range g).biUnion (fun x => P.filter (x ∈ ·)) ∪
        (Ico (N - g) N).biUnion (fun x => P.filter (x ∈ ·))) ∪
        (range N ×ˢ Ico 1 g).biUnion (fun p => P.filter (fun B => p.1 ∈ B ∧ p.1 + p.2 ∈ B)) := by
    intro B hB
    obtain ⟨hBP, hns⟩ := mem_filter.1 hB
    have hBN : ∀ a ∈ B, a < N := fun a ha => mem_range.1 ((mem_powersetCard.1 hBP).1 ha)
    simp only [IsSpread, not_and_or, not_forall, not_le, exists_prop] at hns
    simp only [mem_union, mem_biUnion, mem_filter, mem_range, mem_Ico, mem_product]
    rcases hns with ⟨a, ha, h⟩ | ⟨a, ha, b, hb, hab, h⟩
    · rcases h with h | h
      · exact Or.inl (Or.inl ⟨a, h, hBP, ha⟩)
      · exact Or.inl (Or.inr ⟨a, ⟨by omega, hBN a ha⟩, hBP, ha⟩)
    · refine Or.inr ⟨(a, b - a), ⟨hBN a ha, by omega, by omega⟩, hBP, ha, ?_⟩
      rwa [show a + (b - a) = b by omega]
  have hk1 : N.choose (k - 1) ≤ N ^ (k - 1) := Nat.choose_le_pow _ _
  have h1 : ((range g).biUnion (fun x => P.filter (x ∈ ·))).card ≤ g * N ^ (k - 1) := by
    calc _ ≤ ∑ x ∈ range g, (P.filter (x ∈ ·)).card := card_biUnion_le
      _ ≤ ∑ _x ∈ range g, N ^ (k - 1) :=
          sum_le_sum fun x _ => (card_filter_mem_le N k x).trans hk1
      _ = g * N ^ (k - 1) := by rw [sum_const, card_range, smul_eq_mul]
  have h2 : ((Ico (N - g) N).biUnion (fun x => P.filter (x ∈ ·))).card ≤ g * N ^ (k - 1) := by
    calc _ ≤ ∑ x ∈ Ico (N - g) N, (P.filter (x ∈ ·)).card := card_biUnion_le
      _ ≤ ∑ _x ∈ Ico (N - g) N, N ^ (k - 1) :=
          sum_le_sum fun x _ => (card_filter_mem_le N k x).trans hk1
      _ = (N - (N - g)) * N ^ (k - 1) := by rw [sum_const, Nat.card_Ico, smul_eq_mul]
      _ ≤ g * N ^ (k - 1) := Nat.mul_le_mul_right _ (by omega)
  have hpair : ∀ p ∈ range N ×ˢ Ico 1 g,
      (P.filter (fun B => p.1 ∈ B ∧ p.1 + p.2 ∈ B)).card ≤ N ^ (k - 2) := by
    intro p hp
    have hne : p.1 ≠ p.1 + p.2 := by
      have := (mem_Ico.1 (mem_product.1 hp).2).1; omega
    exact (card_filter_mem2_le N k _ _ hne).trans (Nat.choose_le_pow _ _)
  have h3 : ((range N ×ˢ Ico 1 g).biUnion
      (fun p => P.filter (fun B => p.1 ∈ B ∧ p.1 + p.2 ∈ B))).card ≤ g * N ^ (k - 1) := by
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · calc _ ≤ ∑ p ∈ range N ×ˢ Ico 1 g, (P.filter (fun B => p.1 ∈ B ∧ p.1 + p.2 ∈ B)).card :=
            card_biUnion_le
        _ = 0 := sum_eq_zero fun p hp => card_filter_mem2_zero N k _ _ (by
            have := (mem_Ico.1 (mem_product.1 hp).2).1; omega) hk2
        _ ≤ _ := Nat.zero_le _
    · calc _ ≤ ∑ p ∈ range N ×ˢ Ico 1 g, (P.filter (fun B => p.1 ∈ B ∧ p.1 + p.2 ∈ B)).card :=
            card_biUnion_le
        _ ≤ ∑ _p ∈ range N ×ˢ Ico 1 g, N ^ (k - 2) := sum_le_sum hpair
        _ = N * (g - 1) * N ^ (k - 2) := by
            rw [sum_const, card_product, card_range, Nat.card_Ico, smul_eq_mul]
        _ ≤ g * N ^ (k - 1) := by
            have : N ^ (k - 1) = N * N ^ (k - 2) := by
              rw [← pow_succ']; congr 1; omega
            rw [this]
            calc N * (g - 1) * N ^ (k - 2) ≤ N * g * N ^ (k - 2) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
              _ = g * (N * N ^ (k - 2)) := by ring
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ (g * N ^ (k - 1) + g * N ^ (k - 1)) + g * N ^ (k - 1) :=
        add_le_add ((card_union_le _ _).trans (add_le_add h1 h2)) h3
    _ = 3 * g * N ^ (k - 1) := by ring

/-- **Count of spread sequences**: `#spread · (c/L)^k → (λc)^k/k!`. -/
theorem spread_count_tendsto {ι : Type*} {F : Filter ι} (N g : ι → ℕ) (L : ι → ℝ) {k : ℕ}
    (hk : 1 ≤ k) {lam c : ℝ} (hlam : 0 ≤ lam) (hc : 0 ≤ c)
    (hL : Tendsto L F atTop) (hN : Tendsto (fun x => (N x : ℝ) / L x) F (𝓝 lam))
    (hg : Tendsto (fun x => (g x : ℝ) / L x) F (𝓝 0)) :
    Tendsto (fun x => ((((range (N x)).powersetCard k).filter (IsSpread (N x) (g x))).card : ℝ) *
      (c / L x) ^ k) F (𝓝 ((lam * c) ^ k / k.factorial)) := by
  have hLpos : ∀ᶠ x in F, 0 < L x := hL.eventually_gt_atTop 0
  have hkf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  -- total = spread + nonspread
  have hsplit : ∀ x, ((((range (N x)).powersetCard k).filter (IsSpread (N x) (g x))).card : ℝ) =
      (N x).choose k -
        ((((range (N x)).powersetCard k).filter (fun B => ¬ IsSpread (N x) (g x) B)).card : ℝ) := by
    intro x
    have := card_filter_add_card_filter_not (s := (range (N x)).powersetCard k)
      (IsSpread (N x) (g x))
    rw [card_powersetCard, card_range] at this
    have : ((((range (N x)).powersetCard k).filter (IsSpread (N x) (g x))).card : ℝ) +
        ((((range (N x)).powersetCard k).filter (fun B => ¬ IsSpread (N x) (g x) B)).card : ℝ) =
        (N x).choose k := by exact_mod_cast this
    linarith
  -- the nonspread part tends to 0
  have hns : Tendsto (fun x =>
      ((((range (N x)).powersetCard k).filter (fun B => ¬ IsSpread (N x) (g x) B)).card : ℝ) *
        (c / L x) ^ k) F (𝓝 0) := by
    have hb : Tendsto (fun x => 3 * c ^ k * ((g x : ℝ) / L x) * ((N x : ℝ) / L x) ^ (k - 1)) F
        (𝓝 (3 * c ^ k * 0 * lam ^ (k - 1))) :=
      ((tendsto_const_nhds.mul hg).mul (hN.pow _))
    rw [mul_zero, zero_mul] at hb
    apply squeeze_zero' (hLpos.mono fun x hx => by positivity) _ hb
    filter_upwards [hLpos] with x hx
    have h := card_nonspread_le (N x) (g x) k
    have h' : ((((range (N x)).powersetCard k).filter
        (fun B => ¬ IsSpread (N x) (g x) B)).card : ℝ) ≤ 3 * g x * (N x : ℝ) ^ (k - 1) := by
      exact_mod_cast h
    calc _ ≤ 3 * g x * (N x : ℝ) ^ (k - 1) * (c / L x) ^ k :=
          mul_le_mul_of_nonneg_right h' (by positivity)
      _ = 3 * c ^ k * ((g x : ℝ) / L x) * ((N x : ℝ) / L x) ^ (k - 1) := by
          obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
          simp only [Nat.add_sub_cancel]
          rw [div_pow, div_pow, pow_succ, pow_succ]
          field_simp
  -- the total `C(N,k) (c/L)^k` tends to `(λc)^k/k!`
  have hup : Tendsto (fun x => ((N x : ℝ) / L x) ^ k * c ^ k / k.factorial) F
      (𝓝 (lam ^ k * c ^ k / k.factorial)) :=
    ((hN.pow k).mul tendsto_const_nhds).div_const _
  have hmax : Tendsto (fun x => max ((N x : ℝ) / L x - k / L x) 0) F (𝓝 (max (lam - 0) 0)) :=
    (hN.sub (tendsto_const_nhds.div_atTop hL)).max tendsto_const_nhds
  rw [sub_zero, max_eq_left hlam] at hmax
  have hlow : Tendsto (fun x => (max ((N x : ℝ) / L x - k / L x) 0) ^ k * c ^ k / k.factorial) F
      (𝓝 (lam ^ k * c ^ k / k.factorial)) :=
    ((hmax.pow k).mul tendsto_const_nhds).div_const _
  have htot : Tendsto (fun x => ((N x).choose k : ℝ) * (c / L x) ^ k) F
      (𝓝 (lam ^ k * c ^ k / k.factorial)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup
    · filter_upwards [hLpos] with x hx
      have hpc := Nat.pow_le_choose (α := ℝ) k (N x)
      have hm : max ((N x : ℝ) / L x - k / L x) 0 * L x ≤ ((N x + 1 - k : ℕ) : ℝ) := by
        rcases le_total ((N x : ℝ) / L x - k / L x) 0 with h | h
        · rw [max_eq_right h, zero_mul]; positivity
        · rw [max_eq_left h]
          have e : ((N x : ℝ) / L x - k / L x) * L x = N x - k := by field_simp
          rw [e]
          have : (N x : ℝ) - k ≤ ((N x + 1 - k : ℕ) : ℝ) := by
            rcases Nat.lt_or_ge (N x + 1) k with h' | h'
            · have : (N x : ℝ) + 1 ≤ k := by exact_mod_cast h'.le
              have : ((N x + 1 - k : ℕ) : ℝ) = 0 := by
                rw [Nat.sub_eq_zero_of_le h'.le]; simp
              linarith
            · rw [Nat.cast_sub h']; push_cast; linarith
          exact this
      have hm0 : 0 ≤ max ((N x : ℝ) / L x - k / L x) 0 := le_max_right _ _
      calc (max ((N x : ℝ) / L x - k / L x) 0) ^ k * c ^ k / k.factorial
          = (max ((N x : ℝ) / L x - k / L x) 0 * L x) ^ k / k.factorial * (c / L x) ^ k := by
            rw [mul_pow, div_pow]; field_simp
        _ ≤ ((N x + 1 - k : ℕ) : ℝ) ^ k / k.factorial * (c / L x) ^ k := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply div_le_div_of_nonneg_right _ hkf.le
            exact pow_le_pow_left₀ (by positivity) hm _
        _ ≤ ((N x).choose k : ℝ) * (c / L x) ^ k :=
            mul_le_mul_of_nonneg_right hpc (by positivity)
    · filter_upwards [hLpos] with x hx
      have hcp := Nat.choose_le_pow_div (α := ℝ) k (N x)
      calc ((N x).choose k : ℝ) * (c / L x) ^ k ≤ (N x : ℝ) ^ k / k.factorial * (c / L x) ^ k :=
            mul_le_mul_of_nonneg_right hcp (by positivity)
        _ = ((N x : ℝ) / L x) ^ k * c ^ k / k.factorial := by
            rw [div_pow, div_pow]; field_simp
  have := htot.sub hns
  rw [sub_zero, ← mul_pow] at this
  refine this.congr (fun x => ?_)
  rw [hsplit x, sub_mul]

end ConicFarey
