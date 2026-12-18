/-
Glue, part 2b (iii-f): the a priori bound (eq:apriori) for the random `θ = p/q`.

Blocks are given by a strictly increasing `j : ℕ → ℕ` (block `i` is `[2^{j i}, 2^{j i + 1})`). A target
`t = (q,p)` occupies them if for every `i < k` it has a contact (radius `κ/(LQ²)`) in block `i`.
`apriori_theta`: for any finite set `S` of targets with `a ≤ q < b`, `α ≤ p/q < β`, and `#S ≥ c₀ b²`,
`#{t ∈ S occupying the blocks} / #S ≤ (C₁/c₀) (48κ/L)^k`, `C₁ = 2(β - α + 2) + 1`,
as soon as `L ≥ 4κ`. This is `hapriori` of `poisson_law`, with `C = (C₁/c₀)(48κ)^k`.
-/
import ConicFarey.ContactLinks

open Finset

namespace ConicFarey

/-- Contact with radius `κ/(LQ²)`. -/
def IsContactR (θ κ L : ℝ) (x : ℕ × ℤ) : Prop :=
  0 < x.1 ∧ Nat.Coprime x.2.natAbs x.1 ∧ (x.2 : ℝ) / x.1 ≠ θ ∧
    |θ - (x.2 : ℝ) / x.1| ≤ κ / (L * (x.1 : ℝ) ^ 2)

/-- Block scales, then the target scale `b`. -/
def Hb (j : ℕ → ℕ) (k : ℕ) (b : ℤ) (i : ℕ) : ℤ := if i < k then 2 ^ j i else b

/-- Radius of link `i`. -/
noncomputable def dl (j : ℕ → ℕ) (κ L : ℝ) (i : ℕ) : ℝ := 2 * κ / (L * ((2 : ℤ) ^ j i : ℤ) ^ 2)

/-- Successor sets along the blocks. -/
noncomputable def chainSucc (j : ℕ → ℕ) (k : ℕ) (a b : ℤ) (κ L : ℝ) (i : ℕ) (x : ℤ × ℤ) :
    Finset (ℤ × ℤ) :=
  if i + 1 < k then linkSet (2 ^ j i) (2 ^ j (i + 1)) (dl j κ L i) x
  else if i + 1 = k then targetSet (2 ^ j i) a b (dl j κ L i) x else ∅

lemma dl_eq (j : ℕ → ℕ) {κ L : ℝ} (hκ : 0 < κ) (hL : 0 < L) (i : ℕ) :
    dl j κ L i = 2 * (1 / 4) / (L / (4 * κ) * ((2 : ℤ) ^ j i : ℤ) ^ 2) := by
  unfold dl; field_simp

lemma block_pos' (n : ℕ) : (0 : ℤ) < 2 ^ n := by positivity

lemma log_lt_of_contact {x y : ℕ × ℤ} (hx : 0 < x.1) (h : Nat.log 2 x.1 < Nat.log 2 y.1) :
    x.1 < y.1 := by
  by_contra hc
  rw [not_lt] at hc
  have := Nat.log_mono_right (b := 2) hc
  omega

open Classical in
/-- **(eq:apriori) for `θ`**. -/
theorem apriori_theta (S : Finset (ℕ × ℤ)) (j : ℕ → ℕ) (hj : StrictMono j) {k : ℕ} (hk : 1 ≤ k)
    {a b : ℤ} {α β κ L c₀ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hαβ : α ≤ β) (hκ : 0 < κ)
    (hL : 4 * κ ≤ L) (hκL : κ ≤ L) (hc₀ : 0 < c₀)
    (hS : ∀ t ∈ S, 0 < t.1 ∧ a ≤ (t.1 : ℤ) ∧ (t.1 : ℤ) < b ∧
      α ≤ (t.2 : ℝ) / t.1 ∧ (t.2 : ℝ) / t.1 < β)
    (hSc : c₀ * (b : ℝ) ^ 2 ≤ S.card) :
    ((S.filter (fun t : ℕ × ℤ => ∀ i < k, ∃ x, IsContactR ((t.2 : ℝ) / t.1) κ L x ∧
        Nat.log 2 x.1 = j i)).card : ℝ) / S.card ≤
      (2 * (β - α + 2) + 1) / c₀ * (12 / (L / (4 * κ))) ^ k := by
  classical
  set occ := fun t : ℕ × ℤ => ∀ i < k, ∃ x, IsContactR ((t.2 : ℝ) / t.1) κ L x ∧
    Nat.log 2 x.1 = j i
  set L' := L / (4 * κ) with hL'
  have hL0 : 0 < L := by linarith
  have hL'1 : 1 ≤ L' := by rw [hL', le_div_iff₀ (by positivity)]; linarith
  have hScard : (0 : ℝ) < S.card ∨ S.card = 0 := by
    rcases Nat.eq_zero_or_pos S.card with h | h
    · exact Or.inr h
    · exact Or.inl (by exact_mod_cast h)
  have hRHS : 0 ≤ (2 * (β - α + 2) + 1) / c₀ * (12 / L') ^ k := by
    have : 0 ≤ 2 * (β - α + 2) + 1 := by linarith
    positivity
  rcases hScard with hSpos | hS0
  swap
  · rw [hS0, Nat.cast_zero, div_zero]; exact hRHS
  -- separation of the blocks, or nothing is occupied
  by_cases hsep : (∀ i, i + 1 < k → L' * ((2 : ℤ) ^ j i : ℤ) ≤ ((2 : ℤ) ^ j (i + 1) : ℤ)) ∧
      (∀ i, i + 1 = k → L' * ((2 : ℤ) ^ j i : ℤ) ≤ (b : ℝ))
  swap
  · have hempty : S.filter occ = ∅ := by
      rw [filter_eq_empty_iff]
      intro t ht hocc
      apply hsep
      obtain ⟨ht0, -, htb, -, -⟩ := hS t ht
      constructor
      · intro i hi
        obtain ⟨x, hx, hxj⟩ := hocc i (by omega)
        obtain ⟨y, hy, hyj⟩ := hocc (i + 1) hi
        have hlt : x.1 < y.1 := log_lt_of_contact hx.1 (by rw [hxj, hyj]; exact hj (by omega))
        have hne : (x.2 : ℝ) / x.1 ≠ (y.2 : ℝ) / y.1 :=
          ne_of_reduced hx.1 hy.1 hx.2.1 hy.2.1 (fun h => by rw [h] at hlt; exact lt_irrefl _ hlt)
        have := contact_ratio hκ hL0 hx.1 hy.1 hlt.le hne hx.2.2.2 hy.2.2.2
        rw [← hxj, ← hyj]; exact this.le
      · intro i hi
        obtain ⟨x, hx, hxj⟩ := hocc i (by omega)
        have hne : (t.2 : ℝ) / t.1 ≠ (x.2 : ℝ) / x.1 := fun h => hx.2.2.1 h.symm
        have hd : |(t.2 : ℝ) / t.1 - (x.2 : ℝ) / x.1| ≤ κ / (L * (x.1 : ℝ) ^ 2) := hx.2.2.2
        have := contact_ratio_last hκ hL0 hx.1 ht0 hne hd
        have htb' : ((t.1 : ℤ) : ℝ) < b := by exact_mod_cast htb
        rw [← hxj, hL']; push_cast at this htb' ⊢; linarith
    rw [hempty, card_empty, Nat.cast_zero, zero_div]; exact hRHS
  obtain ⟨hsep1, hsep2⟩ := hsep
  -- the chain data
  set H : ℕ → ℝ := fun i => (Hb j k b i : ℝ)
  have hb0 : (0 : ℝ) < b := by
    have : (0 : ℝ) < S.card := hSpos
    obtain ⟨t, ht⟩ := card_pos.1 (by exact_mod_cast this)
    obtain ⟨-, hta, htb, -, -⟩ := hS t ht
    have : (0 : ℤ) < b := lt_of_le_of_lt (le_trans ha hta) htb
    exact_mod_cast this
  have hH : ∀ i, 0 < H i := by
    intro i; simp only [H, Hb]; split_ifs
    · positivity
    · exact hb0
  set S₀ := firstBlock (2 ^ j 0) (α - 1) (β + 1)
  have hH0 : H 0 = (((2 : ℤ) ^ j 0 : ℤ) : ℝ) := by simp only [H, Hb, if_pos (show 0 < k by omega)]
  have hHk : H k = (b : ℝ) := by simp only [H, Hb, lt_irrefl, if_false]
  set C₁ := 2 * (β - α + 2) + 1
  have hS₀ : (S₀.card : ℝ) ≤ C₁ * H 0 ^ 2 := by
    rw [hH0]
    have h1 : (1 : ℤ) ≤ 2 ^ j 0 := one_le_pow₀ (by norm_num)
    have := card_firstBlock_le (u := α - 1) (v := β + 1) h1 (by linarith)
    calc _ ≤ (2 * (β + 1 - (α - 1)) + 1) * (((2 : ℤ) ^ j 0 : ℤ) : ℝ) ^ 2 := this
      _ = _ := by simp only [C₁]; ring
  set succ := chainSucc j k a b κ L
  have hB : ∀ i x, ((succ i x).card : ℝ) ≤ 12 * (H (i + 1) / H i) ^ 2 / L' := by
    intro i x
    simp only [succ, chainSucc]
    split_ifs with h1 h2
    · have eH : H i = (((2 : ℤ) ^ j i : ℤ) : ℝ) := by simp only [H, Hb, if_pos (show i < k by omega)]
      have eH' : H (i + 1) = (((2 : ℤ) ^ j (i + 1) : ℤ) : ℝ) := by simp only [H, Hb, if_pos h1]
      rw [eH, eH', dl_eq j hκ hL0]
      have := card_linkSet_le (c := 1 / 4) (L := L') (by norm_num) hL'1 (block_pos' (j i))
        (hsep1 i h1) x
      calc _ ≤ 4 * (8 * (1 / 4) + 1) * ((((2 : ℤ) ^ j (i + 1) : ℤ) : ℝ) /
            (((2 : ℤ) ^ j i : ℤ) : ℝ)) ^ 2 / L' := this
        _ = _ := by norm_num
    · have eH : H i = (((2 : ℤ) ^ j i : ℤ) : ℝ) := by simp only [H, Hb, if_pos (show i < k by omega)]
      have eH' : H (i + 1) = (b : ℝ) := by simp only [H, Hb, if_neg h1]
      rw [eH, eH', dl_eq j hκ hL0]
      have := card_targetSet_le (c := 1 / 4) (L := L') (by norm_num) hL'1 (block_pos' (j i))
        ha hab (hsep2 i h2) x
      calc _ ≤ 4 * (4 * (1 / 4) + 1) * ((b : ℝ) / (((2 : ℤ) ^ j i : ℤ) : ℝ)) ^ 2 / L' := this
        _ ≤ _ := by
          apply div_le_div_of_nonneg_right _ (by linarith)
          apply mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    · simp only [card_empty, Nat.cast_zero]
      have := hH i; have := hH (i + 1)
      positivity
  -- every occupied target ends a chain
  have hT : ((S.filter occ).image toZ).card ≤ (chains S₀ succ k).card := by
    apply card_le_chains S₀ succ k
    intro z hz
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hz
    obtain ⟨htS, hocc⟩ := mem_filter.1 ht
    obtain ⟨ht0, hta, htb, hα, hβ⟩ := hS t htS
    choose! X hX hXj using hocc
    refine ⟨fun i => if i < k then toZ (X i) else toZ t, ?_, ?_, ?_⟩
    · -- first contact in the first block
      simp only [if_pos (show 0 < k by omega)]
      obtain ⟨hx0, -, -, hd⟩ := hX 0 (by omega)
      rw [mem_firstBlock (block_pos' (j 0))]
      obtain ⟨b1, b2⟩ := block_bounds hx0
      rw [hXj 0 (by omega)] at b1 b2
      have hQ1 : (1 : ℝ) ≤ (X 0).1 := by exact_mod_cast hx0
      have hr : κ / (L * ((X 0).1 : ℝ) ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (1 : ℝ) ≤ ((X 0).1 : ℝ) ^ 2 := by nlinarith
        nlinarith
      have hd' := (abs_le.1 (hd.trans hr))
      simp only [toZ, Int.cast_natCast]
      refine ⟨⟨b1, b2⟩, by linarith [hd'.2], by linarith [hd'.1]⟩
    · intro i hi
      obtain ⟨hx0, hxc, hxne, hxd⟩ := hX i hi
      simp only [if_pos hi, succ, chainSucc]
      by_cases h1 : i + 1 < k
      · simp only [if_pos h1]
        obtain ⟨hy0, hyc, hyne, hyd⟩ := hX (i + 1) h1
        have hlt : (X i).1 < (X (i + 1)).1 :=
          log_lt_of_contact hx0 (by rw [hXj i hi, hXj (i + 1) h1]; exact hj (by omega))
        have hne : ((X i).2 : ℝ) / (X i).1 ≠ ((X (i + 1)).2 : ℝ) / (X (i + 1)).1 :=
          ne_of_reduced hx0 hy0 hxc hyc (fun h => by rw [h] at hlt; exact lt_irrefl _ hlt)
        have := contact_mem_linkSet hκ.le hL0 hx0 hy0 hxc hlt.le hne hxd hyd
        rw [hXj i hi, hXj (i + 1) h1] at this
        exact this
      · have h2 : i + 1 = k := by omega
        simp only [if_neg h1, if_pos h2]
        have hne : ((X i).2 : ℝ) / (X i).1 ≠ (t.2 : ℝ) / t.1 := hxne
        have hd : |(t.2 : ℝ) / t.1 - ((X i).2 : ℝ) / (X i).1| ≤ κ / (L * ((X i).1 : ℝ) ^ 2) := hxd
        have := contact_mem_targetSet hκ.le hL0 hx0 ht0 hxc hta htb hne hd
        rw [hXj i hi] at this
        exact this
    · simp
  have hTc : ((S.filter occ).image toZ).card = (S.filter occ).card :=
    card_image_of_injective _ toZ_injective
  have hratio := apriori_ratio_le (T := (S.card : ℝ)) S₀ succ H hH (by norm_num : (0 : ℝ) ≤ 12) (by linarith) hc₀
    hS₀ hB k (by rw [hHk]; exact hSc)
  calc ((S.filter occ).card : ℝ) / S.card ≤ (chains S₀ succ k).card / S.card := by
        apply div_le_div_of_nonneg_right _ hSpos.le
        rw [← hTc]; exact_mod_cast hT
    _ ≤ _ := hratio

end ConicFarey
