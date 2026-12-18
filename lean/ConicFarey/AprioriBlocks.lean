import ConicFarey.ChainBlocks
import ConicFarey.AprioriTheta
import ConicFarey.TargetBase

/-!
# Brick 4d-iii-c: the a priori bound for the weighted contacts

The event of `lemma_3_1` is `B ⊆ img t`, where `img t` is the set of blocks `b < N` in which
`θ_t = p/q` has a contact with a true window: `y ∈ candBlock (2^b) u v` with
`|θ_t - y.2/y.1| ≤ a w(y)/y.1²`.  A weighted contact is a contact of radius `κ/Q²` with
`κ = a w₁` (`w ≤ w₁`), and it is not the target itself when the blocks lie below the targets
(`2^N ≤ q`, the target `p/q` being reduced: `slope_ne`).  The blocks of `B`, extended to a
strictly increasing sequence (`blkExt`), are then the blocks of `apriori_theta` (with `L = 1`):

`#{t ∈ S : B ⊆ img t}/#S ≤ (2(β - α + 2) + 1)/c₀ · (48 a w₁)^k` (`apriori_weighted`),

which is `hapriori` with `C k = (2(β - α + 2) + 1)/c₀ (48 c w₁)^k` when `a = c/L`.
-/

open Finset

namespace ConicFarey

/-- The blocks of `B`, extended to a strictly increasing sequence. -/
noncomputable def blkExt (B : Finset ℕ) {k : ℕ} (hB : B.card = k) (i : ℕ) : ℕ :=
  if i < k then blk B hB i else blk B hB (k - 1) + 1 + i

lemma blkExt_of_lt {B : Finset ℕ} {k : ℕ} (hB : B.card = k) {i : ℕ} (hi : i < k) :
    blkExt B hB i = blk B hB i := by
  simp [blkExt, hi]

lemma blkExt_strictMono (B : Finset ℕ) {k : ℕ} (hB : B.card = k) :
    StrictMono (blkExt B hB) := by
  intro i i' hii'
  simp only [blkExt]
  split_ifs with h1 h2 h2
  · exact blk_lt hB hii' h2
  · have : blk B hB i ≤ blk B hB (k - 1) := by
      rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt h1) with h | h
      · rw [h]
      · exact (blk_lt hB h (by omega)).le
    omega
  · omega
  · omega

/-- A fraction with a smaller denominator is not the reduced target `t.2/t.1`. -/
lemma slope_ne {x t : ℕ × ℤ} (hx : 0 < x.1) (hco : Nat.Coprime t.2.natAbs t.1)
    (hlt : x.1 < t.1) : (x.2 : ℝ) / x.1 ≠ (t.2 : ℝ) / t.1 := by
  intro h
  have hx' : (x.1 : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
  have ht' : (t.1 : ℝ) ≠ 0 := by exact_mod_cast (hx.trans hlt).ne'
  rw [div_eq_div_iff hx' ht'] at h
  have hZ : x.2 * (t.1 : ℤ) = t.2 * (x.1 : ℤ) := by exact_mod_cast h
  have hdvd : (t.1 : ℤ) ∣ t.2 * (x.1 : ℤ) := ⟨x.2, by rw [← hZ]; ring⟩
  have hcop : IsCoprime (t.1 : ℤ) t.2 := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd, Int.natAbs_natCast, Nat.gcd_comm]
    exact hco
  have h2 : (t.1 : ℤ) ∣ (x.1 : ℤ) := hcop.dvd_of_dvd_mul_left hdvd
  have h3 : (t.1 : ℤ) ≤ (x.1 : ℤ) := Int.le_of_dvd (by exact_mod_cast hx) h2
  have : t.1 ≤ x.1 := by exact_mod_cast h3
  omega

open Classical in
/-- **The a priori bound (`hapriori`) for the weighted contacts.** -/
theorem apriori_weighted (S : Finset (ℕ × ℤ)) {N : ℕ} {B : Finset ℕ} {k : ℕ}
    (hB : B.card = k) (hk : 1 ≤ k) (hBN : B ⊆ range N) {u v : ℝ} (s rad : ℤ × ℤ → ℝ)
    (wt : ℤ × ℤ → ℝ) {a w₁ : ℝ} (haw0 : 0 < a * w₁) (haw : 4 * (a * w₁) ≤ 1) (ha : 0 ≤ a)
    (hwt : ∀ y, wt y ≤ w₁)
    (hs : ∀ b < N, ∀ y ∈ candBlock ((2 : ℤ) ^ b) u v, s y = (y.2 : ℝ) / y.1)
    (hrad : ∀ b < N, ∀ y ∈ candBlock ((2 : ℤ) ^ b) u v, rad y = a * wt y / (y.1 : ℝ) ^ 2)
    {lo hi : ℤ} {α β c₀ : ℝ} (hlo : 0 ≤ lo) (hlohi : lo ≤ hi) (hαβ : α ≤ β) (hc₀ : 0 < c₀)
    (hS : ∀ t ∈ S, 0 < t.1 ∧ lo ≤ (t.1 : ℤ) ∧ (t.1 : ℤ) < hi ∧ α ≤ (t.2 : ℝ) / t.1 ∧
      (t.2 : ℝ) / t.1 < β ∧ Nat.Coprime t.2.natAbs t.1)
    (hSc : c₀ * (hi : ℝ) ^ 2 ≤ S.card) (hgap : (2 : ℤ) ^ N ≤ lo) :
    ((S.filter (fun t => B ⊆ (range N).filter (fun b =>
        ∃ y ∈ candBlock ((2 : ℤ) ^ b) u v, |(t.2 : ℝ) / t.1 - s y| ≤ rad y))).card : ℝ) /
        S.card ≤ (2 * (β - α + 2) + 1) / c₀ * (48 * (a * w₁)) ^ k := by
  have h := apriori_theta S (blkExt B hB) (blkExt_strictMono B hB) hk hlo hlohi hαβ haw0
    (by linarith : 4 * (a * w₁) ≤ 1) (by linarith : a * w₁ ≤ 1) hc₀
    (fun t ht => by obtain ⟨h1, h2, h3, h4, h5, -⟩ := hS t ht; exact ⟨h1, h2, h3, h4, h5⟩) hSc
  rw [show (12 : ℝ) / (1 / (4 * (a * w₁))) = 48 * (a * w₁) by field_simp; ring] at h
  refine le_trans ?_ h
  gcongr with t htS
  intro hE i hi
  obtain ⟨-, hlot, -, -, -, hco⟩ := hS t htS
  have hb : blk B hB i ∈ B := blk_mem hB hi
  have hbN : blk B hB i < N := mem_range.1 (hBN hb)
  obtain ⟨-, y, hy, hc⟩ := mem_filter.1 (hE hb)
  obtain ⟨hy0, hn0, hcop, hlog⟩ := cand_nat hy
  have hH : (0 : ℤ) < 2 ^ blk B hB i := by positivity
  obtain ⟨⟨⟨-, hy2⟩, -, -⟩, -⟩ := (mem_candBlock hH).1 hy
  have hyR : ((y.1.natAbs : ℕ) : ℝ) = (y.1 : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hy0.le]
  refine ⟨(y.1.natAbs, y.2), ⟨hn0, hcop, ?_, ?_⟩, ?_⟩
  · -- not the target itself
    apply slope_ne (x := (y.1.natAbs, y.2)) hn0 hco
    have h1 : y.1 < 2 ^ (blk B hB i + 1) := by rw [pow_succ]; linarith
    have h2 : (2 : ℤ) ^ (blk B hB i + 1) ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hbN
    have h3 : ((y.1.natAbs : ℕ) : ℤ) = y.1 := Int.natAbs_of_nonneg hy0.le
    have : ((y.1.natAbs : ℕ) : ℤ) < (t.1 : ℤ) := by rw [h3]; linarith
    exact_mod_cast this
  · -- the radius
    simp only
    rw [hyR, abs_sub_comm]
    rw [hs _ hbN y hy, hrad _ hbN y hy] at hc
    rw [abs_sub_comm] at hc
    refine hc.trans ?_
    rw [one_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hwt y) ha) (sq_nonneg _)
  · simp only
    rw [hlog, blkExt_of_lt hB hi]

open Classical in
/-- `apriori_weighted` for the targets of `sample` (`n₁ < q ≤ n₂`, blocks below `n₁`). -/
theorem apriori_sample {α β : ℝ} {M a₀ : ℕ} {b₀ : ℤ} {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) {N : ℕ}
    {B : Finset ℕ} {k : ℕ} (hB : B.card = k) (hk : 1 ≤ k) (hBN : B ⊆ range N) {u v : ℝ}
    (s rad : ℤ × ℤ → ℝ) (wt : ℤ × ℤ → ℝ) {a w₁ : ℝ} (haw0 : 0 < a * w₁)
    (haw : 4 * (a * w₁) ≤ 1) (ha : 0 ≤ a) (hwt : ∀ y, wt y ≤ w₁)
    (hs : ∀ b < N, ∀ y ∈ candBlock ((2 : ℤ) ^ b) u v, s y = (y.2 : ℝ) / y.1)
    (hrad : ∀ b < N, ∀ y ∈ candBlock ((2 : ℤ) ^ b) u v, rad y = a * wt y / (y.1 : ℝ) ^ 2)
    (hαβ : α ≤ β) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hSc : c₀ * ((n₂ : ℝ) + 1) ^ 2 ≤ (sample α β M a₀ b₀ n₁ n₂).card)
    (hgap : 2 ^ N ≤ n₁ + 1) :
    (((sample α β M a₀ b₀ n₁ n₂).filter (fun t => B ⊆ (range N).filter (fun b =>
        ∃ y ∈ candBlock ((2 : ℤ) ^ b) u v, |(t.2 : ℝ) / t.1 - s y| ≤ rad y))).card : ℝ) /
        (sample α β M a₀ b₀ n₁ n₂).card ≤
      (2 * (β - α + 2) + 1) / c₀ * (48 * (a * w₁)) ^ k := by
  refine apriori_weighted (sample α β M a₀ b₀ n₁ n₂) hB hk hBN s rad wt haw0 haw ha hwt hs hrad
    (lo := (n₁ : ℤ) + 1) (hi := (n₂ : ℤ) + 1) (by positivity) (by omega) hαβ hc₀
    (fun t ht => ?_) (by push_cast; exact hSc) (by exact_mod_cast hgap)
  obtain ⟨⟨h1, h2, -, -⟩, -, hg⟩ := mem_sample.1 ht
  obtain ⟨hq, h3, h4⟩ := sample_slope ht
  refine ⟨by omega, by omega, by omega, h3, h4, hg⟩

end ConicFarey
