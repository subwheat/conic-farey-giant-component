import ConicFarey.AprioriBlocks
import ConicFarey.RootErrLimit

/-!
# Brick 4d-iv-a: `SandwichData` for the true `θ`

The targets are `t ∈ sample α β M a₀ b₀ n₁ n₂` (`n₁ < q ≤ n₂`, slope `θ_t = p/q ∈ [α, β)`, one
primitive class), the root window is `J = [α, β]` (root `(0, 0)`, centre `c₀ = (α + β)/2`,
radius `r₀ = (β - α)/2`), and the candidates of the block `b` are the primitive `y` with
`2^b ≤ y.1 < 2^{b+1}` and slope in `[u, v] = [α - (β - α), β + (β - α)]`, with centre `y.2/y.1`
and radius `a w(class of y)/y.1²` (`sTrue`, `radTrue`).  The event is `B ⊆ img t`, where
`img t` is the set of blocks `b < N` where `θ_t` has a contact.

`true_sandwich`: for one spread set `B` of `k ≥ 1` blocks, `SandwichData` holds with
`Bk = (2am)^k` and any `ε` above the three errors:
* the level error `(1 + η)²(1 + levelErr) - 1` (`cand_level_sums`, at every candidate; the
  upper sums at a candidate near the edge of `[u, v]` are compared with those of a wider box),
* the root error `(1 + η)²(1 + eR) - 1` (`root_level_sums`, `eR ≥ rootErr` at every block
  `≥ g`),
* the base error `2e'/(1 - e')` (`cand_base`, `e' ≥ ζ + 2 targetErr` and `≥ rootTargetErr`),
and the chain, nesting and uniqueness come from `chain_data`.
-/

open Finset

namespace ConicFarey

/-- Centres: the slopes of the candidates, `c₀` at the root `(0, 0)`. -/
noncomputable def sTrue (c₀ : ℝ) (y : ℤ × ℤ) : ℝ := if y.1 = 0 then c₀ else (y.2 : ℝ) / y.1

/-- Radii: `a w(class)/q²` at the candidates, `r₀` at the root `(0, 0)`. -/
noncomputable def radTrue (M : ℕ) (w : ℕ × ℕ → ℝ) (a r₀ : ℝ) (y : ℤ × ℤ) : ℝ :=
  if y.1 = 0 then r₀ else a * w (resN M y) / ((y.1 : ℤ) : ℝ) ^ 2

/-- The level error of `cand_level_sums` with `e₀ = 2(1 - η) a w₀ sc²`,
`e₁ = 2(1 + η)² a w₁ sc²`. -/
noncomputable def levelErr (M : ℕ) (a w₀ w₁ η sc : ℝ) : ℝ :=
  (4 + 128 * (4 / 3 * (2 * (1 + η) ^ 2 * (a * w₁) * sc ^ 2)) +
    448 / (6 / Real.pi ^ 2 / (2 * (primClasses M).card) *
      (4 / 5 * (2 * (1 - η) * (a * w₀) * sc ^ 2)))) / (2 * Real.log 2 * sc)

lemma sTrue_of_pos {c₀ : ℝ} {y : ℤ × ℤ} (hy : 0 < y.1) : sTrue c₀ y = (y.2 : ℝ) / y.1 := by
  simp [sTrue, hy.ne']

lemma radTrue_of_pos {M : ℕ} {w : ℕ × ℕ → ℝ} {a r₀ : ℝ} {y : ℤ × ℤ} (hy : 0 < y.1) :
    radTrue M w a r₀ y = a * w (resN M y) / ((y.1 : ℤ) : ℝ) ^ 2 := by
  simp [radTrue, hy.ne']

lemma candBlock_pos {H : ℤ} (hH : 0 < H) {u v : ℝ} {y : ℤ × ℤ} (hy : y ∈ candBlock H u v) :
    0 < y.1 := by
  have := ((mem_candBlock hH).1 hy).1.1.1
  omega

lemma mem_candOf_pos {B : Finset ℕ} {k : ℕ} (hB : B.card = k) {u v : ℝ} {j : ℕ} {y : ℤ × ℤ}
    (hy : y ∈ candOf B hB u v j) : 0 < y.1 := by
  unfold candOf at hy
  split_ifs at hy
  · simp at hy
  · exact candBlock_pos (by positivity) hy

lemma candBlock_mono {H : ℤ} (hH : 0 < H) {u v u' v' : ℝ} (hu : u' ≤ u) (hv : v ≤ v') :
    candBlock H u v ⊆ candBlock H u' v' := by
  intro y hy
  rw [mem_candBlock hH] at hy ⊢
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hy
  exact ⟨⟨h1, hu.trans h2, h3.trans hv⟩, h4⟩

/-- What a candidate of the block `b` is. -/
lemma cand_facts {b : ℕ} {u v : ℝ} {x : ℤ × ℤ} (hx : x ∈ candBlock ((2 : ℤ) ^ b) u v)
    (c₀ : ℝ) (M : ℕ) (w : ℕ × ℕ → ℝ) (a r₀ : ℝ) :
    0 < x.1 ∧ Int.gcd x.1 x.2 = 1 ∧ (2 : ℝ) ^ b ≤ x.1 ∧ (x.1 : ℝ) < 2 * 2 ^ b ∧
      u ≤ (x.2 : ℝ) / x.1 ∧ (x.2 : ℝ) / x.1 ≤ v ∧ sTrue c₀ x = (x.2 : ℝ) / x.1 ∧
      (x.1 : ℝ) ^ 2 * radTrue M w a r₀ x = a * w (resN M x) := by
  have hH : (0 : ℤ) < 2 ^ b := by positivity
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := (mem_candBlock hH).1 hx
  have hpos : 0 < x.1 := lt_of_lt_of_le hH h1
  refine ⟨hpos, h5, by exact_mod_cast h1, by exact_mod_cast h2, h3, h4, sTrue_of_pos hpos, ?_⟩
  rw [radTrue_of_pos hpos]
  have : (x.1 : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  field_simp

/-- The ratio `(H - 1/2)/X` between two blocks `g` apart. -/
lemma ratio_ge {b' b g : ℕ} (hbb : b' + g ≤ b) {X : ℝ} (hX0 : 0 < X) (hX : X ≤ 2 * 2 ^ b')
    {T : ℝ} (hT0 : 0 ≤ T) (hT : 2 * T + 1 ≤ (2 : ℝ) ^ g) {H : ℝ} (hH : (2 : ℝ) ^ b ≤ H) :
    T ≤ (H - 1 / 2) / X := by
  rw [le_div_iff₀ hX0]
  have h1 : (2 : ℝ) ^ b' * 2 ^ g ≤ 2 ^ b := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hbb
  have h2 : (1 : ℝ) ≤ 2 ^ b' := one_le_pow₀ (by norm_num)
  have h3 : T * X ≤ T * (2 * 2 ^ b') := mul_le_mul_of_nonneg_left hX hT0
  have h4 : (2 : ℝ) ^ b' * (2 * T + 1) ≤ 2 ^ b' * 2 ^ g :=
    mul_le_mul_of_nonneg_left hT (by positivity)
  linarith

lemma up_mono {ε₁ ε ρ X Y : ℝ} (h : Y ≤ (1 + ε₁) * ρ * X) (hρX : 0 ≤ ρ * X) (hε : ε₁ ≤ ε) :
    Y ≤ (1 + ε) * ρ * X := by
  have := mul_le_mul_of_nonneg_right hε hρX
  linarith

lemma low_mono {ε₁ ε ρ X Y : ℝ} (h : (1 - ε₁) * ρ * X ≤ Y) (hρX : 0 ≤ ρ * X) (hε : ε₁ ≤ ε) :
    (1 - ε) * ρ * X ≤ Y := by
  have := mul_le_mul_of_nonneg_right hε hρX
  linarith

/-- **Brick 4d-iv-a: `SandwichData` for the true `θ` and one spread set of blocks.** -/
theorem true_sandwich {α β : ℝ} (hαβ : α < β) {M : ℕ} (hM : 0 < M) {a₀ b₀ : ℕ}
    (hab : (a₀, b₀) ∈ primClasses M) {n₁ n₂ : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (hn : (1 + lam) * n₁ ≤ n₂) (hS : 0 < (sample α β M a₀ (b₀ : ℤ) n₁ n₂).card)
    (w : ℕ × ℕ → ℝ) {w₀ w₁ : ℝ} (hw₀ : 0 < w₀) (hw : ∀ κ, w₀ ≤ w κ ∧ w κ ≤ w₁)
    {a : ℝ} (ha : 0 < a) (haw : a * w₁ ≤ 1 / 32)
    {N g : ℕ} {B : Finset ℕ} {k : ℕ} (hB : B.card = k) (hk : 1 ≤ k) (hBN : B ⊆ range N)
    (hsp : IsSpread N g B) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hηg : 4 * (w₁ / w₀) / ((2 : ℝ) ^ g) ^ 2 ≤ η)
    (hrootη : a * w₁ / ((2 : ℝ) ^ g) ^ 2 ≤ η * ((β - α) / 2))
    {sc : ℝ} (hsc : 1 ≤ sc) {J : ℕ} (hJs : sc ≤ J) (hJ2 : (J : ℝ) ≤ 2 * sc)
    (hgs : 2 * max 2 (sc ^ 8) + 1 ≤ (2 : ℝ) ^ g)
    {eR : ℝ} (heR0 : 0 ≤ eR)
    (heR : ∀ b, g ≤ b → rootErr M J (2 ^ b) ((1 + η) * (2 + η) * ((β - α) / 2)) ≤ eR ∧
      rootErr M J (2 ^ b) (2 * (1 - η) * ((β - α) / 2)) ≤ eR)
    {ζ e' : ℝ} (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hY : 2 ≤ (n₁ : ℝ) / (2 : ℝ) ^ N)
    (he' : ζ + 2 * targetErr M lam (2 * (a * w₀)) (3 * (a * w₁)) ((n₁ : ℝ) / (2 : ℝ) ^ N) n₂
      ≤ e')
    (hrootT : rootTargetErr M lam (β - α) n₁ n₂ ≤ e') (he'1 : e' < 1) {ε : ℝ}
    (hεL : (1 + η) ^ 2 * (1 + levelErr M a w₀ w₁ η sc) - 1 ≤ ε)
    (hεR : (1 + η) ^ 2 * (1 + eR) - 1 ≤ ε) (hεB : 2 * e' / (1 - e') ≤ ε) :
    SandwichData (ℤ × ℤ) (sample α β M a₀ (b₀ : ℤ) n₁ n₂)
      (fun t => B ⊆ (range N).filter (fun b => ∃ y ∈ candBlock ((2 : ℤ) ^ b) (α - (β - α))
        (β + (β - α)), |(t.2 : ℝ) / t.1 - sTrue ((α + β) / 2) y| ≤
          radTrue M w a ((β - α) / 2) y))
      (fun t => (t.2 : ℝ) / t.1) k ε
      ((2 * a * (6 / Real.pi ^ 2 * (∑ κ ∈ primClasses M, w κ) / (primClasses M).card *
        Real.log 2)) ^ k) := by
  set S := sample α β M a₀ (b₀ : ℤ) n₁ n₂ with hSdef
  set c₀ : ℝ := (α + β) / 2 with hc₀
  set r₀ : ℝ := (β - α) / 2 with hr₀
  set u : ℝ := α - (β - α) with hu
  set v : ℝ := β + (β - α) with hv
  set s := sTrue c₀ with hsdef
  set rad := radTrue M w a r₀ with hraddef
  set m := 6 / Real.pi ^ 2 * (∑ κ ∈ primClasses M, w κ) / (primClasses M).card * Real.log 2
    with hm
  set ν : ℝ := (S.card : ℝ) / (β - α) with hν
  set cand := candOf B hB u v with hcand
  set r : ℤ × ℤ := (0, 0) with hr
  -- basic facts
  have hβα : 0 < β - α := by linarith
  have hr0 : 0 < r₀ := by rw [hr₀]; linarith
  have h1η : 0 < 1 - η := by linarith
  have hsr : s r = c₀ := by simp [hsdef, sTrue, hr]
  have hrr : rad r = r₀ := by simp [hraddef, radTrue, hr]
  have hwnn : ∀ κ, 0 ≤ w κ := fun κ => hw₀.le.trans (hw κ).1
  have hrad0 : ∀ y, 0 ≤ rad y := by
    intro y
    simp only [hraddef, radTrue]
    split_ifs
    · exact hr0.le
    · exact div_nonneg (mul_nonneg ha.le (hwnn _)) (sq_nonneg _)
  have hν0 : 0 ≤ ν := by positivity
  have hm0 : 0 ≤ m := by
    have : 0 ≤ ∑ κ ∈ primClasses M, w κ := sum_nonneg fun κ _ => hwnn κ
    positivity
  have hρ0 : 0 ≤ 2 * a * m := by positivity
  have hscand : ∀ (b : ℕ) (u' v' : ℝ), ∀ y ∈ candBlock ((2 : ℤ) ^ b) u' v',
      s y = (y.2 : ℝ) / y.1 :=
    fun b u' v' y hy => sTrue_of_pos (candBlock_pos (by positivity) hy)
  have hradcand : ∀ (b : ℕ) (u' v' : ℝ), ∀ y ∈ candBlock ((2 : ℤ) ^ b) u' v',
      rad y = a * w (resN M y) / ((y.1 : ℤ) : ℝ) ^ 2 :=
    fun b u' v' y hy => radTrue_of_pos (candBlock_pos (by positivity) hy)
  have hmax2 : (2 : ℝ) ≤ max 2 (sc ^ 8) := le_max_left _ _
  have hmax8 : sc ^ 8 ≤ max 2 (sc ^ 8) := le_max_right _ _
  have hJpos : 0 < J := by
    have : (0 : ℝ) < J := by linarith
    exact_mod_cast this
  -- the chain, the nesting and the uniqueness
  have hcOf_s : ∀ i, ∀ y ∈ candOf B hB u v (i + 1), s y = (y.2 : ℝ) / y.1 :=
    fun i y hy => sTrue_of_pos (mem_candOf_pos hB hy)
  have hcOf_r : ∀ i, ∀ y ∈ candOf B hB u v (i + 1),
      rad y = a * w (resN M y) / (y.1 : ℝ) ^ 2 :=
    fun i y hy => radTrue_of_pos (mem_candOf_pos hB hy)
  have hroot : ∀ t ∈ S, |(t.2 : ℝ) / t.1 - s r| ≤ rad r := by
    intro t ht
    obtain ⟨-, h1, h2⟩ := sample_slope ht
    rw [hsr, hrr, abs_le]
    constructor <;> linarith
  have hcd := chain_data hB hBN hsp S (fun t : ℕ × ℤ => (t.2 : ℝ) / t.1) s rad r
    (fun y => w (resN M y)) ha.le hw₀ (fun y => hw _) (by linarith) hcOf_s hcOf_r hηg
    (by rw [hrr]; exact hrootη) hroot
  dsimp only at hcd
  obtain ⟨hch, hdec, huniq, hE⟩ := hcd
  -- the candidates at level `i ≥ 1`
  have hcand_lvl : ∀ i, 1 ≤ i → i ≤ k → ∀ x ∈ reach cand r i,
      x ∈ candBlock ((2 : ℤ) ^ blk B hB (i - 1)) u v := by
    intro i hi1 hik x hx
    have hi0 : i ≠ 0 := by omega
    have hx' : x ∈ cand i := by simpa [reach, hi0] using hx
    have := candOf_succ B hB u v (i := i - 1) (by omega)
    rw [Nat.sub_add_cancel hi1] at this
    rw [hcand, this] at hx'
    exact hx'
  have hcand_succ : ∀ i, i < k → cand (i + 1) = candBlock ((2 : ℤ) ^ blk B hB i) u v :=
    fun i hi => candOf_succ B hB u v hi
  -- what a candidate of the box `[u, v]` is
  have cfacts : ∀ (b : ℕ), ∀ x ∈ candBlock ((2 : ℤ) ^ b) u v, 0 < x.1 ∧ Int.gcd x.1 x.2 = 1 ∧
      (2 : ℝ) ^ b ≤ x.1 ∧ (x.1 : ℝ) < 2 * 2 ^ b ∧ u ≤ (x.2 : ℝ) / x.1 ∧
      (x.2 : ℝ) / x.1 ≤ v ∧ s x = (x.2 : ℝ) / x.1 ∧
      (x.1 : ℝ) ^ 2 * rad x = a * w (resN M x) ∧ 0 < rad x ∧ rad x ≤ a * w₁ := by
    intro b x hx
    obtain ⟨hQ, hg, h1, h2, h3, h4, hsx, hx12⟩ := cand_facts hx c₀ M w a r₀
    have hx12' : (x.1 : ℝ) ^ 2 * rad x = a * w (resN M x) := hx12
    have hq1 : (1 : ℝ) ≤ x.1 := by
      have : (1 : ℤ) ≤ x.1 := hQ
      exact_mod_cast this
    have hwx := hw (resN M x)
    have hpos : 0 < a * w (resN M x) := mul_pos ha (hw₀.trans_le hwx.1)
    have hradx : 0 < rad x := by
      by_contra hc
      have : (x.1 : ℝ) ^ 2 * rad x ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (not_lt.1 hc)
      linarith
    have hrad1 : rad x ≤ a * w₁ := by
      have hsq : (1 : ℝ) ≤ (x.1 : ℝ) ^ 2 := one_le_pow₀ hq1
      have h5 : rad x ≤ (x.1 : ℝ) ^ 2 * rad x := le_mul_of_one_le_left hradx.le hsq
      have h6 := mul_le_mul_of_nonneg_left hwx.2 ha.le
      linarith
    exact ⟨hQ, hg, h1, h2, h3, h4, hsx, hx12', hradx, hrad1⟩
  -- the base at a candidate of the last level
  have hbase : ∀ x ∈ reach cand r k,
      ((S.filter (fun t => InW (fun t : ℕ × ℤ => (t.2 : ℝ) / t.1) s rad k x t)).card : ℝ) ≤
        (1 + 2 * e' / (1 - e')) * (2 * ν * rad x) ∧
      (α ≤ s x - rad x → s x + rad x ≤ β →
        (1 - 2 * e' / (1 - e')) * (2 * ν * rad x) ≤
          ((S.filter (fun t => InW (fun t : ℕ × ℤ => (t.2 : ℝ) / t.1) s rad k x t)).card :
            ℝ)) := by
    intro x hx
    have hxc := hcand_lvl k hk le_rfl x hx
    obtain ⟨hQ, hg, -, hX2, -, -, hsx, hx12, hradx, hrad1⟩ := cfacts _ x hxc
    have hq : (0 : ℝ) < x.1 := by exact_mod_cast hQ
    have hxN : (x.1 : ℝ) ≤ 2 ^ N := by
      have hb : blk B hB (k - 1) < N := mem_range.1 (hBN (blk_mem hB (by omega)))
      have : (2 : ℝ) * 2 ^ blk B hB (k - 1) ≤ 2 ^ N := by
        rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) hb
      linarith
    have hYn : (n₁ : ℝ) / 2 ^ N ≤ (n₁ : ℝ) / x.1 :=
      div_le_div_of_nonneg_left (by positivity) hq hxN
    have hwx := hw (resN M x)
    have haw1 := mul_le_mul_of_nonneg_left hwx.2 ha.le
    have haw0 := mul_le_mul_of_nonneg_left hwx.1 ha.le
    have hcb := cand_base hαβ hM hab hY hlam hn hQ hg hradx hζ hζ1
      (by rw [hx12]; linarith) (by positivity : (0 : ℝ) < 2 * (a * w₀))
      (by rw [hx12]; linarith) (by rw [hx12]; linarith) hYn he' hrootT he'1 le_rfl
    have hfil : S.filter (fun t => InW (fun t : ℕ × ℤ => (t.2 : ℝ) / t.1) s rad k x t) =
        S.filter (fun t : ℕ × ℤ => |(t.2 : ℝ) / t.1 - (x.2 : ℝ) / x.1| ≤ rad x) := by
      apply filter_congr
      intro t _
      simp only [InW, hsx]
    rw [hfil]
    refine ⟨hcb.1, fun h1 h2 => hcb.2 (by rw [hsx] at h1; exact h1) (by rw [hsx] at h2; exact h2)⟩
  -- the level sums at a candidate of level `i ≥ 1`
  have hlevel : ∀ i, 1 ≤ i → i < k → ∀ x ∈ reach cand r i,
      (∑ y ∈ succWin cand s rad (1 + η) i x, 2 * ν * rad y ≤
        (1 + ε) * (2 * a * m) * (2 * ν * rad x)) ∧
      (α ≤ s x - rad x → s x + rad x ≤ β →
        (1 - ε) * (2 * a * m) * (2 * ν * rad x) ≤
          ∑ y ∈ succWin cand s rad (1 - η) i x, 2 * ν * rad y) := by
    intro i hi1 hik x hx
    have hxc := hcand_lvl i hi1 hik.le x hx
    obtain ⟨hQ, hg, -, hX2, hxu, hxv, hsx, hx12, hradx, hrad1⟩ := cfacts _ x hxc
    have hbb : blk B hB (i - 1) + g ≤ blk B hB i := by
      have := blk_spread hB hsp (i := i - 1) (by omega)
      rwa [Nat.sub_add_cancel hi1] at this
    have hH1 : (1 : ℤ) ≤ 2 ^ blk B hB i := one_le_pow₀ (by norm_num)
    have hq : (0 : ℝ) < x.1 := by exact_mod_cast hQ
    have hrat : max 2 (sc ^ 8) ≤ ((((2 : ℤ) ^ blk B hB i : ℤ) : ℝ) - 1 / 2) / x.1 :=
      ratio_ge hbb hq hX2.le (by positivity) hgs (by push_cast; exact le_rfl)
    have hwx := hw (resN M x)
    have haw1 := mul_le_mul_of_nonneg_left hwx.2 ha.le
    have haw0 := mul_le_mul_of_nonneg_left hwx.1 ha.le
    have hA : (x.1 : ℝ) ^ 2 * rad x ≤ 1 / 32 := by rw [hx12]; linarith
    have he₀ : 0 < 2 * (1 - η) * (a * w₀) * sc ^ 2 :=
      mul_pos (mul_pos (mul_pos two_pos h1η) (mul_pos ha hw₀)) (by positivity)
    have hA₀ : 2 * (1 - η) * (a * w₀) * sc ^ 2 ≤
        2 * (1 - η) * ((x.1 : ℝ) ^ 2 * rad x) * sc ^ 2 := by
      rw [hx12]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left haw0 (by linarith)
    have hA₁ : 2 * (1 + η) ^ 2 * ((x.1 : ℝ) ^ 2 * rad x) * sc ^ 2 ≤
        2 * (1 + η) ^ 2 * (a * w₁) * sc ^ 2 := by
      rw [hx12]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left haw1 (by positivity)
    have hηr : η * rad x ≤ rad x := by
      have := mul_le_mul_of_nonneg_right hη1.le hradx.le
      linarith
    have hρX : 0 ≤ 2 * a * m * (2 * ν * rad x) := by
      have := hradx.le
      positivity
    constructor
    · -- upper sums, compared with those of the wider box `[u - 1, v + 1]`
      have hsub : succWin cand s rad (1 + η) i x ⊆
          succWin (fun _ => candBlock ((2 : ℤ) ^ blk B hB i) (u - 1) (v + 1)) s rad (1 + η) i x := by
        intro y hy
        rw [mem_succWin] at hy ⊢
        refine ⟨?_, hy.2⟩
        have hy1 := hy.1
        rw [hcand_succ i hik] at hy1
        exact candBlock_mono (by positivity) (by linarith) (by linarith) hy1
      have hcl := cand_level_sums
        (fun _ => candBlock ((2 : ℤ) ^ blk B hB i) (u - 1) (v + 1)) s rad (i := i) (x := x) hQ hg
        hH1 rfl (hscand _ _ _) hsx hM w hwnn ha.le hν0 (hradcand _ _ _) hη0 hη1 hradx
        (by linarith) (by linarith) hA hsc he₀ hA₀ hA₁ (hmax2.trans hrat) (hmax8.trans hrat)
        hJs hJ2
      dsimp only at hcl
      calc ∑ y ∈ succWin cand s rad (1 + η) i x, 2 * ν * rad y
          ≤ ∑ y ∈ succWin (fun _ => candBlock ((2 : ℤ) ^ blk B hB i) (u - 1) (v + 1)) s rad
              (1 + η) i x, 2 * ν * rad y :=
            sum_le_sum_of_subset_of_nonneg hsub
              (fun y _ _ => mul_nonneg (by positivity) (hrad0 y))
        _ ≤ (1 + ε) * (2 * a * m) * (2 * ν * rad x) := up_mono hcl.1 hρX hεL
    · intro hlo hhi
      rw [hsx] at hlo hhi
      have hcl := cand_level_sums cand s rad (i := i) (x := x) hQ hg hH1 (hcand_succ i hik)
        (hscand _ _ _) hsx hM w hwnn ha.le hν0 (hradcand _ _ _) hη0 hη1 hradx
        (by linarith) (by linarith) hA hsc he₀ hA₀ hA₁ (hmax2.trans hrat) (hmax8.trans hrat)
        hJs hJ2
      dsimp only at hcl
      exact low_mono hcl.2 hρX hεL
  -- the level sums at the root
  have hroot_sums :
      (∑ y ∈ succWin cand s rad (1 + η) 0 r, 2 * ν * rad y ≤
        (1 + ε) * (2 * a * m) * (2 * ν * rad r)) ∧
      ((1 - ε) * (2 * a * m) * (2 * ν * rad r) ≤
        ∑ y ∈ succWin cand s rad (1 - η) 0 r, 2 * ν * rad y) := by
    have hg0 := blk_ge hB hsp (i := 0) (by omega)
    have hH2 : (2 : ℤ) ≤ 2 ^ blk B hB 0 := by
      have h2g : (2 : ℝ) ≤ 2 ^ g := by linarith
      have : (2 : ℝ) ≤ 2 ^ blk B hB 0 := h2g.trans (pow_le_pow_right₀ (by norm_num) hg0)
      exact_mod_cast this
    have hηr := mul_le_mul_of_nonneg_right hη1.le hr0.le
    have hrl := root_level_sums cand s rad r hH2 (hcand_succ 0 (by omega)) (hscand _ _ _) hsr
      hrr hr0 hM w hwnn ha.le hν0 (hradcand _ _ _) hη0 hη1 (by linarith)
      (by linarith) hJpos heR0 (heR _ hg0).1 (heR _ hg0).2
    dsimp only at hrl
    have hρX : 0 ≤ 2 * a * m * (2 * ν * rad r) := by
      rw [hrr]; have := hr0.le; positivity
    exact ⟨up_mono hrl.1 hρX hεR, low_mono hrl.2 hρX hεR⟩
  have hWnn : ∀ x, 0 ≤ 2 * ν * rad x := fun x => mul_nonneg (by positivity) (hrad0 x)
  refine ⟨cand, s, rad, fun x => 2 * ν * rad x, r, η, 2 * a * m, α, β, hρ0, ?_,
    fun i _ x _ => hWnn x, hch, hdec, huniq, hE, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsr, hrr, hc₀, hr₀]
    constructor <;> linarith
  · intro x hx
    have h := (hbase x hx).1
    have := mul_le_mul_of_nonneg_right hεB (hWnn x)
    show _ ≤ (1 + ε) * (2 * ν * rad x)
    linarith
  · intro x hx
    obtain ⟨hx, hlo, hhi⟩ := hx
    have h := (hbase x hx).2 hlo hhi
    have := mul_le_mul_of_nonneg_right hεB (hWnn x)
    show (1 - ε) * (2 * ν * rad x) ≤ _
    linarith
  · intro i hi x hx
    rcases Nat.eq_zero_or_pos i with hi0 | hi0
    · subst hi0
      have hxr : x = r := by simpa [reach] using hx
      rw [hxr]
      exact hroot_sums.1
    · exact (hlevel i hi0 hi x hx).1
  · intro i hi x hx
    obtain ⟨hx, hlo, hhi⟩ := hx
    rcases Nat.eq_zero_or_pos i with hi0 | hi0
    · subst hi0
      have hxr : x = r := by simpa [reach] using hx
      rw [hxr]
      exact hroot_sums.2
    · exact (hlevel i hi0 hi x hx).2 hlo hhi
  · show (2 * a * m) ^ k * (2 * ν * rad r) / (S.card : ℝ) = (2 * a * m) ^ k
    rw [hν]
    exact root_norm hβα (by exact_mod_cast hS) (hrr.trans hr₀) k

end ConicFarey
