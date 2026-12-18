import ConicFarey.TiltedArea
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Brick Q4: primitive points of a class under a curve `q² g(p/q) ≤ T` (Lemma 2.3, conic arcs)

For `g` continuous on `[α, β]`, `g ≥ m > 0` and `|g s - g t| ≤ K|s - t|`, the number of primitive
points `(q, p)` of a class mod `M` with `α ≤ p/q < β` and `q² g(p/q) ≤ T` satisfies
`#/T → (6/π²)/(2 #classes) · ∫_α^β dθ/g(θ)` (`tendsto_conicRegion`).  The area of the region is
`T/2 · ∫ dθ/g`: in the coordinates `(q, θ)`, `dq dp = q dq dθ`.

Proof as in `Tilted.lean`: the angle is cut into `J` pieces; on a piece `g` lies between
`g(tᵢ) ± Kh`, so the region lies between two sectors `q ≤ √(T/g)` (`le_card_conicRegion`,
`card_conicRegion_le`), whose densities are known (`tendsto_primClassSector_sqrt`); the two
Riemann sums frame the integral within `O(K(β - α)²/(J m²))`.
-/

open Finset Filter Topology

namespace ConicFarey

/-- Primitive points of class `(a, b)` mod `M` with `α ≤ p/q < β` and `q² g(p/q) ≤ T`. -/
noncomputable def conicRegion (g : ℝ → ℝ) (α β T : ℝ) (M a : ℕ) (b : ℤ) : Finset (ℕ × ℤ) :=
  (primClassSector α β ⌊T⌋₊ M a b).filter fun x => (x.1 : ℝ) ^ 2 * g ((x.2 : ℝ) / x.1) ≤ T

lemma slope_mem {α β : ℝ} {x : ℕ × ℤ} (h1 : 1 ≤ x.1) (h3 : α * x.1 ≤ x.2)
    (h4 : (x.2 : ℝ) < β * x.1) : (x.2 : ℝ) / x.1 ∈ Set.Icc α β := by
  have hq : (0 : ℝ) < x.1 := by exact_mod_cast h1
  exact ⟨(le_div_iff₀ hq).2 h3, ((div_lt_iff₀ hq).2 h4).le⟩

lemma mem_conicRegion {g : ℝ → ℝ} {α β m T : ℝ} (hm : 0 < m)
    (hg : ∀ θ ∈ Set.Icc α β, m ≤ g θ) (hT : 1 ≤ m * T) {M a : ℕ} {b : ℤ} {x : ℕ × ℤ} :
    x ∈ conicRegion g α β T M a b ↔
      (1 ≤ x.1 ∧ α * x.1 ≤ x.2 ∧ (x.2 : ℝ) < β * x.1 ∧
        (x.1 : ℝ) ^ 2 * g ((x.2 : ℝ) / x.1) ≤ T) ∧
        (x.1 ≡ a [MOD M] ∧ x.2 ≡ b [ZMOD M]) ∧ Nat.gcd x.2.natAbs x.1 = 1 := by
  rw [conicRegion, mem_filter, mem_primClassSector]
  constructor
  · rintro ⟨⟨⟨h1, -, h3, h4⟩, hc, hp⟩, h5⟩
    exact ⟨⟨h1, h3, h4, h5⟩, hc, hp⟩
  · rintro ⟨⟨h1, h3, h4, h5⟩, hc, hp⟩
    refine ⟨⟨⟨h1, ?_, h3, h4⟩, hc, hp⟩, h5⟩
    apply Nat.le_floor
    have hq : (1 : ℝ) ≤ x.1 := by exact_mod_cast h1
    have hgm := hg _ (slope_mem h1 h3 h4)
    have hT0 : 0 < T := by
      by_contra h
      have : m * T ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm.le (not_lt.1 h)
      linarith
    have h6 : (x.1 : ℝ) ^ 2 * m ≤ T :=
      le_trans (mul_le_mul_of_nonneg_left hgm (by positivity)) h5
    by_contra hc'
    have hlt : T < x.1 := not_le.1 hc'
    have h7 : T ^ 2 < (x.1 : ℝ) ^ 2 := by nlinarith
    have h8 : T ^ 2 * m < (x.1 : ℝ) ^ 2 * m := mul_lt_mul_of_pos_right h7 hm
    have h9 : T ≤ T ^ 2 * m := by nlinarith
    linarith

lemma card_conicRegion_split {g : ℝ → ℝ} {α t β m T : ℝ} (hm : 0 < m)
    (hg : ∀ θ ∈ Set.Icc α β, m ≤ g θ) (hT : 1 ≤ m * T) (hαt : α ≤ t) (htβ : t ≤ β)
    {M a : ℕ} {b : ℤ} :
    (conicRegion g α β T M a b).card =
      (conicRegion g α t T M a b).card + (conicRegion g t β T M a b).card := by
  have hg1 : ∀ θ ∈ Set.Icc α t, m ≤ g θ := fun θ hθ => hg θ ⟨hθ.1, hθ.2.trans htβ⟩
  have hg2 : ∀ θ ∈ Set.Icc t β, m ≤ g θ := fun θ hθ => hg θ ⟨hαt.trans hθ.1, hθ.2⟩
  rw [← card_union_of_disjoint]
  · congr 1
    ext x
    simp only [mem_union, mem_conicRegion hm hg hT, mem_conicRegion hm hg1 hT,
      mem_conicRegion hm hg2 hT]
    constructor
    · rintro ⟨⟨h1, h3, h4, h5⟩, hc, hp⟩
      by_cases h : (x.2 : ℝ) < t * x.1
      · exact Or.inl ⟨⟨h1, h3, h, h5⟩, hc, hp⟩
      · exact Or.inr ⟨⟨h1, by linarith, h4, h5⟩, hc, hp⟩
    · rintro (⟨⟨h1, h3, h4, h5⟩, hc, hp⟩ | ⟨⟨h1, h3, h4, h5⟩, hc, hp⟩)
      · refine ⟨⟨h1, h3, ?_, h5⟩, hc, hp⟩
        have : (0 : ℝ) ≤ x.1 := by positivity
        nlinarith
      · refine ⟨⟨h1, ?_, h4, h5⟩, hc, hp⟩
        have : (0 : ℝ) ≤ x.1 := by positivity
        nlinarith
  · rw [disjoint_left]
    intro x hx hx'
    rw [mem_conicRegion hm hg1 hT] at hx
    rw [mem_conicRegion hm hg2 hT] at hx'
    linarith [hx.1.2.2.1, hx'.1.2.1]

lemma card_conicRegion_sum {g : ℝ → ℝ} {α β m T h : ℝ} (hm : 0 < m)
    (hg : ∀ θ ∈ Set.Icc α β, m ≤ g θ) (hT : 1 ≤ m * T) (hh : 0 ≤ h) {M a : ℕ} {b : ℤ}
    (k : ℕ) (hk : α + k * h ≤ β) :
    (conicRegion g α (α + k * h) T M a b).card =
      ∑ i ∈ range k, (conicRegion g (α + i * h) (α + ((i : ℝ) + 1) * h) T M a b).card := by
  induction k with
  | zero =>
    have hαβ : α ≤ β := by simpa using hk
    simp only [Nat.cast_zero, zero_mul, add_zero, range_zero, sum_empty]
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_conicRegion hm (fun θ hθ => hg θ ⟨hθ.1, hθ.2.trans hαβ⟩) hT] at hx
    linarith [hx.1.2.1, hx.1.2.2.1]
  | succ k ih =>
    have e : α + ((k + 1 : ℕ) : ℝ) * h = α + ((k : ℝ) + 1) * h := by push_cast; ring
    have hk' : α + k * h ≤ β := by rw [e] at hk; nlinarith
    rw [sum_range_succ, ← ih hk', e,
      card_conicRegion_split (α := α) (t := α + k * h) (β := α + ((k : ℝ) + 1) * h) hm
        (fun θ hθ => hg θ ⟨hθ.1, hθ.2.trans (e ▸ hk)⟩) hT
        (by have : (0 : ℝ) ≤ k * h := by positivity
            linarith) (by nlinarith)]

/-- Lower sector: below `q ≤ √(T/G)` with `g ≤ G`. -/
lemma le_card_conicRegion {g : ℝ → ℝ} {α β m T G : ℝ} (hm : 0 < m)
    (hg : ∀ θ ∈ Set.Icc α β, m ≤ g θ) (hG : ∀ θ ∈ Set.Icc α β, g θ ≤ G) (hT : 1 ≤ m * T)
    {M a : ℕ} {b : ℤ} :
    (primClassSector α β ⌊Real.sqrt (T / G)⌋₊ M a b).card ≤
      (conicRegion g α β T M a b).card := by
  refine card_le_card fun x hx => ?_
  rw [mem_primClassSector] at hx
  obtain ⟨⟨h1, h2, h3, h4⟩, hc, hp⟩ := hx
  rw [mem_conicRegion hm hg hT]
  refine ⟨⟨h1, h3, h4, ?_⟩, hc, hp⟩
  have hθ := slope_mem h1 h3 h4
  have hG0 : 0 < G := lt_of_lt_of_le hm ((hg _ hθ).trans (hG _ hθ))
  have hT0 : 0 ≤ T := by
    by_contra h
    have : m * T ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm.le (not_le.1 h).le
    linarith
  have hq : (x.1 : ℝ) ≤ Real.sqrt (T / G) :=
    le_trans (Nat.cast_le.2 h2) (Nat.floor_le (Real.sqrt_nonneg _))
  have hq2 : (x.1 : ℝ) ^ 2 ≤ T / G := by
    calc (x.1 : ℝ) ^ 2 ≤ (Real.sqrt (T / G)) ^ 2 := pow_le_pow_left₀ (by positivity) hq 2
      _ = T / G := Real.sq_sqrt (by positivity)
  have h5 : (x.1 : ℝ) ^ 2 * G ≤ T := by rwa [le_div_iff₀ hG0] at hq2
  calc (x.1 : ℝ) ^ 2 * g ((x.2 : ℝ) / x.1) ≤ (x.1 : ℝ) ^ 2 * G :=
        mul_le_mul_of_nonneg_left (hG _ hθ) (by positivity)
    _ ≤ T := h5

/-- Upper sector: above `q ≤ √(T/G)` with `G ≤ g`. -/
lemma card_conicRegion_le {g : ℝ → ℝ} {α β m T G : ℝ} (hm : 0 < m)
    (hg : ∀ θ ∈ Set.Icc α β, m ≤ g θ) (hG0 : 0 < G) (hG : ∀ θ ∈ Set.Icc α β, G ≤ g θ)
    (hT : 1 ≤ m * T) {M a : ℕ} {b : ℤ} :
    (conicRegion g α β T M a b).card ≤
      (primClassSector α β ⌊Real.sqrt (T / G)⌋₊ M a b).card := by
  refine card_le_card fun x hx => ?_
  rw [mem_conicRegion hm hg hT] at hx
  obtain ⟨⟨h1, h3, h4, h5⟩, hc, hp⟩ := hx
  rw [mem_primClassSector]
  refine ⟨⟨h1, ?_, h3, h4⟩, hc, hp⟩
  apply Nat.le_floor
  have hθ := slope_mem h1 h3 h4
  have h6 : (x.1 : ℝ) ^ 2 * G ≤ T :=
    le_trans (mul_le_mul_of_nonneg_left (hG _ hθ) (by positivity)) h5
  have hq2 : (x.1 : ℝ) ^ 2 ≤ T / G := by rwa [le_div_iff₀ hG0]
  rw [show (x.1 : ℝ) = Real.sqrt ((x.1 : ℝ) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
  exact Real.sqrt_le_sqrt hq2

lemma tendsto_floor_sqrt {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℝ => ⌊Real.sqrt (T / c)⌋₊) atTop atTop :=
  tendsto_nat_floor_atTop.comp (Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_div_const hc))

lemma tendsto_floor_sqrt_sq_div {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℝ => (⌊Real.sqrt (T / c)⌋₊ : ℝ) ^ 2 / T) atTop (𝓝 (1 / c)) := by
  have hs : Tendsto (fun T : ℝ => c * Real.sqrt (T / c)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_div_const hc)).const_mul_atTop hc
  have hlow : Tendsto (fun T : ℝ => 1 / c - 2 / (c * Real.sqrt (T / c))) atTop (𝓝 (1 / c)) := by
    have := (tendsto_const_nhds (x := (1 / c : ℝ))).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hs)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop c] with T hT
    set s := Real.sqrt (T / c) with hsdef
    have hs1 : 1 ≤ s := Real.one_le_sqrt.2 (by rwa [le_div_iff₀ hc, one_mul])
    have hTs : T = c * s ^ 2 := by
      rw [hsdef, Real.sq_sqrt (div_nonneg (hc.le.trans hT) hc.le)]; field_simp
    have hn2 : s - 1 ≤ (⌊s⌋₊ : ℝ) := by have := Nat.lt_floor_add_one s; linarith
    have key : (s - 1) ^ 2 ≤ (⌊s⌋₊ : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hn2 2
    rw [hTs, le_div_iff₀ (by positivity)]
    have e : (1 / c - 2 / (c * s)) * (c * s ^ 2) = s ^ 2 - 2 * s := by
      field_simp
    rw [e]; nlinarith
  · filter_upwards [eventually_ge_atTop c] with T hT
    set s := Real.sqrt (T / c) with hsdef
    have hs1 : 1 ≤ s := Real.one_le_sqrt.2 (by rwa [le_div_iff₀ hc, one_mul])
    have hTs : T = c * s ^ 2 := by
      rw [hsdef, Real.sq_sqrt (div_nonneg (hc.le.trans hT) hc.le)]; field_simp
    have hn1 : (⌊s⌋₊ : ℝ) ≤ s := Nat.floor_le (by linarith)
    have key : (⌊s⌋₊ : ℝ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) hn1 2
    rw [hTs, div_le_div_iff₀ (by positivity) hc]
    nlinarith

/-- The density of a class in the sector `q ≤ √(T/c)`, per unit of `T`. -/
lemma tendsto_primClassSector_sqrt {α β c : ℝ} (hαβ : α ≤ β) (hc : 0 < c) {M a : ℕ} {b : ℤ}
    (hM : 0 < M) (hab : Nat.Coprime (Nat.gcd a b.natAbs) M) :
    Tendsto (fun T => ((primClassSector α β ⌊Real.sqrt (T / c)⌋₊ M a b).card : ℝ) / T) atTop
      (𝓝 ((β - α) / 2 * (6 / Real.pi ^ 2) / (primClasses M).card * (1 / c))) := by
  have h1 := (tendsto_primClassSector_six hαβ hM hab).comp (tendsto_floor_sqrt hc)
  have h2 := h1.mul (tendsto_floor_sqrt_sq_div hc)
  refine h2.congr' ?_
  filter_upwards [(tendsto_floor_sqrt hc).eventually_ge_atTop 1, eventually_gt_atTop 0]
    with T hn hT
  simp only [Function.comp]
  have hn' : (⌊Real.sqrt (T / c)⌋₊ : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ ⌊Real.sqrt (T / c)⌋₊ := by exact_mod_cast hn
    linarith
  field_simp


/-- Lower envelope of `g` on the `i`-th of `J` pieces. -/
noncomputable def gLo (g : ℝ → ℝ) (m K α β : ℝ) (J i : ℕ) : ℝ :=
  max m (g (α + i * ((β - α) / J)) - K * ((β - α) / J))

/-- Upper envelope of `g` on the `i`-th of `J` pieces. -/
noncomputable def gHi (g : ℝ → ℝ) (K α β : ℝ) (J i : ℕ) : ℝ :=
  g (α + i * ((β - α) / J)) + K * ((β - α) / J)

/-- The lower sum of sector counts (`J` pieces, `q ≤ √(T/gHi)`). -/
noncomputable def loSum (g : ℝ → ℝ) (K α β T : ℝ) (J M a : ℕ) (b : ℤ) : ℕ :=
  ∑ i ∈ range J, (primClassSector (α + i * ((β - α) / J)) (α + ((i : ℝ) + 1) * ((β - α) / J))
    ⌊Real.sqrt (T / gHi g K α β J i)⌋₊ M a b).card

/-- The upper sum of sector counts (`J` pieces, `q ≤ √(T/gLo)`). -/
noncomputable def upSum (g : ℝ → ℝ) (m K α β T : ℝ) (J M a : ℕ) (b : ℤ) : ℕ :=
  ∑ i ∈ range J, (primClassSector (α + i * ((β - α) / J)) (α + ((i : ℝ) + 1) * ((β - α) / J))
    ⌊Real.sqrt (T / gLo g m K α β J i)⌋₊ M a b).card

lemma piece_sub {α β : ℝ} (hαβ : α ≤ β) {J i : ℕ} (hJ : 0 < J) (hi : i < J) :
    α ≤ α + i * ((β - α) / J) ∧ α + i * ((β - α) / J) ≤ α + ((i : ℝ) + 1) * ((β - α) / J) ∧
      α + ((i : ℝ) + 1) * ((β - α) / J) ≤ β := by
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  have hh : 0 ≤ (β - α) / J := div_nonneg (by linarith) hJR.le
  have hiJ : (i : ℝ) + 1 ≤ J := by exact_mod_cast hi
  have h0 : (0 : ℝ) ≤ i * ((β - α) / J) := by positivity
  have h1 : ((i : ℝ) + 1) * ((β - α) / J) ≤ J * ((β - α) / J) :=
    mul_le_mul_of_nonneg_right hiJ hh
  have e : (J : ℝ) * ((β - α) / J) = β - α := by field_simp
  refine ⟨by linarith, by nlinarith, by linarith⟩

lemma piece_bounds {g : ℝ → ℝ} {α β m K : ℝ} (hαβ : α ≤ β) (hK : 0 ≤ K)
    (hg : ∀ θ ∈ Set.Icc α β, m ≤ g θ)
    (hLip : ∀ s ∈ Set.Icc α β, ∀ t ∈ Set.Icc α β, |g s - g t| ≤ K * |s - t|) {J i : ℕ}
    (hJ : 0 < J) (hi : i < J) :
    ∀ θ ∈ Set.Icc (α + i * ((β - α) / J)) (α + ((i : ℝ) + 1) * ((β - α) / J)),
      m ≤ g θ ∧ gLo g m K α β J i ≤ g θ ∧ g θ ≤ gHi g K α β J i := by
  intro θ hθ
  obtain ⟨p1, p2, p3⟩ := piece_sub hαβ hJ hi
  have hθ' : θ ∈ Set.Icc α β := ⟨p1.trans hθ.1, hθ.2.trans p3⟩
  have ht : α + i * ((β - α) / J) ∈ Set.Icc α β := ⟨p1, p2.trans p3⟩
  have hL := hLip θ hθ' _ ht
  have hd : |θ - (α + i * ((β - α) / J))| ≤ (β - α) / J := by
    rw [abs_le]; constructor <;> nlinarith [hθ.1, hθ.2]
  have hK' : |g θ - g (α + i * ((β - α) / J))| ≤ K * ((β - α) / J) :=
    hL.trans (mul_le_mul_of_nonneg_left hd hK)
  rw [abs_le] at hK'
  refine ⟨hg θ hθ', max_le (hg θ hθ') (by linarith), ?_⟩
  unfold gHi; linarith

/-- The sandwich for `J` pieces. -/
lemma conicRegion_sandwich {g : ℝ → ℝ} {α β m K T : ℝ} (hαβ : α ≤ β) (hm : 0 < m)
    (hK : 0 ≤ K) (hg : ∀ θ ∈ Set.Icc α β, m ≤ g θ)
    (hLip : ∀ s ∈ Set.Icc α β, ∀ t ∈ Set.Icc α β, |g s - g t| ≤ K * |s - t|) {J : ℕ}
    (hJ : 0 < J) (hT : 1 ≤ m * T) {M a : ℕ} {b : ℤ} :
    loSum g K α β T J M a b ≤ (conicRegion g α β T M a b).card ∧
      (conicRegion g α β T M a b).card ≤ upSum g m K α β T J M a b := by
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  have hh : 0 ≤ (β - α) / J := div_nonneg (by linarith) hJR.le
  have hβ : α + (J : ℝ) * ((β - α) / J) = β := by
    have e : (J : ℝ) * ((β - α) / J) = β - α := by field_simp
    linarith
  have hsum := card_conicRegion_sum (g := g) (M := M) (a := a) (b := b) hm hg hT hh J hβ.le
  rw [hβ] at hsum
  rw [hsum, loSum, upSum]
  constructor
  · refine sum_le_sum fun i hi => ?_
    have hb := piece_bounds hαβ hK hg hLip hJ (mem_range.1 hi)
    exact le_card_conicRegion hm (fun θ hθ => (hb θ hθ).1) (fun θ hθ => (hb θ hθ).2.2) hT
  · refine sum_le_sum fun i hi => ?_
    have hb := piece_bounds hαβ hK hg hLip hJ (mem_range.1 hi)
    exact card_conicRegion_le hm (fun θ hθ => (hb θ hθ).1)
      (lt_of_lt_of_le hm (le_max_left _ _)) (fun θ hθ => (hb θ hθ).2.1) hT

/-- **Lemma 2.3 for a region bounded by an arc `q² g(p/q) = T`**: the primitive points of a
class mod `M` with `α ≤ p/q < β` and `q² g(p/q) ≤ T` number
`~ (6/π²)/(2#classes) · T ∫_α^β dθ/g`. -/
theorem tendsto_conicRegion {g : ℝ → ℝ} {α β m K : ℝ} (hαβ : α < β) (hm : 0 < m) (hK : 0 ≤ K)
    (hcont : ContinuousOn g (Set.Icc α β)) (hg : ∀ θ ∈ Set.Icc α β, m ≤ g θ)
    (hLip : ∀ s ∈ Set.Icc α β, ∀ t ∈ Set.Icc α β, |g s - g t| ≤ K * |s - t|)
    {M a : ℕ} {b : ℤ} (hM : 0 < M) (hab : Nat.Coprime (Nat.gcd a b.natAbs) M) :
    Tendsto (fun T => ((conicRegion g α β T M a b).card : ℝ) / T) atTop
      (𝓝 (6 / Real.pi ^ 2 / (2 * (primClasses M).card) * ∫ θ in α..β, 1 / g θ)) := by
  set c₆ := 6 / Real.pi ^ 2 / ((primClasses M).card : ℝ) with hc₆
  have hcl : (0 : ℝ) < (primClasses M).card := by exact_mod_cast card_primClasses_pos hM
  have hc₆0 : 0 < c₆ := by have := Real.pi_pos; positivity
  set L := 6 / Real.pi ^ 2 / (2 * (primClasses M).card) * ∫ θ in α..β, 1 / g θ with hL
  have hinv : ContinuousOn (fun θ => 1 / g θ) (Set.Icc α β) :=
    continuousOn_const.div hcont (fun θ hθ => (lt_of_lt_of_le hm (hg θ hθ)).ne')
  -- the facts for `J` pieces
  have facts : ∀ J : ℕ, 0 < J →
      (∀ᶠ T in atTop, ((loSum g K α β T J M a b : ℕ) : ℝ) / T ≤
          ((conicRegion g α β T M a b).card : ℝ) / T ∧
        ((conicRegion g α β T M a b).card : ℝ) / T ≤ ((upSum g m K α β T J M a b : ℕ) : ℝ) / T) ∧
      Tendsto (fun T => ((loSum g K α β T J M a b : ℕ) : ℝ) / T) atTop
        (𝓝 (∑ i ∈ range J, (β - α) / J / 2 * c₆ * (1 / gHi g K α β J i))) ∧
      Tendsto (fun T => ((upSum g m K α β T J M a b : ℕ) : ℝ) / T) atTop
        (𝓝 (∑ i ∈ range J, (β - α) / J / 2 * c₆ * (1 / gLo g m K α β J i))) ∧
      ∑ i ∈ range J, (β - α) / J / 2 * c₆ * (1 / gHi g K α β J i) ≤ L ∧
      L ≤ ∑ i ∈ range J, (β - α) / J / 2 * c₆ * (1 / gLo g m K α β J i) ∧
      ∑ i ∈ range J, (β - α) / J / 2 * c₆ * (1 / gLo g m K α β J i) -
        ∑ i ∈ range J, (β - α) / J / 2 * c₆ * (1 / gHi g K α β J i) ≤
          c₆ * K * (β - α) ^ 2 / (J * m ^ 2) := by
    intro J hJ
    have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
    set h := (β - α) / J with hhdef
    have hh : 0 ≤ h := div_nonneg (by linarith) hJR.le
    have hLo : ∀ i, m ≤ gLo g m K α β J i := fun i => le_max_left _ _
    have hHi : ∀ i, i < J → gLo g m K α β J i ≤ gHi g K α β J i := by
      intro i hi
      have hb := piece_bounds hαβ.le hK hg hLip hJ hi _ ⟨le_rfl, (piece_sub hαβ.le hJ hi).2.1⟩
      exact hb.2.1.trans hb.2.2
    have hpiece_lim : ∀ (G : ℕ → ℝ), (∀ i, i < J → 0 < G i) →
        Tendsto (fun T => ((∑ i ∈ range J, (primClassSector (α + i * h)
          (α + ((i : ℝ) + 1) * h) ⌊Real.sqrt (T / G i)⌋₊ M a b).card : ℕ) : ℝ) / T) atTop
          (𝓝 (∑ i ∈ range J, h / 2 * c₆ * (1 / G i))) := by
      intro G hG
      have : (fun T => ((∑ i ∈ range J, (primClassSector (α + i * h)
          (α + ((i : ℝ) + 1) * h) ⌊Real.sqrt (T / G i)⌋₊ M a b).card : ℕ) : ℝ) / T) =
          fun T => ∑ i ∈ range J, ((primClassSector (α + i * h)
            (α + ((i : ℝ) + 1) * h) ⌊Real.sqrt (T / G i)⌋₊ M a b).card : ℝ) / T := by
        funext T; push_cast; rw [sum_div]
      rw [this]
      refine tendsto_finsetSum _ fun i hi => ?_
      have hlim := tendsto_primClassSector_sqrt (α := α + i * h) (β := α + ((i : ℝ) + 1) * h)
        (by nlinarith) (hG i (mem_range.1 hi)) hM hab
      convert hlim using 2
      rw [hc₆]; ring
    refine ⟨?_, hpiece_lim _ (fun i hi => lt_of_lt_of_le hm ((hLo i).trans (hHi i hi))),
      hpiece_lim _ (fun i _ => lt_of_lt_of_le hm (hLo i)), ?_⟩
    · filter_upwards [eventually_ge_atTop (1 / m)] with T hT
      have hT' : 1 ≤ m * T := by rwa [div_le_iff₀ hm, mul_comm] at hT
      have hT0 : 0 ≤ T := le_trans (by positivity) hT
      obtain ⟨h1, h2⟩ := conicRegion_sandwich (M := M) (a := a) (b := b) hαβ.le hm hK hg hLip
        hJ hT'
      exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast h1) hT0,
        div_le_div_of_nonneg_right (by exact_mod_cast h2) hT0⟩
    -- the integral between the two Riemann sums
    have hint : ∀ i, i < J → IntervalIntegrable (fun θ => 1 / g θ) MeasureTheory.volume
        (α + i * h) (α + ((i : ℝ) + 1) * h) := by
      intro i hi
      obtain ⟨p1, p2, p3⟩ := piece_sub hαβ.le hJ hi
      exact (hinv.mono (Set.Icc_subset_Icc p1 p3)).intervalIntegrable_of_Icc p2
    have hsplit : ∫ θ in α..β, 1 / g θ =
        ∑ i ∈ range J, ∫ θ in (α + i * h)..(α + ((i : ℝ) + 1) * h), 1 / g θ := by
      have := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => α + k * h)
        (f := fun θ => 1 / g θ) (μ := MeasureTheory.volume) (n := J)
        (fun k hk => by simpa [add_mul] using hint k hk)
      have e2 : α + (J : ℝ) * h = β := by
        have e : (J : ℝ) * ((β - α) / J) = β - α := by field_simp
        simp only [hhdef]; linarith
      simp only [Nat.cast_zero, zero_mul, add_zero] at this
      rw [e2] at this
      rw [← this]
      refine sum_congr rfl fun i _ => ?_
      push_cast; ring_nf
    have hpb : ∀ i, i < J →
        h * (1 / gHi g K α β J i) ≤ ∫ θ in (α + i * h)..(α + ((i : ℝ) + 1) * h), 1 / g θ ∧
        ∫ θ in (α + i * h)..(α + ((i : ℝ) + 1) * h), 1 / g θ ≤ h * (1 / gLo g m K α β J i) := by
      intro i hi
      obtain ⟨-, p2, -⟩ := piece_sub hαβ.le hJ hi
      have hb := piece_bounds hαβ.le hK hg hLip hJ hi
      have ew : (α + ((i : ℝ) + 1) * h) - (α + i * h) = h := by ring
      constructor
      · have := intervalIntegral.integral_mono_on p2 intervalIntegrable_const (hint i hi)
          (fun θ hθ => one_div_le_one_div_of_le (lt_of_lt_of_le hm (hb θ hθ).1) (hb θ hθ).2.2)
        rwa [intervalIntegral.integral_const, ew, smul_eq_mul] at this
      · have := intervalIntegral.integral_mono_on p2 (hint i hi) intervalIntegrable_const
          (fun θ hθ => one_div_le_one_div_of_le (lt_of_lt_of_le hm (hLo i)) (hb θ hθ).2.1)
        rwa [intervalIntegral.integral_const, ew, smul_eq_mul] at this
    have hLsum : L = ∑ i ∈ range J, c₆ / 2 *
        ∫ θ in (α + i * h)..(α + ((i : ℝ) + 1) * h), 1 / g θ := by
      rw [hL, hsplit, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [hc₆]; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hLsum]
      refine sum_le_sum fun i hi => ?_
      have := (hpb i (mem_range.1 hi)).1
      have e : h / 2 * c₆ * (1 / gHi g K α β J i) = c₆ / 2 * (h * (1 / gHi g K α β J i)) := by
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_left this (by positivity)
    · rw [hLsum]
      refine sum_le_sum fun i hi => ?_
      have := (hpb i (mem_range.1 hi)).2
      have e : h / 2 * c₆ * (1 / gLo g m K α β J i) =
          c₆ / 2 * (h * (1 / gLo g m K α β J i)) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left this (by positivity)
    · rw [← sum_sub_distrib]
      have hterm : ∀ i ∈ range J, h / 2 * c₆ * (1 / gLo g m K α β J i) -
          h / 2 * c₆ * (1 / gHi g K α β J i) ≤ h / 2 * c₆ * (2 * K * h / m ^ 2) := by
        intro i hi
        have hi' := mem_range.1 hi
        have h1 := hLo i
        have h2 := hHi i hi'
        have h3 : gHi g K α β J i - gLo g m K α β J i ≤ 2 * K * h := by
          unfold gHi gLo
          have := le_max_right m (g (α + i * ((β - α) / J)) - K * ((β - α) / J))
          linarith
        have hm2 : 0 < gLo g m K α β J i := lt_of_lt_of_le hm h1
        have h4 : 1 / gLo g m K α β J i - 1 / gHi g K α β J i ≤ 2 * K * h / m ^ 2 := by
          rw [div_sub_div _ _ hm2.ne' (lt_of_lt_of_le hm2 h2).ne']
          rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
          have hprod : m ^ 2 ≤ gLo g m K α β J i * gHi g K α β J i := by nlinarith
          have hK2 : 0 ≤ 2 * K * h := by positivity
          nlinarith
        have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ h / 2 * c₆ by positivity)
        linarith [mul_sub (h / 2 * c₆) (1 / gLo g m K α β J i) (1 / gHi g K α β J i)]
      refine (sum_le_sum hterm).trans ?_
      rw [sum_const, card_range, nsmul_eq_mul, hhdef]
      apply le_of_eq
      field_simp
  -- the squeeze
  rw [tendsto_order]
  have hgap : ∀ ε > 0, ∃ J : ℕ, 0 < J ∧ c₆ * K * (β - α) ^ 2 / (J * m ^ 2) < ε := by
    intro ε hε
    obtain ⟨J, hJ⟩ := exists_nat_gt (c₆ * K * (β - α) ^ 2 / (m ^ 2 * ε))
    have hJ0 : (0 : ℝ) < J := lt_of_le_of_lt (by positivity) hJ
    refine ⟨J, by exact_mod_cast hJ0, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hJ
    nlinarith
  constructor
  · intro A hA
    obtain ⟨J, hJ, hgJ⟩ := hgap (L - A) (by linarith)
    obtain ⟨hev, hlo, -, hLoL, hLUp, hgp⟩ := facts J hJ
    have hlt : A < ∑ i ∈ range J, (β - α) / J / 2 * c₆ * (1 / gHi g K α β J i) := by linarith
    filter_upwards [hev, hlo.eventually (lt_mem_nhds hlt)] with T h1 h2
    exact lt_of_lt_of_le h2 h1.1
  · intro A hA
    obtain ⟨J, hJ, hgJ⟩ := hgap (A - L) (by linarith)
    obtain ⟨hev, -, hup, hLoL, hLUp, hgp⟩ := facts J hJ
    have hlt : ∑ i ∈ range J, (β - α) / J / 2 * c₆ * (1 / gLo g m K α β J i) < A := by linarith
    filter_upwards [hev, hup.eventually (gt_mem_nhds hlt)] with T h1 h2
    exact lt_of_le_of_lt h1.2 h2

end ConicFarey
