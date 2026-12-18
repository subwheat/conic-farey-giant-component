import ConicFarey.Lemma31Paper
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Brick P4: Lemma 3.1 with weights `w ≥ 0` (zeros allowed)

The paper only asks `w ≥ 0` on the primitive classes.  `lemma_3_1_paper` asks `w ≥ w₀ > 0`.
`lemma_3_1_paper_nonneg` removes this: `w` is only asked to be `≥ 0` on `primClasses M`.

Proof by comparison, at the level of the final statement:
* the values of `w` off the primitive classes play no role (`contactSet_congr_w`,
  `resN_mem_primClasses`), so `w` may be taken in `[0, W]` everywhere;
* `w_δ = max(w, δ) ≥ δ > 0`: `Z_w ≤ Z_{w_δ}`, and `Z_w ≠ Z_{w_δ}` forces a contact for the
  constant weight `δ` (`Z_compare`), whose mean tends to `6aδ/π²` (`lemma_3_1_paper` with
  `k = 1`); so `|P(Z_w = j) - P(Z_{w_δ} = j)| ≤ E Z_δ`, and `W_*(w_δ) → W_*(w)` as `δ → 0`;
* for the factorial moments: `E C(Z_w, k) ≤ E C(Z_{w_δ}, k)` from above, and
  `E C(Z_w, k) ≥ Σ_{j < T} C(j, k) P(Z_w = j)` from below, with
  `Σ_j C(j, k) e^{-μ} μ^j/j! = μ^k/k!` (`hasSum_choose_poisson`).
-/

open Finset Filter Topology

namespace ConicFarey

/-- A primitive vector has a primitive class. -/
lemma resN_mem_primClasses {M : ℕ} (hM : 0 < M) {z : ℤ × ℤ} (hz : Int.gcd z.1 z.2 = 1) :
    resN M z ∈ primClasses M := by
  rw [mem_primClasses_iff]
  refine ⟨resN_lt hM z, ?_⟩
  obtain ⟨h1, h2⟩ := resN_cast_modEq hM z
  have := gcd_M_eq (z := (((resN M z).1 : ℤ), ((resN M z).2 : ℤ))) (z' := z) h1 h2
  simp only at this
  rw [this, hz]
  exact Nat.gcd_one_left M

/-- Only the weights of coprime pairs matter. -/
lemma contactSet_congr_w {θ c : ℝ} {w w' : ℕ → ℤ → ℝ}
    (h : ∀ Q P, Nat.Coprime P.natAbs Q → w Q P = w' Q P) :
    contactSet θ c w = contactSet θ c w' := by
  ext x
  simp only [contactSet, Set.mem_ofPred_eq, IsContact]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, by rwa [← h x.1 x.2 h2]⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, by rwa [h x.1 x.2 h2]⟩

/-- Larger weights, more contacts. -/
lemma contactSet_mono_w {θ c : ℝ} {w w' : ℕ → ℤ → ℝ} (hc : 0 ≤ c)
    (h : ∀ Q P, w Q P ≤ w' Q P) : contactSet θ c w ⊆ contactSet θ c w' := by
  rintro x ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2, h3, h4.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h _ _) hc) (by positivity))⟩

lemma contactSet_finite {c W : ℝ} {w : ℕ → ℤ → ℝ} (hc : 0 ≤ c)
    (hw : ∀ Q P, 0 ≤ w Q P ∧ w Q P ≤ W) (hcw : c * W ≤ 1) {q : ℕ} {p : ℤ} (hq : 0 < q) :
    (contactSet ((p : ℝ) / q) c w).Finite := by
  rw [contactSet_eq_contacts hc hw hcw hq rfl (Nat.le_ceil _)]
  exact Finset.finite_toSet _

/-- **The comparison with `max(w, δ)`**: `Z_w ≤ Z_{max(w, δ)}`, and if they differ then the
constant weight `δ` has a contact. -/
lemma Z_compare {c δ W : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) {M : ℕ} {w : ℕ × ℕ → ℝ}
    (hw : ∀ κ, 0 ≤ w κ ∧ w κ ≤ W) (hcW : c * max W δ ≤ 1) {q : ℕ} {p : ℤ} (hq : 0 < q) :
    (contactSet ((p : ℝ) / q) c (wPair M w)).ncard ≤
        (contactSet ((p : ℝ) / q) c (wPair M (fun κ => max (w κ) δ))).ncard ∧
      ((contactSet ((p : ℝ) / q) c (wPair M w)).ncard ≠
        (contactSet ((p : ℝ) / q) c (wPair M (fun κ => max (w κ) δ))).ncard →
          1 ≤ (contactSet ((p : ℝ) / q) c (wPair M (fun _ => δ))).ncard) := by
  have hsub : contactSet ((p : ℝ) / q) c (wPair M w) ⊆
      contactSet ((p : ℝ) / q) c (wPair M (fun κ => max (w κ) δ)) :=
    contactSet_mono_w hc (fun Q P => le_max_left _ _)
  have hfin := contactSet_finite (W := max W δ) (w := wPair M (fun κ => max (w κ) δ)) hc
    (fun Q P => ⟨le_max_of_le_right hδ.le, max_le_max (hw _).2 le_rfl⟩) hcW (p := p) hq
  refine ⟨Set.ncard_le_ncard hsub hfin, fun hne => ?_⟩
  have hns : ¬ contactSet ((p : ℝ) / q) c (wPair M (fun κ => max (w κ) δ)) ⊆
      contactSet ((p : ℝ) / q) c (wPair M w) :=
    fun h => hne (by rw [Set.Subset.antisymm hsub h])
  obtain ⟨x, hx, hnx⟩ := Set.not_subset.1 hns
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have e : wPair M (fun κ => max (w κ) δ) x.1 x.2 = max (wPair M w x.1 x.2) δ := rfl
  have hlt : wPair M w x.1 x.2 < δ := by
    by_contra hge'
    have hge := not_lt.1 hge'
    apply hnx
    refine ⟨h1, h2, h3, ?_⟩
    rw [e, max_eq_left hge] at h4
    exact h4
  have hδc : IsContact ((p : ℝ) / q) c (wPair M (fun _ => δ)) x := by
    refine ⟨h1, h2, h3, ?_⟩
    rw [e, max_eq_right hlt.le] at h4
    exact h4
  have hfinδ := contactSet_finite (W := δ) (w := wPair M (fun _ => δ)) hc
    (fun Q P => ⟨hδ.le, le_rfl⟩) ((mul_le_mul_of_nonneg_left (le_max_right W δ) hc).trans hcW)
    (p := p) hq
  exact (Set.ncard_pos hfinδ).2 ⟨x, hδc⟩

/-- Two counts that differ only where `Y ≥ 1`. -/
lemma abs_card_filter_sub_le {β : Type*} (S : Finset β) (Z Z' Y : β → ℕ) (j : ℕ)
    (h : ∀ t ∈ S, Z t ≠ Z' t → 1 ≤ Y t) :
    |(((S.filter (fun t => Z t = j)).card : ℝ) - (S.filter (fun t => Z' t = j)).card)| ≤
      ∑ t ∈ S, (Y t : ℝ) := by
  rw [← sum_boole, ← sum_boole, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t ht => ?_)
  by_cases hZ : Z t = Z' t
  · rw [hZ, sub_self, abs_zero]; positivity
  · have h1 : (1 : ℝ) ≤ Y t := by exact_mod_cast h t ht hZ
    have : |((if Z t = j then (1 : ℝ) else 0) - if Z' t = j then 1 else 0)| ≤ 1 := by
      split_ifs <;> norm_num
    linarith

/-- `Σ_{j < T} C(j, k) #{Z = j} ≤ Σ_t C(Z t, k)`. -/
lemma sum_choose_card_le {β : Type*} (S : Finset β) (Z : β → ℕ) (k T : ℕ) :
    ∑ j ∈ range T, ((j.choose k : ℕ) : ℝ) * ((S.filter (fun t => Z t = j)).card : ℝ) ≤
      ∑ t ∈ S, (((Z t).choose k : ℕ) : ℝ) := by
  have e : ∀ j, ((j.choose k : ℕ) : ℝ) * ((S.filter (fun t => Z t = j)).card : ℝ) =
      ∑ t ∈ S, if Z t = j then ((j.choose k : ℕ) : ℝ) else 0 := by
    intro j
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
  simp only [e]
  rw [sum_comm]
  refine sum_le_sum fun t _ => ?_
  rw [sum_ite_eq]
  split_ifs
  exacts [le_rfl, by positivity]

/-- **The binomial moments of the Poisson law**: `Σ_j C(j, k) e^{-μ} μ^j/j! = μ^k/k!`. -/
lemma hasSum_choose_poisson (μ : ℝ) (k : ℕ) :
    HasSum (fun j : ℕ => ((j.choose k : ℕ) : ℝ) * (Real.exp (-μ) * μ ^ j / (j.factorial : ℝ)))
      (μ ^ k / (k.factorial : ℝ)) := by
  have hexp : HasSum (fun i : ℕ => μ ^ i / (i.factorial : ℝ)) (Real.exp μ) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp μ
  have h1 := hexp.mul_left (Real.exp (-μ) * μ ^ k / (k.factorial : ℝ))
  have hval : Real.exp (-μ) * μ ^ k / (k.factorial : ℝ) * Real.exp μ =
      μ ^ k / (k.factorial : ℝ) := by
    rw [mul_comm _ (Real.exp μ), ← mul_div_assoc, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_mul]
  rw [hval] at h1
  rw [← hasSum_nat_add_iff' k]
  have hz : ∑ i ∈ range k, ((i.choose k : ℕ) : ℝ) *
      (Real.exp (-μ) * μ ^ i / (i.factorial : ℝ)) = 0 :=
    sum_eq_zero fun i hi => by rw [Nat.choose_eq_zero_of_lt (mem_range.1 hi)]; simp
  rw [hz, sub_zero]
  convert h1 using 1
  funext i
  have h := Nat.add_choose_mul_factorial_mul_factorial i k
  have h' : (((i + k).choose k : ℕ) : ℝ) * (i.factorial : ℝ) * (k.factorial : ℝ) =
      ((i + k).factorial : ℝ) := by exact_mod_cast h
  have hi : (0 : ℝ) < i.factorial := by exact_mod_cast Nat.factorial_pos i
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hc : (0 : ℝ) < ((i + k).choose k : ℕ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left k i)
  rw [← h', pow_add]
  field_simp

/-- `W_*` of `max(w, δ)` tends to `W_*` of `w` as `δ = 1/(m + 1) → 0`. -/
lemma tendsto_WStar_max (M : ℕ) {w : ℕ × ℕ → ℝ} (hw : ∀ κ, 0 ≤ w κ) :
    Tendsto (fun m : ℕ => WStar M (fun κ => max (w κ) (1 / ((m : ℝ) + 1)))) atTop
      (𝓝 (WStar M w)) := by
  have h : ∀ κ, Tendsto (fun m : ℕ => max (w κ) (1 / ((m : ℝ) + 1))) atTop (𝓝 (w κ)) := by
    intro κ
    have := (tendsto_const_nhds (x := w κ)).max (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rwa [max_eq_left (hw κ)] at this
  have hs := tendsto_finsetSum (primClasses M) (fun κ _ => h κ)
  exact ((hs.const_mul (6 / Real.pi ^ 2)).div_const _)

/-- `W_*` of the constant weight `δ`. -/
lemma WStar_const {M : ℕ} (hM : 0 < M) (δ : ℝ) : WStar M (fun _ => δ) = 6 / Real.pi ^ 2 * δ := by
  have hcard : (0 : ℝ) < (primClasses M).card := by exact_mod_cast card_primClasses_pos hM
  rw [WStar, sum_const, nsmul_eq_mul]
  field_simp

/-- **Lemma 3.1 with `0 ≤ w ≤ W` everywhere (zeros allowed).** -/
theorem lemma_3_1_paper_nonneg_core {α β : ℝ} (hαβ : α < β) {M : ℕ} (hM : 0 < M) {a₀ b₀ : ℕ}
    (hab : (a₀, b₀) ∈ primClasses M) (w : ℕ × ℕ → ℝ) {W : ℝ} (hw : ∀ κ, 0 ≤ w κ ∧ w κ ≤ W)
    {a b b' : ℝ} (ha : 0 < a) (hb : 0 < b) (hbb : b < b') :
    (∀ j : ℕ, Tendsto (fun R => (((paperTargets α β M a₀ b₀ b b' R).filter
        (fun t => Zpaper M w a R t = j)).card : ℝ) / (paperTargets α β M a₀ b₀ b b' R).card)
      atTop (𝓝 (Real.exp (-(a * WStar M w)) * (a * WStar M w) ^ j / (j.factorial : ℝ)))) ∧
    (∀ k : ℕ, Tendsto (fun R => (∑ t ∈ paperTargets α β M a₀ b₀ b b' R,
        (((Zpaper M w a R t).choose k : ℕ) : ℝ)) / (paperTargets α β M a₀ b₀ b b' R).card)
      atTop (𝓝 ((a * WStar M w) ^ k / (k.factorial : ℝ)))) := by
  set S : ℝ → Finset (ℕ × ℤ) := fun R => paperTargets α β M a₀ b₀ b b' R with hSdef
  set δ : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1) with hδdef
  have hδ0 : ∀ m, 0 < δ m := fun m => by simp only [hδdef]; positivity
  have hδ1 : ∀ m, δ m ≤ 1 := fun m => by
    simp only [hδdef]; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hW0 : 0 ≤ W := (hw (0, 0)).1.trans (hw (0, 0)).2
  -- the comparison weights and their limits
  have hmax : ∀ m, ∀ κ, δ m ≤ max (w κ) (δ m) ∧ max (w κ) (δ m) ≤ max W 1 := fun m κ =>
    ⟨le_max_right _ _, max_le_max (hw κ).2 (hδ1 m)⟩
  have hpm := fun m => lemma_3_1_paper hαβ hM hab (fun κ => max (w κ) (δ m)) (hδ0 m) (hmax m)
    ha hb hbb
  have hpc := fun m => (lemma_3_1_paper hαβ hM hab (fun _ => δ m) (hδ0 m)
    (fun _ => ⟨le_rfl, le_rfl⟩) ha hb hbb).2 1
  -- eventually: positive targets, `c ≥ 0` and `c (W + 1) ≤ 1`
  have hcL : Tendsto (fun R => a / LOf R * (W + 1)) atTop (𝓝 0) := by
    have := ((tendsto_const_nhds (x := a)).div_atTop tendsto_LOf).mul_const (W + 1)
    simpa using this
  have hev : ∀ᶠ R in atTop, 0 < LOf R ∧ a / LOf R * (W + 1) ≤ 1 :=
    (tendsto_LOf.eventually_gt_atTop 0).and
      (hcL.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  have hcmp : ∀ m, ∀ᶠ R in atTop, ∀ t ∈ S R,
      Zpaper M w a R t ≤ Zpaper M (fun κ => max (w κ) (δ m)) a R t ∧
      (Zpaper M w a R t ≠ Zpaper M (fun κ => max (w κ) (δ m)) a R t →
        1 ≤ Zpaper M (fun _ => δ m) a R t) := by
    intro m
    filter_upwards [hev] with R ⟨hL, hc1⟩ t ht
    obtain ⟨⟨hq, -⟩, -⟩ := mem_sample.1 ht
    have hc : 0 ≤ a / LOf R := (div_pos ha hL).le
    have hcW : a / LOf R * max W (δ m) ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hc) hc1
      exact max_le (by linarith) (by linarith [hδ1 m])
    exact Z_compare hc (hδ0 m) hw hcW (p := t.2) (by omega)
  -- the comparison of the proportions and of the moments
  have hcP : ∀ m, ∀ᶠ R in atTop, ∀ j : ℕ,
      |(((S R).filter (fun t => Zpaper M w a R t = j)).card : ℝ) / (S R).card -
        (((S R).filter (fun t => Zpaper M (fun κ => max (w κ) (δ m)) a R t = j)).card : ℝ) /
          (S R).card| ≤
        (∑ t ∈ S R, (((Zpaper M (fun _ => δ m) a R t).choose 1 : ℕ) : ℝ)) / (S R).card := by
    intro m
    filter_upwards [hcmp m] with R hR j
    rw [← sub_div, abs_div, Nat.abs_cast]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    simp only [Nat.choose_one_right]
    exact abs_card_filter_sub_le (S R) _ _ _ j (fun t ht => (hR t ht).2)
  have hμm : Tendsto (fun m => a * WStar M (fun κ => max (w κ) (δ m))) atTop
      (𝓝 (a * WStar M w)) := (tendsto_WStar_max M (fun κ => (hw κ).1)).const_mul a
  -- Part 1: the probabilities
  have part1 : ∀ j : ℕ, Tendsto (fun R => (((S R).filter
      (fun t => Zpaper M w a R t = j)).card : ℝ) / (S R).card)
      atTop (𝓝 (Real.exp (-(a * WStar M w)) * (a * WStar M w) ^ j / (j.factorial : ℝ))) := by
    intro j
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hp : Tendsto (fun m => |Real.exp (-(a * WStar M (fun κ => max (w κ) (δ m)))) *
        (a * WStar M (fun κ => max (w κ) (δ m))) ^ j / (j.factorial : ℝ) -
        Real.exp (-(a * WStar M w)) * (a * WStar M w) ^ j / (j.factorial : ℝ)| +
        a * (6 / Real.pi ^ 2 * δ m)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m => Real.exp (-(a * WStar M (fun κ => max (w κ) (δ m)))) *
          (a * WStar M (fun κ => max (w κ) (δ m))) ^ j / (j.factorial : ℝ)) atTop
          (𝓝 (Real.exp (-(a * WStar M w)) * (a * WStar M w) ^ j / (j.factorial : ℝ))) :=
        (((Real.continuous_exp.tendsto _).comp hμm.neg).mul (hμm.pow j)).div_const _
      have h2 : Tendsto (fun m => a * (6 / Real.pi ^ 2 * δ m)) atTop (𝓝 0) := by
        have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
          (6 / Real.pi ^ 2)).const_mul a
        rw [mul_zero, mul_zero] at this
        exact this
      have := (h1.sub_const (Real.exp (-(a * WStar M w)) * (a * WStar M w) ^ j /
        (j.factorial : ℝ))).abs.add h2
      simpa using this
    obtain ⟨m, hm⟩ := (hp.eventually (gt_mem_nhds (half_pos hε))).exists
    have h1 := ((hpm m).1 j)
    have h2 := hpc m
    rw [WStar_const hM, pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h2
    filter_upwards [Metric.tendsto_nhds.1 h1 (ε / 4) (by positivity),
      Metric.tendsto_nhds.1 h2 (ε / 4) (by positivity), hcP m] with R hR1 hR2 hR3
    rw [Real.dist_eq] at hR1 hR2 ⊢
    have hR3j := hR3 j
    have hR2' := (abs_lt.1 hR2).2
    have hm' : |Real.exp (-(a * WStar M (fun κ => max (w κ) (δ m)))) *
        (a * WStar M (fun κ => max (w κ) (δ m))) ^ j / (j.factorial : ℝ) -
        Real.exp (-(a * WStar M w)) * (a * WStar M w) ^ j / (j.factorial : ℝ)| +
        a * (6 / Real.pi ^ 2 * δ m) < ε / 2 := hm
    have tri := abs_sub_le ((((S R).filter (fun t => Zpaper M w a R t = j)).card : ℝ) /
      (S R).card) ((((S R).filter (fun t => Zpaper M (fun κ => max (w κ) (δ m)) a R t =
        j)).card : ℝ) / (S R).card) (Real.exp (-(a * WStar M w)) * (a * WStar M w) ^ j /
          (j.factorial : ℝ))
    have tri2 := abs_sub_le ((((S R).filter (fun t => Zpaper M (fun κ => max (w κ) (δ m)) a R
      t = j)).card : ℝ) / (S R).card) (Real.exp (-(a * WStar M (fun κ => max (w κ) (δ m)))) *
        (a * WStar M (fun κ => max (w κ) (δ m))) ^ j / (j.factorial : ℝ))
      (Real.exp (-(a * WStar M w)) * (a * WStar M w) ^ j / (j.factorial : ℝ))
    linarith
  refine ⟨part1, fun k => ?_⟩
  -- Part 2: the factorial moments
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hser := (hasSum_choose_poisson (a * WStar M w) k).tendsto_sum_nat
  obtain ⟨T, hT⟩ := (hser.eventually (lt_mem_nhds (show (a * WStar M w) ^ k /
    (k.factorial : ℝ) - ε / 2 < (a * WStar M w) ^ k / (k.factorial : ℝ) by linarith))).exists
  have hμk : Tendsto (fun m => (a * WStar M (fun κ => max (w κ) (δ m))) ^ k /
      (k.factorial : ℝ)) atTop (𝓝 ((a * WStar M w) ^ k / (k.factorial : ℝ))) :=
    (hμm.pow k).div_const _
  obtain ⟨m, hm⟩ := (hμk.eventually (gt_mem_nhds (show (a * WStar M w) ^ k /
    (k.factorial : ℝ) < (a * WStar M w) ^ k / (k.factorial : ℝ) + ε / 2 by linarith))).exists
  have hlow : Tendsto (fun R => ∑ j ∈ range T, ((j.choose k : ℕ) : ℝ) *
      ((((S R).filter (fun t => Zpaper M w a R t = j)).card : ℝ) / (S R).card)) atTop
      (𝓝 (∑ j ∈ range T, ((j.choose k : ℕ) : ℝ) * (Real.exp (-(a * WStar M w)) *
        (a * WStar M w) ^ j / (j.factorial : ℝ)))) :=
    tendsto_finsetSum _ (fun j _ => (part1 j).const_mul _)
  filter_upwards [Metric.tendsto_nhds.1 hlow (ε / 2) (by positivity),
    Metric.tendsto_nhds.1 ((hpm m).2 k) (ε / 2) (by positivity), hcmp m] with R hR1 hR2 hR3
  rw [Real.dist_eq] at hR1 hR2 ⊢
  have hge : ∑ j ∈ range T, ((j.choose k : ℕ) : ℝ) *
      ((((S R).filter (fun t => Zpaper M w a R t = j)).card : ℝ) / (S R).card) ≤
      (∑ t ∈ S R, (((Zpaper M w a R t).choose k : ℕ) : ℝ)) / (S R).card := by
    simp only [← mul_div_assoc]
    rw [← sum_div]
    exact div_le_div_of_nonneg_right (sum_choose_card_le (S R) _ k T) (Nat.cast_nonneg _)
  have hle : (∑ t ∈ S R, (((Zpaper M w a R t).choose k : ℕ) : ℝ)) / (S R).card ≤
      (∑ t ∈ S R, (((Zpaper M (fun κ => max (w κ) (δ m)) a R t).choose k : ℕ) : ℝ)) /
        (S R).card := by
    refine div_le_div_of_nonneg_right (sum_le_sum fun t ht => ?_) (Nat.cast_nonneg _)
    exact_mod_cast Nat.choose_le_choose k (hR3 t ht).1
  have hR1' := (abs_lt.1 hR1).1
  have hR2' := (abs_lt.1 hR2).2
  rw [abs_sub_lt_iff]
  constructor <;> linarith


/-- **Lemma 3.1 of the paper, with its hypotheses on the weights**: `w ≥ 0` on the primitive
classes mod `M` (zeros allowed, no other condition).  As `R → ∞`, for the uniform target of
`paperTargets` (`bR ≤ q < b'R`, `p/q ∈ [α, β)`, class `κ₀`) and `Z = Zpaper` (all the
contacts, radius `a w/(L Q²)`, `L = 2 log R`): `P(Z = j) → e^{-aW_*}(aW_*)^j/j!` and
`E C(Z, k) → (aW_*)^k/k!`. -/
theorem lemma_3_1_paper_nonneg {α β : ℝ} (hαβ : α < β) {M : ℕ} (hM : 0 < M) {a₀ b₀ : ℕ}
    (hab : (a₀, b₀) ∈ primClasses M) (w : ℕ × ℕ → ℝ) (hw : ∀ κ ∈ primClasses M, 0 ≤ w κ)
    {a b b' : ℝ} (ha : 0 < a) (hb : 0 < b) (hbb : b < b') :
    (∀ j : ℕ, Tendsto (fun R => (((paperTargets α β M a₀ b₀ b b' R).filter
        (fun t => Zpaper M w a R t = j)).card : ℝ) / (paperTargets α β M a₀ b₀ b b' R).card)
      atTop (𝓝 (Real.exp (-(a * WStar M w)) * (a * WStar M w) ^ j / (j.factorial : ℝ)))) ∧
    (∀ k : ℕ, Tendsto (fun R => (∑ t ∈ paperTargets α β M a₀ b₀ b b' R,
        (((Zpaper M w a R t).choose k : ℕ) : ℝ)) / (paperTargets α β M a₀ b₀ b b' R).card)
      atTop (𝓝 ((a * WStar M w) ^ k / (k.factorial : ℝ)))) := by
  classical
  set w' : ℕ × ℕ → ℝ := fun κ => if κ ∈ primClasses M then w κ else 0 with hw'def
  have hw' : ∀ κ, 0 ≤ w' κ ∧ w' κ ≤ ∑ κ ∈ primClasses M, w κ := by
    intro κ
    simp only [hw'def]
    split_ifs with hκ
    · exact ⟨hw κ hκ, single_le_sum (fun i hi => hw i hi) hκ⟩
    · exact ⟨le_rfl, sum_nonneg (fun i hi => hw i hi)⟩
  have hZ : ∀ R t, Zpaper M w' a R t = Zpaper M w a R t := by
    intro R t
    unfold Zpaper
    rw [contactSet_congr_w]
    intro Q P hcop
    have hg : Int.gcd ((Q : ℤ), P).1 ((Q : ℤ), P).2 = 1 := by
      simp only [Int.gcd_eq_natAbs, Int.natAbs_natCast]
      exact Nat.Coprime.symm hcop
    simp only [wPair, hw'def, resN_mem_primClasses hM hg, ite_true]
  have hWs : WStar M w' = WStar M w := by
    unfold WStar
    congr 2
    exact sum_congr rfl (fun κ hκ => by simp only [hw'def, hκ, ite_true])
  obtain ⟨h1, h2⟩ := lemma_3_1_paper_nonneg_core hαβ hM hab w' hw' ha hb hbb
  simp only [hZ, hWs] at h1 h2
  exact ⟨h1, h2⟩

end ConicFarey
