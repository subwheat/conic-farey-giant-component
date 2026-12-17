import ConicFarey.PoissonSandwich
import ConicFarey.ThetaWindows

/-!
# Brick 4b-i: the Step 5 sandwich for the windows of the true `θ`

`theta_sandwich` feeds the windows of `θ` (`succWin`, `InW`) into `sandwich_rel`:
* `hup` from a chain of windows with radii decreasing by `η` (`theta_hup`),
* `hlow` from the nesting of windows and one contact per block (`theta_hlow`),
* the level sums and the base counts with one common error `ε`.

The errors are merged: the base error of `ratio_bounds` is `2e/(1-e)` (`base_of_ratio`), and
`max` of errors tending to `0` tends to `0` (`tendsto_max_err`).
-/

open Finset Filter Topology

namespace ConicFarey

variable {α β : Type*}

/-- **Brick 4b-i: the sandwich for `θ`.** -/
theorem theta_sandwich (S : Finset β) (E : β → Prop) [DecidablePred E] (cand : ℕ → Finset α)
    (s rad : α → ℝ) (θ : β → ℝ) (w : α → ℝ) (r : α) {k : ℕ} {η ε ρ Bk : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hρ : 0 ≤ ρ) (hw : ∀ x, 0 ≤ w x) (hS : 0 < S.card)
    (hBk : 0 ≤ Bk)
    (hchain : ∀ t ∈ S, E t → ∃ f : ℕ → α, f 0 = r ∧ (∀ i ≤ k, |θ t - s (f i)| ≤ rad (f i)) ∧
      (∀ i < k, f (i + 1) ∈ cand (i + 1)) ∧ (∀ i < k, rad (f (i + 1)) ≤ η * rad (f i)))
    (hdec : ∀ j x y, y ∈ cand (j + 1) → |s y - s x| ≤ (1 - η) * rad x → rad y ≤ η * rad x)
    (huniq : ∀ t ∈ S, ∀ j y y', y ∈ cand (j + 1) → y' ∈ cand (j + 1) → |θ t - s y| ≤ rad y →
      |θ t - s y'| ≤ rad y' → y = y')
    (hE : ∀ t ∈ S, ∀ f : ℕ → α, f 0 = r → (∀ i ≤ k, |θ t - s (f i)| ≤ rad (f i)) →
      (∀ i < k, f (i + 1) ∈ cand (i + 1)) → E t)
    (hbaseP : ∀ x, ((S.filter (fun t => InW θ s rad k x t)).card : ℝ) ≤ (1 + ε) * w x)
    (hbaseM : ∀ x, (1 - ε) * w x ≤ ((S.filter (fun t => InW θ s rad k x t)).card : ℝ))
    (hsumP : ∀ i < k, ∀ x, ∑ y ∈ succWin cand s rad (1 + η) i x, w y ≤ (1 + ε) * ρ * w x)
    (hsumM : ∀ i < k, ∀ x, (1 - ε) * ρ * w x ≤ ∑ y ∈ succWin cand s rad (1 - η) i x, w y)
    (hnorm : ρ ^ k * w r / S.card = Bk) :
    |((S.filter E).card : ℝ) / S.card - Bk| ≤ ((1 + ε) ^ (k + 1) - 1) * Bk := by
  refine sandwich_rel S E (succWin cand s rad (1 + η)) (succWin cand s rad (1 - η))
    (InW θ s rad) (InW θ s rad) w r hε hε1 hρ hw hS hBk ?_ ?_ hbaseP hbaseM hsumP hsumM hnorm
  · intro t ht hEt
    obtain ⟨f, hf0, hin, hcand, hd⟩ := hchain t ht hEt
    exact theta_hup cand s rad θ r k t f hf0 hin hcand hd
  · intro t ht
    exact theta_hlow cand s rad θ r k t (E t) hdec (huniq t ht) (hE t ht)

/-- The base error of `ratio_bounds` as one symmetric error `2e/(1-e)`. -/
lemma base_of_ratio {NU W e : ℝ} (hW : 0 ≤ W) (he : 0 ≤ e) (he1 : e < 1)
    (h : NU ≤ (1 + 2 * e / (1 - e)) * W ∧ (1 - 2 * e / (1 + e)) * W ≤ NU) :
    NU ≤ (1 + 2 * e / (1 - e)) * W ∧ (1 - 2 * e / (1 - e)) * W ≤ NU := by
  refine ⟨h.1, le_trans ?_ h.2⟩
  apply mul_le_mul_of_nonneg_right _ hW
  have h1 : 0 < 1 - e := by linarith
  have h2 : 0 < 1 + e := by linarith
  have : 2 * e / (1 + e) ≤ 2 * e / (1 - e) :=
    div_le_div_of_nonneg_left (by linarith) h1 (by linarith)
  linarith

lemma tendsto_ratio_err {ι : Type*} {F : Filter ι} {e : ι → ℝ} (he : Tendsto e F (𝓝 0)) :
    Tendsto (fun n => 2 * e n / (1 - e n)) F (𝓝 0) := by
  have : Tendsto (fun n => 2 * e n / (1 - e n)) F (𝓝 (2 * 0 / (1 - 0))) :=
    (tendsto_const_nhds.mul he).div (tendsto_const_nhds.sub he) (by norm_num)
  simpa using this

lemma tendsto_max_err {ι : Type*} {F : Filter ι} {a b : ι → ℝ} (ha : Tendsto a F (𝓝 0))
    (hb : Tendsto b F (𝓝 0)) : Tendsto (fun n => max (a n) (b n)) F (𝓝 0) := by
  simpa using ha.max hb

end ConicFarey
