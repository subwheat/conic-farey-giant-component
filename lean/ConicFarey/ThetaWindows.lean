import ConicFarey.Windows
import ConicFarey.Contacts

/-!
# Final glue 2: the windows of the true `θ`

Level `0` is a root `r` (the interval `J`, centre `s r`, half-length `rad r`); level `i + 1`
holds the candidates of block `i` (`cand (i + 1)`), with centre `s y = P/Q` and radius
`rad y = c w(class)/Q²`.  The target `t` is in the window of `x` when `|θ_t - s x| ≤ rad x`
(`InW`).  The successors are `succWin cand s rad (1 ± η)`.
* `theta_hup`: a chain of windows containing `θ_t`, with radii decreasing by `η` at each
  step, is counted by the `U⁺` paths (`hup` of `sandwich_count`);
* `theta_hlow`: with the same decrease and at most one candidate per block whose window
  contains `θ_t`, the `U⁻` path count is below the indicator of the event (`hlow`);
* `block_unique`: Step 1 gives that uniqueness: two reduced fractions in the same dyadic block,
  both within `c/Q²` of `θ` with `c < 1/4`, are equal.
-/

open Finset

namespace ConicFarey

variable {α β : Type*}

/-- `θ_t` lies in the window of `x`. -/
def InW (θ : β → ℝ) (s rad : α → ℝ) (_i : ℕ) (x : α) (t : β) : Prop := |θ t - s x| ≤ rad x

noncomputable instance (θ : β → ℝ) (s rad : α → ℝ) (i : ℕ) (x : α) (t : β) :
    Decidable (InW θ s rad i x t) := Classical.dec _

/-- **`hup` for `θ`.** -/
theorem theta_hup (cand : ℕ → Finset α) (s rad : α → ℝ) (θ : β → ℝ) {η : ℝ} (r : α) (k : ℕ)
    (t : β) (f : ℕ → α) (hf0 : f 0 = r) (hin : ∀ i ≤ k, |θ t - s (f i)| ≤ rad (f i))
    (hcand : ∀ i < k, f (i + 1) ∈ cand (i + 1))
    (hdec : ∀ i < k, rad (f (i + 1)) ≤ η * rad (f i)) :
    1 ≤ phi (succWin cand s rad (1 + η)) (InW θ s rad) k 0 r t := by
  rw [← hf0]
  refine one_le_phi _ _ t f k 0 (fun j _ hj => ?_) (by simpa [InW] using hin k le_rfl)
  rw [mem_succWin]
  exact ⟨hcand j (by omega), window_forward (hdec j (by omega)) (hin j (by omega))
    (hin (j + 1) (by omega))⟩

/-- **`hlow` for `θ`.** -/
theorem theta_hlow (cand : ℕ → Finset α) (s rad : α → ℝ) (θ : β → ℝ) {η : ℝ} (r : α) (k : ℕ)
    (t : β) (E : Prop) [Decidable E]
    (hdec : ∀ j x y, y ∈ cand (j + 1) → |s y - s x| ≤ (1 - η) * rad x → rad y ≤ η * rad x)
    (huniq : ∀ j y y', y ∈ cand (j + 1) → y' ∈ cand (j + 1) → |θ t - s y| ≤ rad y →
      |θ t - s y'| ≤ rad y' → y = y')
    (hE : ∀ f : ℕ → α, f 0 = r → (∀ i ≤ k, |θ t - s (f i)| ≤ rad (f i)) →
      (∀ i < k, f (i + 1) ∈ cand (i + 1)) → E) :
    phi (succWin cand s rad (1 - η)) (InW θ s rad) k 0 r t ≤ if E then 1 else 0 := by
  apply phi_le_indicator _ _ t E
  · intro j x y hy hyin
    rw [mem_succWin] at hy
    exact window_nest (hdec j x y hy.1 hy.2) hy.2 hyin
  · intro j x y y' hy hy' h1 h2
    rw [mem_succWin] at hy hy'
    exact huniq j y y' hy.1 hy'.1 h1 h2
  · intro f hf0 hin hsucc
    exact hE f hf0 hin (fun i hi => ((mem_succWin _ _ _ _ _ _ _).1 (hsucc i hi)).1)

/-- **One contact per block** (Step 1): two coprime pairs in the same dyadic block, both
within `c/Q²` of `θ` with `c < 1/4`, are equal. -/
theorem block_unique {θ c : ℝ} (hc : c < 1 / 4) {x y : ℕ × ℤ} (hx : 0 < x.1) (hy : 0 < y.1)
    (hxc : Nat.Coprime x.2.natAbs x.1) (hyc : Nat.Coprime y.2.natAbs y.1)
    (hlog : Nat.log 2 x.1 = Nat.log 2 y.1)
    (h1 : |θ - (x.2 : ℝ) / x.1| ≤ c / (x.1 : ℝ) ^ 2)
    (h2 : |θ - (y.2 : ℝ) / y.1| ≤ c / (y.1 : ℝ) ^ 2) : x = y := by
  by_contra hne
  have hne' := ne_of_reduced hx hy hxc hyc hne
  exact contact_blocks_ne hc hx hy hne' h1 h2 hlog

end ConicFarey
