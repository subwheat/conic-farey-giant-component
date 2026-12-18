import ConicFarey.Sandwich

/-!
# Step 5, the concrete windows `U^±`

Contacts at level `i` are points `x` with position `s x` and radius `rad x`; `θ_t` is in the
window of `x` when `|θ_t - s x| ≤ rad x`.  The successors of `x` in the `U^±` systems are the
candidates `y` of the next block with `|s y - s x| ≤ (1 ± η) rad x`.  With `rad y ≤ η rad x`
(spread blocks, `η = L^{-2}` in the paper):
* a chain of contacts is a `U⁺` path (`window_forward`, from `nested_forward`);
* a `U⁻` successor whose window contains `θ_t` forces the parent's window (`window_nest`);
* a nonzero `U⁻` path count gives a whole chain of windows containing `θ_t`
  (`phi_ne_zero_chain`), hence the event, hence `hlow` of `sandwich_count` (`phi_le_indicator`).
-/

open Finset

namespace ConicFarey

variable {α β : Type*}

/-- `U⁺` successors: candidates `y` with `|s y - s x| ≤ (1 + η) rad x`. -/
noncomputable def succWin (cand : ℕ → Finset α) (s rad : α → ℝ) (c : ℝ) (i : ℕ) (x : α) :
    Finset α := by
  classical exact (cand (i + 1)).filter (fun y => |s y - s x| ≤ c * rad x)

lemma mem_succWin (cand : ℕ → Finset α) (s rad : α → ℝ) (c : ℝ) (i : ℕ) (x y : α) :
    y ∈ succWin cand s rad c i x ↔ y ∈ cand (i + 1) ∧ |s y - s x| ≤ c * rad x := by
  classical
  unfold succWin; rw [mem_filter]

/-- **Upper side**: two consecutive contacts of `θ` are `U⁺`-successors. -/
lemma window_forward {s rad : α → ℝ} {η θ : ℝ} {x y : α} (hy : rad y ≤ η * rad x)
    (hx : |θ - s x| ≤ rad x) (hy' : |θ - s y| ≤ rad y) :
    |s y - s x| ≤ (1 + η) * rad x := by
  calc |s y - s x| = |(θ - s x) - (θ - s y)| := by ring_nf
    _ ≤ |θ - s x| + |θ - s y| := abs_sub _ _
    _ ≤ rad x + η * rad x := add_le_add hx (hy'.trans hy)
    _ = (1 + η) * rad x := by ring

/-- **Lower side**: a `U⁻`-successor whose window contains `θ` forces the parent's window. -/
lemma window_nest {s rad : α → ℝ} {η θ : ℝ} {x y : α} (hy : rad y ≤ η * rad x)
    (hstep : |s y - s x| ≤ (1 - η) * rad x) (hy' : |θ - s y| ≤ rad y) :
    |θ - s x| ≤ rad x := by
  calc |θ - s x| = |(θ - s y) + (s y - s x)| := by ring_nf
    _ ≤ |θ - s y| + |s y - s x| := abs_add_le _ _
    _ ≤ η * rad x + (1 - η) * rad x := add_le_add (hy'.trans hy) hstep
    _ = rad x := by ring

variable (succ : ℕ → α → Finset α) (In : ℕ → α → β → Prop)

/-- A nonzero path count yields a path along which every count is nonzero. -/
lemma phi_ne_zero_chain (t : β) : ∀ d i x, phi succ In d i x t ≠ 0 →
    ∃ f : ℕ → α, f i = x ∧ ∀ j, i ≤ j → j ≤ i + d →
      phi succ In (i + d - j) j (f j) t ≠ 0 ∧ (j < i + d → f (j + 1) ∈ succ j (f j)) := by
  intro d
  induction d with
  | zero =>
    intro i x h
    refine ⟨fun _ => x, rfl, fun j h1 h2 => ?_⟩
    have : j = i := by omega
    subst this
    exact ⟨by simpa using h, fun h' => absurd h' (by omega)⟩
  | succ d ih =>
    intro i x h
    rw [phi_succ] at h
    obtain ⟨y, hy, hy0⟩ : ∃ y ∈ succ i x, phi succ In d (i + 1) y t ≠ 0 := by
      by_contra hc
      simp only [not_exists, not_and, not_not] at hc
      exact h (sum_eq_zero hc)
    obtain ⟨f, hf0, hf⟩ := ih (i + 1) y hy0
    classical
    refine ⟨fun j => if j = i then x else f j, by simp, fun j h1 h2 => ?_⟩
    rcases Nat.eq_or_lt_of_le h1 with hji | hlt
    · subst hji
      simp only [if_true]
      refine ⟨?_, fun _ => ?_⟩
      · rw [show i + (d + 1) - i = d + 1 by omega]; exact h
      · simp only [show i + 1 ≠ i by omega, if_false, hf0]; exact hy
    · simp only [show j ≠ i by omega, if_false]
      have := hf j (by omega) (by omega)
      refine ⟨by rw [show i + (d + 1) - j = i + 1 + d - j by omega]; exact this.1, fun h3 => ?_⟩
      simp only [show j + 1 ≠ i by omega, if_false]
      exact this.2 (by omega)

/-- **`hlow` of `sandwich_count`**: with nested windows and one contact per block, the `U⁻`
path count is at most the indicator of any event implied by a chain of windows containing
`θ_t`. -/
lemma phi_le_indicator (t : β) (E : Prop) [Decidable E]
    (hnest : ∀ j x y, y ∈ succ j x → In (j + 1) y t → In j x t)
    (huniq : ∀ j x y y', y ∈ succ j x → y' ∈ succ j x → In (j + 1) y t → In (j + 1) y' t →
      y = y')
    (k : ℕ) (r : α)
    (hE : ∀ f : ℕ → α, f 0 = r → (∀ j ≤ k, In j (f j) t) → (∀ j < k, f (j + 1) ∈ succ j (f j)) →
      E) :
    phi succ In k 0 r t ≤ if E then 1 else 0 := by
  have h1 := phi_le_one succ In t hnest huniq k 0 r
  split_ifs with hEt
  · exact h1.1
  · by_contra hc
    rw [not_le] at hc
    obtain ⟨f, hf0, hf⟩ := phi_ne_zero_chain succ In t k 0 r hc.ne'
    apply hEt
    refine hE f hf0 (fun j hj => ?_) (fun j hj => (hf j (by omega) (by omega)).2 (by omega))
    exact (phi_le_one succ In t hnest huniq (0 + k - j) j (f j)).2 (hf j (by omega) (by omega)).1

end ConicFarey
