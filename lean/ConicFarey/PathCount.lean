import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Step 5, the path count behind the `U^±` sandwich

`phi d i x t` counts the paths of length `d` from `x` at level `i` through the successor sets
(windows `U_i^±`) whose end `y` satisfies `In (i + d) y t` (the target `θ_t` lies in `U(y)`).
* summing over targets gives exactly the recursion of `inside_out_upper/lower` (`sum_phi_succ`);
* if `θ_t` has a chain of contacts, the path count is `≥ 1` (`one_le_phi`, used with `U⁺`);
* if the windows are nested level by level and two successors cannot both contain `θ_t`
  (Step 1: one contact per block), the path count is `≤ 1` and positive only when `θ_t ∈ U(x)`
  (`phi_le_one`, used with `U⁻`).
-/

open Finset

namespace ConicFarey

variable {α β : Type*}

/-- Number of paths of length `d` from `x` at level `i` ending in a window containing `t`. -/
noncomputable def phi (succ : ℕ → α → Finset α) (In : ℕ → α → β → Prop) :
    ℕ → ℕ → α → β → ℝ
  | 0, i, x, t => by classical exact if In i x t then 1 else 0
  | d + 1, i, x, t => ∑ y ∈ succ i x, phi succ In d (i + 1) y t

variable (succ : ℕ → α → Finset α) (In : ℕ → α → β → Prop)

lemma phi_zero [∀ i x t, Decidable (In i x t)] (i : ℕ) (x : α) (t : β) :
    phi succ In 0 i x t = if In i x t then 1 else 0 := by
  simp only [phi]; congr

lemma phi_succ (d i : ℕ) (x : α) (t : β) :
    phi succ In (d + 1) i x t = ∑ y ∈ succ i x, phi succ In d (i + 1) y t := rfl

lemma phi_nonneg : ∀ d i x t, 0 ≤ phi succ In d i x t := by
  intro d
  induction d with
  | zero => intro i x t; classical rw [phi_zero]; split_ifs <;> norm_num
  | succ d ih => intro i x t; rw [phi_succ]; exact sum_nonneg (fun y _ => ih _ _ _)

/-- Summing over the targets: the count above `x` is the sum of the counts above its
successors (the `hstep` of `inside_out_upper/lower`, with equality). -/
lemma sum_phi_succ (S : Finset β) (d i : ℕ) (x : α) :
    ∑ t ∈ S, phi succ In (d + 1) i x t = ∑ y ∈ succ i x, ∑ t ∈ S, phi succ In d (i + 1) y t := by
  simp only [phi_succ]; exact sum_comm

/-- **Upper side**: a chain `f` through the successor sets ending in a window containing `t`
is counted, so the path count is at least `1`. -/
lemma one_le_phi (t : β) (f : ℕ → α) : ∀ d i,
    (∀ j, i ≤ j → j < i + d → f (j + 1) ∈ succ j (f j)) → In (i + d) (f (i + d)) t →
      1 ≤ phi succ In d i (f i) t := by
  intro d
  induction d with
  | zero =>
    intro i _ hin
    classical
    rw [phi_zero, if_pos (by simpa using hin)]
  | succ d ih =>
    intro i hf hin
    rw [phi_succ]
    have hmem : f (i + 1) ∈ succ i (f i) := hf i le_rfl (by omega)
    have hin' : In (i + 1 + d) (f (i + 1 + d)) t := by
      rw [show i + 1 + d = i + (d + 1) by omega]; exact hin
    have h1 : 1 ≤ phi succ In d (i + 1) (f (i + 1)) t :=
      ih (i + 1) (fun j h1 h2 => hf j (by omega) (by omega)) hin'
    exact h1.trans (single_le_sum (f := fun y => phi succ In d (i + 1) y t)
      (fun y _ => phi_nonneg succ In d (i + 1) y t) hmem)

/-- **Lower side**: if the windows are nested level by level (`hnest`: a successor's window
containing `t` forces the parent's) and at most one successor's window contains `t` (`huniq`),
then the path count is at most `1`, and nonzero only when `t` is in the window of `x`. -/
lemma phi_le_one (t : β)
    (hnest : ∀ j x y, y ∈ succ j x → In (j + 1) y t → In j x t)
    (huniq : ∀ j x y y', y ∈ succ j x → y' ∈ succ j x → In (j + 1) y t → In (j + 1) y' t →
      y = y') :
    ∀ d i x, phi succ In d i x t ≤ 1 ∧ (phi succ In d i x t ≠ 0 → In i x t) := by
  intro d
  induction d with
  | zero =>
    intro i x
    classical
    rw [phi_zero]
    split_ifs with h
    · exact ⟨le_rfl, fun _ => h⟩
    · exact ⟨by norm_num, fun h' => absurd rfl h'⟩
  | succ d ih =>
    intro i x
    rw [phi_succ]
    classical
    by_cases hex : ∃ y ∈ succ i x, phi succ In d (i + 1) y t ≠ 0
    · obtain ⟨y, hy, hy0⟩ := hex
      have hyin := (ih (i + 1) y).2 hy0
      have hrest : ∀ y' ∈ succ i x, y' ≠ y → phi succ In d (i + 1) y' t = 0 := by
        intro y' hy' hne
        by_contra h0
        exact hne (huniq i x y' y hy' hy ((ih (i + 1) y').2 h0) hyin)
      rw [sum_eq_single_of_mem y hy hrest]
      exact ⟨(ih (i + 1) y).1, fun _ => hnest i x y hy hyin⟩
    · simp only [not_exists, not_and, not_not] at hex
      rw [sum_eq_zero hex]
      exact ⟨by norm_num, fun h => absurd rfl h⟩

end ConicFarey
