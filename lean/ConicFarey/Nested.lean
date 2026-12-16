/-
Step 5: nested windows and the limit of the binomial moments.

Windows `U_i = [s_i - r_i, s_i + r_i]` with fast-decreasing radii `r_{i+1} ≤ η r_i`.

* `nested_forward`: `θ ∈ U_0 ∩ … ∩ U_k` implies `|s_{i+1} - s_i| ≤ (1 + η) r_i` (`s_{i+1} ∈ U_i^+`).
* `nested_backward`: `|s_{i+1} - s_i| ≤ (1 - η) r_i` for `i < k` (`s_{i+1} ∈ U_i^-`) and `θ ∈ U_k`
  imply `θ ∈ U_0 ∩ … ∩ U_k`.
* `spread_main_term`: `(1/k!) (L/(2 log 2))^k (2aW log 2 / L)^k = (aW)^k/k!`.
* `moment_limit`: if `E_L = (1 + u_L) · main + v_L` with `u_L, v_L → 0`, then `E_L → (aW)^k/k!`.
-/
import ConicFarey.RelAsymp

open Filter Topology

namespace ConicFarey

theorem nested_forward {s r : ℕ → ℝ} {θ η : ℝ} {k : ℕ}
    (hdec : ∀ i < k, r (i + 1) ≤ η * r i) (hθ : ∀ i ≤ k, |θ - s i| ≤ r i) :
    ∀ i < k, |s (i + 1) - s i| ≤ (1 + η) * r i := by
  intro i hi
  have h1 := hθ i hi.le
  have h2 := hθ (i + 1) hi
  calc |s (i + 1) - s i| = |(θ - s i) - (θ - s (i + 1))| := by ring_nf
    _ ≤ |θ - s i| + |θ - s (i + 1)| := abs_sub _ _
    _ ≤ r i + η * r i := add_le_add h1 (h2.trans (hdec i hi))
    _ = (1 + η) * r i := by ring

theorem nested_backward {s r : ℕ → ℝ} {θ η : ℝ} {k : ℕ}
    (hdec : ∀ i < k, r (i + 1) ≤ η * r i) (hstep : ∀ i < k, |s (i + 1) - s i| ≤ (1 - η) * r i)
    (hk : |θ - s k| ≤ r k) : ∀ i ≤ k, |θ - s i| ≤ r i := by
  have key : ∀ d i, i + d = k → |θ - s i| ≤ r i := by
    intro d
    induction d with
    | zero => intro i h; simp at h; subst h; exact hk
    | succ d ih =>
      intro i h
      have h1 := ih (i + 1) (by omega)
      have hd := hdec i (by omega)
      have hs := hstep i (by omega)
      calc |θ - s i| = |(θ - s (i + 1)) + (s (i + 1) - s i)| := by ring_nf
        _ ≤ |θ - s (i + 1)| + |s (i + 1) - s i| := abs_add_le _ _
        _ ≤ η * r i + (1 - η) * r i := add_le_add (h1.trans hd) hs
        _ = r i := by ring
  intro i hi
  exact key (k - i) i (by omega)

/-- The main term of Step 5: `(L/(2 log 2))^k / k!` spread sequences, each of weight
`(2aW log 2/L)^k`. -/
theorem spread_main_term {a W L : ℝ} (hL : L ≠ 0) (k : ℕ) :
    1 / (k.factorial : ℝ) * (L / (2 * Real.log 2)) ^ k * (2 * a * W * Real.log 2 / L) ^ k =
      (a * W) ^ k / k.factorial := by
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have : L / (2 * Real.log 2) * (2 * a * W * Real.log 2 / L) = a * W := by field_simp
  rw [mul_assoc, ← mul_pow, this]; ring

/-- **The binomial moments converge**: `E_L = (1 + u_L) · main + v_L → main`. -/
theorem moment_limit {ι : Type*} {F : Filter ι} {E u v : ι → ℝ} {main : ℝ}
    (hE : ∀ x, E x = (1 + u x) * main + v x) (hu : Tendsto u F (𝓝 0))
    (hv : Tendsto v F (𝓝 0)) : Tendsto E F (𝓝 main) := by
  have : Tendsto (fun x => (1 + u x) * main + v x) F (𝓝 ((1 + 0) * main + 0)) :=
    ((tendsto_const_nhds.add hu).mul tendsto_const_nhds).add hv
  simp only [add_zero, one_mul] at this
  exact this.congr (fun x => (hE x).symm)

end ConicFarey
