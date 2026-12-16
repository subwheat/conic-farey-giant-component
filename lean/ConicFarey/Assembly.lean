/-
Glue, part 1: the assembly of Steps 3 and 5.

`E C(Z,k)` is a sum over sequences of blocks, split into spread sequences `Sp` and the others `NS`.
If every spread sequence contributes `(1 + O(ε)) m` uniformly (Step 5, with `ε → 0`), if
`#Sp · m → main` (count of spread sequences times the main weight) and if the non-spread sequences
contribute `→ 0` (Step 3), then `E C(Z,k) → main` (`assembly_limit`). With `spread_main_term`,
`main = (aW)^k/k!`.
-/
import ConicFarey.Nested

open Finset Filter Topology

namespace ConicFarey

theorem assembly_limit {ι α : Type*} {F : Filter ι} (Sp NS : ι → Finset α) (c : ι → α → ℝ)
    (m ε : ι → ℝ) {main : ℝ}
    (hunif : ∀ x, ∀ σ ∈ Sp x, |c x σ - m x| ≤ ε x * m x) (hε : Tendsto ε F (𝓝 0))
    (hcount : Tendsto (fun x => ((Sp x).card : ℝ) * m x) F (𝓝 main))
    (hns : Tendsto (fun x => ∑ σ ∈ NS x, c x σ) F (𝓝 0)) :
    Tendsto (fun x => ∑ σ ∈ Sp x, c x σ + ∑ σ ∈ NS x, c x σ) F (𝓝 main) := by
  -- the spread part is within `ε · #Sp · m` of `#Sp · m`
  have hdiff : ∀ x, |∑ σ ∈ Sp x, c x σ - ((Sp x).card : ℝ) * m x| ≤
      |ε x| * |((Sp x).card : ℝ) * m x| := by
    intro x
    have e : ∑ σ ∈ Sp x, c x σ - ((Sp x).card : ℝ) * m x = ∑ σ ∈ Sp x, (c x σ - m x) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    rw [e]
    calc |∑ σ ∈ Sp x, (c x σ - m x)| ≤ ∑ σ ∈ Sp x, |c x σ - m x| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ σ ∈ Sp x, ε x * m x := sum_le_sum (hunif x)
      _ = ε x * (((Sp x).card : ℝ) * m x) := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ |ε x * (((Sp x).card : ℝ) * m x)| := le_abs_self _
      _ = |ε x| * |((Sp x).card : ℝ) * m x| := abs_mul _ _
  have hεa : Tendsto (fun x => |ε x|) F (𝓝 0) := by simpa using hε.abs
  have hbound : Tendsto (fun x => |ε x| * |((Sp x).card : ℝ) * m x|) F (𝓝 (0 * |main|)) :=
    hεa.mul hcount.abs
  rw [zero_mul] at hbound
  have hd : Tendsto (fun x => ∑ σ ∈ Sp x, c x σ - ((Sp x).card : ℝ) * m x) F (𝓝 0) :=
    squeeze_zero_norm (fun x => by simpa [Real.norm_eq_abs] using hdiff x) hbound
  have hsp : Tendsto (fun x => ∑ σ ∈ Sp x, c x σ) F (𝓝 main) := by
    have := hd.add hcount
    simp only [sub_add_cancel, zero_add] at this
    exact this
  simpa using hsp.add hns

end ConicFarey
