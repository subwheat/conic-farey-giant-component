# Lean 4: weighted Poisson lemma (Lemma 3.1)

Toolchain `leanprover/lean4:v4.37.0-rc2`, Mathlib `f1d23bf8` (same pins as the atlas).
Build: `cd lean && lake build && lake env lean CheckPoisson.lean` (axioms: `propext`,
`Classical.choice`, `Quot.sound`; no `sorry`).

## Done (no `sorry`)

| File | Statement | Role in Lemma 3.1 |
|---|---|---|
| `ConicFarey/Bonferroni.lean` | `prob_zero_tendsto_of_factorial_moments`: if `E C(Z_n,k) → μ^k/k!` for all `k`, then `P(Z_n = 0) → e^{-μ}` | final step (from moments to the law) |
| | `prob_eq_tendsto_of_factorial_moments`: same hypothesis ⇒ `P(Z_n = j) → e^{-μ} μ^j/j!` for every `j` | "converges in law to Poisson" |
| `ConicFarey/Separation.lean` | `contact_sep`: two distinct contacts with `Q₁ ≤ Q₂` have `Q₁ ≤ 2cQ₂` | Step 1, (3.1) |
| | `contact_height`: a contact of `p/q` has `Q ≤ c q` | Step 1 |
| | `contact_blocks_ne`: for `c < 1/4`, distinct contacts lie in distinct dyadic blocks | Step 1 (one contact per block) |

The probability space is a finite type with the uniform measure; no measure theory is used.

## Still to formalise (in order)

1. Definition of the contact count `Z(θ)` as a `Finset.card`, and `C(Z,k) = #` increasing
   `k`-tuples of blocks with a contact (from `contact_blocks_ne`).
2. Lattice-point count in a trapezium with error `O(perimeter)` (floor/ceil sums), primitive
   vectors by Möbius inversion, restriction to a class mod `M`.
3. Step 2 (a priori bound `O(L^{-k})`) and Step 3 (non-spread sequences contribute `O(log L/L)`).
4. Step 4: change of basis `(Q,P),(Q₀,P₀)` and the count in a thin sector, partial summation in `1/q'^2`.
5. Step 5: nested windows and the sandwich `U^±`, giving `E C(Z,k) → (aW_*)^k/k!`.
