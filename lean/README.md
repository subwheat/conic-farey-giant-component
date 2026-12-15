# Lean 4: weighted Poisson lemma (Lemma 3.1)

Toolchain `leanprover/lean4:v4.37.0-rc2`, Mathlib `f1d23bf8` (same pins as the atlas).
CI: `.github/workflows/lean-poisson.yml` (Mathlib cache, no `sorry`, axiom list checked).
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
| `ConicFarey/Contacts.lean` | `contacts`, `Z` (number of contacts as a `Finset.card`), `mem_contacts_iff` (the finite box contains every contact) | Step 1, definitions |
| | `block_injOn`, `choose_Z_eq_card_blocks`: `C(Z,k)` = number of `k`-sets of dyadic blocks containing a contact | Step 1, end |
| `ConicFarey/Lattice.lean` | `abs_rowCount_sub_lt`, `abs_strip_count_sub_le`, `trapezium_count`: lattice points in a sheared strip, error ≤ number of rows | Step 2a (counting in the trapezium of Step 4) |
| `ConicFarey/Primitive.lean` | `card_primitive_eq`: primitive pairs = `∑_{d ≤ D} μ(d) #{d ∣ Q, d ∣ P}` | Step 2b (Möbius) |

The probability space is a finite type with the uniform measure; no measure theory is used.

## Still to formalise (in order)

1. Combine 2a and 2b: primitive vectors of a class mod `M` in a dilated trapezium,
   main term `(6/π²)·area/#classes`, error `O(T log T)`.
2. Step 2 (a priori bound `O(L^{-k})`) and Step 3 (non-spread sequences contribute `O(log L/L)`).
3. Step 4: change of basis `(Q,P),(Q₀,P₀)` and the count in a thin sector, partial summation in `1/q'^2`.
4. Step 5: nested windows and the sandwich `U^±`, giving `E C(Z,k) → (aW_*)^k/k!`.
