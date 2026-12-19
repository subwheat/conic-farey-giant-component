# Giant-component thresholds for Farey-type graphs on a conic family of rationals

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25415907.svg)](https://doi.org/10.5281/zenodo.25415907)

Julien Tournier — preprint v1.0.1, December 2026. Archived on Zenodo, concept DOI [10.5281/zenodo.25415907](https://doi.org/10.5281/zenodo.25415907), which always resolves to the latest version.

Fractions `a/c` with `c = a + b`, `gcd(a, b) = 1`, `c` odd, `5 ∤ abc`, and first trace
`c² − 2(b − a)² = ±S u²`, joined when `|ac' − a'c| ≤ K`. The paper proves the density and joint
limit law of the family, connectivity for every `K = o(X)`, a weighted Poisson law for contacts
(an adaptation of Hensley's law for large partial quotients), the threshold law
`N_S K_r log X / X² → F_σ⁻¹(r)`, the `√2` and `30°` corollaries for positive traces, and an exact
criterion for determinants between residue classes. Second-order behaviour and the rank law under
further folds are stated as conjectures.

The proofs of §§2–6 are formalised in Lean 4 with Mathlib (`lean/`, no `sorry`, standard axioms only,
checked in CI on every push). Not formalised: the error terms `O(√X log X)` of §2, the law of the
degree in Theorem 4.2 beyond `V(K)/N_S(X) → F_σ(ν_S λ)` (all that the threshold uses), and the
real-analyticity in Proposition 2.2. Appendix B of the paper lists the formal statements; details in
`lean/README.md`.

## Layout
- `paper/main.tex`, `paper/main.pdf` — the article; `paper/gen/` — tables generated from `data/`.
- `scripts/fibre.py` — two independent generators of the family (direct and parametric).
- `scripts/thresholds.py` — exact component thresholds (pruned traversal + union–find).
- `scripts/constants.py` — `J±`, `W*`, `ν_S`, `F±⁻¹`, `λ_r`, `I_r`.
- `scripts/classes.py` — class criterion against enumeration; `K_min ≤ 5S`.
- `scripts/connectivity_check.py` — numerical check of the connectivity proposition.
- `scripts/make_numbers.py` — writes `paper/gen/*.tex`.
- `scripts/figures.py` — writes `paper/fig/*.pdf` and the data behind them (`data/fig_*.csv`).
- `lean/` — Lean 4 formalisation (Lean v4.37.0-rc2, Mathlib `f1d23bf8`); `lean/CheckPoisson.lean`
  prints the axioms of 431 declarations.
- `data/` — outputs; `SHA256SUMS` — fingerprints.

## Reproduce
```
pip install -r requirements.txt
make check      # ~15 s
make data       # ~10 min (thresholds up to X = 3·10^6)
make tables pdf sums
make lean       # Lean proofs (needs elan; downloads the Mathlib cache, then ~7 800 jobs)
```
Rows at `X = 10^7` and `3·10^7` in Table 2 come from the atlas C++ code and are not re-run here.

## Licences
Code: MIT (`LICENSE`). Manuscript and figures: CC BY 4.0.
