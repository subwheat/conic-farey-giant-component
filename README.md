# Giant-component thresholds for Farey-type graphs on a conic family of rationals

Julien Tournier — preprint draft v0.3.1, December 2026 (private; one external reading done, two more planned).

Fractions `a/c` with `c = a + b`, `gcd(a, b) = 1`, `c` odd, `5 ∤ abc`, and first trace
`c² − 2(b − a)² = ±S u²`, joined when `|ac' − a'c| ≤ K`. The paper proves the density and joint
limit law of the family, connectivity for every `K = o(X)`, a weighted Poisson law for contacts
(an adaptation of Hensley's law for large partial quotients), the threshold law
`N_S K_r log X / X² → F_σ⁻¹(r)`, the `√2` and `30°` corollaries for positive traces, and an exact
criterion for determinants between residue classes. Second-order behaviour and the rank law under
further folds are stated as conjectures.

## Layout
- `paper/main.tex`, `paper/main.pdf` — the article; `paper/gen/` — tables generated from `data/`.
- `scripts/fibre.py` — two independent generators of the family (direct and parametric).
- `scripts/thresholds.py` — exact component thresholds (pruned traversal + union–find).
- `scripts/constants.py` — `J±`, `W*`, `ν_S`, `F±⁻¹`, `λ_r`, `I_r`.
- `scripts/classes.py` — class criterion against enumeration; `K_min ≤ 5S`.
- `scripts/connectivity_check.py` — numerical check of the connectivity proposition.
- `scripts/make_numbers.py` — writes `paper/gen/*.tex`.
- `scripts/figures.py` — writes `paper/fig/*.pdf` and the data behind them (`data/fig_*.csv`).
- `data/` — outputs; `SHA256SUMS` — fingerprints.

## Reproduce
```
pip install -r requirements.txt
make check      # ~15 s
make data       # ~10 min (thresholds up to X = 3·10^6)
make tables pdf sums
```
Rows at `X = 10^7` and `3·10^7` in Table 2 come from the atlas C++ code and are not re-run here.

## Licences
Code: MIT (`LICENSE`). Manuscript and figures: CC BY 4.0.
