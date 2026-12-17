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
| `ConicFarey/Sector.lean` | `sector α β n` = `{(q,p) : 1 ≤ q ≤ n, αq ≤ p < βq}`; `abs_card_sector_sub_le`: `|#sector − (β−α)n(n+1)/2| ≤ n`; `card_primitive_sector`: primitive points = `∑_{d ≤ n} μ(d) #sector(⌊n/d⌋)` | 2a + 2b in a sector |
| `ConicFarey/Density.lean` | `tendsto_primitive_sector`: `#primitive/n² → (β−α)/2 · ∑ μ(d)/d²` | density of primitive pairs |
| `ConicFarey/ClassCount.lean` | `abs_card_classSector_sub_le`: points of a class `(a, b)` mod `M` in a sector number `(β−α)n²/(2M²) + O(n)`, uniformly in the class | 2a for a class mod `M` |
| `ConicFarey/ClassDensity.lean` | `tendsto_dilate_sum` (general Möbius-type limit); `tendsto_primClassSector_six`: for a primitive class mod `M`, `#primitive/n² → (β−α)/2 · (6/π²) / #{primitive classes mod M}` | Lemma 2.4 (lattice count) in a sector, as a limit |
| `ConicFarey/Uniform.lean` | `abs_card_primClassSector_sub_le`: for `n ≥ 1`, `|#primitive of class (a,b) − (β−α)/2 · (6/π²)/#classes · n²| ≤ (B+2A) n (1 + log n) + B n + A n`, `A = (β−α)/(2M²)`, `B = 1 + 3(β−α)` | Lemma 2.4 for sectors, error `O(n log n)` uniform in `α, β` |
| `ConicFarey/Basis.lean` | `exists_basis` (`QP₀ − PQ₀ = 1`, `0 ≤ Q₀ < Q`); `toNew (m,n) = m(Q,P) + n(Q₀,P₀)` and its inverse; `cross_toNew`: `Qp' − Pq' = n`; `abs_slope_le_iff`: `|p'/q' − P/Q| ≤ u ⟺ |n| ≤ uQq'`; `gcd_toNew` (primitivity kept); `card_primitive_class_toOld` (counts of a class transported) | Step 4, change of basis |
| `ConicFarey/Tilted.lean` | `tilted`: primitive points of a class with `α m ≤ n < β m`, `m + γ n ≤ X` (the Step 4 region after the change of basis, `γ = Q₀/Q`); `tilted_sandwich`: with `K` angular pieces, squeezed between sums of sector counts; `tilted_bounds`: explicit two-sided bounds `∑ (c h N±ᵢ² ∓ err(N±ᵢ))`, `c = (6/π²)/(2#classes)` | Step 4, count in the thin region |
| `ConicFarey/TiltedArea.lean` | `abs_card_tilted_sub_le`: `|#tilted − c X² V| ≤ c X² γ(β−α)²/(K m₀³) + 2c(β−α)X/m₀ + K·err(X/m₀)`, `V = (β−α)/((1+γα)(1+γβ))`, `m₀ = 1+γα` (area by telescoping, no integral) | Step 4: relative error `o(1)` once `T ≥ L⁴` |
| `ConicFarey/Window.lean` | `abs_sum_wt_window_sub_le`: over the window `X₁ < m + γn ≤ X₂`, `|∑ 1/(m+γn)² − 2cV log(X₂/X₁)| ≤ cVJ(ρ−ρ⁻¹)² + ∑ⱼ (e(Xⱼ)+e(Xⱼ₊₁))/Xⱼ²`, geometric slices `Xⱼ = X₁ρʲ` (no integral: `1 − ρ⁻² ≤ 2 log ρ ≤ ρ² − 1`) | Step 4, partial summation in `1/q'²`, (4.3) for one class |
| `ConicFarey/ClassSum.lean` | `abs_classSum_sub_le`: `|∑_κ w(κ) · (window sum of class κ) − W* V log(X₂/X₁)| ≤ (∑ w) · E`, `W* = (6/π²)(∑ w)/#classes` | (4.3) in the `(m, n)` plane |
| `ConicFarey/Bridge.lean` | `sum_classPerm`: the change of basis permutes the primitive classes mod `M` (`∑ w` unchanged); `windowSum_eq`: `1/(m+γn)² = Q²/q'²`; `mem_img`: image points are primitive, of class `toNew κ`, with `QX₁ < q' ≤ QX₂`; `abs_weighted_q_sum_sub_le`: (4.3) in the `(q', p')` coordinates | Step 4, back to the original lattice |
| `ConicFarey/Angle.lean` | `mem_img_iff`: with angle `[A(a₁), A(a₂))`, `A(a) = aQ²/(1 − aQQ₀)`, the counted set is exactly {primitive `(q',p')` of class `toNew κ`, `QX₁ < q' ≤ QX₂`, `p'/q' − P/Q ∈ [a₁, a₂)`} | Step 4: the region of the paper, `p'/q' ∈ U` |
| `ConicFarey/ErrorBound.lean` | `errW_le`: `errW ≤ cV · 4(X₂/X₁ − 1)²/J + 2J · errT(X₂)/X₁²` (Bernoulli for `ρ`, monotonicity of `errT`) | Step 4: the error of (4.3) in simple terms |
| `ConicFarey/RelError.lean` | `errW_rel_le`: with `X₂ = 2X`, `errW ≤ cV (4/J + 2J R)`, `R = 4γD(1+γβ)/(K m²) + 4(1+γβ)/X + 2K(1+γβ)(1+4D/K)(2+log(2X/m))/(cDX)` | Step 4: explicit relative error of (4.3) (main term `2 log 2 · cV`) |
| `ConicFarey/RelAsymp.lean` | `errW_sqrt_le`: `K = 1`, `L = s²`, `D = 1/L`, `s ≤ J ≤ 2s`, `X ≥ L⁴` give `errW ≤ cV · C/√L`, `C = 4 + 16Γ(1+ΓB) + 224(1+ΓB)/c` | Step 4: relative error of (4.3) is `O(L^{-1/2})`, uniformly in the window |
| `ConicFarey/Neighbour.lean` | `card_sol_le`: solutions of `p'Q − Pq' = e`, `a ≤ q' < b`, number ≤ `(b−a)/Q + 1` (coset of `ℤ(Q,P)`); `card_close_le`: neighbours `0 < |p'/q' − P/Q| ≤ δ`, `H' ≤ q' < 2H'`, number ≤ `2E(H'/Q + 1)` when `δQ·2H' ≤ E` | Step 2: one link of the a priori bound |
| `ConicFarey/Chain.lean` | `card_chains_le`: chains `x₀ ∈ S₀`, `x_{i+1} ∈ succ_i(x_i)` number ≤ `#S₀ ∏ B_i`; `card_link_le`: with `H ≤ Q < 2H`, `H' ≥ LH`, `δ = 2c/(LH²)`, a link has ≤ `4(8c+1)(H'/H)²/L` choices | Step 2: the product behind `E(H_1,…,H_k) ≪ L^{-k}` |
| `ConicFarey/Apriori.lean` | `card_chains_apriori`: first set `≤ C₁H₀²`, links `≤ A(H_{i+1}/H_i)²/L` give chains `≤ C₁A^kH_k²/L^k` (telescoping); `apriori_ratio_le`: divided by `≥ c₀H_k²` targets, `≤ (C₁/c₀)(A/L)^k` | Step 2: (eq:apriori), `E ≪ L^{-k}` |
| `ConicFarey/Spread.lean` | `card_chains_one_short`: one link with ≤ `g` choices, the others ≤ `N`, gives ≤ `#S₀ · g · N^{n−1}`; `nonspread_total_le`: `(k+1)gN^{k−1}` sequences times `C/L^k` is ≤ `(k+1)Cg/L` when `N ≤ L` | Step 3: non-spread sequences contribute `O(log L/L)` |
| `ConicFarey/Nested.lean` | `nested_forward` / `nested_backward`: with `r_{i+1} ≤ ηr_i`, `θ ∈ ∩U_i` ⇒ `s_{i+1} ∈ U_i^+`, and `s_{i+1} ∈ U_i^-`, `θ ∈ U_k` ⇒ `θ ∈ ∩U_i`; `spread_main_term`: `(1/k!)(L/2log2)^k(2aW log2/L)^k = (aW)^k/k!`; `moment_limit` | Step 5: sandwich `U^±` and the limit of `E C(Z,k)` |
| `ConicFarey/Assembly.lean` | `assembly_limit`: spread sequences each `(1+O(ε))m` uniformly, `#Sp·m → main`, non-spread part `→ 0` ⇒ the sum over all sequences `→ main` | Glue, part 1: Steps 3 and 5 combined |
| `ConicFarey/Exchange.lean` | `avg_card_powersetCard`: `avg #(k-subsets of the occupied blocks) = Σ_B P(B occupied)`; `moment_tendsto_of_blocks`: with Steps 3 and 5 on the `k`-sets of blocks, `avg C(Z,k) → main`, in the form used by the Bonferroni brick | Glue, part 2a: exchange of sums |
| `ConicFarey/SpreadCount.lean` | `card_nonspread_le`: at most `3gN^{k−1}` `k`-sets of blocks are not spread; `spread_count_tendsto`: `N/L → λ`, `g/L → 0` give `#spread · (c/L)^k → (λc)^k/k!` | Glue, part 2b (i): `hcount` of `moment_tendsto_of_blocks` |
| `ConicFarey/Reduction.lean` | `binomial_moment_tendsto`: Step 2 (`P(B) ≤ C/L^k` for every `k`-set of blocks) and Step 5 (`P(B) = (1+O(ε))(c/L)^k` for spread ones) give `E C(Z,k) → (λc)^k/k!`; `poisson_law`: then `P(Z = j) → e^{−λc}(λc)^j/j!`; `poisson_parameter`: `λc = aW` | Glue, part 2b (ii): the lemma reduced to two estimates on `θ` |
| `ConicFarey/ChainOf.lean` | `card_le_chains`: targets that end a chain are at most `#chains`; `contact_step_le`: two contacts are within `r + r'`; `avg_occupied_le`: `P(B occupied) ≤ (C₁/c₀)(A/L)^k` when every such `θ` ends a chain and `#Ω ≥ c₀H_k²` | Glue, part 2b (iii-a): Step 2 for the random `θ` |
| `ConicFarey/FirstBlock.lean` | `card_firstBlock_le`: pairs `H ≤ Q < 2H`, `u ≤ P/Q ≤ v` number ≤ `(2(v−u)+1)H²`; `sample`: primitive `(q,p)` of class `(a,b)`, `α ≤ p/q < β`, `n₁ < q ≤ n₂`; `sample_card_tendsto`: `#sample/R² → K(b₂² − b₁²)`; `sample_card_eventually_ge`: `#Ω ≥ c₀R²` | Glue, part 2b (iii-b): first block and size of the sample space |
| `ConicFarey/Links.lean` | `linkSet`: successors of a primitive `(Q,P)` of block `H` in block `H'` within `δ`; `mem_linkSet`: the next contact is a successor; `card_linkSet_le`: `≤ 4(8c+1)(H'/H)²/L` for every `x` | Glue, part 2b (iii-c): successor sets of Step 2 |
| `ConicFarey/LastLink.lean` | `targetSet`: targets `(q,p)`, `a ≤ q < b`, within `δ` of the last contact; `mem_targetSet`; `card_targetSet_le`: `≤ 4(4c+1)(b/H)²/L` when `LH ≤ b` | Glue, part 2b (iii-d): last link of Step 2 |
| `ConicFarey/ContactLinks.lean` | `contact_mem_linkSet` / `contact_mem_targetSet`: consecutive contacts of `θ`, and the target, lie in the successor sets with `δ = 2κ/(LH²)`; `contact_ratio` / `contact_ratio_last`: occupied blocks are `L/(4κ)`-separated | Glue, part 2b (iii-e): the contacts of `θ` form a chain |
| `ConicFarey/AprioriTheta.lean` | `apriori_theta`: among targets `t` in a window (`#S ≥ c₀b²`), the share whose `θ = t₂/t₁` has a contact in each of `k` given dyadic blocks is `≤ (2(β−α+2)+1)/c₀ · (48κ/L)^k` | Glue, part 2b (iii-f): `hapriori` for the true `θ` |
| `ConicFarey/InsideOut.lean` | `inside_out_upper` / `inside_out_lower`: if the count above a contact is bounded by the sum over its successors and the successors' radii sum to `(1 ± ε)ρ` times its own, then the count is `(1 ± ε)^{k−i+1} ρ^{k−i} w`; `squeeze_rel`: squeezed between the `U⁻` and `U⁺` counts gives relative error `(1+ε)^{m+1} − 1 → 0` | Step 5, inside-out induction (first piece of `hunif`) |
| `ConicFarey/PathCount.lean` | `phi`: number of paths through the windows `U_i^±` ending in a window that contains `θ_t`; `sum_phi_succ`: summed over targets it satisfies the recursion of `InsideOut`; `one_le_phi`: a chain of contacts gives `≥ 1` (upper count, `U⁺`); `phi_le_one`: nested windows plus one contact per block give `≤ 1`, nonzero only if `θ_t ∈ U(x)` (lower count, `U⁻`) | Step 5, the `U^±` sandwich (second piece of `hunif`) |
| `ConicFarey/Sandwich.lean` | `sandwich_count`: with `U⁺` paths covering every target that has a contact in each block, `U⁻` path counts below the indicator, last windows holding `(1 ± ε) w` targets and Step 4's block sums `(1 ± ε) ρ w`, the number of such targets is `ρ^k w(root)` up to relative error `(1+ε)^{k+1} − 1` | Step 5 assembled (third piece of `hunif`) |
| `ConicFarey/Windows.lean` | `succWin`: successors with `|s y − s x| ≤ (1 ± η) rad x`; `window_forward`: consecutive contacts are `U⁺`-successors; `window_nest`: a `U⁻`-successor containing `θ` forces the parent's window; `phi_ne_zero_chain`, `phi_le_indicator`: the `U⁻` path count is below the event's indicator (`hlow` of `sandwich_count`) | Step 5, concrete windows (fourth piece of `hunif`) |
| `ConicFarey/BlockSum.lean` | `blockSet`: all primitive points of the window, every class at once; `mem_blockSet_iff`: they are exactly the primitive `(q', p')` with `Q X₁ < q' ≤ Q X₂` and `a₁ ≤ p'/q' − P/Q < a₂`; `abs_blockSum_sub_le`: (4.3) as one sum of `w(class)/q'²` over the window | Step 4 in the form used by Step 5 (fifth piece of `hunif`) |
| `ConicFarey/MoebiusTwo.lean` | `cMoeb_eq`: `∑ μ(d)/d² = 6/π²` (from `L(1,2)L(μ,2) = 1` and `ζ(2) = π²/6`); `tendsto_primitive_sector_six`: limit `(β−α)/2 · 6/π²` | the constant `6/π²` |

The probability space is a finite type with the uniform measure; no measure theory is used.

## Still to formalise (in order)

1. Step 2, glue: the contacts of `θ` written as chains (first block `O(H_1²)`, targets `≍ R²`).
2. Final glue: `hunif` for the true `θ` (apply `sandwich_count` with the windows `U^±` of `Windows`, block sums from `abs_blockSum_sub_le` with `errW_sqrt_le`, and the targets' proportion in a thin window), then instantiate `poisson_law` (blocks of `B` ↔ dyadic indices `j`, `IsContact` ↔ `IsContactR`, sample space `sample`).
