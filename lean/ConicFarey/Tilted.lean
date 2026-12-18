/-
Step 4b: the region of Step 4 in the `(m, n)` plane, sandwiched between sectors.

After the change of basis (`Basis.lean`), with `γ = Q₀/Q ∈ [0, 1)`, the region `q' ≤ X Q`,
`p'/q' ∈ U` becomes `α m ≤ n < β m`, `m + γ n ≤ X`: a sector cut by a *tilted* line. We cut
the angle `[α, β)` into `K` equal pieces `[tᵢ, tᵢ₊₁)`; on each piece the tilted cut lies
between the vertical cuts `m ≤ X/(1 + γ tᵢ₊₁)` and `m ≤ X/(1 + γ tᵢ)`, so the count of
primitive points of a class is squeezed between two sums of sector counts, each of which is
known with error `O(n log n)` (`Uniform.lean`).
-/
import ConicFarey.Uniform

open Finset

namespace ConicFarey

/-- Primitive points of class `(a, b)` mod `M` with `1 ≤ m`, `α m ≤ n < β m`, `m + γ n ≤ X`. -/
noncomputable def tilted (α β γ X : ℝ) (M a : ℕ) (b : ℤ) : Finset (ℕ × ℤ) :=
  (primClassSector α β ⌊X / (1 + γ * α)⌋₊ M a b).filter fun x => (x.1 : ℝ) + γ * x.2 ≤ X

lemma mem_primClassSector {α β : ℝ} {N M a : ℕ} {b : ℤ} {x : ℕ × ℤ} :
    x ∈ primClassSector α β N M a b ↔
      (1 ≤ x.1 ∧ x.1 ≤ N ∧ α * x.1 ≤ x.2 ∧ (x.2 : ℝ) < β * x.1) ∧
        (x.1 ≡ a [MOD M] ∧ x.2 ≡ b [ZMOD M]) ∧ Nat.gcd x.2.natAbs x.1 = 1 := by
  simp only [primClassSector, classSector, mem_filter, mem_sector, and_assoc]

lemma mem_tilted {α β γ X : ℝ} (hγ : 0 ≤ γ) (hα : 0 < 1 + γ * α) {M a : ℕ} {b : ℤ}
    {x : ℕ × ℤ} :
    x ∈ tilted α β γ X M a b ↔
      (1 ≤ x.1 ∧ α * x.1 ≤ x.2 ∧ (x.2 : ℝ) < β * x.1 ∧ (x.1 : ℝ) + γ * x.2 ≤ X) ∧
        (x.1 ≡ a [MOD M] ∧ x.2 ≡ b [ZMOD M]) ∧ Nat.gcd x.2.natAbs x.1 = 1 := by
  rw [tilted, mem_filter, mem_primClassSector]
  constructor
  · rintro ⟨⟨⟨h1, -, h3, h4⟩, hc, hp⟩, h5⟩
    exact ⟨⟨h1, h3, h4, h5⟩, hc, hp⟩
  · rintro ⟨⟨h1, h3, h4, h5⟩, hc, hp⟩
    refine ⟨⟨⟨h1, ?_, h3, h4⟩, hc, hp⟩, h5⟩
    apply Nat.le_floor
    rw [le_div_iff₀ hα]
    nlinarith

/-- Additivity in the angle. -/
lemma card_tilted_split {α t β γ X : ℝ} (hγ : 0 ≤ γ) (hα : 0 < 1 + γ * α) (hαt : α ≤ t) (htβ : t ≤ β)
    {M a : ℕ} {b : ℤ} :
    (tilted α β γ X M a b).card = (tilted α t γ X M a b).card + (tilted t β γ X M a b).card := by
  have ht : 0 < 1 + γ * t := by nlinarith
  rw [← card_union_of_disjoint]
  · congr 1
    ext x
    simp only [mem_union, mem_tilted hγ hα, mem_tilted hγ ht]
    constructor
    · rintro ⟨⟨h1, h3, h4, h5⟩, hc, hp⟩
      by_cases h : (x.2 : ℝ) < t * x.1
      · exact Or.inl ⟨⟨h1, h3, h, h5⟩, hc, hp⟩
      · exact Or.inr ⟨⟨h1, by linarith, h4, h5⟩, hc, hp⟩
    · rintro (⟨⟨h1, h3, h4, h5⟩, hc, hp⟩ | ⟨⟨h1, h3, h4, h5⟩, hc, hp⟩)
      · refine ⟨⟨h1, h3, ?_, h5⟩, hc, hp⟩
        have : (0 : ℝ) ≤ x.1 := by positivity
        nlinarith
      · refine ⟨⟨h1, ?_, h4, h5⟩, hc, hp⟩
        have : (0 : ℝ) ≤ x.1 := by positivity
        nlinarith
  · rw [disjoint_left]
    intro x hx hx'
    rw [mem_tilted hγ hα] at hx
    rw [mem_tilted hγ ht] at hx'
    linarith [hx.1.2.2.1, hx'.1.2.1]

/-- On one piece, the tilted cut lies between two vertical cuts. -/
lemma card_tilted_le {α β γ X : ℝ} {M a : ℕ} {b : ℤ} :
    (tilted α β γ X M a b).card ≤ (primClassSector α β ⌊X / (1 + γ * α)⌋₊ M a b).card :=
  card_le_card (filter_subset _ _)

lemma le_card_tilted {α β γ X : ℝ} (hγ : 0 ≤ γ) (hα : 0 < 1 + γ * α) (hαβ : α ≤ β)
    (hX : 0 ≤ X) {M a : ℕ} {b : ℤ} :
    (primClassSector α β ⌊X / (1 + γ * β)⌋₊ M a b).card ≤ (tilted α β γ X M a b).card := by
  have hβ : 0 < 1 + γ * β := by nlinarith
  refine card_le_card fun x hx => ?_
  rw [mem_primClassSector] at hx
  obtain ⟨⟨h1, h2, h3, h4⟩, hc, hp⟩ := hx
  rw [mem_tilted hγ hα]
  refine ⟨⟨h1, h3, h4, ?_⟩, hc, hp⟩
  have hm : (x.1 : ℝ) ≤ X / (1 + γ * β) :=
    (Nat.le_floor_iff (div_nonneg hX hβ.le)).1 h2
  rw [le_div_iff₀ hβ] at hm
  have : γ * (x.2 : ℝ) ≤ γ * (β * x.1) := mul_le_mul_of_nonneg_left h4.le hγ
  nlinarith

/-- Subdivision of the angle into `k` pieces of width `h`. -/
lemma card_tilted_sum {α h γ X : ℝ} (hγ : 0 ≤ γ) (hα : 0 < 1 + γ * α) (hh : 0 ≤ h)
    {M a : ℕ} {b : ℤ} (k : ℕ) :
    (tilted α (α + k * h) γ X M a b).card =
      ∑ i ∈ range k, (tilted (α + i * h) (α + ((i : ℝ) + 1) * h) γ X M a b).card := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero, range_zero, sum_empty]
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_tilted hγ hα] at hx
    linarith [hx.1.2.1, hx.1.2.2.1]
  | succ k ih =>
    rw [sum_range_succ, ← ih, card_tilted_split hγ hα (t := α + k * h)]
    · push_cast; ring_nf
    · have : (0 : ℝ) ≤ k * h := by positivity
      linarith
    · push_cast; nlinarith

/-- **Sandwich.** With `K` pieces of width `h = (β - α)/K` and `tᵢ = α + i h`, the primitive
points of a class in the tilted region are squeezed between sums of sector counts. -/
theorem tilted_sandwich {α β γ X : ℝ} (hγ : 0 ≤ γ) (hα : 0 < 1 + γ * α) (hαβ : α ≤ β)
    (hX : 0 ≤ X) {M a : ℕ} {b : ℤ} {K : ℕ} (hK : 0 < K) :
    let h := (β - α) / K
    (∑ i ∈ range K, (primClassSector (α + i * h) (α + ((i : ℝ) + 1) * h)
        ⌊X / (1 + γ * (α + ((i : ℝ) + 1) * h))⌋₊ M a b).card ≤ (tilted α β γ X M a b).card) ∧
    ((tilted α β γ X M a b).card ≤ ∑ i ∈ range K, (primClassSector (α + i * h) (α + ((i : ℝ) + 1) * h)
        ⌊X / (1 + γ * (α + i * h))⌋₊ M a b).card) := by
  intro h
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hh : 0 ≤ h := div_nonneg (by linarith) hKR.le
  have hβ : α + K * h = β := by simp only [h]; field_simp; ring
  have hsum := card_tilted_sum (M := M) (a := a) (b := b) (X := X) hγ hα hh K
  rw [hβ] at hsum
  have hti : ∀ i : ℕ, 0 < 1 + γ * (α + i * h) := fun i => by
    have : 0 ≤ γ * (i * h) := by positivity
    nlinarith
  rw [hsum]
  constructor
  · refine sum_le_sum fun i _ => le_card_tilted hγ (hti i) ?_ hX
    nlinarith
  · exact sum_le_sum fun i _ => card_tilted_le

/-- Error term of `Uniform.lean` for a sector of angular width `h` and height `N`. -/
noncomputable def errU (M : ℕ) (h N : ℝ) : ℝ :=
  ((1 + 3 * h) + 2 * (h / (2 * (M : ℝ) ^ 2))) * N * (1 + Real.log N) + (1 + 3 * h) * N +
    h / (2 * (M : ℝ) ^ 2) * N

/-- **Tilted count with explicit error.** For a primitive class mod `M`, `X ≥ 1 + γβ` and `K`
pieces of width `h = (β - α)/K`, writing `c = (6/π²)/(2 #classes)`,
`∑ (c h N⁻ᵢ² - err(N⁻ᵢ)) ≤ #tilted ≤ ∑ (c h N⁺ᵢ² + err(N⁺ᵢ))`, where
`N⁻ᵢ = ⌊X/(1 + γ tᵢ₊₁)⌋`, `N⁺ᵢ = ⌊X/(1 + γ tᵢ)⌋`. -/
theorem tilted_bounds {α β γ X : ℝ} (hγ : 0 ≤ γ) (hα : 0 < 1 + γ * α) (hαβ : α ≤ β)
    (hX : 1 + γ * β ≤ X) {M a : ℕ} {b : ℤ} (hM : 0 < M)
    (hab : Nat.Coprime (Nat.gcd a b.natAbs) M) {K : ℕ} (hK : 0 < K) :
    (∑ i ∈ range K, (6 / Real.pi ^ 2 / (2 * (primClasses M).card) * ((β - α) / K) *
        (⌊X / (1 + γ * (α + ((i : ℝ) + 1) * ((β - α) / K)))⌋₊ : ℝ) ^ 2 -
        errU M ((β - α) / K) (⌊X / (1 + γ * (α + ((i : ℝ) + 1) * ((β - α) / K)))⌋₊ : ℝ)) ≤
        ((tilted α β γ X M a b).card : ℝ)) ∧
    (((tilted α β γ X M a b).card : ℝ) ≤ ∑ i ∈ range K,
      (6 / Real.pi ^ 2 / (2 * (primClasses M).card) * ((β - α) / K) *
        (⌊X / (1 + γ * (α + (i : ℝ) * ((β - α) / K)))⌋₊ : ℝ) ^ 2 +
        errU M ((β - α) / K) (⌊X / (1 + γ * (α + (i : ℝ) * ((β - α) / K)))⌋₊ : ℝ))) := by
  set h := (β - α) / K with hdef
  set c := 6 / Real.pi ^ 2 / (2 * (primClasses M).card) with hc
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hh : 0 ≤ h := div_nonneg (by linarith) hKR.le
  set Nm : ℕ → ℕ := fun i => ⌊X / (1 + γ * (α + ((i : ℝ) + 1) * h))⌋₊ with hNm
  set Np : ℕ → ℕ := fun i => ⌊X / (1 + γ * (α + (i : ℝ) * h))⌋₊ with hNp
  have hβ0 : 0 < 1 + γ * β := by nlinarith
  have hX0 : 0 ≤ X := by nlinarith
  obtain ⟨hlow, hup⟩ := tilted_sandwich (M := M) (a := a) (b := b) hγ hα hαβ hX0 hK
  simp only [← hdef] at hlow hup
  have hpiece : ∀ i : ℕ, i < K → (α + i * h) ≤ α + ((i : ℝ) + 1) * h ∧ α + ((i : ℝ) + 1) * h ≤ β := by
    intro i hi
    have hiK : (i : ℝ) + 1 ≤ K := by exact_mod_cast hi
    constructor
    · nlinarith
    · have : (i + 1 : ℝ) * h ≤ K * h := mul_le_mul_of_nonneg_right hiK hh
      have e : (K : ℝ) * h = β - α := by rw [hdef]; field_simp
      linarith
  -- floors are at least 1
  have hfloor : ∀ t : ℝ, t ≤ β → 0 < 1 + γ * t → 1 ≤ ⌊X / (1 + γ * t)⌋₊ := by
    intro t ht hpos
    apply Nat.le_floor
    rw [Nat.cast_one, le_div_iff₀ hpos]
    nlinarith
  -- the uniform estimate on one piece
  have hU : ∀ i : ℕ, i < K → ∀ N : ℕ, 1 ≤ N →
      |((primClassSector (α + i * h) (α + ((i : ℝ) + 1) * h) N M a b).card : ℝ) - c * h * (N : ℝ) ^ 2| ≤
        errU M h N := by
    intro i hi N hN
    obtain ⟨h1, -⟩ := hpiece i hi
    have := abs_card_primClassSector_sub_le h1 hM hab hN
    have e : α + ((i : ℝ) + 1) * h - (α + i * h) = h := by ring
    rw [e] at this
    have e2 : h / 2 * (6 / Real.pi ^ 2) / (primClasses M).card = c * h := by
      rw [hc]; field_simp
    rw [e2] at this
    exact this
  have hti : ∀ i : ℕ, 0 < 1 + γ * (α + i * h) := fun i => by
    have : 0 ≤ γ * (i * h) := by positivity
    nlinarith
  constructor
  · have hlow' : (∑ i ∈ range K, ((primClassSector (α + i * h) (α + ((i : ℝ) + 1) * h)
        (Nm i) M a b).card : ℝ)) ≤ (tilted α β γ X M a b).card := by simp only [hNm]; exact_mod_cast hlow
    refine le_trans (sum_le_sum fun i hi => ?_) hlow'
    have hi' := mem_range.1 hi
    have hN : 1 ≤ Nm i := hfloor _ (hpiece i hi').2 (by
      have := hti (i + 1); push_cast at this; exact this)
    have := hU i hi' (Nm i) hN
    rw [abs_le] at this
    linarith [this.1]
  · have hup' : ((tilted α β γ X M a b).card : ℝ) ≤ ∑ i ∈ range K, ((primClassSector (α + i * h)
        (α + ((i : ℝ) + 1) * h) (Np i) M a b).card : ℝ) := by simp only [hNp]; exact_mod_cast hup
    refine le_trans hup' (sum_le_sum fun i hi => ?_)
    have hi' := mem_range.1 hi
    have hN : 1 ≤ Np i := hfloor _ (by linarith [(hpiece i hi').1, (hpiece i hi').2]) (hti i)
    have := hU i hi' (Np i) hN
    rw [abs_le] at this
    linarith [this.2]

end ConicFarey
