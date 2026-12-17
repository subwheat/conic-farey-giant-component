import ConicFarey.Angle

/-!
# Step 4 as one weighted sum over the window

`abs_weighted_q_sum_sub_le` sums class by class.  Here the classes are glued: the window
`blockSet` is the disjoint union of the images `img κ`, every point of `img κ` has class
`classPerm κ`, so (4.3) becomes one sum of `w(class y) / q'²` over all the primitive points of
the window, which is the form `∑_{s' ∈ U} 2 r_{s'}` used in Step 5.
-/

open Finset

namespace ConicFarey

variable {Q P Q₀ P₀ : ℤ}

/-- All the primitive points of the window, every class at once. -/
noncomputable def blockSet (Q P Q₀ P₀ : ℤ) (α β X₁ X₂ : ℝ) (M : ℕ) : Finset (ℤ × ℤ) :=
  (primClasses M).biUnion (img Q P Q₀ P₀ α β X₁ X₂ M)

/-- Every point of `img κ` has class `classPerm κ`. -/
lemma resN_of_mem_img (h : Q * P₀ - P * Q₀ = 1) (hQ : 0 < Q) {α β X₁ X₂ : ℝ}
    (hγ : 0 ≤ (Q₀ : ℝ) / Q) (hα : 0 < 1 + (Q₀ : ℝ) / Q * α) {M : ℕ} (hM : 0 < M)
    {κ : ℕ × ℕ} {y : ℤ × ℤ} (hy : y ∈ img Q P Q₀ P₀ α β X₁ X₂ M κ) :
    resN M y = classPerm Q P Q₀ P₀ M κ := by
  obtain ⟨-, ⟨c1, c2⟩, -⟩ := mem_img h hQ hγ hα hy
  set t := toNew Q P Q₀ P₀ ((κ.1 : ℤ), (κ.2 : ℤ))
  obtain ⟨r1, r2⟩ := resN_cast_modEq hM t
  have hl := resN_lt hM t
  exact resN_eq_of_modEq hl.1 hl.2 (c1.trans r1.symm) (c2.trans r2.symm)

/-- The images of distinct classes are disjoint. -/
lemma img_disjoint (h : Q * P₀ - P * Q₀ = 1) (hQ : 0 < Q) {α β X₁ X₂ : ℝ}
    (hγ : 0 ≤ (Q₀ : ℝ) / Q) (hα : 0 < 1 + (Q₀ : ℝ) / Q * α) {M : ℕ} (hM : 0 < M) :
    Set.PairwiseDisjoint (↑(primClasses M)) (img Q P Q₀ P₀ α β X₁ X₂ M) := by
  intro κ hκ κ' hκ' hne
  rw [Function.onFun, disjoint_left]
  intro y hy hy'
  apply hne
  have e : classPerm Q P Q₀ P₀ M κ = classPerm Q P Q₀ P₀ M κ' := by
    rw [← resN_of_mem_img h hQ hγ hα hM hy, ← resN_of_mem_img h hQ hγ hα hM hy']
  have := congrArg (classPermInv Q P Q₀ P₀ M) e
  rwa [classPermInv_classPerm h hM hκ, classPermInv_classPerm h hM hκ'] at this

/-- **(4.3) as one weighted sum over the window.** -/
theorem abs_blockSum_sub_le (h : Q * P₀ - P * Q₀ = 1) (hQ : 0 < Q) (hQ₀ : 0 ≤ Q₀)
    {α β X₁ X₂ : ℝ} (hα : 0 < 1 + (Q₀ : ℝ) / Q * α) (hαβ : α ≤ β)
    (hX₁ : 1 + (Q₀ : ℝ) / Q * β ≤ X₁) (hX₁₂ : X₁ ≤ X₂) {M : ℕ} (hM : 0 < M)
    {K J : ℕ} (hK : 0 < K) (hJ : 0 < J) (w : ℕ × ℕ → ℝ) (hw : ∀ κ, 0 ≤ w κ) :
    |(Q : ℝ) ^ 2 * ∑ y ∈ blockSet Q P Q₀ P₀ α β X₁ X₂ M, w (resN M y) / ((y.1 : ℤ) : ℝ) ^ 2 -
        6 / Real.pi ^ 2 * (∑ κ ∈ primClasses M, w κ) / (primClasses M).card *
          ((β - α) / ((1 + (Q₀ : ℝ) / Q * α) * (1 + (Q₀ : ℝ) / Q * β))) * Real.log (X₂ / X₁)| ≤
      (∑ κ ∈ primClasses M, w κ) * errW M K J α β ((Q₀ : ℝ) / Q) X₁ X₂ := by
  have hγ : 0 ≤ (Q₀ : ℝ) / Q := div_nonneg (by exact_mod_cast hQ₀) (by exact_mod_cast hQ.le)
  have key := abs_weighted_q_sum_sub_le h hQ hQ₀ hα hαβ hX₁ hX₁₂ hM hK hJ w hw
  convert key using 3
  rw [blockSet, sum_biUnion (img_disjoint h hQ hγ hα hM), mul_sum]
  refine sum_congr rfl (fun κ _ => ?_)
  rw [mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl (fun y hy => ?_)
  rw [resN_of_mem_img h hQ hγ hα hM hy]
  ring

/-- **What the window is**: the primitive points with `Q X₁ < q' ≤ Q X₂` and
`a₁ ≤ p'/q' - P/Q < a₂`. -/
theorem mem_blockSet_iff (h : Q * P₀ - P * Q₀ = 1) (hQ : 0 < Q) (hQ₀ : 0 ≤ Q₀) {a₁ a₂ X₁ X₂ : ℝ}
    (ha₁ : 0 < 1 - a₁ * Q * Q₀) (ha₂ : 0 < 1 - a₂ * Q * Q₀) (hX₁ : 0 ≤ X₁) {M : ℕ} (hM : 0 < M)
    {y : ℤ × ℤ} :
    y ∈ blockSet Q P Q₀ P₀ (angleOf Q Q₀ a₁) (angleOf Q Q₀ a₂) X₁ X₂ M ↔
      Int.gcd y.1 y.2 = 1 ∧ ((Q : ℝ) * X₁ < (y.1 : ℝ) ∧ (y.1 : ℝ) ≤ Q * X₂) ∧
      (a₁ ≤ (y.2 : ℝ) / y.1 - (P : ℝ) / Q ∧ (y.2 : ℝ) / y.1 - (P : ℝ) / Q < a₂) := by
  rw [blockSet, mem_biUnion]
  constructor
  · rintro ⟨κ, -, hy⟩
    obtain ⟨hg, -, hw, ha⟩ := (mem_img_iff h hQ hQ₀ ha₁ ha₂ hX₁).1 hy
    exact ⟨hg, hw, ha⟩
  · rintro ⟨hg, hw, ha⟩
    set c := resN M y with hc
    obtain ⟨r1, r2⟩ := resN_cast_modEq hM y
    have hcl := resN_lt hM y
    have hcmem : c ∈ primClasses M := by
      rw [mem_primClasses_iff]
      refine ⟨hcl, ?_⟩
      have e := gcd_M_eq (z := ((c.1 : ℤ), (c.2 : ℤ))) (z' := y) r1 r2
      simp only at e
      rw [e, hg, Nat.gcd_one_left]
    refine ⟨classPermInv Q P Q₀ P₀ M c, classPermInv_mem h hM hcmem, ?_⟩
    rw [mem_img_iff h hQ hQ₀ ha₁ ha₂ hX₁]
    refine ⟨hg, ?_, hw, ha⟩
    set t := toOld Q P Q₀ P₀ ((c.1 : ℤ), (c.2 : ℤ))
    obtain ⟨s1, s2⟩ := resN_cast_modEq hM t
    obtain ⟨u1, u2⟩ := toNew_modEq (Q := Q) (P := P) (Q₀ := Q₀) (P₀ := P₀)
      (x := (((resN M t).1 : ℤ), ((resN M t).2 : ℤ))) (x' := t) s1 s2
    rw [toNew_toOld h] at u1 u2
    simp only [classPermInv]
    exact ⟨r1.symm.trans u1.symm, r2.symm.trans u2.symm⟩

end ConicFarey
