import ConicFarey.RadiusDecay
import ConicFarey.FirstBlock

/-!
# Final glue 3b-i: the candidates of a block are the windows of Step 4

The candidates of the block `[H, 2H)` are its primitive points with slope in a box `[u, v]`
(`candBlock`, a finite set).  Around a contact `s = P/Q` whose window `[s - R, s + R]` lies in
the box, the candidates within `R` of `s` are exactly `closedBlock` of Step 4
(`candBlock_filter_eq`), so the sums over the successor sets of `Windows` are the sums
bounded by `closedBlock_rel`.
-/

open Finset

namespace ConicFarey

variable {Q P Q₀ P₀ : ℤ}

/-- The primitive points of the block `[H, 2H)` with slope in `[u, v]`. -/
noncomputable def candBlock (H : ℤ) (u v : ℝ) : Finset (ℤ × ℤ) := by
  classical exact (firstBlock H u v).filter (fun y => Int.gcd y.1 y.2 = 1)

lemma mem_candBlock {H : ℤ} (hH : 0 < H) {u v : ℝ} {y : ℤ × ℤ} :
    y ∈ candBlock H u v ↔ ((H ≤ y.1 ∧ y.1 < 2 * H) ∧ u ≤ (y.2 : ℝ) / y.1 ∧
      (y.2 : ℝ) / y.1 ≤ v) ∧ Int.gcd y.1 y.2 = 1 := by
  classical
  unfold candBlock
  rw [mem_filter, mem_firstBlock hH]

/-- **The candidates near `s = P/Q` are the window of Step 4.** -/
theorem candBlock_filter_eq (h : Q * P₀ - P * Q₀ = 1) (hQ : 0 < Q) (hQ₀ : 0 ≤ Q₀) {R R' : ℝ}
    (hRR : R < R') (hR : 0 ≤ R) (hR' : 0 < 1 - R' * Q * Q₀) {H : ℤ} (hH : 1 ≤ H) {M : ℕ}
    (hM : 0 < M) {u v : ℝ} (hu : u ≤ (P : ℝ) / Q - R) (hv : (P : ℝ) / Q + R ≤ v) :
    (candBlock H u v).filter (fun y => |(y.2 : ℝ) / y.1 - (P : ℝ) / Q| ≤ R) =
      closedBlock Q P Q₀ P₀ R R' H M := by
  ext y
  rw [mem_filter, mem_candBlock (by omega), mem_closedBlock h hQ hQ₀ hRR hR hR' hH hM]
  constructor
  · rintro ⟨⟨⟨hb, -, -⟩, hg⟩, ha⟩
    exact ⟨hg, hb, ha⟩
  · rintro ⟨hg, hb, ha⟩
    have ha' := abs_le.1 ha
    exact ⟨⟨⟨hb, by linarith, by linarith⟩, hg⟩, ha⟩

/-- The same for sums. -/
theorem sum_candBlock_filter_eq (h : Q * P₀ - P * Q₀ = 1) (hQ : 0 < Q) (hQ₀ : 0 ≤ Q₀) {R R' : ℝ}
    (hRR : R < R') (hR : 0 ≤ R) (hR' : 0 < 1 - R' * Q * Q₀) {H : ℤ} (hH : 1 ≤ H) {M : ℕ}
    (hM : 0 < M) {u v : ℝ} (hu : u ≤ (P : ℝ) / Q - R) (hv : (P : ℝ) / Q + R ≤ v)
    (f : ℤ × ℤ → ℝ) :
    ∑ y ∈ (candBlock H u v).filter (fun y => |(y.2 : ℝ) / y.1 - (P : ℝ) / Q| ≤ R), f y =
      ∑ y ∈ closedBlock Q P Q₀ P₀ R R' H M, f y := by
  rw [candBlock_filter_eq h hQ hQ₀ hRR hR hR' hH hM hu hv]

end ConicFarey
