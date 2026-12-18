import ConicFarey.KminSeven
import Mathlib.NumberTheory.PrimesCongruentOne

/-!
# Brick Q35: §6, Corollary 6.2: `K_min(X, X) = 5S` for infinitely many traces `S`

There are infinitely many primes `S ≡ 1 mod 40` (`Nat.exists_prime_gt_modEq_one`, by cyclotomic
polynomials; the paper quotes Dirichlet). Each is `≡ 1 mod 8`, hence a trace, carries labels, and is
`≡ 1 mod 5`, so `K_min(X, X) = 5S` for each of its labels (`Kmin_equal_labels`).
-/

namespace ConicFarey

/-- **`K_min(X, X) = 5S` for infinitely many `S`**: above every `N` there is a prime trace
`S ≡ 1 mod 40`, it carries labels, and every label `X` of `S` has `K_min(X, X) = 5S`. -/
theorem Kmin_five_infinitely_often (N : ℕ) :
    ∃ S : ℕ, N < S ∧ S.Prime ∧ S % 40 = 1 ∧ (∃ R : ℤ, (S : ℤ) ∣ R ^ 2 - 2) ∧
      ∀ R e : ℤ, (S : ℤ) ∣ R ^ 2 - 2 → Odd e →
      ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
        (∃ c₁ d₁ u₁ c₂ d₂ u₂ : ℤ, IsDeparture σ S c₁ d₁ u₁ ∧ IsDeparture σ S c₂ d₂ u₂ ∧
          (c₁, d₁) ≠ (c₂, d₂) ∧ (S : ℤ) ∣ c₁ - R * d₁ ∧ (S : ℤ) ∣ c₂ - R * d₂ ∧
          c₁ * u₁ ≡ e [ZMOD 4] ∧ c₂ * u₂ ≡ e [ZMOD 4] ∧
          K1 (c₁, d₁, u₁) (c₂, d₂, u₂) = ((5 * S : ℤ) : ℝ)) ∧
        (∀ c₁ d₁ u₁ c₂ d₂ u₂ : ℤ, IsDeparture σ S c₁ d₁ u₁ → IsDeparture σ S c₂ d₂ u₂ →
          (c₁, d₁) ≠ (c₂, d₂) → (S : ℤ) ∣ c₁ - R * d₁ → (S : ℤ) ∣ c₂ - R * d₂ →
          c₁ * u₁ ≡ e [ZMOD 4] → c₂ * u₂ ≡ e [ZMOD 4] →
          ((5 * S : ℤ) : ℝ) ≤ K1 (c₁, d₁, u₁) (c₂, d₂, u₂)) := by
  obtain ⟨S, hS, hNS, hmod⟩ := Nat.exists_prime_gt_modEq_one (k := 40) N (by norm_num)
  have h40 : S % 40 = 1 := hmod
  have h8 : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (S : ℤ) → p % 8 = 1 ∨ p % 8 = 7 := by
    intro p hp hpS
    have : p = S := (Nat.prime_dvd_prime_iff_eq hp hS).1 (by exact_mod_cast hpS)
    subst this
    left; omega
  have hsq : Squarefree (S : ℤ) := Int.squarefree_natCast.2 hS.squarefree
  have hS0 : (0 : ℤ) < S := by exact_mod_cast hS.pos
  refine ⟨S, hNS, hS, h40, ?_, ?_⟩
  · have := Fact.mk hS
    have hS2 : S ≠ 2 := by rintro rfl; norm_num at h40
    obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_two_iff hS2).2 (Or.inl (by omega))
    refine ⟨(r.val : ℤ), ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, hr]
    ring
  · intro R e hR he
    obtain ⟨σ, hσ, hex, hlow⟩ := Kmin_equal_labels hS0 hsq h8 hR he
    have hc : σ * S % 5 = 1 ∨ σ * S % 5 = 4 := by
      have h5 : (S : ℤ) % 5 = 1 := by omega
      rcases hσ with rfl | rfl
      · left; simpa using h5
      · right; omega
    have hif : (if σ * S % 5 = 1 ∨ σ * S % 5 = 4 then (5 : ℤ) else 3) = 5 := by
      simp only [hc, ↓reduceIte]
    rw [hif] at hex hlow
    exact ⟨σ, hσ, hex, hlow⟩

end ConicFarey
