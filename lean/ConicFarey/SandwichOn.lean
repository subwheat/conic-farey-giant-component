import ConicFarey.BaseRoot

/-!
# Brick 4c-i: the sandwich restricted to the windows actually reached

`sandwich_count` asked for the level sums and the base counts at *every* `x`.  Only the
windows reached from the root matter: here the hypotheses are asked on domains `D i`
(`r ∈ D 0`, successors of `D i` in `D (i + 1)`), e.g. `D (i + 1) = cand (i + 1)`, the
candidates of block `i`.  `theta_sandwich_on` is `theta_sandwich` with this restriction.
-/

open Finset

namespace ConicFarey

variable {α β : Type*}

/-- Inside-out induction on a domain, upper bound. -/
theorem inside_out_upper_on (succ : ℕ → α → Finset α) (G : ℕ → α → ℝ) (w : α → ℝ)
    (D : ℕ → Set α) {k : ℕ} {ε ρ : ℝ} (hε : 0 ≤ ε) (hρ : 0 ≤ ρ)
    (hD : ∀ i < k, ∀ x ∈ D i, ∀ y ∈ succ i x, y ∈ D (i + 1))
    (hw : ∀ i ≤ k, ∀ x ∈ D i, 0 ≤ w x)
    (hbase : ∀ x ∈ D k, G k x ≤ (1 + ε) * w x)
    (hstep : ∀ i < k, ∀ x ∈ D i, G i x ≤ ∑ y ∈ succ i x, G (i + 1) y)
    (hsum : ∀ i < k, ∀ x ∈ D i, ∑ y ∈ succ i x, w y ≤ (1 + ε) * ρ * w x) :
    ∀ i ≤ k, ∀ x ∈ D i, G i x ≤ (1 + ε) ^ (k - i + 1) * ρ ^ (k - i) * w x := by
  have key : ∀ d i, i + d = k → ∀ x ∈ D i, G i x ≤ (1 + ε) ^ (d + 1) * ρ ^ d * w x := by
    intro d
    induction d with
    | zero => intro i h x hx; simp at h; subst h; simpa using hbase x hx
    | succ d ih =>
      intro i h x hx
      have hc : 0 ≤ (1 + ε) ^ (d + 1) * ρ ^ d := by positivity
      calc G i x ≤ ∑ y ∈ succ i x, G (i + 1) y := hstep i (by omega) x hx
        _ ≤ ∑ y ∈ succ i x, (1 + ε) ^ (d + 1) * ρ ^ d * w y :=
            sum_le_sum (fun y hy => ih (i + 1) (by omega) y (hD i (by omega) x hx y hy))
        _ = (1 + ε) ^ (d + 1) * ρ ^ d * ∑ y ∈ succ i x, w y := by rw [mul_sum]
        _ ≤ (1 + ε) ^ (d + 1) * ρ ^ d * ((1 + ε) * ρ * w x) :=
            mul_le_mul_of_nonneg_left (hsum i (by omega) x hx) hc
        _ = (1 + ε) ^ (d + 1 + 1) * ρ ^ (d + 1) * w x := by ring
  intro i hi x hx
  exact key (k - i) i (by omega) x hx

/-- Inside-out induction on a domain, lower bound. -/
theorem inside_out_lower_on (succ : ℕ → α → Finset α) (G : ℕ → α → ℝ) (w : α → ℝ)
    (D : ℕ → Set α) {k : ℕ} {ε ρ : ℝ} (hε1 : ε ≤ 1) (hρ : 0 ≤ ρ)
    (hD : ∀ i < k, ∀ x ∈ D i, ∀ y ∈ succ i x, y ∈ D (i + 1))
    (hbase : ∀ x ∈ D k, (1 - ε) * w x ≤ G k x)
    (hstep : ∀ i < k, ∀ x ∈ D i, ∑ y ∈ succ i x, G (i + 1) y ≤ G i x)
    (hsum : ∀ i < k, ∀ x ∈ D i, (1 - ε) * ρ * w x ≤ ∑ y ∈ succ i x, w y) :
    ∀ i ≤ k, ∀ x ∈ D i, (1 - ε) ^ (k - i + 1) * ρ ^ (k - i) * w x ≤ G i x := by
  have hε' : 0 ≤ 1 - ε := by linarith
  have key : ∀ d i, i + d = k → ∀ x ∈ D i, (1 - ε) ^ (d + 1) * ρ ^ d * w x ≤ G i x := by
    intro d
    induction d with
    | zero => intro i h x hx; simp at h; subst h; simpa using hbase x hx
    | succ d ih =>
      intro i h x hx
      have hc : 0 ≤ (1 - ε) ^ (d + 1) * ρ ^ d := by positivity
      calc (1 - ε) ^ (d + 1 + 1) * ρ ^ (d + 1) * w x
            = (1 - ε) ^ (d + 1) * ρ ^ d * ((1 - ε) * ρ * w x) := by ring
        _ ≤ (1 - ε) ^ (d + 1) * ρ ^ d * ∑ y ∈ succ i x, w y :=
            mul_le_mul_of_nonneg_left (hsum i (by omega) x hx) hc
        _ = ∑ y ∈ succ i x, (1 - ε) ^ (d + 1) * ρ ^ d * w y := by rw [mul_sum]
        _ ≤ ∑ y ∈ succ i x, G (i + 1) y :=
            sum_le_sum (fun y hy => ih (i + 1) (by omega) y (hD i (by omega) x hx y hy))
        _ ≤ G i x := hstep i (by omega) x hx
  intro i hi x hx
  exact key (k - i) i (by omega) x hx

/-- **Step 5 on the reached windows.** -/
theorem sandwich_count_on (S : Finset β) (E : β → Prop) [DecidablePred E]
    (succP succM : ℕ → α → Finset α) (InP InM : ℕ → α → β → Prop)
    [∀ i x t, Decidable (InP i x t)] [∀ i x t, Decidable (InM i x t)]
    (w : α → ℝ) (r : α) (DP DM : ℕ → Set α) {k : ℕ} {ε ρ : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hρ : 0 ≤ ρ) (hrP : r ∈ DP 0) (hrM : r ∈ DM 0)
    (hDP : ∀ i < k, ∀ x ∈ DP i, ∀ y ∈ succP i x, y ∈ DP (i + 1))
    (hDM : ∀ i < k, ∀ x ∈ DM i, ∀ y ∈ succM i x, y ∈ DM (i + 1))
    (hw : ∀ i ≤ k, ∀ x ∈ DP i, 0 ≤ w x) (hwr : 0 ≤ w r)
    (hup : ∀ t ∈ S, E t → 1 ≤ phi succP InP k 0 r t)
    (hlow : ∀ t ∈ S, phi succM InM k 0 r t ≤ if E t then 1 else 0)
    (hbaseP : ∀ x ∈ DP k, ((S.filter (fun t => InP k x t)).card : ℝ) ≤ (1 + ε) * w x)
    (hbaseM : ∀ x ∈ DM k, (1 - ε) * w x ≤ ((S.filter (fun t => InM k x t)).card : ℝ))
    (hsumP : ∀ i < k, ∀ x ∈ DP i, ∑ y ∈ succP i x, w y ≤ (1 + ε) * ρ * w x)
    (hsumM : ∀ i < k, ∀ x ∈ DM i, (1 - ε) * ρ * w x ≤ ∑ y ∈ succM i x, w y) :
    |((S.filter E).card : ℝ) - ρ ^ k * w r| ≤ ((1 + ε) ^ (k + 1) - 1) * (ρ ^ k * w r) := by
  have hU := inside_out_upper_on succP (Gcount succP InP S k) w DP hε hρ hDP hw
    (fun x hx => by rw [Gcount_top]; exact hbaseP x hx)
    (fun i hi x _ => (Gcount_step succP InP S hi x).le) hsumP 0 (Nat.zero_le _) r hrP
  have hL := inside_out_lower_on succM (Gcount succM InM S k) w DM hε1 hρ hDM
    (fun x hx => by rw [Gcount_top]; exact hbaseM x hx)
    (fun i hi x _ => (Gcount_step succM InM S hi x).ge) hsumM 0 (Nat.zero_le _) r hrM
  simp only [Nat.sub_zero] at hU hL
  have hcard : ((S.filter E).card : ℝ) = ∑ t ∈ S, if E t then (1 : ℝ) else 0 := by
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
  have hGp : ((S.filter E).card : ℝ) ≤ Gcount succP InP S k 0 r := by
    rw [hcard]
    unfold Gcount
    simp only [Nat.sub_zero]
    apply sum_le_sum
    intro t ht
    split_ifs with h
    · exact hup t ht h
    · exact phi_nonneg succP InP k 0 r t
  have hGm : Gcount succM InM S k 0 r ≤ ((S.filter E).card : ℝ) := by
    rw [hcard]
    unfold Gcount
    simp only [Nat.sub_zero]
    exact sum_le_sum (fun t ht => hlow t ht)
  have hρw : 0 ≤ ρ ^ k * w r := mul_nonneg (pow_nonneg hρ k) hwr
  exact squeeze_rel (m := k) hε hε1 hρw hL hGm hGp hU

/-- **Brick 4c-i: the sandwich for `θ` on the reached windows**, normalised (`e' = 0`). -/
theorem theta_sandwich_on (S : Finset β) (E : β → Prop) [DecidablePred E]
    (cand : ℕ → Finset α) (s rad : α → ℝ) (θ : β → ℝ) (w : α → ℝ) (r : α) {k : ℕ}
    {η ε ρ Bk : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hρ : 0 ≤ ρ) (hS : 0 < S.card)
    (hw : ∀ i ≤ k, ∀ x ∈ (fun i => if i = 0 then {r} else (cand i : Set α)) i, 0 ≤ w x)
    (hchain : ∀ t ∈ S, E t → ∃ f : ℕ → α, f 0 = r ∧ (∀ i ≤ k, |θ t - s (f i)| ≤ rad (f i)) ∧
      (∀ i < k, f (i + 1) ∈ cand (i + 1)) ∧ (∀ i < k, rad (f (i + 1)) ≤ η * rad (f i)))
    (hdec : ∀ j x y, y ∈ cand (j + 1) → |s y - s x| ≤ (1 - η) * rad x → rad y ≤ η * rad x)
    (huniq : ∀ t ∈ S, ∀ j y y', y ∈ cand (j + 1) → y' ∈ cand (j + 1) → |θ t - s y| ≤ rad y →
      |θ t - s y'| ≤ rad y' → y = y')
    (hE : ∀ t ∈ S, ∀ f : ℕ → α, f 0 = r → (∀ i ≤ k, |θ t - s (f i)| ≤ rad (f i)) →
      (∀ i < k, f (i + 1) ∈ cand (i + 1)) → E t)
    (hbaseP : ∀ x ∈ (fun i => if i = 0 then {r} else (cand i : Set α)) k,
      ((S.filter (fun t => InW θ s rad k x t)).card : ℝ) ≤ (1 + ε) * w x)
    (hbaseM : ∀ x ∈ (fun i => if i = 0 then {r} else (cand i : Set α)) k,
      (1 - ε) * w x ≤ ((S.filter (fun t => InW θ s rad k x t)).card : ℝ))
    (hsumP : ∀ i < k, ∀ x ∈ (fun i => if i = 0 then {r} else (cand i : Set α)) i,
      ∑ y ∈ succWin cand s rad (1 + η) i x, w y ≤ (1 + ε) * ρ * w x)
    (hsumM : ∀ i < k, ∀ x ∈ (fun i => if i = 0 then {r} else (cand i : Set α)) i,
      (1 - ε) * ρ * w x ≤ ∑ y ∈ succWin cand s rad (1 - η) i x, w y)
    (hnorm : ρ ^ k * w r / S.card = Bk) :
    |((S.filter E).card : ℝ) / S.card - Bk| ≤ ((1 + ε) ^ (k + 1) - 1) * Bk := by
  set D : ℕ → Set α := fun i => if i = 0 then {r} else (cand i : Set α) with hDdef
  have hr0 : r ∈ D 0 := by simp [hDdef]
  have hDs : ∀ c, ∀ i < k, ∀ x ∈ D i, ∀ y ∈ succWin cand s rad c i x, y ∈ D (i + 1) := by
    intro c i _ x _ y hy
    simp only [hDdef, Nat.add_one_ne_zero, ite_false, Finset.mem_coe]
    exact ((mem_succWin _ _ _ _ _ _ _).1 hy).1
  have hwr : 0 ≤ w r := hw 0 (Nat.zero_le _) r hr0
  have h := sandwich_count_on S E (succWin cand s rad (1 + η)) (succWin cand s rad (1 - η))
    (InW θ s rad) (InW θ s rad) w r D D hε hε1 hρ hr0 hr0 (hDs _) (hDs _) hw hwr ?_ ?_
    hbaseP hbaseM hsumP hsumM
  · have hSR : (0 : ℝ) < S.card := by exact_mod_cast hS
    have hBk : 0 ≤ Bk := by rw [← hnorm]; positivity
    have h' : |((S.filter E).card : ℝ) / S.card - ρ ^ k * w r / S.card| ≤
        ((1 + ε) ^ (k + 1) - 1) * (ρ ^ k * w r / S.card) := by
      rw [← sub_div, abs_div, abs_of_pos hSR, mul_div_assoc']
      exact div_le_div_of_nonneg_right h hSR.le
    rwa [hnorm] at h'
  · intro t ht hEt
    obtain ⟨f, hf0, hin, hcand, hd⟩ := hchain t ht hEt
    exact theta_hup cand s rad θ r k t f hf0 hin hcand hd
  · intro t ht
    exact theta_hlow cand s rad θ r k t (E t) hdec (huniq t ht) (hE t ht)

end ConicFarey
