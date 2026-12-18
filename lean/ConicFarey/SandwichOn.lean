import ConicFarey.BaseRoot

/-!
# Brick 4c-i: the sandwich restricted to the windows actually reached

`sandwich_count` asked for the level sums and the base counts at *every* `x`.  Only the
windows reached from the root matter: here the hypotheses are asked on domains `D i`
(`r ∈ D 0`, successors of `D i` in `D (i + 1)`), e.g. `D (i + 1) = cand (i + 1)`, the
candidates of block `i`.  `theta_sandwich_on` is `theta_sandwich` with this restriction; the
`U⁻` successors are cut down to the reached windows (`succOn`), so that the decrease of radii
is asked only there (`theta_hlow_on`).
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

/-- The reached windows: the root at level `0`, the candidates of block `i` at level `i`. -/
def reach (cand : ℕ → Finset α) (r : α) (i : ℕ) : Set α :=
  if i = 0 then {r} else (cand i : Set α)

/-- Successors cut down to the reached windows (`∅` elsewhere). -/
noncomputable def succOn (D : ℕ → Set α) (succ : ℕ → α → Finset α) (i : ℕ) (x : α) :
    Finset α := by
  classical exact if x ∈ D i then succ i x else ∅

lemma succOn_of_mem {D : ℕ → Set α} {succ : ℕ → α → Finset α} {i : ℕ} {x : α} (hx : x ∈ D i) :
    succOn D succ i x = succ i x := by
  classical
  unfold succOn; simp [hx]

lemma mem_succOn {D : ℕ → Set α} {succ : ℕ → α → Finset α} {i : ℕ} {x y : α} :
    y ∈ succOn D succ i x ↔ x ∈ D i ∧ y ∈ succ i x := by
  classical
  unfold succOn
  split_ifs with h
  · exact ⟨fun hy => ⟨h, hy⟩, fun hy => hy.2⟩
  · simp [h]

/-- **`hlow` for `θ` with the decrease of radii asked only on the windows `D` actually used.** -/
theorem theta_hlow_on (cand : ℕ → Finset α) (s rad : α → ℝ) (θ : β → ℝ) {η : ℝ} (r : α)
    (k : ℕ) (t : β) (E : Prop) [Decidable E] (D : ℕ → Set α)
    (hdec : ∀ j x y, x ∈ D j → y ∈ cand (j + 1) → |s y - s x| ≤ (1 - η) * rad x →
      rad y ≤ η * rad x)
    (huniq : ∀ j y y', y ∈ cand (j + 1) → y' ∈ cand (j + 1) → |θ t - s y| ≤ rad y →
      |θ t - s y'| ≤ rad y' → y = y')
    (hE : ∀ f : ℕ → α, f 0 = r → (∀ i ≤ k, |θ t - s (f i)| ≤ rad (f i)) →
      (∀ i < k, f (i + 1) ∈ cand (i + 1)) → E) :
    phi (succOn D (succWin cand s rad (1 - η))) (InW θ s rad) k 0 r t ≤
      if E then 1 else 0 := by
  apply phi_le_indicator _ _ t E
  · intro j x y hy hyin
    obtain ⟨hx, hy⟩ := mem_succOn.1 hy
    rw [mem_succWin] at hy
    exact window_nest (hdec j x y hx hy.1 hy.2) hy.2 hyin
  · intro j x y y' hy hy' h1 h2
    have hy1 := ((mem_succWin _ _ _ _ _ _ _).1 (mem_succOn.1 hy).2).1
    have hy1' := ((mem_succWin _ _ _ _ _ _ _).1 (mem_succOn.1 hy').2).1
    exact huniq j y y' hy1 hy1' h1 h2
  · intro f hf0 hin hsucc
    exact hE f hf0 hin
      (fun i hi => ((mem_succWin _ _ _ _ _ _ _).1 (mem_succOn.1 (hsucc i hi)).2).1)

/-- The reached windows that lie inside `[lo, hi]` (the domain of the `U⁻` side). -/
def innerReach (cand : ℕ → Finset α) (r : α) (s rad : α → ℝ) (lo hi : ℝ) (i : ℕ) : Set α :=
  {x | x ∈ reach cand r i ∧ lo ≤ s x - rad x ∧ s x + rad x ≤ hi}

/-- **Brick 4c-i: the sandwich for `θ` on the reached windows**, normalised (`e' = 0`).
Brick 4d-iii-c: the lower bounds are asked only on the reached windows inside `[lo, hi]`
(`innerReach`); this domain is closed under the `U⁻` step since a `U⁻` successor `y` of `x`
has `|s y - s x| ≤ (1 - η) rad x` and `rad y ≤ η rad x`. -/
theorem theta_sandwich_on (S : Finset β) (E : β → Prop) [DecidablePred E]
    (cand : ℕ → Finset α) (s rad : α → ℝ) (θ : β → ℝ) (w : α → ℝ) (r : α) {k : ℕ}
    {η ε ρ Bk : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hρ : 0 ≤ ρ) (hS : 0 < S.card)
    (hw : ∀ i ≤ k, ∀ x ∈ reach cand r i, 0 ≤ w x)
    (hchain : ∀ t ∈ S, E t → ∃ f : ℕ → α, f 0 = r ∧ (∀ i ≤ k, |θ t - s (f i)| ≤ rad (f i)) ∧
      (∀ i < k, f (i + 1) ∈ cand (i + 1)) ∧ (∀ i < k, rad (f (i + 1)) ≤ η * rad (f i)))
    (hdec : ∀ j x y, x ∈ reach cand r j → y ∈ cand (j + 1) → |s y - s x| ≤ (1 - η) * rad x →
      rad y ≤ η * rad x)
    (huniq : ∀ t ∈ S, ∀ j y y', y ∈ cand (j + 1) → y' ∈ cand (j + 1) → |θ t - s y| ≤ rad y →
      |θ t - s y'| ≤ rad y' → y = y')
    (hE : ∀ t ∈ S, ∀ f : ℕ → α, f 0 = r → (∀ i ≤ k, |θ t - s (f i)| ≤ rad (f i)) →
      (∀ i < k, f (i + 1) ∈ cand (i + 1)) → E t)
    (hbaseP : ∀ x ∈ reach cand r k,
      ((S.filter (fun t => InW θ s rad k x t)).card : ℝ) ≤ (1 + ε) * w x)
    {lo hi : ℝ} (hJr : lo ≤ s r - rad r ∧ s r + rad r ≤ hi)
    (hbaseM : ∀ x ∈ innerReach cand r s rad lo hi k,
      (1 - ε) * w x ≤ ((S.filter (fun t => InW θ s rad k x t)).card : ℝ))
    (hsumP : ∀ i < k, ∀ x ∈ reach cand r i,
      ∑ y ∈ succWin cand s rad (1 + η) i x, w y ≤ (1 + ε) * ρ * w x)
    (hsumM : ∀ i < k, ∀ x ∈ innerReach cand r s rad lo hi i,
      (1 - ε) * ρ * w x ≤ ∑ y ∈ succWin cand s rad (1 - η) i x, w y)
    (hnorm : ρ ^ k * w r / S.card = Bk) :
    |((S.filter E).card : ℝ) / S.card - Bk| ≤ ((1 + ε) ^ (k + 1) - 1) * Bk := by
  set D : ℕ → Set α := reach cand r with hDdef
  have hr0 : r ∈ D 0 := by simp [hDdef, reach]
  have hDs : ∀ c, ∀ i < k, ∀ x ∈ D i, ∀ y ∈ succWin cand s rad c i x, y ∈ D (i + 1) := by
    intro c i _ x _ y hy
    simp only [hDdef, reach, Nat.add_one_ne_zero, ite_false, Finset.mem_coe]
    exact ((mem_succWin _ _ _ _ _ _ _).1 hy).1
  set DM : ℕ → Set α := innerReach cand r s rad lo hi with hDMdef
  have hrM : r ∈ DM 0 := ⟨hr0, hJr.1, hJr.2⟩
  have hDM : ∀ i < k, ∀ x ∈ DM i,
      ∀ y ∈ succOn DM (succWin cand s rad (1 - η)) i x, y ∈ DM (i + 1) := by
    intro i hi x hx y hy
    obtain ⟨hx', hy'⟩ := mem_succOn.1 hy
    have hy1 := (mem_succWin _ _ _ _ _ _ _).1 hy'
    have hd := hdec i x y hx'.1 hy1.1 hy1.2
    have hab := abs_le.1 hy1.2
    obtain ⟨-, hlo, hhi⟩ := hx'
    exact ⟨hDs _ i hi x hx.1 y hy', by linarith, by linarith⟩
  have hwr : 0 ≤ w r := hw 0 (Nat.zero_le _) r hr0
  have h := sandwich_count_on S E (succWin cand s rad (1 + η))
    (succOn DM (succWin cand s rad (1 - η)))
    (InW θ s rad) (InW θ s rad) w r D DM hε hε1 hρ hr0 hrM (hDs _) hDM hw hwr ?_ ?_
    hbaseP hbaseM hsumP (fun i hi x hx => by rw [succOn_of_mem hx]; exact hsumM i hi x hx)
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
    exact theta_hlow_on cand s rad θ r k t (E t) DM (fun j x y hx => hdec j x y hx.1)
      (huniq t ht) (hE t ht)

end ConicFarey
