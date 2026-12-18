import ConicFarey.TracePrime

/-!
# Brick Q29: §6, the traces are exactly the products of primes `≡ ±1 mod 8`

`trace_exists`: a squarefree `S > 0` all of whose prime factors are `≡ ±1 mod 8` is a trace, and
even carries a departure of depth `u = 1` (the element `Z₀` of the proof of Theorem 6.1).
`trace_iff`: with `trace_prime_mod_eight`, this is the last sentence of Corollary 6.2.

The proof avoids the arithmetic of `ℤ[√2]`:
* a prime `p ≡ ±1 mod 8` has `x² − 2y² = −p`: with `ρ² ≡ 2 mod p`, the pigeonhole principle on
  `0 ≤ a, b ≤ ⌊√p⌋` gives `x ≡ ρy mod p` with `x², y² < p`, so `x² − 2y² ∈ {−p, 0}`, and `0` is
  excluded by descent (`exists_norm_neg_prime`);
* norms multiply (`exists_norm_of_primes`), and `1 + √2` changes the sign;
* `S` squarefree makes the representation primitive, the sign is chosen so that `σS ≡ 7 mod 8`
  (then `c, d` are odd), one step of `P = 3 + 2√2` gives `0 < d < c`, and one of the next three
  steps satisfies `5 ∤ c(c − d)(c + d)` (`zmod5_phase`).
-/

namespace ConicFarey

lemma eq_zero_of_sq_eq_two_mul_sq :
    ∀ (n : ℕ) (x y : ℤ), x.natAbs = n → x ^ 2 = 2 * y ^ 2 → x = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y hn h
    have hev : ∀ z w : ℤ, z ^ 2 = 2 * w ^ 2 → Even z := fun z w hzw => by
      rcases Int.even_or_odd z with hz | hz
      · exact hz
      · exfalso
        have := hz.pow (n := 2)
        rw [hzw] at this
        exact (Int.not_even_iff_odd.2 this) (even_two_mul _)
    obtain ⟨i, hi⟩ := hev x y h
    have hy : y ^ 2 = 2 * i ^ 2 := by
      have h' : (2 : ℤ) * (y ^ 2 - 2 * i ^ 2) = 0 := by rw [hi] at h; linear_combination -h
      rcases mul_eq_zero.1 h' with h0 | h0
      · norm_num at h0
      · linarith
    obtain ⟨j, hj⟩ := hev y i hy
    have hi2 : i ^ 2 = 2 * j ^ 2 := by
      have h' : (2 : ℤ) * (i ^ 2 - 2 * j ^ 2) = 0 := by rw [hj] at hy; linear_combination -hy
      rcases mul_eq_zero.1 h' with h0 | h0
      · norm_num at h0
      · linarith
    by_contra hx0
    have hi0 : i ≠ 0 := by rintro rfl; apply hx0; rw [hi]; ring
    have hn2 : n = 2 * i.natAbs := by
      rw [← hn, hi, show i + i = 2 * i by ring, Int.natAbs_mul]; rfl
    have hlt : i.natAbs < n := by
      have := Int.natAbs_ne_zero.2 hi0
      omega
    exact hi0 (ih _ hlt i j rfl hi2)

/-- A prime `p ≡ ±1 mod 8` is `−(x² − 2y²)`. -/
lemma exists_norm_neg_prime {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 1 ∨ p % 8 = 7) :
    ∃ x y : ℤ, x ^ 2 - 2 * y ^ 2 = -(p : ℤ) := by
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at h8
  obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_two_iff hp2).2 h8
  have hk : p < (Nat.sqrt p + 1) * (Nat.sqrt p + 1) := Nat.lt_succ_sqrt p
  have hk2 : Nat.sqrt p * Nat.sqrt p < p := by
    rcases (Nat.sqrt_le p).lt_or_eq with h | h
    · exact h
    · exfalso
      rcases hp.eq_one_or_self_of_dvd _ ⟨_, h.symm⟩ with h1 | h1
      · rw [h1] at h; exact hp.one_lt.ne' (by omega)
      · rw [h1] at h; nlinarith [hp.two_le]
  set k := Nat.sqrt p with hkdef
  have hcard : (Finset.univ : Finset (ZMod p)).card <
      (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).card := by
    rw [Finset.card_univ, ZMod.card, Finset.card_product, Finset.card_range]; exact hk
  obtain ⟨⟨a₁, b₁⟩, h₁, ⟨a₂, b₂⟩, h₂, hne, hf⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
      (f := fun ab : ℕ × ℕ => (ab.1 : ZMod p) - r * ab.2) (fun _ _ => Finset.mem_univ _)
  simp only [Finset.mem_product, Finset.mem_range] at h₁ h₂
  obtain ⟨x, hx⟩ : ∃ x : ℤ, x = (a₁ : ℤ) - a₂ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℤ, y = (b₁ : ℤ) - b₂ := ⟨_, rfl⟩
  have hxy : ((x : ℤ) : ZMod p) = r * ((y : ℤ) : ZMod p) := by
    rw [hx, hy]; push_cast; linear_combination hf
  have hdvd : (p : ℤ) ∣ x ^ 2 - 2 * y ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hxy]
    linear_combination (-((y : ℤ) : ZMod p) ^ 2) * hr
  have hkp : ((k : ℤ) * k) < p := by exact_mod_cast hk2
  have hx2 : x ^ 2 < p := by
    have h3 : |x| ≤ k := by rw [abs_le]; constructor <;> omega
    have : x ^ 2 ≤ (k : ℤ) * k := by
      rw [← sq_abs, sq]; exact mul_le_mul h3 h3 (abs_nonneg _) (by positivity)
    linarith
  have hy2 : y ^ 2 < p := by
    have h3 : |y| ≤ k := by rw [abs_le]; constructor <;> omega
    have : y ^ 2 ≤ (k : ℤ) * k := by
      rw [← sq_abs, sq]; exact mul_le_mul h3 h3 (abs_nonneg _) (by positivity)
    linarith
  obtain ⟨t, ht⟩ := hdvd
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have ht1 : t < 1 := by
    by_contra hc
    have : (p : ℤ) * 1 ≤ p * t := mul_le_mul_of_nonneg_left (by omega) hp0.le
    nlinarith [sq_nonneg y]
  have ht2 : -2 < t := by
    by_contra hc
    have : (p : ℤ) * t ≤ p * (-2) := mul_le_mul_of_nonneg_left (by omega) hp0.le
    nlinarith [sq_nonneg x]
  rcases (show t = -1 ∨ t = 0 by omega) with rfl | rfl
  · exact ⟨x, y, by rw [ht]; ring⟩
  · exfalso
    have h0 : x ^ 2 = 2 * y ^ 2 := by rw [mul_zero] at ht; linarith
    have hx0 := eq_zero_of_sq_eq_two_mul_sq _ x y rfl h0
    have hy0 : y = 0 := by
      have : y ^ 2 = 0 := by rw [hx0] at h0; linarith
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    rw [hx] at hx0
    rw [hy] at hy0
    exact hne (Prod.ext (by show a₁ = a₂; omega) (by show b₁ = b₂; omega))

/-- Every `n ≠ 0` whose prime factors are `≡ ±1 mod 8` is `x² − 2y²`. -/
lemma exists_norm_of_primes : ∀ n : ℕ, n ≠ 0 →
    (∀ p : ℕ, p.Prime → p ∣ n → p % 8 = 1 ∨ p % 8 = 7) → ∃ x y : ℤ, x ^ 2 - 2 * y ^ 2 = n := by
  intro n
  induction n using induction_on_primes with
  | zero => intro h; exact absurd rfl h
  | one => intro _ _; exact ⟨1, 0, by norm_num⟩
  | prime_mul p a hp ih =>
    intro hn h
    have ha : a ≠ 0 := by rintro rfl; simp at hn
    obtain ⟨x, y, e⟩ := ih ha (fun q hq hqa => h q hq (dvd_mul_of_dvd_right hqa p))
    obtain ⟨z, w, e'⟩ := exists_norm_neg_prime hp (h p hp (dvd_mul_right p a))
    refine ⟨(z + 2 * w) * x + 2 * (z + w) * y, (z + 2 * w) * y + (z + w) * x, ?_⟩
    push_cast
    linear_combination (-(z ^ 2 - 2 * w ^ 2)) * e - (a : ℤ) * e'

lemma norm_mod_eight {x y n : ℤ} (e : x ^ 2 - 2 * y ^ 2 = n) (hn : Odd n) :
    n % 8 = 1 ∨ n % 8 = 7 := by
  rcases Int.even_or_odd x with ⟨i, hi⟩ | hx
  · exfalso
    have : n = 2 * (2 * i ^ 2 - y ^ 2) := by rw [← e, hi]; ring
    obtain ⟨k, hk⟩ := hn
    generalize 2 * i ^ 2 - y ^ 2 = M at this
    omega
  · obtain ⟨i, hi⟩ := hx
    obtain ⟨I, hI⟩ := Int.even_mul_succ_self i
    rcases Int.even_or_odd y with ⟨j, hj⟩ | ⟨j, hj⟩
    · left
      have : n = 8 * (I - j ^ 2) + 1 := by rw [← e, hi, hj]; linear_combination 4 * hI
      generalize I - j ^ 2 = M at this
      omega
    · right
      obtain ⟨J, hJ⟩ := Int.even_mul_succ_self j
      have : n = 8 * (I - 2 * J) - 1 := by
        rw [← e, hi, hj]; linear_combination 4 * hI - 8 * hJ
      generalize I - 2 * J = M at this
      omega

lemma odd_odd_of_norm {c d P : ℤ} (e : c ^ 2 - 2 * d ^ 2 = P) (h7 : P % 8 = 7) :
    Odd c ∧ Odd d := by
  rcases Int.even_or_odd c with ⟨i, hi⟩ | hc
  · exfalso
    have : P = 2 * (2 * i ^ 2 - d ^ 2) := by rw [← e, hi]; ring
    generalize 2 * i ^ 2 - d ^ 2 = M at this
    omega
  · refine ⟨hc, ?_⟩
    rcases Int.even_or_odd d with ⟨j, hj⟩ | hd
    · exfalso
      obtain ⟨i, hi⟩ := hc
      obtain ⟨I, hI⟩ := Int.even_mul_succ_self i
      have : P = 8 * (I - j ^ 2) + 1 := by rw [← e, hi, hj]; linear_combination 4 * hI
      generalize I - j ^ 2 = M at this
      omega
    · exact hd

lemma zmod5_phase : ∀ c d : ZMod 5, c ^ 2 - 2 * d ^ 2 ≠ 0 →
    c * (c - d) * (c + d) ≠ 0 ∨
    (3 * c + 4 * d) * ((3 * c + 4 * d) - (2 * c + 3 * d)) * ((3 * c + 4 * d) + (2 * c + 3 * d)) ≠ 0 ∨
    (3 * (3 * c + 4 * d) + 4 * (2 * c + 3 * d)) *
      ((3 * (3 * c + 4 * d) + 4 * (2 * c + 3 * d)) - (2 * (3 * c + 4 * d) + 3 * (2 * c + 3 * d))) *
      ((3 * (3 * c + 4 * d) + 4 * (2 * c + 3 * d)) + (2 * (3 * c + 4 * d) + 3 * (2 * c + 3 * d)))
      ≠ 0 := by
  decide

/-- **Corollary 6.2, existence of the traces**: a squarefree `S > 0` whose prime factors are all
`≡ ±1 mod 8` is a trace, with a departure of depth `u = 1`. -/
theorem trace_exists {S : ℤ} (hS : 0 < S) (hsq : Squarefree S)
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ S → p % 8 = 1 ∨ p % 8 = 7) :
    ∃ σ c d : ℤ, (σ = 1 ∨ σ = -1) ∧ IsDeparture σ S c d 1 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, S = n := ⟨S.toNat, (Int.toNat_of_nonneg hS.le).symm⟩
  have hn0 : n ≠ 0 := by rintro rfl; simp at hS
  obtain ⟨x, y, e⟩ :=
    exists_norm_of_primes n hn0 (fun p hp hpn => h p hp (by exact_mod_cast hpn))
  have hodd : Odd (n : ℤ) := by
    rcases Int.even_or_odd (n : ℤ) with he | ho
    · exfalso
      have := h 2 Nat.prime_two (by exact_mod_cast even_iff_two_dvd.1 he)
      norm_num at this
    · exact ho
  have h5 : ¬ (5 : ℤ) ∣ n := fun h5 => by
    have := h 5 Nat.prime_five (by exact_mod_cast h5)
    norm_num at this
  obtain ⟨σ, c₀, d₀, hσ, e0, h7⟩ : ∃ σ c₀ d₀ : ℤ, (σ = 1 ∨ σ = -1) ∧
      c₀ ^ 2 - 2 * d₀ ^ 2 = σ * n ∧ σ * n % 8 = 7 := by
    rcases norm_mod_eight e hodd with h1 | h1
    · exact ⟨-1, x + 2 * y, x + y, Or.inr rfl, by linear_combination -e, by omega⟩
    · exact ⟨1, x, y, Or.inl rfl, by linear_combination e, by omega⟩
  obtain ⟨hco, hdo⟩ := odd_odd_of_norm e0 h7
  have e1 : |c₀| ^ 2 - 2 * |d₀| ^ 2 = σ * n := by rw [sq_abs, sq_abs]; exact e0
  have hc1o : Odd |c₀| := odd_abs.2 hco
  have hd1o : Odd |d₀| := odd_abs.2 hdo
  have hc1 : 0 < |c₀| := abs_pos.2 (fun h0 => by
    rw [h0] at hco; exact (Int.not_even_iff_odd.2 hco) ⟨0, by norm_num⟩)
  have hd1 : 0 < |d₀| := abs_pos.2 (fun h0 => by
    rw [h0] at hdo; exact (Int.not_even_iff_odd.2 hdo) ⟨0, by norm_num⟩)
  have hcop1 : IsCoprime |c₀| |d₀| := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hg1 : (Int.gcd |c₀| |d₀| : ℤ) ∣ |c₀| := Int.gcd_dvd_left _ _
    have hg2 : (Int.gcd |c₀| |d₀| : ℤ) ∣ |d₀| := Int.gcd_dvd_right _ _
    have hgg : (Int.gcd |c₀| |d₀| : ℤ) * (Int.gcd |c₀| |d₀| : ℤ) ∣ (n : ℤ) := by
      have : (Int.gcd |c₀| |d₀| : ℤ) * (Int.gcd |c₀| |d₀| : ℤ) ∣ |c₀| ^ 2 - 2 * |d₀| ^ 2 := by
        rw [sq, sq]
        exact dvd_sub (mul_dvd_mul hg1 hg1) (Dvd.dvd.mul_left (mul_dvd_mul hg2 hg2) 2)
      rw [e1] at this
      rcases hσ with rfl | rfl
      · simpa using this
      · rwa [neg_one_mul, dvd_neg] at this
    have hu := hsq _ hgg
    rw [Int.isUnit_iff] at hu
    omega
  have good : ∀ c d : ℤ, 0 < c → 0 < d → Odd c → Odd d → IsCoprime c d →
      c ^ 2 - 2 * d ^ 2 = σ * n →
      ∃ c' d' : ℤ, 0 < c' ∧ 0 < d' ∧ Odd c' ∧ Odd d' ∧ IsCoprime c' d' ∧
        c' ^ 2 - 2 * d' ^ 2 = σ * n ∧ d' < c' ∧
        (c' : ZMod 5) = 3 * c + 4 * d ∧ (d' : ZMod 5) = 2 * c + 3 * d := by
    intro c d hc hd hco hdo hcop e
    refine ⟨3 * c + 4 * d, 2 * c + 3 * d, by omega, by omega, ?_, ?_, ?_, by rw [← e]; ring,
      by omega, by push_cast; ring, by push_cast; ring⟩
    · rw [show 3 * c + 4 * d = 3 * c + 2 * (2 * d) by ring]
      exact (Odd.mul (by decide) hco).add_even (even_two_mul _)
    · exact (even_two_mul c).add_odd (Odd.mul (by decide) hdo)
    · obtain ⟨α, β, hab⟩ := hcop
      exact ⟨3 * α - 2 * β, -4 * α + 3 * β, by linear_combination hab⟩
  have five_of : ∀ a b : ℤ, (a : ZMod 5) * (a - b) * (a + b) ≠ 0 →
      ¬ (5 : ℤ) ∣ a * (a - b) * (a + b) := fun a b hab hd => hab (by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a * (a - b) * (a + b)) 5).2 (by exact_mod_cast hd)
    push_cast at this
    exact this)
  obtain ⟨c₂, d₂, p1, p2, p3, p4, p5, p6, p7, -, -⟩ := good _ _ hc1 hd1 hc1o hd1o hcop1 e1
  obtain ⟨c₃, d₃, q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := good _ _ p1 p2 p3 p4 p5 p6
  obtain ⟨c₄, d₄, -, r2, r3, r4, r5, r6, r7, r8, r9⟩ := good _ _ q1 q2 q3 q4 q5 q6
  have hne5 : (c₂ : ZMod 5) ^ 2 - 2 * (d₂ : ZMod 5) ^ 2 ≠ 0 := by
    intro h0
    apply h5
    have : ((c₂ ^ 2 - 2 * d₂ ^ 2 : ℤ) : ZMod 5) = 0 := by push_cast; exact h0
    rw [p6, ZMod.intCast_zmod_eq_zero_iff_dvd] at this
    have : (5 : ℤ) ∣ σ * n := by exact_mod_cast this
    rcases hσ with rfl | rfl
    · simpa using this
    · rwa [neg_one_mul, dvd_neg] at this
  rcases zmod5_phase _ _ hne5 with hA | hA | hA
  · exact ⟨σ, c₂, d₂, hσ, ⟨p3, p4, p2, p7, p5, five_of _ _ hA, one_pos, by rw [p6]; ring⟩⟩
  · rw [← q8, ← q9] at hA
    exact ⟨σ, c₃, d₃, hσ, ⟨q3, q4, q2, q7, q5, five_of _ _ hA, one_pos, by rw [q6]; ring⟩⟩
  · rw [← q8, ← q9, ← r8, ← r9] at hA
    exact ⟨σ, c₄, d₄, hσ, ⟨r3, r4, r2, r7, r5, five_of _ _ hA, one_pos, by rw [r6]; ring⟩⟩

/-- **Corollary 6.2, last sentence**: a squarefree `S > 0` is a trace if and only if every prime
factor of `S` is `≡ ±1 mod 8`. -/
theorem trace_iff {S : ℤ} (hS : 0 < S) (hsq : Squarefree S) :
    (∃ σ c d u : ℤ, (σ = 1 ∨ σ = -1) ∧ IsDeparture σ S c d u) ↔
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ S → p % 8 = 1 ∨ p % 8 = 7 :=
  ⟨fun ⟨_, _, _, _, _, h⟩ _ hp hpS => trace_prime_mod_eight h hp hpS,
   fun h => let ⟨σ, c, d, hσ, hd⟩ := trace_exists hS hsq h; ⟨σ, c, d, 1, hσ, hd⟩⟩

end ConicFarey
