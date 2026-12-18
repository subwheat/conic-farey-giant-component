import ConicFarey.OneComponent
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Brick Q9: `(V(K) - C(K))/N_S(X) → 0` for `K = o(X)` (Theorem 1.2, Proposition 4.1)

`graphK σ S X K` is the graph `G_K` of the paper on the departures with `c ≤ X` (an edge when
`K₁ ≤ K`), seen as a graph on all triples whose edges stay inside `departures σ S X`.
`Vcount` is the number of non-isolated vertices, `Ccount` the size of the largest component.

* `Ccount_le`: `C ≤ V + 1` (a component with two vertices has no isolated vertex);
* `V_sub_C_le` (from `one_component`): `V - C ≤ ε N` for `X` large;
* `tendsto_V_sub_C`: `(V(K) - C(K))/N_S(X) → 0` whenever `K/X → 0`.
-/

open Finset Filter Topology

namespace ConicFarey

lemma K1_comm (x y : ℤ × ℤ × ℤ) : K1 x y = K1 y x := by
  unfold K1
  push_cast
  rw [abs_sub_comm]

/-- The graph `G_K` on the departures with `c ≤ X`. -/
noncomputable def graphK (σ S : ℤ) (X K : ℝ) : SimpleGraph (ℤ × ℤ × ℤ) where
  Adj x y := x ∈ departures σ S X ∧ y ∈ departures σ S X ∧ x ≠ y ∧ K1 x y ≤ K
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.1.symm, by rw [K1_comm]; exact h.2.2.2⟩⟩
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

/-- `V(K)`: the number of non-isolated departures. -/
noncomputable def Vcount (σ S : ℤ) (X K : ℝ) : ℕ := by
  classical
  exact ((departures σ S X).filter fun x => ∃ y, (graphK σ S X K).Adj x y).card

/-- `C(K)`: the size of the largest component. -/
noncomputable def Ccount (σ S : ℤ) (X K : ℝ) : ℕ := by
  classical
  exact (departures σ S X).sup fun x =>
    ((departures σ S X).filter fun y => (graphK σ S X K).Reachable x y).card

/-- `C ≤ V + 1`. -/
lemma Ccount_le (σ S : ℤ) (X K : ℝ) : Ccount σ S X K ≤ Vcount σ S X K + 1 := by
  classical
  unfold Ccount Vcount
  apply Finset.sup_le
  intro x hx
  set R := (departures σ S X).filter fun y => (graphK σ S X K).Reachable x y
  by_cases h : R.card ≤ 1
  · omega
  · have hsub : R ⊆ (departures σ S X).filter fun x => ∃ y, (graphK σ S X K).Adj x y := by
      intro w hw
      rw [mem_filter] at hw ⊢
      refine ⟨hw.1, ?_⟩
      obtain ⟨u, hu, huw⟩ := Finset.exists_mem_ne (not_le.1 h) w
      have hxu := (mem_filter.1 hu).2
      have hwu : (graphK σ S X K).Reachable w u := hw.2.symm.trans hxu
      obtain ⟨p⟩ := hwu
      cases p with
      | nil => exact absurd rfl huw
      | cons hadj _ => exact ⟨_, hadj⟩
    have := card_le_card hsub
    convert this.trans (Nat.le_succ _) using 2

/-- **From Proposition 4.1**: for `K = o(X)` and `ε > 0`, `V - C ≤ ε N` for `X` large. -/
theorem V_sub_C_le {σ S c₀ d₀ u₀ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : Squarefree S)
    (hS0 : 0 < S) (h0 : IsDeparture σ S c₀ d₀ u₀) {K : ℝ → ℝ}
    (hK : Tendsto (fun X => K X / X) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X in atTop, (Vcount σ S X (K X) : ℝ) ≤
      Ccount σ S X (K X) + ε * (departures σ S X).card := by
  classical
  have hc₀ : ∀ᶠ X in atTop, ((c₀, d₀, u₀) : ℤ × ℤ × ℤ) ∈ departures σ S X := by
    filter_upwards [eventually_ge_atTop (c₀ : ℝ)] with X hX
    rw [mem_departures hσ hS0]
    exact ⟨h0, hX⟩
  filter_upwards [one_component hσ hS hS0 h0 hK hε, hc₀] with X hX hx₀
  obtain ⟨A, hA, hcard, hprop⟩ := hX
  set D := departures σ S X with hD
  set G := graphK σ S X (K X) with hG
  -- the non-isolated members of `A` are reachable from `x₀`
  have hreach : A.filter (fun x => ∃ y, G.Adj x y) ⊆
      D.filter (fun y => G.Reachable (c₀, d₀, u₀) y) := by
    intro x hx
    rw [mem_filter] at hx ⊢
    obtain ⟨hxA, y, hxy⟩ := hx
    refine ⟨hA hxA, ?_⟩
    obtain ⟨hxD, hyD, hne, hK1⟩ := hxy
    have h1 := hprop x hxA y hyD hne.symm hK1
    have hyx : G.Adj y x := ⟨hyD, hxD, hne.symm, by rw [K1_comm]; exact hK1⟩
    by_cases hy : y = (c₀, d₀, u₀)
    · rw [← hy]
      exact hyx.reachable
    · have hadj : G.Adj (c₀, d₀, u₀) y := ⟨hx₀, hyD, fun h => hy h.symm, h1⟩
      exact hadj.reachable.trans hyx.reachable
  have hC : (D.filter (fun y => G.Reachable (c₀, d₀, u₀) y)).card ≤ Ccount σ S X (K X) := by
    unfold Ccount
    exact Finset.le_sup (f := fun x => (D.filter fun y => G.Reachable x y).card) hx₀
  have hV : D.filter (fun x => ∃ y, G.Adj x y) ⊆
      A.filter (fun x => ∃ y, G.Adj x y) ∪ (D \ A) := by
    intro x hx
    rw [mem_filter] at hx
    by_cases hxA : x ∈ A
    · exact mem_union_left _ (mem_filter.2 ⟨hxA, hx.2⟩)
    · exact mem_union_right _ (mem_sdiff.2 ⟨hx.1, hxA⟩)
  have hcardV : Vcount σ S X (K X) ≤
      (A.filter (fun x => ∃ y, G.Adj x y)).card + (D \ A).card := by
    unfold Vcount
    exact (card_le_card hV).trans (card_union_le _ _)
  have hsd := card_sdiff_add_card_eq_card hA
  have r1 : (Vcount σ S X (K X) : ℝ) ≤ Ccount σ S X (K X) + (D \ A).card := by
    have := (card_le_card hreach).trans hC
    have : Vcount σ S X (K X) ≤ Ccount σ S X (K X) + (D \ A).card := by omega
    exact_mod_cast this
  have r2 : ((D \ A).card : ℝ) + A.card = D.card := by exact_mod_cast hsd
  linarith

/-- **Theorem 1.2 (one component)**: `(V(K) - C(K))/N_S(X) → 0` whenever `K = o(X)`. -/
theorem tendsto_V_sub_C {σ S c₀ d₀ u₀ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hS : Squarefree S)
    (hS0 : 0 < S) (h0 : IsDeparture σ S c₀ d₀ u₀) {K : ℝ → ℝ}
    (hK : Tendsto (fun X => K X / X) atTop (𝓝 0)) :
    Tendsto (fun X => ((Vcount σ S X (K X) : ℝ) - Ccount σ S X (K X)) /
      (departures σ S X).card) atTop (𝓝 0) := by
  have hN : Tendsto (fun X => ((departures σ S X).card : ℝ)) atTop atTop := by
    have h := (tendsto_departures_nu hσ hS hS0 h0).pos_mul_atTop (nuS_pos hσ hS0 h0) tendsto_id
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with X hX
    simp only [id]
    field_simp
  rw [tendsto_order]
  constructor
  · intro a ha
    have h1 : Tendsto (fun X => (-1 : ℝ) / (departures σ S X).card) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hN
    filter_upwards [h1.eventually (lt_mem_nhds ha), hN.eventually_gt_atTop 0] with X hX hNpos
    have hle : (-1 : ℝ) ≤ (Vcount σ S X (K X) : ℝ) - Ccount σ S X (K X) := by
      have := Ccount_le σ S X (K X)
      have : (Ccount σ S X (K X) : ℝ) ≤ Vcount σ S X (K X) + 1 := by exact_mod_cast this
      linarith
    exact lt_of_lt_of_le hX (div_le_div_of_nonneg_right hle hNpos.le)
  · intro b hb
    filter_upwards [V_sub_C_le hσ hS hS0 h0 hK (half_pos hb), hN.eventually_gt_atTop 0]
      with X hX hNpos
    rw [div_lt_iff₀ hNpos]
    nlinarith

end ConicFarey
