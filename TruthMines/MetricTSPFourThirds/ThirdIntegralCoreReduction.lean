import TruthMines.MetricTSPFourThirds.ClosedWalkShortcutting

/-!
# Third-Integral Subtour-LP Core Structure, `k = 1` Impossibility, and `1`-Path Re-Insertion

Formalizes the structural reduction of third-integral subtour-LP points (`x_e ∈ {0, 1/3, 2/3, 1}`,
`x ∈ subtourLP n`) underlying the resolution of Fischetti's Conjecture 8(ii) (`|supp(x)| ≤ n + 7`):
1. Scaled integer weights `thirdWeight x e ∈ {0, 1, 2, 3}` are `6`-regular and `6`-edge-connected,
   with total off-diagonal scaled weight `3 * n`.
2. **Vertex Profile & `1`-Path Isolation (`thirdIntegral_vertex_profile`)**: every vertex satisfies
   `d₁ + 2 * d₂ + 3 * d₃ = 6`; internal `1`-path vertices (`d₃ = 2`) have `d₁ = d₂ = 0`, `1`-path
   endpoints (`d₃ = 1`) have active weight-`3` residual degree `d₁ + 2 * d₂ = 3`, and unsubdivided
   core vertices (`d₃ = 0`) have even `d₁ ∈ {0, 2, 4, 6}`.
3. **Impossibility of Excess `k = 1` (`supportCard_ne_add_one_of_isThirdIntegral`)**: for **all**
   `3 ≤ n`, no third-integral `x ∈ subtourLP n` has `|supp(x)| = n + 1`.
4. **`1`-Path Parity Re-Insertion & `9`-Eulerian Load Criterion (`onePath_reinsertion_load_iff`)**:
   routing multiplicity `1` when an active split has odd degree and `2` when even restores even
   Eulerian degree `(≥ 2)` on both sides across all local parity states, and achieves cumulative
   `1`-edge load `≤ 12` across `9` multigraphs if and only if at least `6` of the `9` core
   multigraphs induce odd degree on the active split.
-/

set_option autoImplicit false

namespace TruthMines.MetricTSPFourThirds

open Finset

/-- Predicate that a subtour-LP point `x` is third-integral (`x e ∈ {0, 1/3, 2/3, 1}` on all
off-diagonal edges `e ∈ edgeFinset n`). -/
def IsThirdIntegral (n : ℕ) (x : Sym2 (Fin n) → ℝ) : Prop :=
  ∀ e ∈ edgeFinset n, x e = 0 ∨ x e = (1 : ℝ) / 3 ∨ x e = (2 : ℝ) / 3 ∨ x e = 1

/-- Scaled integer weight `3 * x(e) ∈ {0, 1, 2, 3}` of a third-integral point `x`. -/
noncomputable def thirdWeight {n : ℕ} (x : Sym2 (Fin n) → ℝ) (e : Sym2 (Fin n)) : ℕ :=
  by
    classical
    exact if x e = 1 then 3 else if x e = (2 : ℝ) / 3 then 2 else if x e = (1 : ℝ) / 3 then 1 else 0

/-- Support `Finset` `{e ∈ edgeFinset n | x e ≠ 0}` of `x`. -/
noncomputable def supportEdges (n : ℕ) (x : Sym2 (Fin n) → ℝ) : Finset (Sym2 (Fin n)) :=
  by
    classical
    exact (edgeFinset n).filter fun e => x e ≠ 0

lemma thirdWeight_cast_eq {n : ℕ} {x : Sym2 (Fin n) → ℝ} (h3 : IsThirdIntegral n x)
    {e : Sym2 (Fin n)} (he : e ∈ edgeFinset n) :
    (thirdWeight x e : ℝ) = 3 * x e := by
  classical
  dsimp [thirdWeight]
  rcases h3 e he with h | h | h | h <;> simp [h] <;> norm_num

lemma thirdWeight_le_three {n : ℕ} (x : Sym2 (Fin n) → ℝ) (e : Sym2 (Fin n)) :
    thirdWeight x e ≤ 3 := by
  classical
  dsimp [thirdWeight]
  split_ifs <;> omega

lemma mem_supportEdges_iff_thirdWeight_pos {n : ℕ} {x : Sym2 (Fin n) → ℝ}
    (h3 : IsThirdIntegral n x) {e : Sym2 (Fin n)} :
    e ∈ supportEdges n x ↔ e ∈ edgeFinset n ∧ 1 ≤ thirdWeight x e := by
  classical
  simp only [supportEdges, Finset.mem_filter]
  constructor
  · rintro ⟨he, hne⟩
    refine ⟨he, ?_⟩
    dsimp [thirdWeight]
    rcases h3 e he with h | h | h | h
    · exact absurd h hne
    · simp [h]; norm_num
    · simp [h]; norm_num
    · simp [h]
  · rintro ⟨he, hpos⟩
    refine ⟨he, fun h0 => ?_⟩
    have hc := thirdWeight_cast_eq h3 he
    rw [h0, mul_zero] at hc
    have hz : thirdWeight x e = 0 := by exact_mod_cast hc
    omega

/-- Every third-integral `x ∈ subtourLP n` has scaled degree `6` at every vertex `v : Fin n`. -/
theorem thirdWeight_deg_eq_six {n : ℕ} {x : Sym2 (Fin n) → ℝ}
    (hx : x ∈ subtourLP n) (h3 : IsThirdIntegral n x) (v : Fin n) :
    ∑ e ∈ cutEdges ({v} : Finset (Fin n)), thirdWeight x e = 6 := by
  have hcast : ((∑ e ∈ cutEdges ({v} : Finset (Fin n)), thirdWeight x e : ℕ) : ℝ) = ((6 : ℕ) : ℝ) := by
    push_cast
    have hcongr :
        (∑ e ∈ cutEdges ({v} : Finset (Fin n)), (thirdWeight x e : ℝ)) =
          3 * cutSum x {v} := by
      dsimp [cutSum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      exact thirdWeight_cast_eq h3 (cutEdges_subset_edgeFinset _ he)
    rw [hcongr, hx.2.1 v]
    norm_num
  exact Nat.cast_injective hcast

/-- Every third-integral `x ∈ subtourLP n` is `6`-edge-connected in scaled weights across every
nonempty proper cut `S ⊂ Fin n`. -/
theorem six_le_thirdWeight_cut {n : ℕ} {x : Sym2 (Fin n) → ℝ}
    (hx : x ∈ subtourLP n) (h3 : IsThirdIntegral n x)
    {S : Finset (Fin n)} (hNe : S.Nonempty) (hProper : S ≠ Finset.univ) :
    6 ≤ ∑ e ∈ cutEdges S, thirdWeight x e := by
  have hcast : ((6 : ℕ) : ℝ) ≤ ((∑ e ∈ cutEdges S, thirdWeight x e : ℕ) : ℝ) := by
    push_cast
    have hcongr :
        (∑ e ∈ cutEdges S, (thirdWeight x e : ℝ)) = 3 * cutSum x S := by
      dsimp [cutSum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      exact thirdWeight_cast_eq h3 (cutEdges_subset_edgeFinset _ he)
    have hcut := hx.2.2 S hNe hProper
    linarith
  exact Nat.cast_le.mp hcast

/-- Total off-diagonal scaled weight of any third-integral `x ∈ subtourLP n` equals `3 * n`. -/
theorem sum_edgeFinset_thirdWeight {n : ℕ} {x : Sym2 (Fin n) → ℝ}
    (hx : x ∈ subtourLP n) (h3 : IsThirdIntegral n x) :
    ∑ e ∈ edgeFinset n, thirdWeight x e = 3 * n := by
  have hcast : ((∑ e ∈ edgeFinset n, thirdWeight x e : ℕ) : ℝ) = ((3 * n : ℕ) : ℝ) := by
    have hDouble :
        2 * (∑ e ∈ edgeFinset n, x e) = 2 * (n : ℝ) := by
      calc
        2 * (∑ e ∈ edgeFinset n, x e)
            = ∑ e ∈ edgeFinset n,
                (∑ v : Fin n, if e ∈ cutEdges ({v} : Finset (Fin n)) then (1 : ℝ) else 0) * x e := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun e he => ?_
              have hs := sum_singleton_cut_potentials (fun _ : Fin n => (1 : ℝ)) he
              have htwo :
                  Sym2.lift ⟨fun (_ _ : Fin n) => (1 : ℝ) + 1, fun _ _ => add_comm _ _⟩ e = 2 := by
                induction e using Sym2.ind with | _ _ _ => norm_num
              rw [hs, htwo]
        _ = ∑ v : Fin n, cutSum x {v} := by
              have h1 :
                  (∑ e ∈ edgeFinset n,
                    (∑ v : Fin n, if e ∈ cutEdges ({v} : Finset (Fin n)) then (1 : ℝ) else 0) * x e) =
                  ∑ v : Fin n, ∑ e ∈ edgeFinset n,
                    if e ∈ cutEdges ({v} : Finset (Fin n)) then x e else 0 := by
                trans (∑ e ∈ edgeFinset n, ∑ v : Fin n,
                  if e ∈ cutEdges ({v} : Finset (Fin n)) then x e else 0)
                · refine Finset.sum_congr rfl fun e _ => ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
                · exact Finset.sum_comm
              rw [h1]
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [← Finset.sum_filter]
              have hsub : (edgeFinset n).filter (fun e => e ∈ cutEdges ({v} : Finset (Fin n))) =
                  cutEdges ({v} : Finset (Fin n)) := by
                ext e
                simp only [mem_filter, and_iff_right_iff_imp]
                exact fun h => cutEdges_subset_edgeFinset _ h
              rw [hsub, cutSum]
        _ = 2 * (n : ℝ) := by
              simp [hx.2.1, mul_comm]
    push_cast
    have hsum_3x :
        (∑ e ∈ edgeFinset n, (thirdWeight x e : ℝ)) = 3 * (∑ e ∈ edgeFinset n, x e) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun e he => thirdWeight_cast_eq h3 he
    rw [hsum_3x]
    linarith
  exact Nat.cast_injective hcast

/-- Number of incident edges at `v` of scaled weight `k ∈ {1, 2, 3}`. -/
noncomputable def incWeightCard {n : ℕ} (x : Sym2 (Fin n) → ℝ) (v : Fin n) (k : ℕ) : ℕ :=
  by
    classical
    exact ((cutEdges ({v} : Finset (Fin n))).filter fun e => thirdWeight x e = k).card

private lemma sum_thirdWeight_eq_weighted_cards {n : ℕ} (x : Sym2 (Fin n) → ℝ)
    (S : Finset (Sym2 (Fin n))) :
    by
      classical
      exact ∑ e ∈ S, thirdWeight x e =
        (S.filter fun e => thirdWeight x e = 1).card +
        2 * (S.filter fun e => thirdWeight x e = 2).card +
        3 * (S.filter fun e => thirdWeight x e = 3).card := by
  classical
  have hpoint :
      (∑ e ∈ S, thirdWeight x e) =
        ∑ e ∈ S,
          ((if thirdWeight x e = 1 then 1 else 0) +
           2 * (if thirdWeight x e = 2 then 1 else 0) +
           3 * (if thirdWeight x e = 3 then 1 else 0)) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    have hle := thirdWeight_le_three x e
    split_ifs <;> omega
  rw [hpoint, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  simp

/-- **Third-Integral Vertex Profile Theorem**:
At every vertex `v : Fin n` of a third-integral `x ∈ subtourLP n`:
1. `incWeightCard x v 1 + 2 * incWeightCard x v 2 + 3 * incWeightCard x v 3 = 6`.
2. `incWeightCard x v 3 ≤ 2`, and if `incWeightCard x v 3 = 2` (internal `1`-path vertex),
   `incWeightCard x v 1 = 0 ∧ incWeightCard x v 2 = 0`.
3. If `incWeightCard x v 3 = 1` (`1`-path endpoint), `incWeightCard x v 1 + 2 * incWeightCard x v 2 = 3`
   (`incWeightCard x v 1 ∈ {1, 3}`).
4. If `incWeightCard x v 3 = 0` (unsubdivided core vertex), `Even (incWeightCard x v 1)`. -/
theorem thirdIntegral_vertex_profile {n : ℕ} {x : Sym2 (Fin n) → ℝ}
    (hx : x ∈ subtourLP n) (h3 : IsThirdIntegral n x) (v : Fin n) :
    let d₁ := incWeightCard x v 1
    let d₂ := incWeightCard x v 2
    let d₃ := incWeightCard x v 3
    d₁ + 2 * d₂ + 3 * d₃ = 6 ∧
    d₃ ≤ 2 ∧
    (d₃ = 2 → d₁ = 0 ∧ d₂ = 0) ∧
    (d₃ = 1 → d₁ + 2 * d₂ = 3 ∧ (d₁ = 1 ∨ d₁ = 3)) ∧
    (d₃ = 0 → Even d₁) := by
  dsimp only [incWeightCard]
  have hsum := thirdWeight_deg_eq_six hx h3 v
  rw [sum_thirdWeight_eq_weighted_cards x (cutEdges ({v} : Finset (Fin n)))] at hsum
  refine ⟨hsum, by omega, fun h => by omega, fun h => ⟨by omega, by omega⟩, fun h => ?_⟩
  refine ⟨3 - ((cutEdges ({v} : Finset (Fin n))).filter fun e => thirdWeight x e = 2).card, ?_⟩
  omega

private lemma card_offDiag_in_subset_le_one {n : ℕ} (A : Finset (Fin n)) (hA : A.card ≤ 2) :
    ((edgeFinset n).filter fun e => ∀ u ∈ e, u ∈ A).card ≤ 1 := by
  by_contra hgt
  have htwo : 1 < ((edgeFinset n).filter fun e => ∀ u ∈ e, u ∈ A).card := by omega
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp htwo
  simp only [Finset.mem_filter] at he₁ he₂
  induction e₁ using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := mem_edgeFinset_iff.mp he₁.1
    have haA : a ∈ A := he₁.2 a (Sym2.mem_mk_left a b)
    have hbA : b ∈ A := he₁.2 b (Sym2.mem_mk_right a b)
    have hsub : ({a, b} : Finset (Fin n)) ⊆ A := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hcard_ab : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair hab
    have hA_eq : A = {a, b} :=
      (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    induction e₂ using Sym2.ind with
    | _ c d =>
      have hcd : c ≠ d := mem_edgeFinset_iff.mp he₂.1
      have hc : c ∈ ({a, b} : Finset (Fin n)) := hA_eq ▸ he₂.2 c (Sym2.mem_mk_left c d)
      have hd : d ∈ ({a, b} : Finset (Fin n)) := hA_eq ▸ he₂.2 d (Sym2.mem_mk_right c d)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
      have heq12 : s(c, d) = s(a, b) := by
        rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
        · exact absurd rfl hcd
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hcd
      exact hne heq12.symm

/-- **Impossibility of Excess `k = 1` for All `n ≥ 3`**:
No third-integral `x ∈ subtourLP n` has `|supp(x)| = n + 1`. -/
theorem supportCard_ne_add_one_of_isThirdIntegral {n : ℕ} (_hn : 3 ≤ n)
    {x : Sym2 (Fin n) → ℝ} (hx : x ∈ subtourLP n) (h3 : IsThirdIntegral n x) :
    (supportEdges n x).card ≠ n + 1 := by
  classical
  intro hCard
  let E1 := (edgeFinset n).filter fun e => thirdWeight x e = 1
  let E2 := (edgeFinset n).filter fun e => thirdWeight x e = 2
  let E3 := (edgeFinset n).filter fun e => thirdWeight x e = 3
  have hSuppCard : (supportEdges n x).card = E1.card + E2.card + E3.card := by
    have hpart :
        supportEdges n x = E1 ∪ E2 ∪ E3 := by
      ext e
      rw [mem_supportEdges_iff_thirdWeight_pos h3]
      simp only [E1, E2, E3, Finset.mem_union, Finset.mem_filter]
      have hle := thirdWeight_le_three x e
      constructor
      · rintro ⟨he, hpos⟩
        have : thirdWeight x e = 1 ∨ thirdWeight x e = 2 ∨ thirdWeight x e = 3 := by omega
        rcases this with h1 | h2 | h3'
        · exact Or.inl (Or.inl ⟨he, h1⟩)
        · exact Or.inl (Or.inr ⟨he, h2⟩)
        · exact Or.inr ⟨he, h3'⟩
      · rintro ((⟨he, h1⟩ | ⟨he, h2⟩) | ⟨he, h3'⟩) <;> refine ⟨he, by omega⟩
    have hd12 : Disjoint E1 E2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hd123 : Disjoint (E1 ∪ E2) E3 := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega,
             Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega⟩
    rw [hpart, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]
  have hWsum := sum_edgeFinset_thirdWeight hx h3
  rw [sum_thirdWeight_eq_weighted_cards x (edgeFinset n)] at hWsum
  change E1.card + 2 * E2.card + 3 * E3.card = 3 * n at hWsum
  have hm12 : 2 * E1.card + E2.card = 3 := by omega
  -- Residual non-1-edge degree at each vertex
  let resDeg : Fin n → ℕ := fun v => incWeightCard x v 1 + 2 * incWeightCard x v 2
  have hResProfile : ∀ v : Fin n,
      resDeg v + 3 * incWeightCard x v 3 = 6 :=
    fun v => (thirdIntegral_vertex_profile hx h3 v).1
  have hSumInc : ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
      (∑ v : Fin n, incWeightCard x v k) =
        2 * ((edgeFinset n).filter fun e => thirdWeight x e = k).card := by
    intro k _ _
    dsimp [incWeightCard]
    simp only [Finset.card_filter]
    have h1 :
        (∑ v : Fin n, ∑ e ∈ cutEdges ({v} : Finset (Fin n)),
          if thirdWeight x e = k then (1 : ℕ) else 0) =
        ∑ v : Fin n, ∑ e ∈ edgeFinset n,
          if e ∈ cutEdges ({v} : Finset (Fin n)) ∧ thirdWeight x e = k then 1 else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      have hsub : (edgeFinset n).filter (fun e => e ∈ cutEdges ({v} : Finset (Fin n))) =
          cutEdges ({v} : Finset (Fin n)) := by
        ext e
        simp only [mem_filter, and_iff_right_iff_imp]
        exact fun h => cutEdges_subset_edgeFinset _ h
      conv_lhs => rw [← hsub]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => by
        by_cases hmem : e ∈ cutEdges ({v} : Finset (Fin n)) <;>
          by_cases hwk : thirdWeight x e = k <;> simp [hmem, hwk]
    rw [h1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    by_cases hwk : thirdWeight x e = k
    · simp only [hwk, and_true, ↓reduceIte, mul_one]
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := mem_edgeFinset_iff.mp he
        have hcongr :
            (∑ v : Fin n, if s(a, b) ∈ cutEdges ({v} : Finset (Fin n)) then (1 : ℕ) else 0) =
              ((Finset.univ.filter fun v : Fin n => v = a ∨ v = b).card) := by
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun v _ => ?_
          simp only [mem_cutEdges_singleton_iff v hab]
        rw [hcongr]
        have hpair : (Finset.univ.filter fun v : Fin n => v = a ∨ v = b) = {a, b} := by
          ext v; simp
        rw [hpair, Finset.card_pair hab]
    · simp [hwk]
  have hSumRes : (∑ v : Fin n, resDeg v) = 2 * E1.card + 4 * E2.card := by
    dsimp [resDeg, E1, E2]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hSumInc 1 (by omega) (by omega),
      hSumInc 2 (by omega) (by omega)]
    omega
  -- Active vertex set A = {v | 0 < resDeg v}
  let A : Finset (Fin n) := Finset.univ.filter fun v => 0 < resDeg v
  have hEdgesInA : E1 ∪ E2 ⊆ (edgeFinset n).filter fun e => ∀ u ∈ e, u ∈ A := by
    intro e he
    simp only [E1, E2, Finset.mem_union, Finset.mem_filter] at he ⊢
    rcases he with ⟨he0, hw1⟩ | ⟨he0, hw2⟩
    · refine ⟨he0, fun u hu => ?_⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := mem_edgeFinset_iff.mp he0
        have he_cut : s(a, b) ∈ cutEdges ({u} : Finset (Fin n)) := by
          rw [mem_cutEdges_singleton_iff u hab]
          exact Sym2.mem_iff.mp hu
        have hpos1 : 1 ≤ incWeightCard x u 1 :=
          Finset.card_pos.mpr ⟨s(a, b), Finset.mem_filter.mpr ⟨he_cut, hw1⟩⟩
        dsimp [resDeg]; omega
    · refine ⟨he0, fun u hu => ?_⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := mem_edgeFinset_iff.mp he0
        have he_cut : s(a, b) ∈ cutEdges ({u} : Finset (Fin n)) := by
          rw [mem_cutEdges_singleton_iff u hab]
          exact Sym2.mem_iff.mp hu
        have hpos2 : 1 ≤ incWeightCard x u 2 :=
          Finset.card_pos.mpr ⟨s(a, b), Finset.mem_filter.mpr ⟨he_cut, hw2⟩⟩
        dsimp [resDeg]; omega
  -- Case split on (E1.card, E2.card) from 2*E1.card + E2.card = 3: (0, 3) or (1, 1)
  have hCases : (E1.card = 0 ∧ E2.card = 3) ∨ (E1.card = 1 ∧ E2.card = 1) := by omega
  rcases hCases with ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩
  · -- Case (0, 3): E1 = ∅, every v ∈ A has incWeightCard v 1 = 0, so resDeg v = 2*d₂ and
    -- 2*d₂ + 3*d₃ = 6 with resDeg v > 0 forces resDeg v = 6! Thus 6 * A.card = 12 => A.card ≤ 2.
    have hE1_empty : E1 = ∅ := Finset.card_eq_zero.mp hm1
    have hSixOnA : ∀ v ∈ A, 6 ≤ resDeg v := by
      intro v hv
      have hv_pos : 0 < resDeg v := (Finset.mem_filter.mp hv).2
      have hd1_zero : incWeightCard x v 1 = 0 := by
        by_contra hne0
        obtain ⟨e, he⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
        simp only [Finset.mem_filter] at he
        have heE1 : e ∈ E1 := Finset.mem_filter.mpr ⟨cutEdges_subset_edgeFinset _ he.1, he.2⟩
        rw [hE1_empty] at heE1
        simp at heE1
      have hp := hResProfile v
      dsimp [resDeg] at hv_pos hp ⊢
      omega
    have hA_card : A.card ≤ 2 := by
      have h1 : 6 * A.card ≤ ∑ v ∈ A, resDeg v := by
        have hle := Finset.sum_le_sum hSixOnA
        simp only [Finset.sum_const, smul_eq_mul] at hle
        omega
      have h2 : ∑ v ∈ A, resDeg v ≤ ∑ v : Fin n, resDeg v :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      omega
    have hCardSub := Finset.card_le_card hEdgesInA
    have hLe1 := card_offDiag_in_subset_le_one A hA_card
    have hE12_card : (E1 ∪ E2).card = 3 := by
      rw [hE1_empty, Finset.empty_union, hm2]
    omega
  · -- Case (1, 1): every v ∈ A has resDeg v ≥ 3 (since d₃ = 2 => resDeg = 0),
    -- and ∑ resDeg = 6 => 3 * A.card ≤ 6 => A.card ≤ 2, while (E1 ∪ E2).card = 2 ≤ 1!
    have hThreeOnA : ∀ v ∈ A, 3 ≤ resDeg v := by
      intro v hv
      have hv_pos : 0 < resDeg v := (Finset.mem_filter.mp hv).2
      have hp := hResProfile v
      omega
    have hA_card : A.card ≤ 2 := by
      have h1 : 3 * A.card ≤ ∑ v ∈ A, resDeg v := by
        have hle := Finset.sum_le_sum hThreeOnA
        simp only [Finset.sum_const, smul_eq_mul] at hle
        omega
      have h2 : ∑ v ∈ A, resDeg v ≤ ∑ v : Fin n, resDeg v :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      omega
    have hd12 : Disjoint E1 E2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hE12_card : (E1 ∪ E2).card = 2 := by
      rw [Finset.card_union_of_disjoint hd12, hm1, hm2]
    have hCardSub := Finset.card_le_card hEdgesInA
    have hLe1 := card_offDiag_in_subset_le_one A hA_card
    omega

/-- **Exact `1`-Path Parity Re-Insertion and `9`-Eulerian Load Criterion**:
1. For any split vertex whose two split sides have degrees `dA, dB` in a core Eulerian multigraph
   (`Even (dA + dB)`), inserting multiplicity `m = if dA % 2 == 1 then 1 else 2` on the contracted
   `1`-path makes both endpoint degrees `dA + m` and `dB + m` **even and at least `2`**, and makes
   every internal `1`-path vertex degree `2 * m ∈ {2, 4}` **even and at least `2`**.
2. Across `9` core Eulerian multigraphs (`odd : Fin 9 → Bool`), the cumulative `1`-path edge load
   `∑ r : Fin 9, (if odd r then 1 else 2)` is at most `12` (`= 12 * 1`) **if and only if** at least
   `6` of the `9` multigraphs satisfy `odd r = true`. -/
theorem onePath_reinsertion_parity_and_load :
    (∀ dA dB : ℕ, Even (dA + dB) →
      let m := if dA % 2 = 1 then 1 else 2
      Even (dA + m) ∧ 2 ≤ dA + m ∧ Even (dB + m) ∧ 2 ≤ dB + m ∧ Even (2 * m) ∧ 2 ≤ 2 * m) ∧
    (∀ odd : Fin 9 → Bool,
      (∑ r : Fin 9, if odd r = true then (1 : ℕ) else 2) ≤ 12 ↔
        6 ≤ ((Finset.univ : Finset (Fin 9)).filter fun r => odd r = true).card) := by
  constructor
  · intro dA dB hEv
    dsimp only
    rcases hEv with ⟨k, hk⟩
    by_cases hOdd : dA % 2 = 1
    · simp only [hOdd, ↓reduceIte]
      refine ⟨⟨(dA + 1) / 2, by omega⟩, by omega, ⟨(dB + 1) / 2, by omega⟩, by omega,
        ⟨1, rfl⟩, by omega⟩
    · simp only [hOdd, ↓reduceIte]
      refine ⟨⟨(dA + 2) / 2, by omega⟩, by omega, ⟨(dB + 2) / 2, by omega⟩, by omega,
        ⟨2, rfl⟩, by omega⟩
  · intro odd
    have hIdentity :
        (∑ r : Fin 9, if odd r = true then (1 : ℕ) else 2) +
          ((Finset.univ : Finset (Fin 9)).filter fun r => odd r = true).card = 18 := by
      rw [Finset.card_filter, ← Finset.sum_add_distrib]
      have h1 :
          (∑ r : Fin 9,
            ((if odd r = true then (1 : ℕ) else 2) + (if odd r = true then 1 else 0))) =
          ∑ _r : Fin 9, 2 := by
        refine Finset.sum_congr rfl fun r _ => ?_
        cases odd r <;> rfl
      rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rfl
    omega

end TruthMines.MetricTSPFourThirds
