module

public import Mathlib.Analysis.SpecificLimits.Normed
public import TruthMines.CohenLenstraImaginaryQuadratic.Question

/-!
# Convergence and positivity of the Cohen–Lenstra Euler factor

For every integer `p ≥ 2`, the unit-rank-zero Cohen–Lenstra Euler product
`η_p = ∏_{k ≥ 1} (1 - p^{-k})` converges via monotone decreasing finite products and satisfies
the two-sided Weierstrass sandwich

`1 - 1 / (p - 1) ≤ η_p ≤ 1 - 1 / p`.

In particular, for every odd prime `p ≥ 3`, `1 / 2 ≤ η_p < 1` and every probability weight
`cohenLenstraWeight p G` is strictly positive.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.CohenLenstraImaginaryQuadratic

open Finset Filter Topology

/-- Rewriting the `(k + 1)`-st reciprocal power `(p : ℝ) ^ (-(k + 1 : ℤ))` as `(1 / p) ^ (k + 1)`. -/
theorem zpow_neg_succ_eq_inv_pow {p : ℕ} (hp : 0 < p) (k : ℕ) :
    (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) = ((p : ℝ)⁻¹) ^ (k + 1) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [zpow_neg, zpow_natCast, inv_pow]

/-- Each factor `1 - p^{-(k+1)}` lies in `[0, 1]` whenever `p ≥ 2`. -/
theorem eulerTerm_bounds {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    0 ≤ 1 - (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) ∧
      1 - (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) ≤ 1 := by
  have hp_pos : 0 < p := by omega
  rw [zpow_neg_succ_eq_inv_pow hp_pos]
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hinv_pos : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (by linarith)
  have hinv_le : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hpow_pos : 0 ≤ ((p : ℝ)⁻¹) ^ (k + 1) := pow_nonneg hinv_pos _
  have hpow_le : ((p : ℝ)⁻¹) ^ (k + 1) ≤ 1 := pow_le_one₀ hinv_pos hinv_le
  exact ⟨by linarith, by linarith⟩

/-- Finite Weierstrass product lower bound `1 - ∑_{k ∈ s} a_k ≤ ∏_{k ∈ s} (1 - a_k)` for terms
`a_k ∈ [0, 1]`. -/
theorem one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hjt ih =>
    have ha0_t : ∀ i ∈ t, 0 ≤ a i := fun i hi => ha0 i (mem_insert_of_mem hi)
    have ha1_t : ∀ i ∈ t, a i ≤ 1 := fun i hi => ha1 i (mem_insert_of_mem hi)
    have hj0 : 0 ≤ a j := ha0 j (mem_insert_self j t)
    have hj1 : a j ≤ 1 := ha1 j (mem_insert_self j t)
    have hprod_le_one : ∏ i ∈ t, (1 - a i) ≤ 1 :=
      Finset.prod_le_one₀ (fun i hi => sub_nonneg.mpr (ha1_t i hi))
        (fun i hi => sub_le_self 1 (ha0_t i hi))
    rw [Finset.sum_insert hjt, Finset.prod_insert hjt]
    have hih := ih ha0_t ha1_t
    nlinarith

/-- The infinite product defining `cohenLenstraEulerFactor p` converges for every `p ≥ 2`. -/
theorem hasProd_cohenLenstraEulerFactor {p : ℕ} (hp : 2 ≤ p) :
    HasProd (fun k : ℕ => 1 - (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) (cohenLenstraEulerFactor p) := by
  let f : ℕ → ℝ := fun k => 1 - (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ))
  have hbdd : BddBelow (Set.range fun s : Finset ℕ => ∏ k ∈ s, f k) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact Finset.prod_nonneg fun k _ => (eulerTerm_bounds hp k).1
  have hanti : Antitone (fun s : Finset ℕ => ∏ k ∈ s, f k) := by
    intro s t hst
    classical
    dsimp only
    rw [← Finset.sdiff_union_of_subset hst, Finset.prod_union Finset.sdiff_disjoint]
    exact mul_le_of_le_one_left
      (Finset.prod_nonneg fun k _ => (eulerTerm_bounds hp k).1)
      (Finset.prod_le_one₀ (fun k _ => (eulerTerm_bounds hp k).1)
        (fun k _ => (eulerTerm_bounds hp k).2))
  have hconv : HasProd f (⨅ s : Finset ℕ, ∏ k ∈ s, f k) := tendsto_atTop_ciInf hanti hbdd
  unfold cohenLenstraEulerFactor
  rwa [hconv.tprod_eq]

/-- Two-sided sandwich `1 - 1 / (p - 1) ≤ η_p ≤ 1 - 1 / p` for every `p ≥ 2`. -/
theorem cohenLenstraEulerFactor_bounds {p : ℕ} (hp : 2 ≤ p) :
    1 - 1 / ((p : ℝ) - 1) ≤ cohenLenstraEulerFactor p ∧
      cohenLenstraEulerFactor p ≤ 1 - 1 / (p : ℝ) := by
  let f : ℕ → ℝ := fun k => 1 - (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ))
  have hp_pos : 0 < p := by omega
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hbdd : BddBelow (Set.range fun s : Finset ℕ => ∏ k ∈ s, f k) :=
    ⟨0, by rintro _ ⟨s, rfl⟩; exact Finset.prod_nonneg fun k _ => (eulerTerm_bounds hp k).1⟩
  have hanti : Antitone (fun s : Finset ℕ => ∏ k ∈ s, f k) := fun s t hst => by
    classical
    dsimp only
    rw [← Finset.sdiff_union_of_subset hst, Finset.prod_union Finset.sdiff_disjoint]
    exact mul_le_of_le_one_left
      (Finset.prod_nonneg fun k _ => (eulerTerm_bounds hp k).1)
      (Finset.prod_le_one₀ (fun k _ => (eulerTerm_bounds hp k).1)
        (fun k _ => (eulerTerm_bounds hp k).2))
  have hconv : HasProd f (⨅ s : Finset ℕ, ∏ k ∈ s, f k) := tendsto_atTop_ciInf hanti hbdd
  have heq : cohenLenstraEulerFactor p = ⨅ s : Finset ℕ, ∏ k ∈ s, f k := hconv.tprod_eq
  rw [heq]
  refine ⟨le_ciInf fun s => ?_, ?_⟩
  · have ha0 : ∀ k ∈ s, 0 ≤ ((p : ℝ)⁻¹) ^ (k + 1) :=
      fun k _ => pow_nonneg (inv_nonneg.mpr (by linarith)) _
    have ha1 : ∀ k ∈ s, ((p : ℝ)⁻¹) ^ (k + 1) ≤ 1 :=
      fun k _ => pow_le_one₀ (inv_nonneg.mpr (by linarith)) (inv_le_one_of_one_le₀ (by linarith))
    have hw : 1 - ∑ k ∈ s, ((p : ℝ)⁻¹) ^ (k + 1) ≤ ∏ k ∈ s, f k := by
      simpa only [f, zpow_neg_succ_eq_inv_pow hp_pos] using
        one_sub_sum_le_prod_one_sub s (fun k => ((p : ℝ)⁻¹) ^ (k + 1)) ha0 ha1
    have hgeom := hasSum_geometric_of_lt_one (inv_nonneg.mpr (by linarith) : 0 ≤ (p : ℝ)⁻¹)
      (inv_lt_one_of_one_lt₀ (by linarith))
    have hsum_le : ∑ k ∈ s, ((p : ℝ)⁻¹) ^ (k + 1) ≤ 1 / ((p : ℝ) - 1) := by
      have h1 : ∑ k ∈ s, ((p : ℝ)⁻¹) ^ (k + 1) = (p : ℝ)⁻¹ * ∑ k ∈ s, ((p : ℝ)⁻¹) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_succ']
      rw [h1]
      have h2 : ∑ k ∈ s, ((p : ℝ)⁻¹) ^ k ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
        rw [← hgeom.tsum_eq]
        exact hgeom.summable.sum_le_tsum s fun k _ => pow_nonneg (inv_nonneg.mpr (by linarith)) k
      have h3 : (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)⁻¹ = 1 / ((p : ℝ) - 1) := by
        have hp_ne : (p : ℝ) ≠ 0 := by linarith
        have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp
      exact (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (by linarith))).trans_eq h3
    linarith
  · refine (ciInf_le hbdd {0}).trans ?_
    simp only [Finset.prod_singleton, f, Nat.zero_add, Nat.cast_one, zpow_neg_one, one_div]
    exact le_rfl

/-- For every odd prime `p` (`p ≥ 3`), `1 / 2 ≤ cohenLenstraEulerFactor p` and the weight
`cohenLenstraWeight p G` is strictly positive for every finite abelian group `G`. -/
theorem cohenLenstraWeight_pos {p : ℕ} (hp_prime : p.Prime) (hp_ne : p ≠ 2)
    (G : Type) [CommGroup G] [Fintype G] :
    1 / 2 ≤ cohenLenstraEulerFactor p ∧ 0 < cohenLenstraWeight p G := by
  have hp3 : 3 ≤ p := by
    have h2 := hp_prime.two_le
    omega
  have hp_real : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hlo := (cohenLenstraEulerFactor_bounds (by omega : 2 ≤ p)).1
  have hhalf : (1 / 2 : ℝ) ≤ 1 - 1 / ((p : ℝ) - 1) := by
    have hdiv : 1 / ((p : ℝ) - 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have heta : (1 / 2 : ℝ) ≤ cohenLenstraEulerFactor p := hhalf.trans hlo
  refine ⟨heta, ?_⟩
  classical
  unfold cohenLenstraWeight
  have haut_pos : 0 < Fintype.card (G ≃* G) := Fintype.card_pos_iff.mpr ⟨MulEquiv.refl G⟩
  exact div_pos (by linarith) (Nat.cast_pos.mpr haut_pos)

end TruthMines.CohenLenstraImaginaryQuadratic
