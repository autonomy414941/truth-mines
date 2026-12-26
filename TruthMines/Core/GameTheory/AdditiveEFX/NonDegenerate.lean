module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Interval.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import TruthMines.Core.GameTheory.AdditiveEFX.Basic

/-!
# Non-Degenerate Positive Perturbation for `EFX₀`

This module establishes the finite-precision base-3 positive perturbation and integer-to-real
reduction for complete strong zero-tolerant EFX (`IsEFX0`) allocations:

- `exists_complete_efx0_int_of_real`: reduces `IsEFX0` existence for nonnegative integer valuations
  `v : ι → G → ℤ` to nonnegative real valuations `ι → G → ℝ`.
- `IsBoundedCoeffFree K v`: no nontrivial integer combination `∑ g, c g * v i g` with
  `|c g| ≤ K` vanishes for any agent `i`.
- `IsPosNonDeg v`: combines `IsPosProfile v` and `IsBoundedCoeffFree 1 v` (which entails strict
  subset-sum tie-freeness `bundleVal_ne_of_ne`).
- `exists_pos_nondeg_reduction`: for any finite set of goods `G` and nonnegative profile
  `v : ι → G → ℝ`, constructs a profile `v̄` satisfying `IsPosNonDeg v̄` such that every
  `IsEFX0 v̄` allocation is also `IsEFX0 v`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace TruthMines.Core.GameTheory.AdditiveEFX

section IntReduction

theorem bundleVal_intCast {G : Type*} (u : G → ℤ) (S : Finset G) :
    bundleVal (fun g => (u g : ℝ)) S = ((bundleVal u S : ℤ) : ℝ) := by
  unfold bundleVal
  push_cast
  rfl

/-- Existence of complete `IsEFX0` allocations over `ℝ` implies existence over `ℤ`. -/
theorem exists_complete_efx0_int_of_real {ι G : Type*} [Fintype ι] [Fintype G] [DecidableEq G]
    (hReal : ∀ (v : ι → G → ℝ), IsNonnegProfile v →
      ∃ X : ι → Finset G, IsCompleteAllocation X ∧ IsEFX0 v X)
    (v : ι → G → ℤ) (hv : IsNonnegProfile v) :
    ∃ X : ι → Finset G, IsCompleteAllocation X ∧ IsEFX0 v X := by
  let vR : ι → G → ℝ := fun i g => (v i g : ℝ)
  have hvR : IsNonnegProfile vR := fun i g => by
    dsimp [vR]
    exact_mod_cast hv i g
  rcases hReal vR hvR with ⟨X, hComp, hEFX⟩
  refine ⟨X, hComp, ?_⟩
  intro i j g hg
  have hle := hEFX i j g hg
  rw [bundleVal_intCast, bundleVal_intCast] at hle
  exact_mod_cast hle

end IntReduction

section BaseThreeIndependence

/-- Nonzero integer combinations of `3^k` with coefficients in `{-1, 0, 1}` never vanish. -/
theorem sum_coeff_pow_three_ne_zero :
    ∀ {m : ℕ} (c : Fin m → ℤ), (∀ k, |c k| ≤ 1) → (∃ k, c k ≠ 0) →
      (∑ k : Fin m, c k * (3 : ℤ) ^ (k : ℕ)) ≠ 0
  | 0, _, _, ⟨k, _⟩, _ => Fin.elim0 k
  | m + 1, c, hbd, ⟨k, hk⟩, hsum => by
      rw [Fin.sum_univ_succ] at hsum
      have hfactor :
          (∑ i : Fin m, c i.succ * (3 : ℤ) ^ (i.succ : ℕ)) =
            3 * ∑ i : Fin m, c i.succ * (3 : ℤ) ^ (i : ℕ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Fin.val_succ, pow_succ]
        ring
      rw [Fin.val_zero, pow_zero, mul_one, hfactor] at hsum
      have hc0_abs : -1 ≤ c 0 ∧ c 0 ≤ 1 := abs_le.mp (hbd 0)
      have hc0 : c 0 = 0 := by omega
      have htail : (∑ i : Fin m, c i.succ * (3 : ℤ) ^ (i : ℕ)) = 0 := by omega
      refine Fin.cases (fun h0 => h0 hc0) (fun j hj => ?_) k hk
      exact sum_coeff_pow_three_ne_zero (fun i => c i.succ) (fun i => hbd i.succ) ⟨j, hj⟩ htail

/-- Absolute value of `∑ c_k 3^k` with `|c_k| ≤ 1` is strictly less than `3^m`. -/
theorem abs_sum_coeff_pow_three_lt :
    ∀ {m : ℕ} (c : Fin m → ℤ), (∀ k, |c k| ≤ 1) →
      |∑ k : Fin m, c k * (3 : ℤ) ^ (k : ℕ)| < (3 : ℤ) ^ m
  | 0, _, _ => by simp
  | m + 1, c, hbd => by
      rw [Fin.sum_univ_succ]
      have hfactor :
          (∑ i : Fin m, c i.succ * (3 : ℤ) ^ (i.succ : ℕ)) =
            3 * ∑ i : Fin m, c i.succ * (3 : ℤ) ^ (i : ℕ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Fin.val_succ, pow_succ]
        ring
      rw [Fin.val_zero, pow_zero, mul_one, hfactor]
      have hc0 : -1 ≤ c 0 ∧ c 0 ≤ 1 := abs_le.mp (hbd 0)
      have hIH := abs_lt.mp (abs_sum_coeff_pow_three_lt (fun i => c i.succ) (fun i => hbd i.succ))
      have hpow : (3 : ℤ) ^ (m + 1) = 3 * (3 : ℤ) ^ m := by ring
      rw [abs_lt]
      omega

end BaseThreeIndependence

section NonDegPredicates

variable {ι G : Type*} [Fintype G]

/-- No nontrivial integer linear combination of agent `i`'s item values with `|c g| ≤ K` vanishes. -/
def IsBoundedCoeffFree (K : ℕ) (v : ι → G → ℝ) : Prop :=
  ∀ i : ι, ∀ c : G → ℤ, (∀ g, |c g| ≤ (K : ℤ)) → (∃ g, c g ≠ 0) →
    (∑ g : G, (c g : ℝ) * v i g) ≠ 0

/-- Strictly positive, subset-sum non-degenerate profile (`IsPosProfile v ∧ IsBoundedCoeffFree 1 v`). -/
def IsPosNonDeg (v : ι → G → ℝ) : Prop :=
  IsPosProfile v ∧ IsBoundedCoeffFree 1 v

theorem bundleVal_eq_sum_indicator [DecidableEq G] (u : G → ℝ) (A : Finset G) :
    bundleVal u A = ∑ g : G, ((if g ∈ A then (1 : ℤ) else 0 : ℤ) : ℝ) * u g := by
  simp [bundleVal]

theorem bundleVal_sub_eq_sum_indicator [DecidableEq G] (u : G → ℝ) (A B : Finset G) :
    bundleVal u A - bundleVal u B =
      ∑ g : G, (((if g ∈ A then (1 : ℤ) else 0) - (if g ∈ B then (1 : ℤ) else 0) : ℤ) : ℝ) * u g := by
  rw [bundleVal_eq_sum_indicator u A, bundleVal_eq_sum_indicator u B, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  push_cast
  ring

/-- Under `IsBoundedCoeffFree 1 v`, distinct bundles have strictly distinct values for every agent. -/
theorem IsBoundedCoeffFree.bundleVal_ne_of_ne [DecidableEq G]
    {v : ι → G → ℝ} (hnd : IsBoundedCoeffFree 1 v) (i : ι)
    {A B : Finset G} (hAB : A ≠ B) :
    bundleVal (v i) A ≠ bundleVal (v i) B := by
  intro hEq
  have hsub : bundleVal (v i) A - bundleVal (v i) B = 0 := sub_eq_zero.mpr hEq
  rw [bundleVal_sub_eq_sum_indicator] at hsub
  let c : G → ℤ := fun g => (if g ∈ A then 1 else 0) - (if g ∈ B then 1 else 0)
  have hbd : ∀ g, |c g| ≤ (1 : ℤ) := by
    intro g
    dsimp [c]
    split_ifs <;> norm_num
  have hex : ∃ g, c g ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hAB
    ext g
    have hg := hno g
    dsimp [c] at hg
    by_cases h1 : g ∈ A <;> by_cases h2 : g ∈ B <;> simp [h1, h2] at hg ⊢
  exact hnd i c hbd hex hsub

end NonDegPredicates

section Perturbation

theorem sum_coeff_pow_three_equiv_ne_zero {G : Type*} [Fintype G]
    (eG : G ≃ Fin (Fintype.card G))
    (c : G → ℤ) (hbd : ∀ g, |c g| ≤ 1) (hex : ∃ g, c g ≠ 0) :
    (∑ g : G, (c g : ℝ) * (3 : ℝ) ^ (eG g : ℕ)) ≠ 0 := by
  have hcast :
      (∑ g : G, (c g : ℝ) * (3 : ℝ) ^ (eG g : ℕ)) =
        ((∑ k : Fin (Fintype.card G), c (eG.symm k) * (3 : ℤ) ^ (k : ℕ) : ℤ) : ℝ) := by
    refine (Fintype.sum_equiv eG
      (fun g => (c g : ℝ) * (3 : ℝ) ^ (eG g : ℕ))
      (fun k => (c (eG.symm k) : ℝ) * (3 : ℝ) ^ (k : ℕ))
      (fun g => by simp)).trans ?_
    push_cast
    rfl
  rw [hcast, Int.cast_ne_zero]
  rcases hex with ⟨g₀, hg₀⟩
  exact sum_coeff_pow_three_ne_zero
    (fun k => c (eG.symm k))
    (fun k => hbd (eG.symm k))
    ⟨eG g₀, by simpa using hg₀⟩

theorem abs_sum_coeff_pow_three_equiv_lt {G : Type*} [Fintype G]
    (eG : G ≃ Fin (Fintype.card G))
    (c : G → ℤ) (hbd : ∀ g, |c g| ≤ 1) :
    |∑ g : G, (c g : ℝ) * (3 : ℝ) ^ (eG g : ℕ)| < (3 : ℝ) ^ Fintype.card G := by
  have hcast :
      (∑ g : G, (c g : ℝ) * (3 : ℝ) ^ (eG g : ℕ)) =
        ((∑ k : Fin (Fintype.card G), c (eG.symm k) * (3 : ℤ) ^ (k : ℕ) : ℤ) : ℝ) := by
    refine (Fintype.sum_equiv eG
      (fun g => (c g : ℝ) * (3 : ℝ) ^ (eG g : ℕ))
      (fun k => (c (eG.symm k) : ℝ) * (3 : ℝ) ^ (k : ℕ))
      (fun g => by simp)).trans ?_
    push_cast
    rfl
  rw [hcast, ← Int.cast_abs]
  have hlt := abs_sum_coeff_pow_three_lt (fun k => c (eG.symm k)) (fun k => hbd (eG.symm k))
  exact_mod_cast hlt

/-- Perturbs any nonnegative real profile `v` into a strictly positive, subset-sum non-degenerate
profile `v̄` whose `IsEFX0` allocations pull back to `v`. -/
theorem exists_pos_nondeg_reduction {ι G : Type*} [Fintype ι] [Fintype G]
    [DecidableEq G]
    (v : ι → G → ℝ) (hv : IsNonnegProfile v) :
    ∃ vBar : ι → G → ℝ,
      IsPosNonDeg vBar ∧ ∀ X : ι → Finset G, IsEFX0 vBar X → IsEFX0 v X := by
  let eG : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
  let CFin : Finset (G → ℤ) := Fintype.piFinset (fun _ : G => Finset.Icc (-1 : ℤ) 1)
  have hmem_CFin : ∀ c : G → ℤ, c ∈ CFin ↔ ∀ g, |c g| ≤ 1 := by
    intro c
    simp only [CFin, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
  let rawGaps : Finset ℝ :=
    (Finset.univ ×ˢ CFin).image (fun p : ι × (G → ℤ) => |∑ g : G, (p.2 g : ℝ) * v p.1 g|)
  let posGaps : Finset ℝ := rawGaps.filter (fun x => 0 < x)
  let M : ℝ := (3 : ℝ) ^ Fintype.card G
  have hM_pos : 0 < M := pow_pos (by norm_num) _
  have hε_exists : ∃ ε : ℝ, 0 < ε ∧
      ∀ (i : ι) (c : G → ℤ), (∀ g, |c g| ≤ 1) →
        (∑ g : G, (c g : ℝ) * v i g) ≠ 0 →
        ε * M < |∑ g : G, (c g : ℝ) * v i g| := by
    by_cases hne : posGaps.Nonempty
    · let μ : ℝ := posGaps.min' hne
      have hμ_mem : μ ∈ posGaps := Finset.min'_mem posGaps hne
      have hμ_pos : 0 < μ := (Finset.mem_filter.mp hμ_mem).2
      refine ⟨μ / (2 * M), div_pos hμ_pos (by linarith), ?_⟩
      intro i c hbd hnz
      have hc_mem : c ∈ CFin := (hmem_CFin c).mpr hbd
      have hgap_mem : |∑ g : G, (c g : ℝ) * v i g| ∈ posGaps := by
        refine Finset.mem_filter.mpr ⟨?_, abs_pos.mpr hnz⟩
        exact Finset.mem_image.mpr ⟨(i, c), Finset.mem_product.mpr ⟨Finset.mem_univ i, hc_mem⟩, rfl⟩
      have hμ_le : μ ≤ |∑ g : G, (c g : ℝ) * v i g| := Finset.min'_le posGaps _ hgap_mem
      have hcalc : (μ / (2 * M)) * M = μ / 2 := by
        field_simp [ne_of_gt hM_pos]
      linarith
    · refine ⟨1, zero_lt_one, ?_⟩
      intro i c hbd hnz
      exfalso
      apply hne
      have hc_mem : c ∈ CFin := (hmem_CFin c).mpr hbd
      refine ⟨|∑ g : G, (c g : ℝ) * v i g|, Finset.mem_filter.mpr ⟨?_, abs_pos.mpr hnz⟩⟩
      exact Finset.mem_image.mpr ⟨(i, c), Finset.mem_product.mpr ⟨Finset.mem_univ i, hc_mem⟩, rfl⟩
  rcases hε_exists with ⟨ε, hε_pos, hε_lt⟩
  let vPert : ι → G → ℝ := fun i g => v i g + ε * (3 : ℝ) ^ (eG g : ℕ)
  have hvPert_pos : IsPosProfile vPert := by
    intro i g
    have h1 : 0 ≤ v i g := hv i g
    have h2 : 0 < ε * (3 : ℝ) ^ (eG g : ℕ) := mul_pos hε_pos (pow_pos (by norm_num) _)
    dsimp [vPert]
    linarith
  have hvPert_sum : ∀ (i : ι) (c : G → ℤ),
      (∑ g : G, (c g : ℝ) * vPert i g) =
        (∑ g : G, (c g : ℝ) * v i g) + ε * (∑ g : G, (c g : ℝ) * (3 : ℝ) ^ (eG g : ℕ)) := by
    intro i c
    simp only [vPert, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm _ ε]
  have hvPert_nd : IsBoundedCoeffFree 1 vPert := by
    intro i c hbd hex
    rw [hvPert_sum]
    by_cases h0 : (∑ g : G, (c g : ℝ) * v i g) = 0
    · rw [h0, zero_add]
      exact mul_ne_zero (ne_of_gt hε_pos) (sum_coeff_pow_three_equiv_ne_zero eG c hbd hex)
    · have hlt1 : |∑ g : G, (c g : ℝ) * (3 : ℝ) ^ (eG g : ℕ)| < M :=
        abs_sum_coeff_pow_three_equiv_lt eG c hbd
      have hlt2 : |ε * ∑ g : G, (c g : ℝ) * (3 : ℝ) ^ (eG g : ℕ)| < ε * M := by
        rw [abs_mul, abs_of_pos hε_pos]
        exact mul_lt_mul_of_pos_left hlt1 hε_pos
      have hlt3 := lt_trans hlt2 (hε_lt i c hbd h0)
      intro hzero
      have heq : ε * (∑ g : G, (c g : ℝ) * (3 : ℝ) ^ (eG g : ℕ)) = -(∑ g : G, (c g : ℝ) * v i g) := by
        linarith
      rw [heq, abs_neg] at hlt3
      exact lt_irrefl _ hlt3
  have hvPert_pullback : ∀ X : ι → Finset G, IsEFX0 vPert X → IsEFX0 v X := by
    intro X hEFX i j g hg
    by_contra hnot
    push Not at hnot
    let A : Finset G := (X j).erase g
    let B : Finset G := X i
    let c : G → ℤ := fun x => (if x ∈ A then 1 else 0) - (if x ∈ B then 1 else 0)
    have hbd : ∀ x, |c x| ≤ 1 := by
      intro x; dsimp [c]; split_ifs <;> norm_num
    have hdiff_v : bundleVal (v i) A - bundleVal (v i) B = ∑ x : G, (c x : ℝ) * v i x :=
      bundleVal_sub_eq_sum_indicator (v i) A B
    have hdiff_p : bundleVal (vPert i) A - bundleVal (vPert i) B = ∑ x : G, (c x : ℝ) * vPert i x :=
      bundleVal_sub_eq_sum_indicator (vPert i) A B
    have hpos_v : 0 < ∑ x : G, (c x : ℝ) * v i x := by linarith
    have hlt1 : |∑ x : G, (c x : ℝ) * (3 : ℝ) ^ (eG x : ℕ)| < M :=
      abs_sum_coeff_pow_three_equiv_lt eG c hbd
    have hlt2 : |ε * ∑ x : G, (c x : ℝ) * (3 : ℝ) ^ (eG x : ℕ)| < ε * M := by
      rw [abs_mul, abs_of_pos hε_pos]
      exact mul_lt_mul_of_pos_left hlt1 hε_pos
    have hlt3 := lt_trans hlt2 (hε_lt i c hbd (ne_of_gt hpos_v))
    rw [abs_of_pos hpos_v] at hlt3
    have hpert_bounds := abs_lt.mp hlt3
    have hpos_p : 0 < bundleVal (vPert i) A - bundleVal (vPert i) B := by
      rw [hdiff_p, hvPert_sum]
      linarith
    have hle_p : bundleVal (vPert i) A ≤ bundleVal (vPert i) B := hEFX i j g hg
    linarith
  exact ⟨vPert, ⟨hvPert_pos, hvPert_nd⟩, hvPert_pullback⟩

end Perturbation

end TruthMines.Core.GameTheory.AdditiveEFX
