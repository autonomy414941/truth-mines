module

public import TruthMines.SparseSeries.Estimates

/-!
# Logarithmic counting with multiplicity

The series may be given in any order, with several terms at the same
degree. All cutoffs refer to the degree rather than the summation index.
-/

@[expose] public section
noncomputable section

namespace TruthMines.SparseSeries

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Transcendence
open TruthMines.MahlerPeriods Filter Real Finset Module
open scoped Classical Topology

/-- The number of terms below degree X is O(log X). -/
structure Sparse (d : ℕ → ℕ) : Prop where
  grows : Tendsto d atTop atTop
  count : ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ t : ℕ in atTop,
    (({k | d k < 2^t} : Set ℕ).ncard : ℝ) ≤ R * t

theorem eventually_large (d : ℕ → ℕ) {p : ℕ → Prop} (hp : ∀ᶠ k in atTop, p k) :
    ∀ᶠ n in atTop, ∀ k, n ≤ d k → p k := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hp
  filter_upwards [eventually_gt_atTop ((range N).sup d)] with n hn k hk
  exact hN _ (le_of_not_gt fun h => (hn.trans_le hk).not_ge (le_sup (mem_range.mpr h)))

namespace Sparse

variable {d : ℕ → ℕ} (h : Sparse d)
include h

theorem finite_lt (X : ℕ) : {k | d k < X}.Finite := by
  have ht := h.grows.eventually (eventually_ge_atTop X)
  rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at ht
  simpa using ht

def pre (X : ℕ) := (h.finite_lt X).toFinset

@[simp] theorem mem_pre {X k : ℕ} : k ∈ h.pre X ↔ d k < X :=
  Set.Finite.mem_toFinset _

theorem mono {X Y : ℕ} (he : X ≤ Y) : h.pre X ⊆ h.pre Y :=
  fun _ hk => h.mem_pre.mpr ((h.mem_pre.mp hk).trans_le he)

theorem summable_exp {b : ℝ} (hb : 0 < b) : Summable (fun k => exp (-b * d k)) := by
  let s (j : ℕ) := {k | d k = j}
  have hs (j : ℕ) : s j ⊆ {k | d k < 2^j} := fun k hk =>
    (show d k = j from hk).trans_lt Nat.lt_two_pow_self
  have hf (j : ℕ) := (h.finite_lt _).subset (hs j)
  refine (summable_partition (fun _ => (exp_pos _).le) (s := s)
    (fun i => ⟨d i, rfl, fun _ h => Eq.symm h⟩)).mpr ⟨fun j => ?_, ?_⟩
  · let := (hf j).fintype
    exact Summable.of_finite
  obtain ⟨R,_,hR⟩ := h.count
  apply Summable.of_norm_bounded_eventually
    ((Real.summable_pow_mul_exp_neg_nat_mul 1 hb).mul_left R)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hR] with j hj
  let := (hf j).fintype
  have he (k : s j) : d k = j := k.property
  simp only [he, tsum_fintype, sum_const, card_univ, Set.fintypeCard_eq_ncard,
    nsmul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (exp_pos _).le),
    pow_one, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (Set.ncard_le_ncard (hs j) (h.finite_lt _))).trans hj) (exp_pos _).le

end Sparse

end TruthMines.SparseSeries
