/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.CarneVaropoulos.MarkovOperator
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# The Varopoulos--Carne theorem for countable reversible Markov chains

Lyons--Peres, *Probability on Trees and Networks*, §13.2, Theorem 13.4.
The graph is the actual undirected support of the native Markov kernel
(without self-loops). The theorem includes the operator-norm factor on
L² of the reversing measure, and unreachable states have zero transition
probability at every finite time.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace TruthMines.Core.Probability.CarneVaropoulos

variable {X : Type*} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
variable (κ : Kernel X X) [IsMarkovKernel κ] (π : Measure X)
variable (hπ : ∀ x, 0 < π {x} ∧ π {x} < ∞) (hrev : κ.IsReversible π)

/-- The support graph of a reversible kernel, excluding self-loops. -/
def transitionGraph : SimpleGraph X where
  Adj x y := x ≠ y ∧ κ x {y} ≠ 0
  symm := by
    constructor
    intro x y h
    refine ⟨h.1.symm, ?_⟩
    intro hz
    have he := singleton_balance κ π hrev x y
    rw [hz, zero_mul] at he
    exact (mul_ne_zero h.2 (hπ x).1.ne') he
  loopless := ⟨fun x h => h.1 rfl⟩

omit [Countable X] [IsMarkovKernel κ] in
private theorem edist_le_one_of_nonzero (x y : X) (h : κ x {y} ≠ 0) :
    (transitionGraph κ π hπ hrev).edist x y ≤ 1 := by
  apply SimpleGraph.edist_le_one_iff_adj_or_eq.mpr
  by_cases hxy : x = y
  · exact Or.inr hxy
  · exact Or.inl ⟨hxy,h⟩

omit [IsMarkovKernel κ] in
/-- No native kernel power can travel farther than the number of steps. -/
theorem kernel_pow_eq_zero_of_lt_edist (n : ℕ) (x y : X)
    (hd : (n : ℕ∞) < (transitionGraph κ π hπ hrev).edist x y) :
    (κ^n) x {y} = 0 := by
  classical
  let G := transitionGraph κ π hπ hrev
  induction n generalizing x with
  | zero =>
    have hxy : x ≠ y := by
      intro hxy
      simp [hxy] at hd
    rw [pow_zero]
    change Kernel.id x {y} = 0
    rw [Kernel.id_apply, Measure.dirac_apply' _ (measurableSet_singleton y)]
    simp [hxy]
  | succ n ih =>
    rw [show n+1 = 1+n by omega, κ.pow_add_apply_eq_lintegral 1 n x
      (measurableSet_singleton y), pow_one, lintegral_countable']
    have he : ∀ z, (κ^n) z {y} * κ x {z} = 0 := by
      intro z
      by_cases hz : κ x {z} = 0
      · simp [hz]
      have hxz : G.edist x z ≤ 1 := edist_le_one_of_nonzero κ π hπ hrev x z hz
      have hyz : (n : ℕ∞) < G.edist z y := by
        by_contra! hh
        have hxy := (G.edist_triangle (v := z) (u := x) (w := y)).trans
          (add_le_add hxz hh)
        have hh' : G.edist x y ≤ ((n+1 : ℕ) : ℕ∞) := by
          simpa [Nat.cast_add, add_comm] using hxy
        exact (not_le_of_gt hd) hh'
      rw [ih z hyz, zero_mul]
    simp_rw [he, tsum_zero]

omit [IsMarkovKernel κ] in
/-- In particular distinct connected components never communicate. -/
theorem kernel_pow_eq_zero_of_not_reachable (n : ℕ) (x y : X)
    (h : ¬(transitionGraph κ π hπ hrev).Reachable x y) : (κ^n) x {y} = 0 := by
  apply kernel_pow_eq_zero_of_lt_edist κ π hπ hrev n x y
  rw [SimpleGraph.edist_eq_top_of_not_reachable h]
  exact ENat.natCast_lt_top _

private theorem norm_inner_markovOperator_pow (n : ℕ) (x y : X) :
    ‖⟪stateIndicator π hπ x,
      ((markovOperator κ π hπ hrev)^n) (stateIndicator π hπ y)⟫_ℂ‖ =
      π.real {x} * ((κ^n) x).real {y} := by
  rw [inner_markovOperator_pow]
  rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private theorem sqrt_mul_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    a * Real.sqrt (b/a) = Real.sqrt a * Real.sqrt b := by
  rw [Real.sqrt_div hb]
  have hs : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  nth_rw 1 [← hs]
  field_simp [Real.sqrt_ne_zero'.mpr ha]

/-- The Varopoulos--Carne Gaussian bound, with the actual L² operator norm.
The native natural-valued distance is zero for disconnected pairs; the
stronger zero assertion for those pairs is proved separately above. -/
theorem carne_varopoulos (n : ℕ) (hn : 0 < n) (x y : X) :
    ((κ^n) x).real {y} ≤
      2 * Real.sqrt (π.real {y} / π.real {x}) *
        ‖markovOperator κ π hπ hrev‖^n *
        Real.exp (-((transitionGraph κ π hπ hrev).dist x y : ℝ)^2/(2*n)) := by
  let P := markovOperator κ π hπ hrev
  let G := transitionGraph κ π hπ hrev
  have hz (j : ℕ) (hj : j < G.dist x y) :
      ⟪stateIndicator π hπ x, (P^j) (stateIndicator π hπ y)⟫_ℂ = 0 := by
    have he : (j:ℕ∞) < G.edist x y :=
      (show (j:ℕ∞) < (G.dist x y : ℕ∞) by exact_mod_cast hj).trans_le
        SimpleGraph.natCast_dist_le_edist
    have hk := kernel_pow_eq_zero_of_lt_edist κ π hπ hrev j x y he
    change ⟪stateIndicator π hπ x, ((markovOperator κ π hπ hrev)^j)
      (stateIndicator π hπ y)⟫_ℂ = 0
    rw [inner_markovOperator_pow]
    change (π.real {x} : ℂ) * (((κ^j) x {y}).toReal : ℂ) = 0
    rw [hk, ENNReal.toReal_zero, Complex.ofReal_zero, mul_zero]
  have hb := norm_inner_pow_le_gaussian P (markovOperator_isSelfAdjoint κ π hπ hrev)
    (stateIndicator π hπ x) (stateIndicator π hπ y) n (G.dist x y) hn hz
  dsimp only [P] at hb
  rw [norm_inner_markovOperator_pow, norm_stateIndicator, norm_stateIndicator] at hb
  have hpos : 0 < π.real {x} := ENNReal.toReal_pos_iff.mpr (hπ x)
  apply le_of_mul_le_mul_left _ hpos
  calc
    _ ≤ 2 * Real.sqrt (π.real {x}) * Real.sqrt (π.real {y}) *
        ‖markovOperator κ π hπ hrev‖^n *
        Real.exp (-(G.dist x y : ℝ)^2/(2*n)) := hb
    _ = _ := by
      change _ = π.real {x} *
        (2 * Real.sqrt (π.real {y} / π.real {x}) *
          ‖markovOperator κ π hπ hrev‖^n *
          Real.exp (-(G.dist x y : ℝ)^2/(2*n)))
      rw [show π.real {x} * (2 * Real.sqrt (π.real {y} / π.real {x}) *
          ‖markovOperator κ π hπ hrev‖^n *
          Real.exp (-(G.dist x y : ℝ)^2/(2*n))) =
        2 * (π.real {x} * Real.sqrt (π.real {y} / π.real {x})) *
          ‖markovOperator κ π hπ hrev‖^n *
          Real.exp (-(G.dist x y : ℝ)^2/(2*n)) by ring,
        sqrt_mul_ratio hpos measureReal_nonneg]
      ring

/-- The usual contraction-norm version of the Varopoulos--Carne bound. -/
theorem carne_varopoulos_contraction (n : ℕ) (hn : 0 < n) (x y : X) :
    ((κ^n) x).real {y} ≤ 2 * Real.sqrt (π.real {y} / π.real {x}) *
      Real.exp (-((transitionGraph κ π hπ hrev).dist x y : ℝ)^2/(2*n)) := by
  refine (carne_varopoulos κ π hπ hrev n hn x y).trans ?_
  have h := pow_le_one₀ (norm_nonneg _) (norm_markovOperator_le_one κ π hπ hrev)
    (n := n)
  calc
    _ ≤ 2 * Real.sqrt (π.real {y} / π.real {x}) * 1 *
      Real.exp (-((transitionGraph κ π hπ hrev).dist x y : ℝ)^2/(2*n)) := by gcongr
    _ = _ := by rw [mul_one]

end TruthMines.Core.Probability.CarneVaropoulos
