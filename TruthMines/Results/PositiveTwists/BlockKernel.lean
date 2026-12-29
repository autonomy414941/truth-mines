module

public import TruthMines.Results.PositiveTwists.Blocks

/-! # The simultaneous matrix has an identity residue on the entire family -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex
open scoped ComplexConjugate

namespace Blocks

variable {ℓ : Nat.Primes}

open scoped Classical

variable (Q : Quadratic ℓ) (S : Finset Nat.Primes)

def kernel (i j : Idx ℓ) (z : ℂ) :=
  block i.1 j.1 (Prime.regular S (direct i j) z) (Prime.regular S (mixed Q i j) z)

theorem modes (E : Signs ℓ) (hS : ℓ ∈ S) :
    E.rows.Modes 1 (row Q S) (col Q S) (kernel Q S) := by
  refine ⟨columns Q S E, row_bound Q S, ?_⟩
  intro i j z hz
  simp_rw [entries Q S hS]
  have ha := Prime.regular_expansion S (direct i j) hz
  have hb := Prime.regular_expansion S (mixed Q i j) hz
  rw [ite_eq_right (show mixed Q i j ≠ 1 from mixed_ne Q i.2 j.2), add_zero] at hb
  by_cases he : i.1 = j.1
  · have ht : direct i j = 1 ↔ i = j := (diagonal i.2 j.2).trans (by simp [Prod.ext_iff, he])
    simp only [ht] at ha
    by_cases hij : i = j <;> simpa only [kernel, block, ite_eq_left he, hij, ↓reduceIte] using ha
  have hn : i ≠ j := fun h => he (congrArg Prod.fst h)
  simp only [kernel, block, ite_eq_right he, ite_eq_right hn, add_zero]
  by_cases hu : i.1 = .std
  · simp only [ite_eq_left hu]
    exact hb.div_const _
  by_cases hv : j.1 = .std
  · simpa only [ite_eq_right hu, ite_eq_left hv] using hb
  simp [hu, hv]

variable {z : ℂ}

theorem diff (i j : Idx ℓ) (hz : -(11/40 : ℝ) < z.re) :
    DifferentiableAt ℂ (kernel Q S i j) z := by
  have ha := Prime.regular_diff S (direct i j) hz
  have hb := Prime.regular_diff S (mixed Q i j) hz
  unfold kernel block
  by_cases he : i.1 = j.1
  · simp only [ite_eq_left he]; exact ha
  simp only [ite_eq_right he]
  by_cases hu : i.1 = .std
  · simp only [ite_eq_left hu]; exact hb.div_const _
  simp only [ite_eq_right hu]
  by_cases hv : j.1 = .std
  · simp only [ite_eq_left hv]; exact hb
  simp only [ite_eq_right hv]
  exact differentiableAt_const _

theorem reflected_kernel (i j : Idx ℓ) (hz : -(11/40 : ℝ) < z.re) :
    kernel Q S (turn i) (turn j) (conj z) = conj (kernel Q S i j z) := by
  have ha : (direct i j)⁻¹ = direct (turn i) (turn j) := joint_inv _ _
  have hb : (mixed Q i j)⁻¹ = mixed Q (turn i) (turn j) := by
    rw [mixed, joint_inv, Q.inv, ha]; rfl
  unfold kernel
  simp only [apply_ite (⇑(conj : ℂ →+* ℂ)), block, map_div₀, map_ofNat, map_zero,
    ← Prime.regular_conj S _ hz, ha, hb]
  rfl

def loss (ℓ : Nat.Primes) (S : Finset Nat.Primes) :=
  3000 * Real.log ℓ.val + Prime.offset S

theorem kernels (E : Signs ℓ) : E.rows.Kernels 3000 (loss ℓ S) (kernel Q S) := by
  refine ⟨by norm_num, fun i j z => diff Q S i j, fun i j z => reflected_kernel Q S i j,
    ?_⟩
  intro i j z hz
  have ha := Prime.regular_bound S (direct i j) hz
  have hb := Prime.regular_bound S (mixed Q i j) hz
  have hl := Real.log_nonneg (show (1:ℝ) ≤ ℓ.val by exact_mod_cast ℓ.property.one_le)
  have hq : E.rows.q i = Real.log i.2.q := rfl
  have hr : E.rows.q j = Real.log j.2.q := rfl
  have hi := NeZero.pos i.2.q
  have hj := NeZero.pos j.2.q
  have hp := ℓ.property.pos
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)] at ha
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity)] at hb
  rw [hq, hr, loss, kernel, block]
  have hn := norm_nonneg (Prime.regular S (mixed Q i j) z)
  split
  · linarith
  split
  · rw [norm_div, norm_ofNat]; linarith
  split
  · linarith
  rw [norm_zero]; linarith

end Blocks

end TruthMines.Results.PositiveTwists
