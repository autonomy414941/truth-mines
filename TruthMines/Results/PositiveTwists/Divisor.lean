module

public import TruthMines.Results.PositiveTwists.Normalize

/-! # Exact off-line divisor and simplicity for the completed systems -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex DirichletCharacter TruthMines.Core.NumberTheory.Analytic TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open scoped ComplexConjugate

namespace Native

open scoped Classical

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {s : ℂ} {ℓ : Nat.Primes}

open Infinity

variable {Q : Quadratic ℓ} {b : ℕ} {U a : ℝ} {move : Bool}
variable {V : Nat.Primes → Multiset ℂ} {Y : Idx ℓ → ℂ → ℂ}

variable (h : Model Q b U a move V Y)


theorem origin_iff (i : Idx ℓ) :
    i = origin ℓ ↔ i.1 = .std ∧ i.2.q = 1 := by
  rw [Prod.ext_iff, origin, Twist.eq_triv]

theorem off_center (hs : s.re ≠ 1/2) : (s-1/2).re ≠ 0 := by
  rw [sub_re, div_ofNat_re, one_re]
  exact sub_ne_zero.mpr hs

include h

theorem result_deriv (i : Idx ℓ) (s : ℂ) :
    HasDerivAt (result Q Y i)
      (deriv (value Q i) s * Y i (s-1/2) + value Q i s * deriv (Y i) (s-1/2)) s := by
  have hd := (h.divisor.1 i (s-1/2)).hasDerivAt.comp_of_eq s
    ((hasDerivAt_id s).sub_const (1/2:ℂ)) rfl
  rw [mul_one] at hd
  exact ((value_diff Q i) s).hasDerivAt.mul hd

theorem result_diff (i : Idx ℓ) : Differentiable ℂ (result Q Y i) :=
  fun s => (result_deriv h i s).differentiableAt

theorem off_zeros (i : Idx ℓ) (hs : s.re ≠ 1/2) :
    result Q Y i s = 0 ↔ move = true ∧ i.1 = .std ∧ i.2.q = 1 ∧
        (s = 1/2 + a ∨ s = 1/2 - a) := by
  have he : Y i (s-1/2) = 0 ↔ move = true ∧ i = origin ℓ ∧
      (s-1/2 = (a:ℂ) ∨ s-1/2 = -(a:ℂ)) := h.divisor.2.2.2 i _ (off_center hs)
  rw [result, mul_eq_zero, or_iff_right (value_ne _ _ hs), he, origin_iff, and_assoc,
    sub_eq_iff_eq_add', sub_eq_iff_eq_add', ← sub_eq_add_neg]

theorem off_simple (i : Idx ℓ) (hs : s.re ≠ 1/2) (hz : result Q Y i s = 0) :
    deriv (result Q Y i) s ≠ 0 := by
  have hv := value_ne Q i hs
  have hy : Y i (s-1/2) = 0 := (mul_eq_zero.mp hz).resolve_left hv
  rw [(result_deriv h i s).deriv, hy, mul_zero, zero_add]
  exact mul_ne_zero hv (h.divisor.2.2.1 i _ hy)

end Native

end TruthMines.Results.PositiveTwists
