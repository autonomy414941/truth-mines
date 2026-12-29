import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Diagonal mirrors, displacement bounds and the scalar radius law

Finite steps used in the paper. Existence of the Hilbert space,
transfer measures, and the boost representation are separate.
-/

set_option autoImplicit false
noncomputable section
namespace MirrorBound

/-- Uniform first difference of a contraction power, even at q = 1. -/
theorem forward {q : ℝ} (hq : 0 ≤ q) (h : q ≤ 1) (n : ℕ) :
    (n+1:ℝ) * (1-q) * q^n ≤ 1-q^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh : q^(n+1) ≤ q^n := pow_le_pow_of_le_one hq h (Nat.le_succ n)
    have hz := mul_le_mul_of_nonneg_left hh
      (mul_nonneg (by positivity : 0 ≤ (n+1:ℝ)) (sub_nonneg.mpr h))
    rw [Nat.cast_succ]
    calc
      _ = (↑n+1) * (1-q) * q^(n+1) + (1-q) * q^(n+1) := by ring
      _ ≤ (1-q^(n+1)) + (1-q) * q^(n+1) :=
        add_le_add_left (hz.trans ih) _
      _ = _ := by rw [pow_succ q (n+1)]; ring

/-- Use a forward step on a diagonal and a reversed axial step. -/
theorem two_mirrors {A B C η : ℝ} (h : |C-A| ≤ η) (k : |C-B| ≤ η) :
    |B-A| ≤ 2*η := by
  rw [show B-A = (C-A) - (C-B) by ring]
  exact (abs_sub _ _).trans (by linarith)

/-- Uniformly smear a neighborhood where a lower bound holds.
Weights need not have exactly unit mass on the lattice. -/
theorem smear {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : ι → ℝ) (v : κ → ℝ) (C : ι → κ → ℝ) (η : ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hc : ∀ i j, η ≤ C i j) :
    (∑ i, u i) * (∑ j, v j) * η ≤
      ∑ i, ∑ j, u i * v j * C i j := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  exact mul_le_mul_of_nonneg_left (hc i j) (mul_nonneg (hu i) (hv j))

/-- Inside the dimension-four radial integral, after v = r E. -/
theorem integrand {s t r : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : t ≤ r)
    (v : ℝ) :
    Real.exp (-v) * Real.sqrt (v^2 - r^2*s) ≤
    Real.exp (-v) * Real.sqrt (v^2 - t^2*s) := by
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact Real.sqrt_le_sqrt
    (sub_le_sub_left (mul_le_mul_of_nonneg_right (by gcongr) hs) _)

/-- Pointwise triviality follows from scale monotonicity at every smaller
positive radius and boundedness. A positive plateau is subtracted first. -/
theorem vanish {C : ℝ → ℝ} {r M : ℝ} (hr : 0 < r) (hM : 0 < M)
    (hc : 0 ≤ C r) (hb : ∀ t, 0 < t → t ≤ r → C t ≤ M)
    (hm : ∀ t, 0 < t → t ≤ r → r^2 * C r ≤ t^2 * C t) : C r = 0 := by
  by_contra hn
  have hp := lt_of_le_of_ne hc (Ne.symm hn)
  obtain ⟨t, ht, ht'⟩ := exists_between
    (show (0 : ℝ) < min r (r * C r / M) by positivity)
  obtain ⟨htr, htm⟩ := lt_min_iff.mp ht'
  have htm' := (lt_div_iff₀ hM).mp htm
  apply lt_irrefl (r^2 * C r)
  calc
    _ ≤ t^2 * C t := hm t ht htr.le
    _ ≤ t^2 * M := mul_le_mul_of_nonneg_left (hb t ht htr.le) (sq_nonneg t)
    _ < r * (t * M) := by
      rw [sq, mul_assoc]
      exact mul_lt_mul_of_pos_right htr (by positivity)
    _ < r^2 * C r := by
      rw [sq, mul_assoc]
      exact mul_lt_mul_of_pos_left htm' hr

end MirrorBound
