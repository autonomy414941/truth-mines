module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Two windows for the normalized Wilson correction

The top derivative is transported by a stochastic pullback along all
successive hidden fields. Lower derivatives use the classical lift.
Only the composite bounds at the ends of the two windows are needed.
-/

@[expose] public section
namespace WindowRenewal

open Finset

/-- The value at position k is the transported contribution from k
steps back. The cost of errors inserted k steps back is charged once. -/
theorem telescope {x e : ℕ → ℝ} {n : ℕ}
    (h : ∀ k < n, x k ≤ x (k+1) + e k) :
    x 0 ≤ x n + ∑ k ∈ range n, e k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    linarith only [ih fun k hk => h k (by omega), h n (by omega)]

/-- The budget for the errors can be specified on the full window,
including when the chain starts less than a window ago. -/
theorem truncated {x e : ℕ → ℝ} {n l : ℕ} {B : ℝ}
    (h : ∀ k < min n l, x k ≤ x (k+1) + e k)
    (he : ∀ k, 0 ≤ e k) (hs : ∑ k ∈ range l, e k ≤ B) :
    x 0 ≤ x (min n l) + B := by
  apply (telescope h).trans
  exact add_le_add_right
    ((sum_le_sum_of_subset_of_nonneg (range_mono (min_le_right n l))
      fun k _ _ => he k).trans hs) _

/-- At a given terminal time, keep the direct terms at every depth and
the upper bounds for the corresponding error terms. -/
structure Bounds (n l h : ℕ) (F C : ℝ) (y z : ℕ → ℝ) where
  low : ℕ → ℝ
  high : ℕ → ℝ
  e : ℕ → ℝ
  g : ℕ → ℝ
  epos : ∀ k, 0 ≤ e k
  gpos : ∀ k, 0 ≤ g k
  baseLow : y n ≤ low 0
  baseHigh : z n ≤ high 0
  lowLink : ∀ k < min n l, low k ≤ low (k+1) + e k
  highLink : ∀ k < min n h,
    high k ≤ high (k+1) + g k * (1 + y (n-k-1))
  lowEnd : low (min n l) ≤ (y (n-l) + z (n-l)) / (10 * C)
  highEnd : high (min n h) ≤ z (n-h) / 4
  lowSum : ∑ k ∈ range l, e k ≤ F
  highSum : ∑ k ∈ range h, g k ≤ C

variable {F C : ℝ} {n l h : ℕ} {y z : ℕ → ℝ}

def InBall (F C : ℝ) (y z : ℕ → ℝ) (n : ℕ) : Prop :=
  y n ≤ 2 * F ∧ z n ≤ 8 * C * F

theorem step (hF : 1 ≤ F) (hC : 1 ≤ C) (hl : 0 < l) (hh : 0 < h)
    (hn : 0 < n) (b : Bounds n l h F C y z)
    (prior : ∀ k < n, InBall F C y z k) : InBall F C y z n := by
  have hy := prior (n-l) (by omega)
  have hz := prior (n-h) (by omega)
  have hFp : 0 ≤ F := by linarith
  have hCp : 0 < C := by linarith
  constructor
  · apply (b.baseLow.trans (truncated b.lowLink b.epos b.lowSum)).trans
    apply (add_le_add_left b.lowEnd F).trans
    have : (y (n-l) + z (n-l)) / (10*C) ≤ F := by
      rw [div_le_iff₀ (by positivity : 0 < 10*C)]
      nlinarith only [hy.1, hy.2, mul_le_mul_of_nonneg_right hC hFp]
    linarith
  · have hb (k) (hk : k < min n h) :
        b.high k ≤ b.high (k+1) + b.g k * (1 + 2*F) := by
      apply (b.highLink k hk).trans
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (add_le_add_right (prior (n-k-1) (by omega)).1 _) (b.gpos k)) _
    have hs : ∑ k ∈ range h, b.g k * (1 + 2*F) ≤ C * (1 + 2*F) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right b.highSum (by positivity)
    apply (b.baseHigh.trans (truncated (e := fun k => b.g k * (1 + 2*F)) hb
      (fun k => mul_nonneg (b.gpos k) (by positivity)) hs)).trans
    nlinarith only [b.highEnd, hz.2, mul_le_mul_of_nonneg_left hF hCp.le, hCp]

/-- No estimate outside the input ball is needed. The integer N may
be the last scale at which the weak-coupling estimates are available. -/
theorem all_prefixes {N : ℕ} (hF : 1 ≤ F) (hC : 1 ≤ C) (hl : 0 < l) (hh : 0 < h)
    (hy : y 0 = 0) (hz : z 0 = 0)
    (checks : ∀ m, 0 < m → m ≤ N → (∀ k < m, InBall F C y z k) →
      Nonempty (Bounds m l h F C y z)) (hn : n ≤ N) : InBall F C y z n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n = 0
    · subst n
      rw [InBall, hy, hz]
      have hFp : 0 ≤ F := by linarith
      have hCp : 0 ≤ C := by linarith
      constructor <;> positivity
    have hp (k) (hk : k < n) : InBall F C y z k := ih k hk (by omega)
    obtain ⟨b⟩ := checks n (by omega) hn hp
    exact step hF hC hl hh (by omega) b hp

end WindowRenewal
