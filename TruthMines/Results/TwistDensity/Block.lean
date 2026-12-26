module

public import TruthMines.Results.HybridDensity.SampleError
public import TruthMines.Results.TwistDensity.Overlap

/-! # Squaring a short block before sampling -/

@[expose] public noncomputable section

namespace TruthMines.Results.TwistDensity

open HybridDensity ArithmeticFunction Finset Complex

/-- The majorant need not be multiplicative. It is independent of both
endpoints, so the mean-square constant survives all the splits. -/
structure Block (u : ArithmeticFunction ℝ) (X Y : ℝ) (a : ArithmeticFunction ℂ) : Prop where
  bound : ∀ n, ‖a n‖ ≤ u n
  range : ∀ n, a n ≠ 0 → X ≤ (n : ℝ) ∧ (n : ℝ) ≤ Y

variable {u : ArithmeticFunction ℝ} {a : ArithmeticFunction ℂ} {X Y Z : ℝ}

private theorem sub_at (a b : ArithmeticFunction ℂ) (n : ℕ) : (a - b) n = a n - b n := rfl

theorem Block.high (h : Block u X Y a) (Z : ℝ) : Block u Z Y (a - trunc a Z) := by
  constructor
  · intro n
    change ‖a n - (if (n : ℝ) ≤ Z then a n else 0)‖ ≤ u n
    split
    · rw [sub_self, norm_zero]; exact (norm_nonneg _).trans (h.bound n)
    · rw [sub_zero]; exact h.bound n
  · intro n hn
    change a n - (if (n : ℝ) ≤ Z then a n else 0) ≠ 0 at hn
    by_cases hz : (n : ℝ) ≤ Z
    · simp [hz] at hn
    · simp [hz] at hn
      exact ⟨le_of_not_ge hz,(h.range n hn).2⟩

theorem Block.low (h : Block u X Y a) (Z : ℝ) : Block u X Z (trunc a Z) := by
  refine ⟨fun n => (norm_trunc_le a Z n).trans (h.bound n),?_⟩
  intro n hn
  by_cases hz : (n : ℝ) ≤ Z
  · simp [trunc,hz] at hn
    exact ⟨(h.range n hn).1,hz⟩
  · simp [trunc,hz] at hn

theorem Block.square (h : Block u X Z a) (hX : 0 ≤ X) (hZ : Z ^ 2 ≤ Y) :
    Block (u * u) (X ^ 2) Y (a * a) := by
  constructor
  · intro n
    rw [mul_apply,mul_apply]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    exact mul_le_mul (h.bound _) (h.bound _) (norm_nonneg _) ((norm_nonneg _).trans (h.bound _))
  · intro n hn
    rw [mul_apply] at hn
    obtain ⟨i,hi,hi'⟩ := exists_ne_zero_of_sum_ne_zero hn
    have h1 := h.range _ (left_ne_zero_of_mul hi')
    have h2 := h.range _ (right_ne_zero_of_mul hi')
    rw [← (Nat.mem_divisorsAntidiagonal.mp hi).1, Nat.cast_mul, sq]
    exact ⟨mul_le_mul h1.1 h2.1 hX (by positivity),
      (mul_le_mul h1.2 h2.2 (by positivity) (by linarith [h1.2])).trans (by rwa [← sq])⟩

theorem Block.series (h : Block u X Z a) (hz : Z ≤ Y) (hy : 0 ≤ Y) (x : Twist) (s : ℂ) :
    LSeriesHasSum (twist x a) s (moll a x Y s) := by
  have he : trunc a Y = a := by
    ext n
    by_cases hn : a n = 0
    · simp [trunc,hn]
    · simp [trunc,(h.range n hn).2.trans hz]
  simpa only [he] using series_moll a x hy s

theorem Block.moll_sq (h : Block u X Z a) (hX : 0 ≤ X) (hZ : Z ^ 2 ≤ Y) (hz : Z ≤ Y)
    (x : Twist) (s : ℂ) : moll (a * a) x Y s = moll a x Y s ^ 2 := by
  have hy := (sq_nonneg _).trans hZ
  have ha := h.series hz hy x s
  have he := ha.convolution ha
  rw [twist_product] at he
  rw [sq]
  exact HasSum.unique ((h.square hX hZ).series le_rfl hy x s) he

theorem moll_split (a : ArithmeticFunction ℂ) (x : Twist) (Y Z : ℝ) (s : ℂ) :
    moll a x Y s = moll (a - trunc a Z) x Y s + moll (trunc a Z) x Y s := by
  unfold moll
  rw [← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  simp [twist,sub_at,sub_mul]

end TruthMines.Results.TwistDensity
