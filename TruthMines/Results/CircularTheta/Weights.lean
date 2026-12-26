module

public import TruthMines.Results.CircularTheta.Angles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

open Finset Real
open scoped Classical
namespace TruthMines.Results.CircularTheta

/-!
## A discrete sine recursion for the extremizer

The entries `d j`, indexed from zero, are proportional to successive
differences of the moments. We start with the recursion, take the
inverse transform against Dirichlet kernels, and show that the
resulting weights have the required signs and roots.
-/

theorem sinRatio {q : ℕ} (hq : 0 < q) (i : ℤ)
    (hi : 1 < i % q) (hi' : i % q < (q : ℤ) - 1) :
    S q (i-1) / S q (i+1) = S q (i%q-1) / S q (i%q+1) ∧ S q (i+1) ≠ 0 := by
  have hp := S_pos (by omega : 0 < i%q+1) (by omega : i%q+1 < (q : ℤ))
  obtain ⟨t,he⟩ := Int.modEq_iff_add_fac.mp (Int.mod_modEq i q)
  have ht : (-1 : ℝ)^t ≠ 0 := zpow_ne_zero _ (by norm_num)
  rw [show i - 1 = i%q - 1 + q*t by omega, show i + 1 = i%q + 1 + q*t by omega,
    S_translate hq, S_translate hq]
  exact ⟨mul_div_mul_left _ _ ht, mul_ne_zero ht hp.ne'⟩

namespace Grid

variable (g : Grid)

def d : ℕ → ℝ
  | 0 => 1
  | j+1 => d j * (S g.q (g.u * (j+1 : ℤ) - 1) / S g.q (g.u * (j+1 : ℤ) + 1))

@[simp] theorem d_zero : g.d 0 = 1 := rfl

theorem d_pos {j : ℕ} (hj : j < g.p) : 0 < g.d j := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨h,h'⟩ := g.interior (by omega : 0 < (j+1 : ℤ)) (by omega)
    rw [d, (sinRatio g.hq _ h h').1]
    exact mul_pos (ih (by omega))
      (div_pos (S_pos (by omega) (by omega)) (S_pos (by omega) (by omega)))

theorem d_step {j : ℕ} (hj : j+1 < g.p) :
    g.d (j+1) * S g.q (g.u * (j+1 : ℤ) + 1) =
    g.d j * S g.q (g.u * (j+1 : ℤ) - 1) := by
  obtain ⟨h,h'⟩ := g.interior (by omega : 0 < (j+1 : ℤ)) (by omega)
  rw [d, mul_assoc, div_mul_cancel₀ _ (sinRatio g.hq _ h h').2]

def mass : ℝ := ∑ j ∈ range g.p, g.d j

theorem mass_pos : 0 < g.mass := by
  exact sum_pos (fun _ hj => g.d_pos (mem_range.mp hj)) (nonempty_range_iff.mpr g.hp.ne')

def kernel (j : ℕ) (k : ℤ) : ℝ :=
  1 + ∑ l ∈ range j, 2 * W g.q ((l+1 : ℤ) * k)

def raw (k : ℤ) : ℝ := ∑ j ∈ range g.p, g.d j * g.kernel j k

/-- The probability in the auxiliary Fourier problem on the complement. -/
def μ (k : ℤ) : ℝ := g.raw k / (g.q * g.mass)

theorem kernel_sine (j : ℕ) (k : ℤ) :
    g.kernel j k * S g.q k = S g.q ((2*j+1)*k) := by
  induction j with
  | zero => simp [kernel]
  | succ j ih =>
    rw [show g.kernel (j+1) k = g.kernel j k + 2 * W g.q ((j+1 : ℤ)*k) by
      simp only [kernel, sum_range_succ, add_assoc], add_mul, ih]
    unfold W
    have := S_add_sub g.q (2*((j+1 : ℤ)*k)) k
    rw [show 2*((j+1 : ℤ)*k) + k = (2*((j+1 : ℕ) : ℤ)+1)*k by push_cast; ring,
        show 2*((j+1 : ℤ)*k) - k = (2*(j : ℤ)+1)*k by ring] at this
    linarith

theorem raw_sine (k : ℤ) :
    g.raw k * S g.q k = ∑ j ∈ range g.p, g.d j * S g.q ((2*j+1)*k) := by
  simp only [raw, sum_mul, mul_assoc, kernel_sine]

theorem raw_congr {k l : ℤ} (h : k ≡ l [ZMOD g.q]) : g.raw k = g.raw l := by
  apply sum_congr rfl
  intro j _
  unfold kernel
  congr 2
  apply sum_congr rfl
  intro i _
  rw [W_congr g.hq (h.mul_left (i+1 : ℤ))]

theorem raw_neg (k : ℤ) : g.raw (-k) = g.raw k := by simp [raw, kernel]

theorem raw_zero_pos : 0 < g.raw 0 := by
  apply sum_pos _ (nonempty_range_iff.mpr g.hp.ne')
  intro i hi
  apply mul_pos (g.d_pos (mem_range.mp hi))
  simp [kernel]; positivity

theorem raw_one_pos : 0 < g.raw 1 := by
  have hs := g.sep
  have hq := g.large
  apply pos_of_mul_pos_left _ (S_pos (by decide : (0 : ℤ) < 1) (by omega : (1 : ℤ) < g.q)).le
  rw [raw_sine]
  apply sum_pos _ (nonempty_range_iff.mpr g.hp.ne')
  intro j hj
  rw [mem_range] at hj
  exact mul_pos (g.d_pos hj) (S_pos (by omega) (by omega))

end Grid

end TruthMines.Results.CircularTheta
