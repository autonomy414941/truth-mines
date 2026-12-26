module

public import TruthMines.Results.StabilizerBarrier.RowBound
public import TruthMines.Results.StabilizerBarrier.DoubleExponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Changing the spectral argument on all orthogonal rows at once
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped InnerProductSpace Classical ComplexConjugate


namespace Boundary

theorem sum_lp {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℕ → PiLp 2 (fun _ : ι => E)} {x : PiLp 2 (fun _ : ι => E)}
    (h : ∀ i, HasSum (fun n => f n i) (x i)) : HasSum f x := by
  let A := PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => E)
  have he : HasSum (fun n => A (f n)) (A x) := by
    unfold HasSum
    apply tendsto_pi_nhds.mpr
    intro i
    have ht : (fun s : Finset ℕ => (∑ n ∈ s, A (f n)) i) =
        (fun s : Finset ℕ => ∑ n ∈ s, f n i) := by
      ext s
      rw [Finset.sum_apply]
      rfl
    rw [ht]
    exact h i
  simpa using A.hasSum.mp he

end Boundary

namespace Model

open Boundary
variable {Ω : Type} [Fintype Ω] {l m : ℕ}
    (M : Model Ω l m) {T : Finset (Label l)} {v : Vec Ω}
    {Y : Op Ω} {L : Label l → Op Ω} {g : ℕ}

def taylorPart (z K : ℝ) (n : ℕ) :=
  diag fun i => (-1 : ℝ)^n * coeff z K n (M.total i)

def shifted (z K : ℝ) (a : Label l) :=
  diag fun i => gate z K (M.total i - M.changed a i)

def smooth (z K : ℝ) := diag fun i => gate z K (M.total i)

theorem restricted_at (a : Label l) (n : ℕ) (x : Vec Ω) (i : Ω) :
    ((M.restrictedSum a) ^ n) x i = (M.changed a i : ℂ)^n * x i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,restrictedSum,diag_apply,← restrictedSum,ih,
      pow_succ',mul_assoc]

theorem taylor_shift (z K : ℝ) (a : Label l) (x : Vec Ω) :
    HasSum (fun n : ℕ => (M.restrictedSum a ^ (n+1)) (M.taylorPart z K (n+1) x))
      (M.shifted z K a x - M.smooth z K x) := by
  apply sum_lp
  intro i
  have hs := (Complex.hasSum_ofReal.mpr (gate_change z K (M.total i) (M.changed a i))).mul_right
    (x i)
  simpa only [restricted_at,taylorPart,shifted,smooth,diag_apply,PiLp.sub_apply,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_sub,sub_mul,mul_assoc] using hs

def shiftedRows (T : Finset (Label l)) (L : Label l → Op Ω) (z K : ℝ) (x : Vec Ω) :
    PiLp 2 (fun _a : T => Vec Ω) :=
  WithLp.toLp 2 fun a => L a (M.shifted z K a x)

theorem shift_sum (T : Finset (Label l)) (L : Label l → Op Ω) (z K : ℝ) (x : Vec Ω) :
    HasSum (fun n : ℕ => M.rows T L (n+1) (M.taylorPart z K (n+1) x))
      (M.shiftedRows T L z K x - M.rows T L 0 (M.smooth z K x)) := by
  apply sum_lp
  intro a
  have hs := (M.taylor_shift z K a x).map (L a) (L a).continuous_of_finiteDimensional
  rw [map_sub] at hs
  simpa only [rows,shiftedRows,PiLp.sub_apply,WithLp.ofLp_toLp,pow_zero,Module.End.one_apply,
    Function.comp_def] using hs

theorem part_bound (z : ℝ) {K : ℝ} (hK : 0 < K) (n : ℕ) (x : Vec Ω) :
    ‖M.taylorPart z K n x‖ ≤ K⁻¹^n * ‖x‖ := by
  apply diagonal_bound _ (by positivity)
  intro i
  simpa only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] using
    (show |(-1 : ℝ)^n| * |coeff z K n (M.total i)| ≤ K⁻¹^n by
      simpa using coeff_bound z hK n (M.total i))

theorem shift_bound (h : M.frame.Split v T Y L)
    (hg : ∀ a ∈ T, (M.active a).card ≤ g)
    {R : ℝ} (hR : 0 < R) (he : Real.sqrt (g * (m : ℝ)) = R)
    (z : ℝ) (x : Vec Ω) :
    ‖M.shiftedRows T L z (64 * R) x - M.rows T L 0 (M.smooth z (64 * R) x)‖ ≤ ‖x‖ / 63 := by
  have hs := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/64)
    (by norm_num)).mul_right (1/64 * ‖x‖)
  have heq : (1 - (1:ℝ)/64)⁻¹ * (1/64 * ‖x‖) = ‖x‖/63 := by ring
  rw [← heq]
  apply (M.shift_sum T L z (64*R) x).norm_le_of_bounded hs
  intro n
  refine (M.row_estimate h hg (n+1) _).trans ?_
  rw [he]
  refine (mul_le_mul_of_nonneg_left
    (M.part_bound z (show 0 < 64*R by positivity) (n+1) x) (by positivity)).trans ?_
  rw [← mul_assoc,← mul_pow,show R * (64*R)⁻¹ = 1/64 from by field_simp,pow_succ,mul_assoc]

end Model

end TruthMines.Results.StabilizerBarrier
