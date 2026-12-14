module

public import TruthMines.LacunarySeries.Realization.Coding
public import TruthMines.LacunarySeries.Analytic

/-!
# The chosen series and the prescribed identity

Use the row `none` for the output and `some i` for input `i`. The finite
identity follows by telescoping. Convergence of the series and continuity
of the form then give the identity at the reciprocal integer.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries.Realization

open Filter
open scoped Classical Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open TruthMines.Core.NumberTheory
open Arith Transcendence.CurvePeriods

variable {b : ℕ} {c : Finset ι → ℕ} {ν : ℕ → ι}

def digit (ν : ℕ → ι) : Option ι → ℕ → ℚ
  | none => fun _ => 1
  | some i => fun n => if ν n = i then 1 else 0

def point (b : ℕ) : ℚ := (b : ℚ)⁻¹

abbrev rat : ℚ →+* ℂ := algebraMap ℚ ℂ

theorem point_ne (hb : 1 < b) : point b ≠ 0 :=
  inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))

theorem norm_point (hb : 1 < b) : ‖rat (point b)‖ < 1 := by
  simpa only [point,map_inv₀,map_natCast,norm_inv,Complex.norm_natCast] using
    inv_lt_one_of_one_lt₀ (show (1 : ℝ) < b by exact_mod_cast hb)

omit [Fintype ι] in
theorem digit_small (ν : ℕ → ι) (u : ℕ → ℕ) (i : Option ι) :
    Small u (digit ν i) := by
  have he (n : ℕ) : height (digit ν i n) = 0 := by
    cases i <;> simp [digit, apply_ite height]
  simp [Small,he]

namespace Coding

variable (A : Coding b c ν)

def support : Option ι → ℕ → ℕ
  | none => A.M
  | some _ => A.N

theorem hadamard (i : Option ι) : Hadamard (A.support i) 2 := by
  cases i
  · exact A.hadamard_M
  · exact A.hadamard_N

def F (i : Option ι) : ℂ → ℂ := series rat (A.support i) (digit ν i)

def euler (j : Option ι × ℕ) : ℂ :=
  moment rat (point b) (A.support j.1) (digit ν j.1) j.2

def values (i : ι) : ℂ := 1 + A.F (some i) (rat (point b))

theorem prefix_eq (n : ℕ) (i : ι) :
    (A.X n i : ℂ) = 1 + ∑ j ∈ Finset.range n, rat (digit ν (some i) j * point b ^ A.N j) := by
  induction n with
  | zero => simp [A.initial]
  | succ n ih =>
    rw [A.update, bump, Complex.ofReal_add,ih,Finset.sum_range_succ,← add_assoc]
    by_cases h : ν n = i <;> simp [digit,h,point]

theorem prefix_limit (i : ι) : Tendsto (fun n => (A.X n i : ℂ)) atTop (𝓝 (A.values i)) := by
  simp only [A.prefix_eq,map_mul,map_pow]
  exact ((digit_small ν A.N (some i)).summable A.hadamard_N rat
    (norm_point A.base)).hasSum.tendsto_sum_nat.const_add 1

theorem increment (n : ℕ) :
    form c (A.X (n+1)) = form c (A.X n) + (A.M n : ℝ) * (b : ℝ)⁻¹ ^ A.M n := by
  rw [A.update,form_bump,A.pair n,pow_add]
  rw [← A.pair n,A.code n]
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (Nat.zero_lt_of_lt A.base)
  rw [inv_pow,inv_pow]
  field_simp

theorem telescope (n : ℕ) :
    form c (fun i => (A.X n i : ℂ)) = form c (fun _ => (1 : ℂ)) +
      ∑ j ∈ Finset.range n, rat (weight A.M (digit ν none) 1 j) * rat (point b) ^ A.M j := by
  have he (j : ℕ) : form c (fun i => (A.X j i : ℂ)) = Complex.ofReal (form c (A.X j)) :=
    (map_form Complex.ofRealHom c (A.X j)).symm
  induction n with
  | zero => simp [A.initial]
  | succ n ih =>
    rw [he,A.increment,Complex.ofReal_add,← he,ih,Finset.sum_range_succ,← add_assoc]
    simp [point,weight,digit]

theorem identity : form c A.values = form c (fun _ => (1 : ℂ)) + A.euler (none,1) := by
  have h : Continuous (form c (R := ℂ)) := by unfold form; fun_prop
  have hl := h.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr A.prefix_limit)
  have he := ((digit_small ν A.M none).weight A.hadamard_M 1).summable A.hadamard_M rat
    (norm_point A.base)
  rw [euler,moment_eq_series]
  exact tendsto_nhds_unique (hl.congr' (.of_forall A.telescope))
    (he.hasSum.tendsto_sum_nat.const_add _)

theorem output : rat (point b) * deriv (A.F none) (rat (point b)) =
    form c A.values - form c (fun _ => (1 : ℂ)) := by
  rw [A.identity,add_sub_cancel_left,euler,moment_eq_series]
  have he := (series_euler (digit_small ν A.M none) A.hadamard_M rat (norm_point A.base) 0).self_of_nhds
  rw [show weight A.M (digit ν none) 0 = digit ν none from by ext; simp [weight]] at he
  exact he.symm

end Coding

end TruthMines.LacunarySeries.Realization
