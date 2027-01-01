module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.RieszPolynomials
public import TruthMines.Results.HybridDensity.Linear
public import TruthMines.Results.HybridDensity.Series
public import TruthMines.Results.TwistClusters.Vector
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

@[expose] public noncomputable section

namespace TruthMines.Results.TwistClusters

open TruthMines.Core.NumberTheory.Analytic.RieszPolynomial (poly)

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # Fourier inversion with an independently shifted inverse polynomial -/

open HybridDensity.LogFree ArithmeticFunction

variable {d : ℕ} {L : ℝ}

/-- Shift only the reciprocal factor by −iu/L. -/
def inverse (F : Family d) (P : Cutoff) (L u : ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n => F.b n * phase (u/L) n * P.window L n, by simp⟩

def combined (F : Family d) (P : Cutoff) (L u : ℝ) :=
  inverse F P L u * F.a

theorem inverse_le (F : Family d) (P : Cutoff) (L u : ℝ) (n : ℕ) :
    ‖inverse F P L u n‖ ≤ ‖F.b n‖ := by
  simp only [inverse,coe_mk,norm_mul,norm_phase,mul_one]
  exact mul_le_of_le_one_right (norm_nonneg _) (P.norm_window _ _)

private theorem phase_add (u t L : ℝ) (n : ℕ) :
    phase ((u+t)/L) n = phase (u/L) n * phase (t/L) n := by
  rw [add_div,phase,add_mul,ofReal_add,mul_add,Complex.exp_add]
  rfl

theorem fourier_coeff (F : Family d) (P : Cutoff) (hL : 0 < L) (u : ℝ) (n : ℕ) :
    Integrable (fun t : ℝ => P.transform t * shifted F ((u+t)/L) n) ∧
      (∫ t : ℝ, P.transform t * shifted F ((u+t)/L) n) = combined F P L u n := by
  let g (i : ℕ × ℕ) (t : ℝ) :=
    P.transform t * phase (t/L) i.1 * (F.b i.1 * phase (u/L) i.1 * F.a i.2)
  have he (t : ℝ) : P.transform t * shifted F ((u+t)/L) n =
      ∑ i ∈ n.divisorsAntidiagonal, g i t := by
    rw [shifted,mul_apply,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [modulate, coe_mk, g,phase_add]
    ring
  have hi (i : ℕ × ℕ) (_ : i ∈ n.divisorsAntidiagonal) : Integrable (g i) :=
    (P.integrable_phase L i.1).mul_const _
  simp_rw [he]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi,combined,mul_apply]
  refine sum_congr rfl fun i _ => ?_
  simp only [g, integral_mul_const, inverse, coe_mk, ← P.window_fourier hL]
  ring

def evaluations (S : Finset Twist) (N : ℕ) (a : ℕ → ℂ) (w : ℕ → ℝ) (s : ℂ) :=
  vec S fun x => poly (twist x a) N w s

theorem fourier_poly (F : Family d) (P : Cutoff) (hL : 0 < L) (u : ℝ)
    (S : Finset Twist) (N : ℕ) (w : ℕ → ℝ) (s : ℂ) :
    evaluations S N (combined F P L u) w s =
      ∫ t : ℝ, P.transform t • evaluations S N (shifted F ((u+t)/L)) w s := by
  let f (t : ℝ) (x : Twist) := P.transform t * poly (twist x (shifted F ((u+t)/L))) N w s
  have hv (x : Twist) : Integrable (fun t => f t x) ∧
      (∫ t : ℝ, f t x) = poly (twist x (combined F P L u)) N w s := by
    simp only [f,poly,twist,mul_sum,← mul_assoc]
    have hi (n : ℕ) (_ : n ∈ Icc 1 N) :=
      (((fourier_coeff F P hL u n).1.mul_const (x.χ n)).mul_const
        ((n:ℂ)^(-s))).mul_const (w n : ℂ)
    refine ⟨integrable_finsetSum _ hi,?_⟩
    rw [integral_finsetSum _ hi]
    refine sum_congr rfl fun n _ => ?_
    rw [integral_mul_const,integral_mul_const,integral_mul_const,(fourier_coeff F P hL u n).2]
  have hint : Integrable fun t => vec S (f t) :=
    integrable_piLp_iff.mpr fun i => (hv i).1
  change vec S _ = ∫ t, vec S (f t)
  rw [← vec_integral hint]
  exact congrArg (vec S) (funext fun x => (hv x).2.symm)

end TruthMines.Results.TwistClusters
