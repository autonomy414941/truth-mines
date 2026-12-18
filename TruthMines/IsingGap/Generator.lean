module

public import TruthMines.IsingGap.Interaction
public import TruthMines.IsingGap.Mass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Zero-field heat-bath dynamics at rate one per site. The common
partition function cancels from the variational spectral gap.
All pairings below use unnormalized Gibbs weights. -/

@[expose] public noncomputable section

open scoped Classical
open scoped symmDiff
open Finset
namespace TruthMines.IsingGap

variable {V : Type*} [Fintype V]

def logWeight (J : Bonds V) (x : State V) : ℝ :=
  (∑ i, spin i x * fieldAt J i x) / 2

def gibbs (J : Bonds V) (x : State V) : ℝ := Real.exp (logWeight J x)

theorem gibbs_pos (J : Bonds V) (x : State V) : 0 < gibbs J x := Real.exp_pos _

theorem gibbs_rev (J : Bonds V) (x : State V) : gibbs J (rev x) = gibbs J x := by
  simp [gibbs, logWeight, fieldAt, sum_neg_distrib]

variable [DecidableEq V]

/-- Inner product, up to a single positive normalizing factor. -/
def pairing (J : Bonds V) (f g : Obs V) := ∑ x, gibbs J x * f x * g x

def Centered (J : Bonds V) (f : Obs V) := pairing J f 1 = 0

def update (J : Bonds V) (i : V) (f : Obs V) := avg i f + bias J i * diff i f

def residual (J : Bonds V) (i : V) (f : Obs V) := f - update J i f

/-- Negative of the continuous-time generator. -/
def generator (J : Bonds V) (f : Obs V) := ∑ i, residual J i f

/-- Variational spectral gap of the rate-one-per-site heat-bath chain. -/
def gap (J : Bonds V) : ℝ :=
  sInf {r : ℝ | ∃ f : Obs V, Centered J f ∧ f ≠ 0 ∧
    r = pairing J f (generator J f) / pairing J f f}

theorem residual_eq (J : Bonds V) (i : V) (f : Obs V) :
    residual J i f = part i f - bias J i * diff i f := by
  ext x
  simp only [residual, update, Pi.add_apply, Pi.sub_apply, avg, part]
  ring

theorem residual_apply (J : Bonds V) (i : V) (f : Obs V) (x : State V) :
    residual J i f x = (spin i x - bias J i x) * diff i f x := by
  rw [residual_eq, ← spin_diff, Pi.sub_apply, Pi.mul_apply, Pi.mul_apply, sub_mul]

theorem generator_eq (J : Bonds V) (f : Obs V) :
    generator J f = orderPart f - ∑ i, bias J i * diff i f := by
  simp only [generator, residual_eq, orderPart, sum_sub_distrib]

theorem generator_add (J : Bonds V) (f g : Obs V) :
    generator J (f + g) = generator J f + generator J g := by
  rw [generator, generator, generator, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ext x
  simp only [Pi.add_apply, residual_apply, diff_apply]
  ring

theorem generator_scale (J : Bonds V) (r : ℝ) (f : Obs V) :
    generator J (r • f) = r • generator J f := by
  rw [generator, generator, smul_sum]
  apply sum_congr rfl
  intro i _
  ext x
  simp only [Pi.smul_apply, residual_apply, diff_scale, smul_eq_mul]
  ring

theorem generator_spin (J : Bonds V) (i : V) : generator J (spin i) = spin i - bias J i := by
  rw [generator, sum_eq_single i]
  · ext x; simp [residual_apply]
  · intro j _ h
    ext x; simp [residual_apply, diff_other h]
  · simp

theorem diff_generator (J : Bonds V) (i : V) (f : Obs V) :
    diff i (generator J f) = orderPart (diff i f) + diff i f -
      ∑ k, diff i (bias J k * diff k f) := by
  simp only [generator_eq, orderPart, diff_sub, diff_sum, diff_part, sum_add_distrib]
  simp

end TruthMines.IsingGap
