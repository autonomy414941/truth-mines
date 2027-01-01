module

public import TruthMines.Results.MixedSlicing.Derivatives

/-!
# The half-line inverse transform and its boundary terms
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MixedSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset
open TruthMines.CriticalFourierDisk
open scoped ContDiff

variable {d n k : ℕ} {a s t u x y r L B R : ℝ} {e : Space d}
variable {f g h : ℝ → ℂ} {F G : 𝓢(Space d,ℂ)} {C D : ℝ}

def wave (s t : ℝ) : ℂ := Complex.exp (↑(2*π*s*t) * Complex.I)
def frequency (s : ℝ) : ℂ := ↑(2*π*s) * Complex.I

@[fun_prop] lemma wave_cont (s : ℝ) : Continuous (wave s) := by unfold wave; fun_prop

lemma wave_unit (s t : ℝ) : ‖wave s t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma freq_norm (s : ℝ) : ‖frequency s‖ = 2*π*|s| := by
  rw [frequency,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_mul,
      abs_of_pos (by positivity : 0 < 2 * π),mul_one]

lemma wave_comm (s t : ℝ) : wave s t = wave t s := by unfold wave; rw [mul_right_comm]

lemma wave_sub (s u t : ℝ) : wave (s-u) t = wave s t * wave (-u) t := by
  unfold wave
  rw [← Complex.exp_add,show 2*π*(s-u)*t = 2*π*s*t+2*π*(-u)*t by ring,
    Complex.ofReal_add,add_mul]

lemma wave_deriv (s t : ℝ) :
    HasDerivAt (wave s) (wave s t * frequency s) t := by
  have he := ((hasDerivAt_id' t).const_mul (2*π*s)).ofReal_comp
  rw [mul_one] at he
  exact (he.mul_const Complex.I).cexp

lemma Damped.wave (hf : Damped f B) (s : ℝ) :
    Damped (fun t => f t * MixedSlicing.wave s t) B := by
  refine ⟨hf.cont.mul (wave_cont s),hf.nn,fun t => ?_⟩
  rw [norm_mul,wave_unit,mul_one]
  exact hf.bound t

def osc (f : ℝ → ℂ) (s : ℝ) := ∫ t in Set.Ioi (0 : ℝ), f t * wave s t

lemma Damped.osc (hf : Damped f B) (s : ℝ) :
    ‖MixedSlicing.osc f s‖ ≤ B * shadeMass :=
  (norm_integral_le_integral_norm _).trans (hf.wave s).abs

lemma oscillation (hf : Damped f B) (hg : Damped g C) (h0 : f 0 = 0)
    (hd : ∀ t, HasDerivAt f (g t) t) (s : ℝ) :
    ‖osc f s‖ * (2*π*|s|) = ‖osc g s‖ := by
  have hi := hf.wave s
  have hz : Tendsto (f * wave s) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [ContinuousWithinAt,Pi.mul_def,h0,zero_mul] using hi.cont.continuousWithinAt
      (s := Set.Ioi (0:ℝ)) (x := (0:ℝ))
  have hj : IntegrableOn (f * fun t => wave s t * frequency s) (Set.Ioi 0) := by
    simpa only [Pi.mul_def,mul_assoc] using (hi.int.mul_const (frequency s)).integrableOn
      (s := Set.Ioi (0:ℝ))
  have he := integral_Ioi_mul_deriv_eq_deriv_mul (u := f) (u' := g)
    (v := wave s) (v' := fun t => wave s t * frequency s) (fun x _ => hd x)
    (fun x _ => wave_deriv s x) hj (hg.wave s).int.integrableOn hz hi.lim
  simp only [← mul_assoc, integral_mul_const, sub_zero,zero_sub] at he
  rw [← freq_norm,← norm_mul,osc,he,norm_neg]
  rfl

end TruthMines.MixedSlicing
