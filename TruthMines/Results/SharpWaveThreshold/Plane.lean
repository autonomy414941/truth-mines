/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpWaveThreshold.Matching
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace TruthMines.Results.SharpWaveThreshold

open scoped ComplexConjugate
open Complex (I)

def oscillation (t : ℝ) : ℂ := Complex.exp (t * I)

def mode (p n x y : ℝ) : ℂ := oscillation (p*x+n*y)

def packet (f : ℝ → ℝ) (p n : ℝ) (z : Point) : ℂ :=
  (f z.1:ℂ) * mode p n z.2.1 z.2.2

theorem osc_smooth : ContDiff ℝ ∞ oscillation :=
  Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)

theorem osc_norm (x : ℝ) : ‖oscillation x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem osc_period {p : ℝ} (hp : lattice p) (x : ℝ) :
    oscillation (x+p) = oscillation x := by
  obtain ⟨k,rfl⟩ := hp
  simp only [oscillation,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,
    Complex.ofReal_intCast,add_mul,Complex.exp_add]
  rw [show (2:ℂ)*π*k*I = k*(2*π*I) by ring,Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem mode_shift {p n : ℝ} (hp : lattice p) (hn : lattice n) (x y : ℝ) :
    mode p n (x+1) y = mode p n x y ∧ mode p n x (y+1) = mode p n x y := by
  unfold mode
  rw [show p*(x+1)+n*y = p*x+n*y+p by ring,show p*x+n*(y+1) = p*x+n*y+n by ring]
  exact ⟨osc_period hp _,osc_period hn _⟩

theorem mode_change (p n q m x y : ℝ) :
    mode (p-q) (n-m) x y * mode q m x y = mode p n x y := by
  unfold mode oscillation
  rw [← Complex.exp_add, ← add_mul,← Complex.ofReal_add]
  congr 3
  ring

theorem mode_star (p n q m x y : ℝ) :
    conj (mode (p-q) (n-m) x y) = mode (q-p) (m-n) x y := by
  simp only [mode,oscillation,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
  rw [mul_neg,← neg_mul,← Complex.ofReal_neg]
  congr 3
  ring

theorem osc_deriv (a b : ℝ) (w : ℂ) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ => w * oscillation (a*t+b)) =
      fun t => w * oscillation (a*t+b) * ((a:ℂ)*I)^k := by
  induction k with
  | zero => funext t; simp
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    funext t
    have hd := ((((hasDerivAt_id' t).const_mul a).add_const b).ofReal_comp.mul_const I).cexp
    have he := ((hd.const_mul w).mul_const (((a:ℂ)*I)^k)).deriv
    unfold oscillation
    rw [he]
    simp only [mul_one,pow_succ]
    ring

theorem packet_y (f : ℝ → ℝ) (p n r x y : ℝ) (k : ℕ) :
    iteratedDeriv k (fun t => packet f p n (r,x,t)) y =
      packet f p n (r,x,y) * ((n:ℂ)*I)^k := by
  simp only [packet,mode,add_comm (p*x)]
  rw [osc_deriv]

theorem packet_x (f : ℝ → ℝ) (p n r x y : ℝ) (k : ℕ) :
    iteratedDeriv k (fun t => packet f p n (r,t,y)) x =
      packet f p n (r,x,y) * ((p:ℂ)*I)^k := by
  simp only [packet,mode]
  rw [osc_deriv]

theorem packet_y_norm (f : ℝ → ℝ) (p n r x y : ℝ) (k : ℕ) :
    ‖iteratedDeriv k (fun t => packet f p n (r,x,t)) y‖ = |f r| * |n|^k := by
  rw [packet_y, packet]
  simp [mode,norm_pow,osc_norm,Real.norm_eq_abs]

theorem packet_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p n : ℝ) :
    ContDiff ℝ ∞ (packet f p n) :=
  (Complex.ofRealCLM.contDiff.comp (hf.comp contDiff_fst)).mul
    (osc_smooth.comp ((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).add
      (contDiff_const.mul (contDiff_snd.comp contDiff_snd))))

theorem packet_wave {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p n : ℝ) (z : Point) :
    wave (packet f p n) z =
      ((iteratedDeriv 2 f z.1 - Q p n z.1 * f z.1:ℝ):ℂ) * mode p n z.2.1 z.2.2 := by
  have hd (r : ℝ) := (((hf.differentiable (by simp) r).hasDerivAt.ofReal_comp).mul_const
    (mode p n z.2.1 z.2.2)).deriv
  have he : deriv (fun r => packet f p n (r,z.2.1,z.2.2)) =
      fun r => ((deriv f r:ℝ):ℂ) * mode p n z.2.1 z.2.2 := funext hd
  have he' := (((((contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp) z.1).hasDerivAt
    ).ofReal_comp).mul_const (mode p n z.2.1 z.2.2)).deriv
  rw [wave,packet_x,packet_y,show (2:ℕ) = 1+1 by rfl]
  simp only [iteratedDeriv_succ,iteratedDeriv_zero,he,he']
  simp only [packet,Q,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_add,
    Complex.ofReal_one,Complex.ofReal_pow,show (1:ℕ)+1=2 by rfl,mul_pow,Complex.I_sq]
  ring

end TruthMines.Results.SharpWaveThreshold
