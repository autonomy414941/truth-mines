module

public import TruthMines.Results.StabilizerBarrier.Functional
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Ring

/-!
# An exponential-moment estimate on the entire low-energy sign space
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

variable {Ω : Type} [Fintype Ω] {l m : ℕ}

theorem integrate_moment {f h : ℝ → ℝ} (hderiv : ∀ s, HasDerivAt f (h s) s)
    (c : ℝ) {t : ℝ} (ht : 0 ≤ t) (hb : ∀ s ∈ Set.Icc 0 t, h s ≤ c * f s) :
    Real.exp (-c * t) * f t ≤ f 0 := by
  let F (s : ℝ) := Real.exp (-c * s) * f s
  let dF (s : ℝ) := Real.exp (-c * s) * (h s - c * f s)
  have hd (s : ℝ) : HasDerivAt F (dF s) s := by
    have he : HasDerivAt (fun r => -c * r) (-c) s := by
      simpa using (hasDerivAt_id' s).const_mul (-c)
    unfold F dF
    convert he.exp.mul (hderiv s) using 1
    ring
  have hn : AntitoneOn F (Set.Icc 0 t) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := dF) (convex_Icc 0 t)
    · exact fun s _ => (hd s).continuousAt.continuousWithinAt
    · exact fun s _ => (hd s).hasDerivWithinAt
    · intro s hs
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (hb _ (interior_subset hs)))
  simpa [F] using hn (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht

namespace Model

variable (M : Model Ω l m)

def moment (w : Vec Ω) (s : ℝ) : ℝ := ∑ i, Real.exp (s * M.total i) * ‖w i‖^2

theorem tilt_mass (w : Vec Ω) (s : ℝ) (i : Ω) :
    ‖M.tilt (s/2) w i‖ ^ 2 = Real.exp (s * M.total i) * ‖w i‖^2 := by
  rw [tilt,diag_apply,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,mul_pow,
    sq,← Real.exp_add]
  ring_nf

theorem moment_norm (w : Vec Ω) (s : ℝ) : M.moment w s = ‖M.tilt (s/2) w‖^2 := by
  simp only [moment,EuclideanSpace.norm_sq_eq,M.tilt_mass]

theorem moment_zero (w : Vec Ω) : M.moment w 0 = ‖w‖^2 := by
  simp [moment,EuclideanSpace.norm_sq_eq]

theorem moment_deriv (w : Vec Ω) (s : ℝ) :
    HasDerivAt (M.moment w) (energy (diag M.total) (M.tilt (s/2) w)) s := by
  rw [diagonal_energy]
  simp only [M.tilt_mass]
  unfold moment
  refine HasDerivAt.fun_sum (A := fun i r => Real.exp (r * M.total i) * ‖w i‖^2) ?_
  intro i _
  have he : HasDerivAt (fun r => r * M.total i) (M.total i) s := by
    simpa using (hasDerivAt_id' s).mul_const (M.total i)
  convert he.exp.mul_const (‖w i‖^2) using 1
  ring

theorem moment_estimate (w : Vec Ω) (c : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (he : ∀ s ∈ Set.Icc 0 t, energy (diag M.total) (M.tilt (s/2) w) ≤
      c * ‖M.tilt (s/2) w‖^2) :
    M.moment w t ≤ Real.exp (c * t) * ‖w‖^2 := by
  have h := integrate_moment (h := fun s => energy (diag M.total) (M.tilt (s/2) w))
    (M.moment_deriv w) c ht fun s hs => by rw [M.moment_norm]; exact he s hs
  rw [M.moment_zero,neg_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at h
  exact h

end Model

end TruthMines.Results.StabilizerBarrier
