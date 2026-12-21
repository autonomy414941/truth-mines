module

public import TruthMines.Core.Analysis.HyperbolicPDE.CauchyPrimitive
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith

/-!
# Forward coercivity of the actual variational wave pair

The integrated estimate is obtained from time-C¹ coefficients without assuming test
integrability, an energy estimate on solutions, a Galerkin limit, or a wave solver.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Interval Topology

namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational
noncomputable section
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The bulk energy appearing in the adjoint lower bound. -/
def frontDiagonal (J : V →L[ℝ] H) (m : ℝ → Form H) (a : ℝ → Form V)
    (v U : ℝ → V) (k r : ℝ) : ℝ :=
  Real.exp (k*r) * m r (J (v r)) (J (v r)) + Real.exp (-(k*r)) * a r (U r) (U r)

private theorem continuousPairEval {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : ℝ → Form F} {v w : ℝ → F} (hA : Continuous A) (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun r => A r (v r) (w r)) := (hA.clm_apply hv).clm_apply hw

/-- Quantitative forward variational estimate from the principal forms and a smooth
terminal-zero test. Its two endpoints and both volume energies have positive signs; no
integrability or evolution estimate is assumed of this test. -/
theorem forward_primitive_coercivity {J : V →L[ℝ] H} {s t : ℝ} (G : PrincipalForms J s t)
    (hst : s ≤ t) (v : ℝ → V) (hv : ContDiff ℝ 1 v) (hvt : v t = 0) (K k : ℝ)
    (growth : ∀ r ∈ Icc s t, (∀ h, |deriv G.mass r h h| ≤ K * G.mass r h h) ∧
      (∀ p, |deriv G.stiffness r p p| ≤ K * G.stiffness r p p)) :
    Real.exp (k*s) * G.mass s (J (v s)) (J (v s)) +
      Real.exp (-(k*t)) * G.stiffness t (forwardPrimitive s k v t) (forwardPrimitive s k v t) +
      (k-K) * (∫ r in s..t, frontDiagonal J G.mass G.stiffness v (forwardPrimitive s k v) k r) ≤
      2 * (∫ r in s..t, primitiveWork J G.mass G.stiffness v (deriv v) (forwardPrimitive s k v) k r) := by
  let U := forwardPrimitive s k v
  let M := G.mass; let A := G.stiffness
  have hU : Continuous U := continuous_iff_continuousAt.mpr <|
    fun r => (primitive_hasDerivAt s k v hv.continuous r).continuousAt
  have he : Continuous (fun r : ℝ => Real.exp (k*r)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hf : Continuous (fun r : ℝ => Real.exp (-(k*r))) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id).neg
  have hvJ : Continuous (fun r => J (v r)) := J.continuous.comp hv.continuous
  have hdvJ : Continuous (fun r => J (deriv v r)) :=
    J.continuous.comp (contDiff_one_iff_deriv.mp hv).2
  have cm := G.mass_c1.continuous; have ca := G.stiffness_c1.continuous
  have cdm := (contDiff_one_iff_deriv.mp G.mass_c1).2
  have cda := (contDiff_one_iff_deriv.mp G.stiffness_c1).2
  have m0 := continuousPairEval cm hvJ hvJ
  have a0 := continuousPairEval ca hU hU
  have iw : IntervalIntegrable (primitiveWork J M A v (deriv v) U k) volume s t :=
    (he.neg.mul (continuousPairEval cm hvJ hdvJ) |>.add
      (continuousPairEval ca hU hv.continuous)).intervalIntegrable s t
  have ig : IntervalIntegrable (primitiveGain J M A (deriv M) (deriv A) v U k) volume s t :=
    ((he.mul ((continuous_const.mul m0).add (continuousPairEval cdm hvJ hvJ))).add
      (hf.mul ((continuous_const.mul a0).sub (continuousPairEval cda hU hU)))).intervalIntegrable s t
  have ic : IntervalIntegrable (frontDiagonal J M A v U k) volume s t :=
    ((he.mul m0).add (hf.mul a0)).intervalIntegrable s t
  have i := primitive_variational_identity J M A (deriv M) (deriv A) v (deriv v) k s t
    hv.continuous hvt (fun r _ => ((contDiff_one_iff_deriv.mp G.mass_c1).1 r).hasDerivAt)
    (fun r _ => ((contDiff_one_iff_deriv.mp G.stiffness_c1).1 r).hasDerivAt)
    (fun r hr => G.mass_symmetric r (uIcc_of_le hst ▸ hr))
    (fun r hr => G.stiffness_symmetric r (uIcc_of_le hst ▸ hr))
    (fun r _ => ((contDiff_one_iff_deriv.mp hv).1 r).hasDerivAt) iw ig
  have gain := intervalIntegral.integral_mono_on hst (ic.const_mul (k-K)) ig
    (fun r hr => primitive_gain_lower G (growth r hr).1 (growth r hr).2 k v U)
  rw [intervalIntegral.integral_const_mul] at gain
  change _ ≤ 2 * (∫ r in s..t, primitiveWork J M A v (deriv v) U k r)
  rw [i]
  exact add_le_add_right gain _

end
end TruthMines.Core.Analysis.HyperbolicPDE.Variational
