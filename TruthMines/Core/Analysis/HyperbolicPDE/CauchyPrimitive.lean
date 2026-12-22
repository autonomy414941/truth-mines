module

public import TruthMines.Core.Analysis.HyperbolicPDE.VariationalCauchy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential time primitives of the variational wave form

Unlike a given-solution energy identity, these multiplier identities use arbitrary test
paths. They are used to construct a solution by Hilbert duality and to prove it is unique.
The two forms act on different spaces and are connected only by the spatial embedding.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem moving_diag {A : ℝ → Form V} {D : Form V} {y : ℝ → V} {z : V} {r : ℝ}
    (hA : HasDerivAt A D r) (hy : HasDerivAt y z r)
    (hs : ∀ p q, A r p q = A r q p) :
    HasDerivAt (fun t => A t (y t) (y t)) (D (y r) (y r) + 2 * A r (y r) z) r := by
  convert (hA.clm_apply hy).clm_apply hy using 1
  simp only [add_apply]
  rw [hs z (y r)]
  ring

private theorem primitive_diagonal_derivative (J : V →L[ℝ] H) {m : ℝ → Form H} {a : ℝ → Form V}
    {m' : Form H} {a' : Form V} {v U : ℝ → V} {v' : V} {r k : ℝ}
    (hm : HasDerivAt m m' r) (ha : HasDerivAt a a' r)
    (hms : ∀ p q, m r p q = m r q p) (has : ∀ p q, a r p q = a r q p)
    (hv : HasDerivAt v v' r) (hu : HasDerivAt U (Real.exp (k*r) • v r) r) :
    HasDerivAt (fun t => Real.exp (-(k*t)) * a t (U t) (U t) -
      Real.exp (k*t) * m t (J (v t)) (J (v t)))
      (2 * (- Real.exp (k*r) * m r (J (v r)) (J v') + a r (U r) (v r)) -
        (Real.exp (k*r) * (k * m r (J (v r)) (J (v r)) + m' (J (v r)) (J (v r))) +
          Real.exp (-(k*r)) * (k * a r (U r) (U r) - a' (U r) (U r)))) r := by
  have hc : HasDerivAt (fun t : ℝ => k*t) k r := by simpa using (hasDerivAt_id r).const_mul k
  have hmD := moving_diag hm (J.hasFDerivAt.comp_hasDerivAt r hv) hms
  simp only [Function.comp_apply] at hmD
  have haD := moving_diag ha hu has
  convert (hc.neg.exp.mul haD).sub (hc.exp.mul hmD) using 1
  simp only [Pi.neg_apply, map_smul, smul_eq_mul, Real.exp_neg]
  field_simp [Real.exp_ne_zero]
  ring

/-- Physical time primitive, with zero initial value. -/
def forwardPrimitive [CompleteSpace V] (s k : ℝ) (v : ℝ → V) (r : ℝ) : V :=
  ∫ z in s..r, Real.exp (k*z) • v z

theorem primitive_hasDerivAt [CompleteSpace V] (s k : ℝ) (v : ℝ → V) (hv : Continuous v) (r : ℝ) :
    HasDerivAt (forwardPrimitive s k v) (Real.exp (k*r) • v r) r := by
  have hc : Continuous (fun z : ℝ => Real.exp (k*z) • v z) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul hv
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- The true weak wave pairing on the forward primitive and a terminal-zero test path. -/
def primitiveWork (J : V →L[ℝ] H) (m : ℝ → Form H) (a : ℝ → Form V)
    (v v' U : ℝ → V) (k r : ℝ) : ℝ :=
  -Real.exp (k*r) * m r (J (v r)) (J (v' r)) + a r (U r) (v r)

def primitiveGain (J : V →L[ℝ] H) (m : ℝ → Form H) (a : ℝ → Form V)
    (m' : ℝ → Form H) (a' : ℝ → Form V) (v U : ℝ → V) (k r : ℝ) : ℝ :=
  Real.exp (k*r) * (k * m r (J (v r)) (J (v r)) + m' r (J (v r)) (J (v r))) +
    Real.exp (-(k*r)) * (k * a r (U r) (U r) - a' r (U r) (U r))

/-- Integrated Lions time-primitive identity before taking the coercive lower bound.
It requires no solution of the Cauchy problem. -/
theorem primitive_variational_identity [CompleteSpace V] (J : V →L[ℝ] H)
    (m : ℝ → Form H) (a : ℝ → Form V) (m' : ℝ → Form H) (a' : ℝ → Form V)
    (v v' : ℝ → V) (k s t : ℝ) (hvC : Continuous v) (hvt : v t = 0)
    (hm : ∀ r ∈ uIcc s t, HasDerivAt m (m' r) r)
    (ha : ∀ r ∈ uIcc s t, HasDerivAt a (a' r) r)
    (hms : ∀ r ∈ uIcc s t, ∀ p q, m r p q = m r q p)
    (has : ∀ r ∈ uIcc s t, ∀ p q, a r p q = a r q p)
    (hv : ∀ r ∈ uIcc s t, HasDerivAt v (v' r) r)
    (iw : IntervalIntegrable (primitiveWork J m a v v' (forwardPrimitive s k v) k) volume s t)
    (ig : IntervalIntegrable (primitiveGain J m a m' a' v (forwardPrimitive s k v) k) volume s t) :
    2 * (∫ r in s..t, primitiveWork J m a v v' (forwardPrimitive s k v) k r) =
      Real.exp (k*s) * m s (J (v s)) (J (v s)) +
      Real.exp (-(k*t)) * a t (forwardPrimitive s k v t) (forwardPrimitive s k v t) +
      ∫ r in s..t, primitiveGain J m a m' a' v (forwardPrimitive s k v) k r := by
  let U := forwardPrimitive s k v
  let W := primitiveWork J m a v v' U k
  let G := primitiveGain J m a m' a' v U k
  let Z := fun q => Real.exp (-(k*q)) * a q (U q) (U q) - Real.exp (k*q) * m q (J (v q)) (J (v q))
  have hd (r : ℝ) (h : r ∈ uIcc s t) : HasDerivAt Z (2 * W r - G r) r :=
    primitive_diagonal_derivative J (hm r h) (ha r h) (hms r h) (has r h)
      (hv r h) (primitive_hasDerivAt s k v hvC r)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((iw.const_mul _).sub ig)
  have hU : U s = 0 := by simp [U, forwardPrimitive]
  change (∫ r in s..t, 2 * W r - G r) = Z t - Z s at h
  rw [intervalIntegral.integral_sub (iw.const_mul _) ig, intervalIntegral.integral_const_mul] at h
  simp [Z, hvt, hU] at h
  change 2 * (∫ r in s..t, W r) = _ + _ + ∫ r in s..t, G r
  linarith only [h]

/-- The growth bounds give the factor `k - K` in front of both diagonal energies.
For `k > K` this factor is positive, but the stiffness may vanish on nonzero vectors.
Controlling that spatial kernel uses the integrated estimate, not pointwise strict positivity. -/
theorem primitive_gain_lower {J : V →L[ℝ] H} {s t : ℝ} (G : PrincipalForms J s t)
    {K r : ℝ} (hm : ∀ h, |deriv G.mass r h h| ≤ K * G.mass r h h)
    (ha : ∀ p, |deriv G.stiffness r p p| ≤ K * G.stiffness r p p)
    (k : ℝ) (v U : ℝ → V) :
    (k-K) * (Real.exp (k*r) * G.mass r (J (v r)) (J (v r)) +
      Real.exp (-(k*r)) * G.stiffness r (U r) (U r)) ≤
    primitiveGain J G.mass G.stiffness (deriv G.mass) (deriv G.stiffness) v U k r := by
  have hm₁ := (abs_le.mp (hm (J (v r)))).1
  have ha₁ := (abs_le.mp (ha (U r))).2
  have hm₂ := mul_nonneg (Real.exp_pos (k*r)).le (sub_nonneg.mpr hm₁)
  have ha₂ := mul_nonneg (Real.exp_pos (-(k*r))).le (sub_nonneg.mpr ha₁)
  unfold primitiveGain
  linarith only [hm₂, ha₂]

end TruthMines.Core.Analysis.HyperbolicPDE.Variational
