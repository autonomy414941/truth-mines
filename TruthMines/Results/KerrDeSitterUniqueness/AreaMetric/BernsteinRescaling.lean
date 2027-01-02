module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.BernsteinTwistSquare
import Mathlib.Tactic

/-! # Rescaling and product rules for the warped area metric.
The factor is a constant change of length unit, not a new geometry. -/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Bochner

def scaledPair (R μ:ℝ)(F:Fields)(f g:OrbitPlane→ℝ)(p:OrbitPlane):ℝ:=R^2*pairing μ F f g p
def scaledLap (R μ:ℝ)(F:Fields)(f:OrbitPlane→ℝ)(p:OrbitPlane):ℝ:=R^2*lap μ F.k (logDensity F) f p
def scaledNorm (R μ:ℝ)(F:Fields)(f:OrbitPlane→ℝ)(p:OrbitPlane):ℝ:=R^2*gradSq μ F.k f p

theorem scaledNorm_nonneg (R μ:ℝ)(F:Fields)(f:OrbitPlane→ℝ)(p:OrbitPlane):0≤scaledNorm R μ F f p:=
  mul_nonneg (sq_nonneg _) (gradSq_nonneg _ _ _ _)

theorem scaledPair_comm (R μ:ℝ)(F:Fields)(f g:OrbitPlane→ℝ)(p:OrbitPlane):
    scaledPair R μ F f g p=scaledPair R μ F g f p:=by
  unfold scaledPair pairing;rw [dot_comm]

theorem scaledPair_self (R μ:ℝ)(F:Fields)(f:OrbitPlane→ℝ)(p:OrbitPlane):
    scaledPair R μ F f f p=scaledNorm R μ F f p:=rfl

theorem scaledPair_sq_le (R μ:ℝ)(F:Fields)(f g:OrbitPlane→ℝ)(p:OrbitPlane):
    (scaledPair R μ F f g p)^2≤scaledNorm R μ F f p*scaledNorm R μ F g p:=by
  have H:=mul_le_mul_of_nonneg_left (pairing_sq_le μ F f g p) (pow_nonneg (sq_nonneg R) 2)
  unfold scaledPair scaledNorm
  nlinarith only [H]

theorem scaledPair_affine {R μ:ℝ}{F:Fields}{f g:OrbitPlane→ℝ}{p:OrbitPlane}
    (hf:DifferentiableAt ℝ f p)(a b:ℝ):
    scaledPair R μ F (fun q=>a*f q+b) g p=a*scaledPair R μ F f g p:=by
  have H:HasDerivAt (fun t:ℝ=>a*t+b) a (f p):=by
    simpa using (((hasDerivAt_id (f p)).const_mul a).add_const b)
  unfold scaledPair pairing
  rw [dot_comm μ _ g,dot_chain_right μ g hf H,dot_comm μ g f];ring

theorem scaledPair_mul {R μ:ℝ}{F:Fields}{f g h:OrbitPlane→ℝ}{p:OrbitPlane}
    (hf:DifferentiableAt ℝ f p)(hg:DifferentiableAt ℝ g p):
    scaledPair R μ F (fun q=>f q*g q) h p=
      g p*scaledPair R μ F f h p+f p*scaledPair R μ F g h p:=by
  unfold scaledPair pairing
  rw [dot_mul_left μ hf hg];ring

theorem scaledLap_affine {R μ:ℝ}{F:Fields}{f:OrbitPlane→ℝ}{p:OrbitPlane}
    (dρ:DifferentiableAt ℝ (orbitRadius F) p)(nρ:orbitRadius F p≠0)(hf:ContDiffAt ℝ 2 f p)(a b:ℝ):
    scaledLap R μ F (fun q=>a*f q+b) p=a*scaledLap R μ F f p:=by
  have H(t:ℝ):HasDerivAt (fun s:ℝ=>a*s+b) a t:=by simpa using (((hasDerivAt_id t).const_mul a).add_const b)
  unfold scaledLap
  rw [lap_eq_drift dρ nρ,lap_eq_drift dρ nρ,
    drift_chain μ (orbitRadius F) hf (Eventually.of_forall H) (hasDerivAt_const (f p) a)]
  ring

theorem scaledLap_mul {R μ:ℝ}{F:Fields}{f g:OrbitPlane→ℝ}{p:OrbitPlane}
    (dρ:DifferentiableAt ℝ (orbitRadius F) p)(nρ:orbitRadius F p≠0)
    (hf:ContDiffAt ℝ 2 f p)(hg:ContDiffAt ℝ 2 g p):
    scaledLap R μ F (fun q=>f q*g q) p=
      g p*scaledLap R μ F f p+f p*scaledLap R μ F g p+2*scaledPair R μ F f g p:=by
  unfold scaledLap scaledPair
  rw [lap_mul_native dρ nρ hf hg];ring

theorem scaledNorm_affine {R μ:ℝ}{F:Fields}{f:OrbitPlane→ℝ}{p:OrbitPlane}
    (hf:DifferentiableAt ℝ f p)(a b:ℝ):
    scaledNorm R μ F (fun q=>a*f q+b) p=a^2*scaledNorm R μ F f p:=by
  rw [←scaledPair_self,scaledPair_affine hf,scaledPair_comm R μ F f _,scaledPair_affine hf,scaledPair_self];ring

theorem lower_of_sq_le {a b:ℝ}(b0:0≤b)(H:a^2≤b^2):-b≤a:=by
  by_contra! h
  have p:=mul_pos (sub_pos.mpr h) (show 0<b-a by linarith only [b0,h])
  nlinarith only [p,H]

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Bochner
