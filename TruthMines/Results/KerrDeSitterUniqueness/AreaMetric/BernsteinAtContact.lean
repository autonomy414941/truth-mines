module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.BernsteinDifferential
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.BernsteinCoercivity
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.WeightedMaximum
import Mathlib.Tactic

/-! # Bernstein's interior maximum contradiction on a smooth upper distance support.
The coefficient estimates are applied after the exact product rule. -/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Bochner

theorem bernstein_pair_lower {R μ:ℝ}{F:Fields}{p:OrbitPlane}{f g:OrbitPlane→ℝ}
    {a b:ℝ}(a0:0≤a)(b0:0≤b)
    (A:scaledNorm R μ F f p≤a^2)(B:scaledNorm R μ F g p≤b^2):
    -(a*b)≤scaledPair R μ F f g p:=
  lower_of_sq_le (mul_nonneg a0 b0) (by
    calc _≤scaledNorm R μ F f p*scaledNorm R μ F g p:=scaledPair_sq_le _ _ _ _ _ _
         _≤a^2*b^2:=mul_le_mul A B (scaledNorm_nonneg _ _ _ _ _) (sq_nonneg _)
         _=_:=by ring)

def bernsteinTest (x y z eta:OrbitPlane→ℝ)(q:OrbitPlane):ℝ:=
  (z q)^2*(3/2+x q)*y q+69*(eta q)^2

theorem bernstein_positive_lap {R μ:ℝ}{F:Fields}{p:OrbitPlane}{x y z eta:OrbitPlane→ℝ}
    (dρ:DifferentiableAt ℝ (orbitRadius F) p)(nρ:orbitRadius F p≠0)
    (xs:ContDiffAt ℝ 2 x p)(ys:ContDiffAt ℝ 2 y p)(zs:ContDiffAt ℝ 2 z p)(es:ContDiffAt ℝ 2 eta p)
    {r u H n:ℝ}(r0:0≤r)(r1:r≤1)(u0:0≤u)(H0:0≤H)(n0:0≤n)
    (xe:x p=u^2)(xle:x p≤1/20)(y0:0<y p)(yle:y p≤1/5)(ze:z p=1-r^2)
    (lx:H^2-u*y p*n≤scaledLap R μ F x p/2)
    (ly:y p*n^2-4*H*y p≤scaledLap R μ F y p/2)
    (nx:scaledNorm R μ F x p≤(2*u*H)^2)
    (ny:scaledNorm R μ F y p≤(2*y p*n)^2)
    (lz:-6≤scaledLap R μ F z p)(nz:scaledNorm R μ F z p≤(2*r)^2)
    (le:y p/2≤scaledLap R μ F (fun q=>(eta q)^2) p/2):
    0<scaledLap R μ F (bernsteinTest x y z eta) p/2:=by
  let m:=fun q=>3/2+x q
  have ms:ContDiffAt ℝ 2 m p:=contDiffAt_const.add xs
  have z0:0≤z p:=by rw [ze];nlinarith only [mul_nonneg r0 (sub_nonneg.mpr r1),r1]
  have m0:0≤m p:=by dsimp [m];rw [xe];positivity
  have mEq:m p=3/2+u^2:=by dsimp [m];rw [xe]
  have Cxy:=bernstein_pair_lower (R:=R) (μ:=μ) (F:=F) (f:=x) (g:=y)
    (by positivity:0≤2*u*H) (by positivity:0≤2*y p*n) nx ny
  have Czx:=bernstein_pair_lower (R:=R) (μ:=μ) (F:=F) (f:=z) (g:=x)
    (by positivity:0≤2*r) (by positivity:0≤2*u*H) nz nx
  have Czy:=bernstein_pair_lower (R:=R) (μ:=μ) (F:=F) (f:=z) (g:=y)
    (by positivity:0≤2*r) (by positivity:0≤2*y p*n) nz ny
  have Lm:scaledLap R μ F m p=scaledLap R μ F x p:=by
    have E:=scaledLap_affine (R:=R) (μ:=μ) (F:=F) dρ nρ xs 1 (3/2)
    simpa [m,add_comm] using E
  have mPair(f:OrbitPlane→ℝ):scaledPair R μ F m f p=scaledPair R μ F x f p:=by
    have E:=scaledPair_affine (R:=R) (μ:=μ) (F:=F) (g:=f) (xs.differentiableAt (by norm_num)) 1 (3/2)
    simpa [m,add_comm] using E
  have z2s:ContDiffAt ℝ 2 (fun q=>z q*z q) p:=zs.mul zs
  have mys:ContDiffAt ℝ 2 (fun q=>m q*y q) p:=ms.mul ys
  have es2:ContDiffAt ℝ 2 (fun q=>(eta q)^2) p:=es.pow 2
  have z2Lap:=scaledLap_mul (R:=R) (μ:=μ) (F:=F) dρ nρ zs zs
  rw [scaledPair_self] at z2Lap
  have myLap:=scaledLap_mul (R:=R) (μ:=μ) (F:=F) dρ nρ ms ys
  rw [Lm,mPair] at myLap
  have prodPair:scaledPair R μ F (fun q=>z q*z q) (fun q=>m q*y q) p=
      2*z p*(m p*scaledPair R μ F z y p+y p*scaledPair R μ F z x p):=by
    rw [scaledPair_mul (zs.differentiableAt (by norm_num)) (zs.differentiableAt (by norm_num)),
      scaledPair_comm R μ F z _,scaledPair_mul (ms.differentiableAt (by norm_num)) (ys.differentiableAt (by norm_num)),
      mPair,scaledPair_comm R μ F x z,scaledPair_comm R μ F y z]
    ring
  have E:scaledLap R μ F (bernsteinTest x y z eta) p/2=
      (z p)^2*m p*(scaledLap R μ F y p/2)+(z p)^2*y p*(scaledLap R μ F x p/2)+
      (z p)^2*scaledPair R μ F x y p+
      m p*y p*(z p*scaledLap R μ F z p+scaledNorm R μ F z p)+
      2*z p*(m p*scaledPair R μ F z y p+y p*scaledPair R μ F z x p)+
      69*(scaledLap R μ F (fun q=>(eta q)^2) p/2):=by
    have X:=scaledLap_mul (R:=R) (μ:=μ) (F:=F) dρ nρ z2s mys
    rw [z2Lap,myLap,prodPair] at X
    have L:scaledLap R μ F (bernsteinTest x y z eta) p=
        scaledLap R μ F (fun q=>(z q*z q)*(m q*y q)) p+
          69*scaledLap R μ F (fun q=>(eta q)^2) p:=by
      have A:=drift_linear μ 69 (orbitRadius F) es2 (z2s.mul mys)
      unfold scaledLap
      rw [lap_eq_drift dρ nρ,lap_eq_drift dρ nρ,lap_eq_drift dρ nρ]
      rw [show bernsteinTest x y z eta=(fun q=>69*(eta q)^2+(z q*z q)*(m q*y q)) by funext q;unfold bernsteinTest m;ring,A]
      ring
    rw [L,X];ring
  have Cz:=scaledNorm_nonneg R μ F z p
  have h1:=mul_le_mul_of_nonneg_left ly (show 0≤(z p)^2*m p by positivity)
  have h2:=mul_le_mul_of_nonneg_left lx (show 0≤(z p)^2*y p by positivity)
  have h3:=mul_le_mul_of_nonneg_left Cxy (sq_nonneg (z p))
  have h4:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left lz z0) (mul_nonneg m0 y0.le)
  have h5:=mul_le_mul_of_nonneg_left Cz (mul_nonneg m0 y0.le)
  have h6:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left Czy m0) (show 0≤2*z p by positivity)
  have h7:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left Czx y0.le) (show 0≤2*z p by positivity)
  have h8:=mul_le_mul_of_nonneg_left le (by norm_num:(0:ℝ)≤69)
  have T:=bernstein_coercivity (h:=z p*H) (n:=z p*n) r0 r1 u0 (xe ▸ xle) y0.le yle
    (mul_nonneg z0 H0) (mul_nonneg z0 n0)
  dsimp only at T
  rw [←ze,←mEq] at T
  have pos:=mul_pos y0 T
  rw [E]
  have slack:0≤(z p)^2*u*(y p)^2*n:=by positivity
  nlinarith only [pos,h1,h2,h3,h4,h5,h6,h7,h8,slack]

theorem bernstein_interior_no_max {R μ:ℝ}{F:Fields}{p:OrbitPlane}{x y z eta:OrbitPlane→ℝ}
    (dρ:DifferentiableAt ℝ (orbitRadius F) p)(nρ:orbitRadius F p≠0)
    (xs:ContDiffAt ℝ 2 x p)(ys:ContDiffAt ℝ 2 y p)(zs:ContDiffAt ℝ 2 z p)(es:ContDiffAt ℝ 2 eta p)
    (positive:0<scaledLap R μ F (bernsteinTest x y z eta) p/2)
    (mx:IsLocalMax (bernsteinTest x y z eta) p):False:=by
  have reg:ContDiffAt ℝ 2 (bernsteinTest x y z eta) p:=
    (((zs.pow 2).mul (contDiffAt_const.add xs)).mul ys).add (contDiffAt_const.mul (es.pow 2))
  have E:=drift_nonpos_at_localMax μ (orbitRadius F) reg mx
  have H:scaledLap R μ F (bernsteinTest x y z eta) p≤0:=by
    unfold scaledLap;rw [lap_eq_drift dρ nρ]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) E)
  linarith only [positive,H]

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Bochner
