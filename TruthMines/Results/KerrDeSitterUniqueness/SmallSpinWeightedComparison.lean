/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.SmallSpinHorizonFlux
public import TruthMines.Results.KerrDeSitterUniqueness.SmallSpinHyperbolicRegularity
import Mathlib.Tactic

/-! The weighted Routhian comparison against arbitrary actual
hyperbolic comparison fields. The weight is the *source* area function
rho, so its flux records the actual horizon data. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Real Filter
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.UltracoldComparison.Hyperbolic
namespace TruthMines.Results.KerrDeSitterUniqueness.SmallSpinComparison

variable (S:Space) (T:GlobalTwist S)
variable (K Z B : OrbitPlane → ℝ)

def displacementU (p:OrbitPlane) := ξa (Z p) (B p)
def displacementJ (p:OrbitPlane) := ξb (Z p) (B p)

def compU (i:OrbitSlot)(p:OrbitPlane) := uRate S i p + orbD i Z p / Z p
def compJ (i:OrbitSlot)(p:OrbitPlane) :=
  (jRate S T i p + orbD i B p + uRate S i p * B p)/Z p

def flux (i:OrbitSlot)(p:OrbitPlane) : ℝ :=
  rho S p * orbD i K p - K p * orbD i (rho S) p +
    (1/2)*(weightedU S i p * displacementU Z B p + weightedJ S i p * displacementJ Z B p)

private theorem dAt {F:OrbitPlane→ℝ}{p:OrbitPlane}(h:ContDiffAt ℝ ∞ F p) :
    DifferentiableAt ℝ F p := h.differentiableAt (by simp)

private theorem dDAt {F:OrbitPlane→ℝ}{p:OrbitPlane}(h:ContDiffAt ℝ ∞ F p)(i:OrbitSlot) :
    ContDiffAt ℝ ∞ (orbD i F) p :=
  ((h.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const)

private theorem Dadd {F G:OrbitPlane→ℝ}{p:OrbitPlane}
    (f:DifferentiableAt ℝ F p)(g:DifferentiableAt ℝ G p)(i:OrbitSlot) :
    orbD i (fun q=>F q+G q) p=orbD i F p+orbD i G p:=by
  change fderiv ℝ (F+G) p (planarBasis i)=_
  rw [(f.hasFDerivAt.add g.hasFDerivAt).fderiv]
  rfl
private theorem Dsub {F G:OrbitPlane→ℝ}{p:OrbitPlane}
    (f:DifferentiableAt ℝ F p)(g:DifferentiableAt ℝ G p)(i:OrbitSlot) :
    orbD i (fun q=>F q-G q) p=orbD i F p-orbD i G p:=by
  change fderiv ℝ (F-G) p (planarBasis i)=_
  rw [(f.hasFDerivAt.sub g.hasFDerivAt).fderiv]
  rfl
private theorem DmulC {F:OrbitPlane→ℝ}{p:OrbitPlane}
    (f:DifferentiableAt ℝ F p)(i:OrbitSlot)(c:ℝ) :
    orbD i (fun q=>c*F q) p=c*orbD i F p:=by
  rw [orbD_mul_at (differentiableAt_const c) f]
  simp [orbD]

theorem flux_smoothAt {p:OrbitPlane}
    (hK:ContDiffAt ℝ ∞ K p)(hZ:ContDiffAt ℝ ∞ Z p)(hB:ContDiffAt ℝ ∞ B p)
    (hz:0<Z p)(i:OrbitSlot) : ContDiffAt ℝ ∞ (flux S K Z B i) p := by
  obtain ⟨ha,hb⟩:=displacement_smoothAt hZ hB hz
  exact (((rho_smooth S).contDiffAt.mul (dDAt hK i)).sub
    (hK.mul (orbD_smooth (rho_smooth S) i).contDiffAt)).add
    (contDiffAt_const.mul (((weightedU_smooth S i).contDiffAt.mul ha).add
      ((weightedJ_smooth S i).contDiffAt.mul hb)))

theorem directional_support {p:OrbitPlane}
    (hZ:ContDiffAt ℝ ∞ Z p)(hB:ContDiffAt ℝ ∞ B p)(hz:0<Z p)(i:OrbitSlot) :
    (uRate S i p)^2+(jRate S T i p)^2+
      2*(uRate S i p*(orbD i (displacementU Z B) p+jRate S T i p*displacementJ Z B p)+
      jRate S T i p*(orbD i (displacementJ Z B) p-jRate S T i p*displacementU Z B p))
      ≤ (compU S Z i p)^2+(compJ S T Z B i p)^2 := by
  let c : ℝ→OrbitPlane := fun t=>p+t • planarBasis i
  have dc:HasDerivAt c (planarBasis i) 0:=by
    simpa [c] using (((hasDerivAt_id (0:ℝ)).smul_const (planarBasis i)).const_add p)
  have c0:c 0=p:=by simp [c]
  have dZ:HasDerivAt (Z ∘ c) (orbD i Z p) 0:=by
    convert (dAt hZ).hasFDerivAt.comp_hasDerivAt_of_eq 0 dc c0.symm using 1
  have dB:HasDerivAt (B ∘ c) (orbD i B p) 0:=by
    convert (dAt hB).hasFDerivAt.comp_hasDerivAt_of_eq 0 dc c0.symm using 1
  have z0:0<(Z ∘ c) 0:=by simpa [Function.comp_apply,c0] using hz
  obtain ⟨e,f,de,df,h⟩:=support dZ dB z0 (uRate S i p) (jRate S T i p)
  obtain ⟨ha,hb⟩:=displacement_smoothAt hZ hB hz
  have a:= (dAt ha).hasFDerivAt.comp_hasDerivAt_of_eq 0 dc c0.symm
  have b:= (dAt hb).hasFDerivAt.comp_hasDerivAt_of_eq 0 dc c0.symm
  have E: e=orbD i (displacementU Z B) p:=de.unique a
  have F: f=orbD i (displacementJ Z B) p:=df.unique b
  simpa only [Function.comp_apply,c0,E,F,compU,compJ,displacementU,displacementJ] using h

private theorem flux_rate {p:OrbitPlane}
    (hK:ContDiffAt ℝ ∞ K p)(hZ:ContDiffAt ℝ ∞ Z p)(hB:ContDiffAt ℝ ∞ B p)
    (hz:0<Z p)(i:OrbitSlot) :
    orbD i (flux S K Z B i) p =
      rho S p*orbD i (orbD i K) p-K p*orbD i (orbD i (rho S)) p+
        (1/2)*(orbD i (weightedU S i) p*displacementU Z B p+
          weightedU S i p*orbD i (displacementU Z B) p+
          orbD i (weightedJ S i) p*displacementJ Z B p+
          weightedJ S i p*orbD i (displacementJ Z B) p) := by
  obtain ⟨ha,hb⟩:=displacement_smoothAt hZ hB hz
  change ContDiffAt ℝ ∞ (displacementU Z B) p at ha
  change ContDiffAt ℝ ∞ (displacementJ Z B) p at hb
  have r:= (rho_smooth S).contDiffAt (x:=p)
  have dr:= (orbD_smooth (rho_smooth S) i).contDiffAt (x:=p)
  have wu:= (weightedU_smooth S i).contDiffAt (x:=p)
  have wj:= (weightedJ_smooth S i).contDiffAt (x:=p)
  have dk:=dDAt hK i
  unfold flux
  rw [Dadd (dAt ((r.mul dk).sub (hK.mul dr))) (dAt
      ((contDiffAt_const (c:=(1/2:ℝ))).mul ((wu.mul ha).add (wj.mul hb)))),
    Dsub (dAt (r.mul dk)) (dAt (hK.mul dr)),
    orbD_mul_at (dAt r) (dAt dk),
    orbD_mul_at (dAt hK) (dAt dr),
    DmulC (dAt ((wu.mul ha).add (wj.mul hb))),
    Dadd (dAt (wu.mul ha)) (dAt (wj.mul hb)),
    orbD_mul_at (dAt wu) (dAt ha),
    orbD_mul_at (dAt wj) (dAt hb)]
  ring

/-- The actual structural comparison inequality, in regular fields.
The premise is the scalar comparison's pointwise subsolution
inequality; it will be established by the explicit harmonic
Nariai comparison, not postulated of the physical spacetime. -/
theorem weighted_comparison_div {p:OrbitPlane} (hp:p∈Exterior)
    (hK:ContDiffAt ℝ ∞ K p)(hZ:ContDiffAt ℝ ∞ Z p)(hB:ContDiffAt ℝ ∞ B p)(hz:0<Z p)
    (hc : conformalLaplacian S.μ K p+
      (1/4)*(S.μ⁻¹^2*((compU S Z 0 p)^2+(compJ S T Z B 0 p)^2-
         (uRate S 0 p)^2-(jRate S T 0 p)^2)+
        (compU S Z 1 p)^2+(compJ S T Z B 1 p)^2-
         (uRate S 1 p)^2-(jRate S T 1 p)^2)+
        S.Λ*exp (2*S.a p)*(exp (2*K p)/Z p-1)≤0) :
    S.μ⁻¹^2*orbD 0 (flux S K Z B 0) p+orbD 1 (flux S K Z B 1) p≤0 := by
  let r:=rho S p
  let e:=S.Λ*exp (2*S.a p)
  let c:=S.μ⁻¹^2
  let a:=displacementU Z B p
  let b:=displacementJ Z B p
  let u:=uRate S 0 p
  let j:=jRate S T 0 p
  let v:=uRate S 1 p
  let l:=jRate S T 1 p
  let au:=orbD 0 (displacementU Z B) p
  let bu:=orbD 0 (displacementJ Z B) p
  let av:=orbD 1 (displacementU Z B) p
  let bv:=orbD 1 (displacementJ Z B) p
  have s0:=directional_support S T Z B hZ hB hz 0
  have s1:=directional_support S T Z B hZ hB hz 1
  have sc:=add_le_add (mul_le_mul_of_nonneg_left s0 (show 0≤c by positivity)) s1
  have expB : 2*K p-a ≤ exp (2*K p)/Z p-1 := by
    have h:=Real.add_one_le_exp (2*K p-log (Z p))
    rw [Real.exp_sub,Real.exp_log hz] at h
    have h2:=ξa_ge_log (v:=B p) hz
    change log (Z p)≤a at h2
    linarith
  have esc:=mul_le_mul_of_nonneg_left expB (show 0≤e by positivity [S.Λ_pos])
  have ra:=rho_pos S hp
  have hu:=weightedU_div S T hp
  have hj:=weightedJ_div S hp
  rw [weightedJ_eq S T hp 0,weightedJ_eq S T hp 1] at hj
  have haR: conformalLaplacian S.μ (rho S) p=-2*e*r:=by
    have E:=(UltracoldComparison.actual_routhian S T p hp).2
    change conformalLaplacian S.μ (rho S) p=_ at E
    rw [E]
    unfold e r rho
    ring
  change S.μ⁻¹^2*orbD 0 (orbD 0 (rho S)) p+orbD 1 (orbD 1 (rho S)) p=_ at haR
  rw [flux_rate S K Z B hK hZ hB hz 0,flux_rate S K Z B hK hZ hB hz 1]
  rw [weightedU_eq S hp 0,weightedU_eq S hp 1,
    weightedJ_eq S T hp 0,weightedJ_eq S T hp 1]
  change c * (r * orbD 0 (orbD 0 K) p - K p*orbD 0 (orbD 0 (rho S)) p+
          (1/2)*(orbD 0 (weightedU S 0) p*a+r*u*au+
            orbD 0 (weightedJ S 0) p*b+r*j*bu))+
      (r * orbD 1 (orbD 1 K) p-K p*orbD 1 (orbD 1 (rho S)) p+
          (1/2)*(orbD 1 (weightedU S 1) p*a+r*v*av+
           orbD 1 (weightedJ S 1) p*b+r*l*bv))≤0
  have E :
      c * (r * orbD 0 (orbD 0 K) p - K p*orbD 0 (orbD 0 (rho S)) p+
          (1/2)*(orbD 0 (weightedU S 0) p*a+r*u*au+orbD 0 (weightedJ S 0) p*b+r*j*bu))+
      (r * orbD 1 (orbD 1 K) p-K p*orbD 1 (orbD 1 (rho S)) p+
          (1/2)*(orbD 1 (weightedU S 1) p*a+r*v*av+orbD 1 (weightedJ S 1) p*b+r*l*bv)) =
      r*(conformalLaplacian S.μ K p+e*(2*K p-a)+
        (1/2)*(c*(u*(au+j*b)+j*(bu-j*a))+v*(av+l*b)+l*(bv-l*a))) := by
    have hu' : c*orbD 0 (weightedU S 0) p+orbD 1 (weightedU S 1) p=
      -r*(c*j^2+l^2+2*e):=by
      convert hu using 1
      unfold c r j l e
      ring
    change c*orbD 0 (weightedJ S 0) p+orbD 1 (weightedJ S 1) p =
      c*u*(r*j)+v*(r*l) at hj
    change c*orbD 0 (orbD 0 (rho S)) p+orbD 1 (orbD 1 (rho S)) p=-2*e*r at haR
    change _=r*(c*orbD 0 (orbD 0 K) p+orbD 1 (orbD 1 K) p+e*(2*K p-a)+_)
    linear_combination (norm:=ring) -(K p)*haR+(1/2)*a*hu'+(1/2)*b*hj
  rw [E]
  apply mul_nonpos_of_nonneg_of_nonpos ra.le
  change c*(u^2+j^2+2*(u*(au+j*b)+j*(bu-j*a)))+(v^2+l^2+2*(v*(av+l*b)+l*(bv-l*a)))≤
    c*((compU S Z 0 p)^2+(compJ S T Z B 0 p)^2)+
      ((compU S Z 1 p)^2+(compJ S T Z B 1 p)^2) at sc
  change conformalLaplacian S.μ K p+
    (1/4)*(c*((compU S Z 0 p)^2+(compJ S T Z B 0 p)^2-u^2-j^2)+
      (compU S Z 1 p)^2+(compJ S T Z B 1 p)^2-v^2-l^2)+
    e*(exp (2*K p)/Z p-1)≤0 at hc
  linarith

end TruthMines.Results.KerrDeSitterUniqueness.SmallSpinComparison
