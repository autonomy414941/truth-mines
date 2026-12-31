module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.IndexVariation
import Mathlib.Tactic

/-! # The actual two endpoint variations and their area-energy trace

Parallel transport of the oriented frame along a unit-speed area geodesic
supplies both endpoint direction tests. The conformal gradient terms
in their second variations cancel exactly, leaving the Gaussian curvature
and the squared derivative of the scalar test function. -/
@[expose] public noncomputable section
open scoped Matrix
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

def rotateTangent (μ : ℝ) (v : OrbitPlane) : OrbitPlane := (-v.2/μ,μ*v.1)

theorem normal_frame {μ : ℝ} (hm : μ≠0) {F : Fields} {q T : OrbitPlane}
    (unit : areaMetric μ F q T T=1) :
    areaMetric μ F q (rotateTangent μ T) (rotateTangent μ T)=1 ∧
    areaMetric μ F q T (rotateTangent μ T)=0 := by
  unfold areaMetric at unit ⊢
  constructor
  · simp [rotateTangent];field_simp [hm];linear_combination unit
  · simp [rotateTangent];field_simp [hm];simp

theorem directional_components (v : OrbitPlane) (f : OrbitPlane→ℝ) (q : OrbitPlane) :
    directional v f q=v.1*orbitD 0 f q+v.2*orbitD 1 f q := by
  have hv:v=v.1•planarBasis 0+v.2•planarBasis 1 := by ext <;> simp [planarBasis]
  unfold directional
  conv_lhs => rw [hv]
  rw [map_add,map_smul,map_smul]
  rfl

private theorem direction2_components (v : OrbitPlane) {f : OrbitPlane→ℝ} {q : OrbitPlane}
    (reg : ContDiffAt ℝ 2 f q) :
    directional v (directional v f) q =
      v.1^2*orbitD 0 (orbitD 0 f) q+
      v.1*v.2*(orbitD 0 (orbitD 1 f) q+orbitD 1 (orbitD 0 f) q)+
      v.2^2*orbitD 1 (orbitD 1 f) q := by
  have d (j:OrbitSlot):DifferentiableAt ℝ (orbitD j f) q :=
    (directional_contDiffAt (n:=1) (planarBasis j) reg).differentiableAt (by norm_num)
  rw [show directional v f=(fun y=>v.1*orbitD 0 f y+v.2*orbitD 1 f y) by
    funext y;exact directional_components v f y]
  have h (i:OrbitSlot) : orbitD i (fun y=>v.1*orbitD 0 f y+v.2*orbitD 1 f y) q=
      v.1*orbitD i (orbitD 0 f) q+v.2*orbitD i (orbitD 1 f) q :=
    by
      rw [orbitD_linear v.1 (d 0) ((d 1).const_mul v.2) i]
      change _+directional (planarBasis i) (fun y=>v.2*orbitD 1 f y) q=_
      rw [directional_mul_real _ (differentiableAt_const v.2) (d 1),directional_const]
      change _+(0*orbitD 1 f q+v.2*orbitD i (orbitD 1 f) q)=_
      ring
  rw [directional_components,h,h];ring

theorem direction2_metric_trace {μ : ℝ} (hm : μ≠0) {F : Fields} {q T : OrbitPlane}
    {f:OrbitPlane→ℝ}(unit : areaMetric μ F q T T=1) (reg : ContDiffAt ℝ 2 f q) :
    directional T (directional T f) q+
      directional (rotateTangent μ T) (directional (rotateTangent μ T) f) q=areaLap μ F f q := by
  unfold areaLap conformalLaplacian areaMetric at *
  have e:(μ^2*T.1^2+T.2^2)*areaScale F q=1 := by linear_combination unit
  rw [direction2_components T reg,direction2_components (rotateTangent μ T) reg]
  simp only [rotateTangent]
  change _=(μ⁻¹^2*orbitD 0 (orbitD 0 f) q+orbitD 1 (orbitD 1 f) q)/areaScale F q
  have harea:areaScale F q≠0 := (Real.exp_pos _).ne'
  field_simp [hm,harea]
  linear_combination (orbitD 0 (orbitD 0 f) q+μ^2*orbitD 1 (orbitD 1 f) q)*e

theorem direction_metric_dot {μ : ℝ}(hm:μ≠0){F:Fields}{q T:OrbitPlane}
    (unit:areaMetric μ F q T T=1)(f g:OrbitPlane→ℝ):
    directional T f q*directional T g q+
      directional (rotateTangent μ T) f q*directional (rotateTangent μ T) g q=
      conformalDot μ f g q/areaScale F q:=by
  unfold areaMetric at unit
  have e:(μ^2*T.1^2+T.2^2)*areaScale F q=1:=by linear_combination unit
  rw [directional_components T f,directional_components T g,
    directional_components (rotateTangent μ T) f,directional_components (rotateTangent μ T) g]
  simp only [rotateTangent]
  unfold conformalDot dxConformal dyConformal
  change _=(μ⁻¹^2*(orbitD 0 f q*orbitD 0 g q)+orbitD 1 f q*orbitD 1 g q)/areaScale F q
  have harea:areaScale F q≠0 := (Real.exp_pos _).ne'
  field_simp [hm,harea]
  linear_combination (orbitD 0 f q*orbitD 0 g q+μ^2*orbitD 1 f q*orbitD 1 g q)*e

private theorem direction2_trace {μ : ℝ} (hm : μ≠0) {F : Fields} {q T : OrbitPlane}
    (unit : areaMetric μ F q T T=1) (reg : ContDiffAt ℝ 2 F.k q) :
    directional T (directional T F.k) q+
      directional (rotateTangent μ T) (directional (rotateTangent μ T) F.k) q=
        -gaussianCurvature μ F q := by
  rw [direction2_metric_trace hm unit reg,gaussianCurvature,neg_neg]

/-- The ordinary coordinate derivative of the unit tangent of the actual
geodesic, expressed in its positively oriented orthonormal frame. -/
theorem geoAcceleration_frame {μ : ℝ} (hm : μ≠0) {F : Fields} {q T : OrbitPlane}
    (reg : DifferentiableAt ℝ F.k q) :
    (geoAcceleration μ F q T.1 T.2 0,geoAcceleration μ F q T.1 T.2 1) =
      -(directional T F.k q)•T+(directional (rotateTangent μ T) F.k q)•(rotateTangent μ T) := by
  rw [directional_components,directional_components]
  unfold geoAcceleration eval2
  simp only [Fin.sum_univ_two,coords,Matrix.cons_val_zero,Matrix.cons_val_one,
    horizontal_conformal_symbol hm reg,conformalSymbols,rotateTangent]
  ext <;> simp <;> field_simp [hm]
  all_goals ring

/-- Pointwise trace of the pair of actual area-energy endpoint variations.
For l=t/r this gives the standard index kernel after integration, including
the exact first derivative needed for the radial drift. -/
theorem endpoint_variation_trace {μ : ℝ} (hm : μ≠0) {F : Fields} {q T : OrbitPlane}
    (unit : areaMetric μ F q T T=1) (reg : ContDiffAt ℝ 2 F.k q) (l v : ℝ) :
    let N:=rotateTangent μ T
    let A:=directional T F.k q
    let B:=directional N F.k q
    let W1:=(v-l*A)•T+(l*B)•N
    let W2:=(-l*B)•T+(v-l*A)•N
    let E1:=affineAreaEnergy μ F q T (l•T) W1
    let E2:=affineAreaEnergy μ F q T (l•N) W2
    deriv E1 0=2*v ∧ deriv E2 0=0 ∧
      deriv (deriv E1) 0+deriv (deriv E2) 0=
        4*v^2-2*l^2*gaussianCurvature μ F q := by
  dsimp only
  let N:=rotateTangent μ T
  let A:=directional T F.k q;let B:=directional N F.k q
  let W1:=(v-l*A)•T+(l*B)•N
  let W2:=(-l*B)•T+(v-l*A)•N
  change deriv (affineAreaEnergy μ F q T (l•T) W1) 0=2*v ∧
    deriv (affineAreaEnergy μ F q T (l•N) W2) 0=0 ∧
    deriv (deriv (affineAreaEnergy μ F q T (l•T) W1)) 0+
      deriv (deriv (affineAreaEnergy μ F q T (l•N) W2)) 0=_
  have fr:=normal_frame hm unit
  have L (a b c d : ℝ) :
      areaMetric μ F q (a•T+b•N) (c•T+d•N)=a*c+b*d := by
    have u:=unit;have w:=fr.1;have k:=fr.2
    change areaMetric μ F q N N=1 at w
    change areaMetric μ F q T N=0 at k
    unfold areaMetric at u w k ⊢
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linear_combination a*c*u+b*d*w+(a*d+b*c)*k
  have P : areaMetric μ F q T W1=v-l*A := by
    convert L 1 0 (v-l*A) (l*B) using 1 <;> simp [W1]
  have Q : areaMetric μ F q T W2= -l*B := by
    convert L 1 0 (-l*B) (v-l*A) using 1 <;> simp [W2]
  have M1:areaMetric μ F q W1 W1=(v-l*A)^2+(l*B)^2 := by
    simpa only [W1,pow_two] using L (v-l*A) (l*B) (v-l*A) (l*B)
  have M2:areaMetric μ F q W2 W2=(-l*B)^2+(v-l*A)^2 := by
    simpa only [W2,pow_two] using L (-l*B) (v-l*A) (-l*B) (v-l*A)
  have D (v:OrbitPlane) (f:OrbitPlane→ℝ) :
      directional (l•v) f q=l*directional v f q := by unfold directional;rw [map_smul];rfl
  have E (v:OrbitPlane) : directional (l•v) (directional (l•v) F.k) q=
      l^2*directional v (directional v F.k) q := by
    rw [direction2_components _ reg,direction2_components _ reg]
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul];ring
  have J1:=affineAreaEnergy_jet unit (V:=l•T) (W:=W1) reg
  have J2:=affineAreaEnergy_jet unit (V:=l•N) (W:=W2) reg
  rw [D,E,P,M1] at J1
  rw [D,E,Q,M2] at J2
  have Tr:=direction2_trace hm unit reg
  constructor
  · rw [J1.1]; dsimp [A];ring
  constructor
  · rw [J2.1];dsimp [B];ring
  · rw [J1.2,J2.2]
    change directional T (directional T F.k) q+directional N (directional N F.k) q= _ at Tr
    dsimp only [A,B]
    linear_combination 2*l^2*Tr

/-- The tangential endpoint variation is an exact reparametrization
to first order. Its second jet consists of the ordinary flat
longitudinal term plus the total derivative of the conformal
connection term. Subtracting it from the checked two-direction
trace yields the transverse index form. -/
theorem tangent_variation_second {μ : ℝ} (hm : μ≠0) {F : Fields} {q T : OrbitPlane}
    (unit:areaMetric μ F q T T=1) (reg:ContDiffAt ℝ 2 F.k q) (l v:ℝ):
    let N:=rotateTangent μ T
    let A:=directional T F.k q
    let B:=directional N F.k q
    let W:=(v-l*A)•T+(l*B)•N
    deriv (deriv (affineAreaEnergy μ F q T (l•T) W)) 0=
      2*v^2+4*l*v*A+2*l^2*(directional T (directional T F.k) q-A^2+B^2) := by
  dsimp only
  let N:=rotateTangent μ T
  let A:=directional T F.k q
  let B:=directional N F.k q
  let W:=(v-l*A)•T+(l*B)•N
  change deriv (deriv (affineAreaEnergy μ F q T (l•T) W)) 0=_
  have fr:=normal_frame hm unit
  have P:areaMetric μ F q T W=v-l*A:=by
    have U:=unit
    have K:=fr.2
    change areaMetric μ F q T N=0 at K
    unfold areaMetric at U K ⊢
    simp only [W,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linear_combination (v-l*A)*U+(l*B)*K
  have Q:areaMetric μ F q W W=(v-l*A)^2+(l*B)^2:=by
    have U:=unit
    have M:=fr.1
    have K:=fr.2
    change areaMetric μ F q N N=1 at M
    change areaMetric μ F q T N=0 at K
    unfold areaMetric at U M K ⊢
    simp only [W,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linear_combination (v-l*A)^2*U+(l*B)^2*M+2*(v-l*A)*(l*B)*K
  have D:directional (l•T) F.k q=l*A:=by unfold A directional;rw [map_smul];rfl
  have E:directional (l•T) (directional (l•T) F.k) q=
      l^2*directional T (directional T F.k) q:=by
    rw [direction2_components _ reg,direction2_components _ reg]
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul];ring
  rw [(affineAreaEnergy_jet unit (V:=l•T) (W:=W) reg).2,D,E,P,Q]
  ring

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
