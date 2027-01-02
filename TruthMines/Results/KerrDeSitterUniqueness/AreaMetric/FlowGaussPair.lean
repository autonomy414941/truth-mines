module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.CompactNormalFlow
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.ConformalGeodesicEquation
import Mathlib.Tactic

/-! # Gauss cross-pairing in a genuine smooth geodesic family

For a two-parameter family of actual affine optical geodesics, the
time derivative of its tangent--time metric pairing is half the
tangential derivative of its squared time velocity. This identity
includes the native conformal connection and the genuine mixed
partial equality; it provides orthogonal optical wave fronts. -/
@[expose] public noncomputable section
open Bundle Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)

def planeD (i:OrbitSlot) (f:Plane→Plane) (z:Plane):Plane:=
  (orbitD i (fun w=>(f w).1) z,orbitD i (fun w=>(f w).2) z)

def flatPair (μ:ℝ)(v w:Plane):ℝ:=μ^2*v.1*w.1+v.2*w.2

theorem planeD_eq_fderiv (i:OrbitSlot){f:Plane→Plane}{z:Plane}
    (hf:DifferentiableAt ℝ f z):
    planeD i f z=fderiv ℝ f z (planarBasis i) := by
  have a:=((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  have b:=((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  change fderiv ℝ (fun w=>(f w).1) z=_ at a
  change fderiv ℝ (fun w=>(f w).2) z=_ at b
  ext
  · change fderiv ℝ (fun w=>(f w).1) z (planarBasis i)=_
    rw [a];rfl
  · change fderiv ℝ (fun w=>(f w).2) z (planarBasis i)=_
    rw [b];rfl

theorem planeD_mixed {f:Plane→Plane}{z:Plane} (hf:ContDiffAt ℝ 2 f z):
    planeD 1 (planeD 0 f) z=planeD 0 (planeD 1 f) z := by
  ext
  · exact orbitD_comm_of_C2 hf.fst 1 0
  · exact orbitD_comm_of_C2 hf.snd 1 0

theorem planeD_regular {f:Plane→Plane}{z:Plane}(hf:ContDiffAt ℝ 2 f z)(i:OrbitSlot):
    ContDiffAt ℝ 1 (planeD i f) z :=
  (directional_contDiffAt (n:=1) (planarBasis i) hf.fst).prodMk
    (directional_contDiffAt (n:=1) (planarBasis i) hf.snd)

theorem direction_flat_pair (μ:ℝ) (i:OrbitSlot) {v w:Plane→Plane} {z:Plane}
    (dv:DifferentiableAt ℝ v z)(dw:DifferentiableAt ℝ w z) :
    orbitD i (fun q=>flatPair μ (v q) (w q)) z =
      flatPair μ (planeD i v z) (w z)+flatPair μ (v z) (planeD i w z) := by
  have D1:=directional_mul_real (planarBasis i) (dv.fst.const_mul (μ^2)) dw.fst
  have D2:=directional_mul_real (planarBasis i) dv.snd dw.snd
  have D3:=directional_add_real (planarBasis i) ((dv.fst.const_mul (μ^2)).mul dw.fst) (dv.snd.mul dw.snd)
  change directional (planarBasis i) (fun q=>μ^2*(v q).1*(w q).1+(v q).2*(w q).2) z=
    directional (planarBasis i) (fun q=>μ^2*(v q).1*(w q).1) z+
      directional (planarBasis i) (fun q=>(v q).2*(w q).2) z at D3
  unfold flatPair
  change directional (planarBasis i) (fun q=>μ^2*(v q).1*(w q).1+(v q).2*(w q).2) z=_
  rw [D3,D1,D2,directional_mul_real _ (differentiableAt_const _) dv.fst,directional_const]
  simp only [planeD,orbitD,directional]
  ring

theorem direction_flow_pair (μ:ℝ) (i:OrbitSlot) {φ v w:Plane→Plane} {b:Plane→ℝ}
    {z:Plane} (dφ:DifferentiableAt ℝ φ z) (db:DifferentiableAt ℝ b (φ z))
    (dv:DifferentiableAt ℝ v z) (dw:DifferentiableAt ℝ w z):
    orbitD i (fun q=>conformalAreaPair μ b (φ q) (v q) (w q)) z=
      Real.exp (2*b (φ z))*(2*directional (planeD i φ z) b (φ z)*flatPair μ (v z) (w z)+
        flatPair μ (planeD i v z) (w z)+flatPair μ (v z) (planeD i w z)) := by
  have bc:DifferentiableAt ℝ (fun q=>b (φ q)) z:=db.comp z dφ
  have e:orbitD i (fun q=>b (φ q)) z=directional (planeD i φ z) b (φ z):=by
    unfold orbitD directional
    have H: fderiv ℝ (fun q=>b (φ q)) z = (fderiv ℝ b (φ z)).comp (fderiv ℝ φ z) :=
      (db.hasFDerivAt.comp z dφ.hasFDerivAt).fderiv
    rw [H,planeD_eq_fderiv i dφ]
    rfl
  have D:orbitD i (fun q=>Real.exp (2*b (φ q))) z=
      Real.exp (2*b (φ z))* (2*directional (planeD i φ z) b (φ z)) := by
    have H:=dir_chain (v:=planarBasis i) bc (((hasDerivAt_id (b (φ z))).const_mul 2).exp)
    simp only [id_eq,smul_eq_mul,one_mul] at H
    rw [show directional (planarBasis i) (fun q=>b (φ q)) z=orbitD i (fun q=>b (φ q)) z from rfl,e] at H
    change orbitD i (fun q=>Real.exp (2*b (φ q))) z=_ at H
    rw [H]
    ring
  rw [show (fun q=>conformalAreaPair μ b (φ q) (v q) (w q))=
    (fun q=>Real.exp (2*b (φ q))*flatPair μ (v q) (w q)) by funext q;rw [pair_eval];unfold flatPair;ring]
  change directional (planarBasis i) _ z=_
  have df:DifferentiableAt ℝ (fun q=>flatPair μ (v q) (w q)) z:=
    ((dv.fst.const_mul (μ^2)).mul dw.fst).add (dv.snd.mul dw.snd)
  have de:DifferentiableAt ℝ (fun q=>Real.exp (2*b (φ q))) z:=(bc.const_mul 2).exp
  rw [directional_mul_real _ de df,
    show directional (planarBasis i) (fun q=>Real.exp (2*b (φ q))) z=_ from D,
    show directional (planarBasis i) (fun q=>flatPair μ (v q) (w q)) z=_ from direction_flat_pair μ i dv dw]
  ring

/-- Exact cross-pairing evolution of the actual smooth optical
geodesic variation (coordinate form of the Gauss lemma). -/
theorem geodesic_family_cross_pair {μ:ℝ} (hm:μ≠0) {φ:Plane→Plane}
    {b:Plane→ℝ}{z:Plane}(hf:ContDiffAt ℝ 2 φ z)
    (db:DifferentiableAt ℝ b (φ z))
    (acc:let V:=planeD 1 φ z
      planeD 1 (planeD 1 φ) z=
        -(2*directional V b (φ z))•V+(μ^2*V.1^2+V.2^2)•
          (μ⁻¹^2*orbitD 0 b (φ z),orbitD 1 b (φ z))) :
    orbitD 1 (fun q=>conformalAreaPair μ b (φ q) (planeD 0 φ q) (planeD 1 φ q)) z=
      (1/2)*orbitD 0 (fun q=>conformalAreaPair μ b (φ q) (planeD 1 φ q) (planeD 1 φ q)) z := by
  let S:=planeD 0 φ z
  let V:=planeD 1 φ z
  let M:=planeD 0 (planeD 1 φ) z
  have dS:=(planeD_regular hf 0).differentiableAt (by norm_num)
  have dV:=(planeD_regular hf 1).differentiableAt (by norm_num)
  rw [direction_flow_pair μ 1 (hf.differentiableAt (by norm_num)) db dS dV,
      direction_flow_pair μ 0 (hf.differentiableAt (by norm_num)) db dV dV,
      planeD_mixed hf,acc]
  have dir:directional S b (φ z)=S.1*orbitD 0 b (φ z)+S.2*orbitD 1 b (φ z):=by
    unfold directional
    conv_lhs=>rw [show S=S.1•planarBasis 0+S.2•planarBasis 1 by ext <;> simp [planarBasis]]
    rw [map_add,map_smul,map_smul]
    rfl
  change Real.exp (2*b (φ z))*(2*directional V b (φ z)*flatPair μ S V+flatPair μ M V+
    flatPair μ S (-(2*directional V b (φ z))•V+(μ^2*V.1^2+V.2^2)•
      (μ⁻¹^2*orbitD 0 b (φ z),orbitD 1 b (φ z))))=_
  change _=(1/2)* (Real.exp (2*b (φ z))*(2*directional S b (φ z)*flatPair μ V V+
    flatPair μ M V+flatPair μ V M))
  rw [dir]
  unfold flatPair
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  field_simp [hm]
  <;> ring

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
