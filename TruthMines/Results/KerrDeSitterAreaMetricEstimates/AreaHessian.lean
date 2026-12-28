module

public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.ConformalBaseCurvature
public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.WeightedFieldEquations
import Mathlib.Tactic

/-! # Change of orbit Hessian and curvature under axial-area rescaling -/
@[expose] public noncomputable section
open Set Filter
open scoped Topology Matrix
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterAreaMetricEstimates

def flatBaseEntry (μ : ℝ) (i j : OrbitSlot) : ℝ :=
  if i=j then if i=0 then μ^2 else 1 else 0

private theorem symbols_action {μ : ℝ} (hm : μ≠0) (w z : OrbitSlot→ℝ) (i j : OrbitSlot) :
    (∑ b, conformalSymbols μ (w 0) (w 1) b i j * z b) =
      w i*z j+w j*z i-flatBaseEntry μ i j*(μ⁻¹^2*w 0*z 0+w 1*z 1) := by
  fin_cases i <;> fin_cases j <;>
    simp [conformalSymbols,flatBaseEntry,Fin.sum_univ_two] <;> field_simp [hm] <;> ring

theorem conformal_orbitHess {μ : ℝ} (hm : μ≠0) {a : OrbitPlane→ℝ} {p : OrbitPlane}
    (ha : DifferentiableAt ℝ a p) (f : OrbitPlane→ℝ) (i j : OrbitSlot) :
    orbitHess (conformalBase μ a) f i j p =
      orbitD i (orbitD j f) p - orbitD i a p*orbitD j f p-orbitD j a p*orbitD i f p+
        flatBaseEntry μ i j*conformalDot μ a f p := by
  unfold orbitHess
  simp only [horizontal_conformal_symbol hm ha]
  rw [symbols_action hm (fun n=>orbitD n a p) (fun n=>orbitD n f p)]
  change _=orbitD i (orbitD j f) p- _- _+flatBaseEntry μ i j*
    (μ⁻¹^2*(orbitD 0 a p*orbitD 0 f p)+orbitD 1 a p*orbitD 1 f p)
  ring

private theorem dot_product_right (μ : ℝ) {a u v : OrbitPlane→ℝ} {p : OrbitPlane}
    (du : DifferentiableAt ℝ u p) (dv : DifferentiableAt ℝ v p) :
    conformalDot μ a (fun x=>u x*v x) p = v p*conformalDot μ a u p+u p*conformalDot μ a v p := by
  rw [dot_comm μ a _,dot_mul_left μ du dv,dot_comm μ u a,dot_comm μ v a]

private theorem second_product {u v : OrbitPlane→ℝ} {p : OrbitPlane}
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) (i j : OrbitSlot) :
    orbitD i (orbitD j (fun x=>u x*v x)) p =
      orbitD i (orbitD j u) p*v p+orbitD j u p*orbitD i v p+
      (orbitD i u p*orbitD j v p+u p*orbitD i (orbitD j v) p) := by
  have du:=hu.differentiableAt (by norm_num)
  have dv:=hv.differentiableAt (by norm_num)
  have DU : DifferentiableAt ℝ (orbitD j u) p :=
    (directional_contDiffAt (n:=1) (planarBasis j) hu).differentiableAt (by norm_num)
  have DV : DifferentiableAt ℝ (orbitD j v) p :=
    (directional_contDiffAt (n:=1) (planarBasis j) hv).differentiableAt (by norm_num)
  have G : orbitD j (fun x=>u x*v x)=ᶠ[𝓝 p] fun x=>orbitD j u x*v x+u x*orbitD j v x := by
    filter_upwards [hu.eventually (by norm_num),hv.eventually (by norm_num)] with x U V
    exact directional_mul_real (planarBasis j) (U.differentiableAt (by norm_num)) (V.differentiableAt (by norm_num))
  change directional (planarBasis i) _ p=_
  rw [directional_congr _ G,directional_add_real (planarBasis i) (a:=fun x=>orbitD j u x*v x)
    (b:=fun x=>u x*orbitD j v x) (DU.mul dv) (du.mul DV),directional_mul_real _ DU dv,directional_mul_real _ du DV]
  rfl

theorem conformalHess_product {μ : ℝ} (hm : μ≠0) {a u v : OrbitPlane→ℝ} {p : OrbitPlane}
    (da : DifferentiableAt ℝ a p) (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p)
    (i j : OrbitSlot) :
    orbitHess (conformalBase μ a) (fun x=>u x*v x) i j p =
      v p*orbitHess (conformalBase μ a) u i j p+u p*orbitHess (conformalBase μ a) v i j p+
        orbitD i u p*orbitD j v p+orbitD j u p*orbitD i v p := by
  have du:=hu.differentiableAt (by norm_num)
  have dv:=hv.differentiableAt (by norm_num)
  have d (k:OrbitSlot) : orbitD k (fun x=>u x*v x) p=orbitD k u p*v p+u p*orbitD k v p :=
    directional_mul_real _ du dv
  simp only [conformal_orbitHess hm da,second_product hu hv,d,dot_product_right μ du dv]; ring

private theorem sumD {a w : OrbitPlane→ℝ} {p : OrbitPlane}
    (da : DifferentiableAt ℝ a p) (dw : DifferentiableAt ℝ w p) (i : OrbitSlot) :
    orbitD i (fun q=>a q+w q) p=orbitD i a p+orbitD i w p := directional_add_real _ da dw

private theorem sumDot (μ : ℝ) {a w : OrbitPlane→ℝ} {p : OrbitPlane}
    (da : DifferentiableAt ℝ a p) (dw : DifferentiableAt ℝ w p) (f : OrbitPlane→ℝ) :
    conformalDot μ (fun q=>a q+w q) f p = conformalDot μ a f p+conformalDot μ w f p := by
  unfold conformalDot dxConformal dyConformal
  rw [directional_add_real _ da dw,directional_add_real _ da dw]; ring

theorem conformalHess_change {μ : ℝ} (hm : μ≠0) {a w : OrbitPlane→ℝ} {p : OrbitPlane}
    (da : DifferentiableAt ℝ a p) (dw : DifferentiableAt ℝ w p) (f : OrbitPlane→ℝ) (i j : OrbitSlot) :
    orbitHess (conformalBase μ (fun q=>a q+w q)) f i j p =
      orbitHess (conformalBase μ a) f i j p-orbitD i w p*orbitD j f p-orbitD j w p*orbitD i f p+
        flatBaseEntry μ i j*conformalDot μ w f p := by
  rw [conformal_orbitHess hm (a:=fun q=>a q+w q) (da.add dw),conformal_orbitHess hm da,
    sumD da dw,sumD da dw,sumDot μ da dw]
  ring

theorem conformalLap_add (μ : ℝ) {a w : OrbitPlane→ℝ} {p : OrbitPlane}
    (da : ContDiffAt ℝ 2 a p) (dw : ContDiffAt ℝ 2 w p) :
    conformalLaplacian μ (fun q=>a q+w q) p=conformalLaplacian μ a p+conformalLaplacian μ w p := by
  have H (d:OrbitPlane) : directional d (directional d (fun q=>a q+w q)) p =
      directional d (directional d a) p+directional d (directional d w) p := by
    have E : directional d (fun q=>a q+w q) =ᶠ[𝓝 p] fun q=>directional d a q+directional d w q := by
      filter_upwards [da.eventually (by norm_num),dw.eventually (by norm_num)] with x a w
      exact directional_add_real d (a.differentiableAt (by norm_num)) (w.differentiableAt (by norm_num))
    rw [directional_congr d E,directional_add_real d
      ((directional_contDiffAt (n:=1) d da).differentiableAt (by norm_num))
      ((directional_contDiffAt (n:=1) d dw).differentiableAt (by norm_num))]
  unfold conformalLaplacian dxConformal dyConformal
  rw [H,H]; ring

theorem conformalRic_change {μ : ℝ} (hm : μ≠0) {a w : OrbitPlane→ℝ} {p : OrbitPlane}
    (da : ContDiffAt ℝ 2 a p) (dw : ContDiffAt ℝ 2 w p) (i j : OrbitSlot) :
    horizontalRic (conformalBase μ (fun q=>a q+w q)) p i j =
      horizontalRic (conformalBase μ a) p i j - flatBaseEntry μ i j*conformalLaplacian μ w p := by
  rw [conformal_base_ric hm (a:=fun q=>a q+w q) (da.add dw),conformal_base_ric hm da,conformalLap_add μ da dw]
  unfold flatBaseEntry
  ring

/-- Exact conformal cancellation in Ric(hat h) minus Hess(hat h)(UV)/(UV).
All second derivatives here are taken of the actual lapse and radius.
No assumption about a Hessian or the warped Ricci tensor is used. -/
theorem areaRic_transformation {μ : ℝ} (hm : μ≠0) {F : Fields} {p : OrbitPlane}
    (u : 0<F.lapse p) (v : 0<F.axial p) (hU : ContDiffAt ℝ 2 F.lapse p)
    (hV : ContDiffAt ℝ 2 F.axial p) (hA : ContDiffAt ℝ 2 F.conformal p) (i j : OrbitSlot) :
    horizontalRic (conformalBase μ F.k) p i j - orbitHess (conformalBase μ F.k) (orbitRadius F) i j p/(orbitRadius F p) =
      horizontalRic (conformalBase μ F.conformal) p i j - orbitHess (conformalBase μ F.conformal) F.lapse i j p/F.lapse p -
        orbitHess (conformalBase μ F.conformal) F.axial i j p/F.axial p+2*orbitD i (logRadius F) p*orbitD j (logRadius F) p-
        flatBaseEntry μ i j*drift μ (orbitRadius F) (logRadius F) p := by
  have dU:=hU.differentiableAt (by norm_num)
  have dV:=hV.differentiableAt (by norm_num)
  have dA:=hA.differentiableAt (by norm_num)
  have hw : ContDiffAt ℝ 2 (logRadius F) p:=hV.log v.ne'
  have dw (k:OrbitSlot) : orbitD k (logRadius F) p = (F.axial p)⁻¹*orbitD k F.axial p :=
    dir_chain (v:=planarBasis k) dV (Real.hasDerivAt_log v.ne')
  have dr (k:OrbitSlot) : orbitD k (orbitRadius F) p=orbitD k F.lapse p*F.axial p+F.lapse p*orbitD k F.axial p :=
    directional_mul_real _ dU dV
  change horizontalRic (conformalBase μ (fun q=>F.conformal q+logRadius F q)) p i j-
    orbitHess (conformalBase μ (fun q=>F.conformal q+logRadius F q)) (orbitRadius F) i j p/_=_
  have productH := conformalHess_product hm dA hU hV i j
  change orbitHess (conformalBase μ F.conformal) (orbitRadius F) i j p = _ at productH
  rw [conformalRic_change hm hA hw,conformalHess_change hm dA (hw.differentiableAt (by norm_num)),
    dr,dr,productH,dw,dw]
  unfold drift
  rw [dot_comm μ (orbitRadius F) (logRadius F) p]
  simp only [orbitRadius]
  field_simp [u.ne',v.ne']; ring

theorem orbitD_linear (c : ℝ) {f g : OrbitPlane→ℝ} {p : OrbitPlane} (df : DifferentiableAt ℝ f p)
    (dg : DifferentiableAt ℝ g p) (i : OrbitSlot) :
    orbitD i (fun y=>c*f y+g y) p=c*orbitD i f p+orbitD i g p := by
  let v:=planarBasis i
  change directional v _ p=_
  rw [directional_add_real v (a:=fun y=>c*f y) (b:=g) (df.const_mul c) dg,
    directional_mul_real v (a:=fun _=>c) (b:=f) (differentiableAt_const c) df,directional_const]
  change 0*f p+c*orbitD i f p+orbitD i g p=_
  ring

end TruthMines.Results.KerrDeSitterAreaMetricEstimates
