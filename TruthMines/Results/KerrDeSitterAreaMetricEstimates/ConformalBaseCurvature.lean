module

public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.EinsteinConstraints
import Mathlib.Tactic

/-! # Christoffel and Ricci curvature of the physical and area conformal charts -/
@[expose] public noncomputable section
open Filter Set
open scoped Topology Matrix
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterAreaMetricEstimates

def conformalBase (μ : ℝ) (a : OrbitPlane→ℝ) (x : OrbitPlane) : OrbitMatrix :=
  sym2 (μ^2*Real.exp (2*a x)) 0 (Real.exp (2*a x))

def conformalSymbols (μ dx dy : ℝ) (s i j : OrbitSlot) : ℝ :=
  ![ (!![dx,dy;dy,-μ⁻¹^2*dx] : OrbitMatrix), (!![-μ^2*dy,dx;dx,dy] : OrbitMatrix)] s i j

private theorem dBase (μ : ℝ) {a : OrbitPlane→ℝ} {p : OrbitPlane} (ha : DifferentiableAt ℝ a p) (s : OrbitSlot) :
    firstBlock (conformalBase μ a) p s =
      (2*orbitD s a p) • conformalBase μ a p := by
  let d:=planarBasis s
  have expd : HasDerivAt (fun z : ℝ=>Real.exp (2*z)) (2*Real.exp (2*a p)) (a p) := by
    convert (((hasDerivAt_id (a p)).const_mul (2:ℝ)).exp) using 1 <;> simp [mul_comm]
  have de : directional d (fun q=>Real.exp (2*a q)) p=2*Real.exp (2*a p)*orbitD s a p :=
    dir_chain (v:=d) ha expd
  have hc (t:ℝ) : directional d (fun x=>t*Real.exp (2*a x)) p =
      t*(2*Real.exp (2*a p)*orbitD s a p) := by
    rw [directional_mul_real d (a:=fun _=>t) (b:=fun x=>Real.exp (2*a x)) (differentiableAt_const t)
      (expd.differentiableAt.comp p ha),directional_const,de]
    ring
  ext i j
  fin_cases i <;> fin_cases j
  · change directional d (fun x=>μ^2*Real.exp (2*a x)) p=_
    rw [hc]; simp [conformalBase,CircularNative.sym2]; ring
  · change directional d (fun _=>(0:ℝ)) p=_; rw [directional_const]; simp [conformalBase,CircularNative.sym2]
  · change directional d (fun _=>(0:ℝ)) p=_; rw [directional_const]; simp [conformalBase,CircularNative.sym2]
  · change directional d (fun x=>Real.exp (2*a x)) p=_; rw [de]; simp [conformalBase,CircularNative.sym2]; ring

theorem horizontal_conformal_symbol {μ : ℝ} (hm : μ≠0) {a : OrbitPlane→ℝ} {p : OrbitPlane}
    (da : DifferentiableAt ℝ a p) (s i j : OrbitSlot) :
    horizontalΓ (conformalBase μ a) p s i j = conformalSymbols μ (orbitD 0 a p) (orbitD 1 a p) s i j := by
  simp only [horizontalΓ,baseΓ,blockSymbol,dBase μ da,Fin.sum_univ_two]
  unfold conformalBase
  rw [sym2_inverse]
  have ne:Real.exp (2*a p)≠0:=(Real.exp_pos _).ne'
  fin_cases s <;> fin_cases i <;> fin_cases j <;>
    simp [conformalSymbols,cof2,CircularNative.sym2] <;> field_simp [hm,ne] <;> ring

private theorem dSymbols {μ : ℝ} {f g : OrbitPlane→ℝ} {p : OrbitPlane}
    (df : DifferentiableAt ℝ f p) (dg : DifferentiableAt ℝ g p) (k s i j : OrbitSlot) :
    orbitD k (fun y=>conformalSymbols μ (f y) (g y) s i j) p =
      conformalSymbols μ (orbitD k f p) (orbitD k g p) s i j := by
  have h (t:ℝ) (f : OrbitPlane→ℝ) (df : DifferentiableAt ℝ f p) :
      orbitD k (fun x=>t*f x) p=t*orbitD k f p := by
    change directional (planarBasis k) _ p=_
    rw [directional_mul_real (planarBasis k) (a:=fun _=>t) (differentiableAt_const t) df,directional_const]
    change 0 * f p+t * orbitD k f p = _
    ring
  fin_cases s <;> fin_cases i <;> fin_cases j <;> simp [conformalSymbols,h _ f df,h _ g dg,neg_mul,orbitD] <;>
    first | rfl | exact h _ _ df | exact h _ _ dg

theorem orbitD_comm_of_C2 {a : OrbitPlane→ℝ} {p : OrbitPlane} (h : ContDiffAt ℝ 2 a p) (i j : OrbitSlot) :
    orbitD i (orbitD j a) p = orbitD j (orbitD i a) p := by
  have D (u v : OrbitSlot) : orbitD u (orbitD v a) p = fderiv ℝ (fderiv ℝ a) p (planarBasis u) (planarBasis v) :=
    directional_compL (planarBasis u) (ContinuousLinearMap.apply ℝ ℝ (planarBasis v))
      ((h.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num))
  rw [D,D]; exact (h.isSymmSndFDerivAt (n:=2) (by norm_num)).eq _ _

theorem conformal_base_ric {μ : ℝ} (hm : μ≠0) {a : OrbitPlane→ℝ} {p : OrbitPlane}
    (da : ContDiffAt ℝ 2 a p) (i j : OrbitSlot) :
    horizontalRic (conformalBase μ a) p i j =
      -(conformalLaplacian μ a p)*(if i=j then if i=0 then μ^2 else 1 else 0) := by
  have hΓ:=horizontal_conformal_symbol hm (da.differentiableAt (by norm_num))
  have rate (k s i j : OrbitSlot) : orbitD k (fun y=>horizontalΓ (conformalBase μ a) y s i j) p =
      conformalSymbols μ (orbitD k (orbitD 0 a) p) (orbitD k (orbitD 1 a) p) s i j := by
    have hh : (fun y=>horizontalΓ (conformalBase μ a) y s i j)=ᶠ[𝓝 p]
        fun y=>conformalSymbols μ (orbitD 0 a y) (orbitD 1 a y) s i j := by
      filter_upwards [da.eventually (by norm_num)] with y h
      exact horizontal_conformal_symbol hm (h.differentiableAt (by norm_num)) s i j
    change (fderiv ℝ (fun y=>horizontalΓ (conformalBase μ a) y s i j) p) (planarBasis k) = _
    rw [hh.fderiv_eq]
    exact dSymbols ((directional_contDiffAt (n:=1) (planarBasis 0) da).differentiableAt (by norm_num))
      ((directional_contDiffAt (n:=1) (planarBasis 1) da).differentiableAt (by norm_num)) k s i j
  have hx : dxConformal (dxConformal a) p=orbitD 0 (orbitD 0 a) p := rfl
  have hy : dyConformal (dyConformal a) p=orbitD 1 (orbitD 1 a) p := rfl
  simp only [horizontalRic,rate,hΓ,Fin.sum_univ_two,conformalLaplacian,hx,hy]
  have hcomm:=orbitD_comm_of_C2 da 1 0
  fin_cases i <;> fin_cases j <;> simp [conformalSymbols,hcomm] <;> field_simp [hm] <;> ring

end TruthMines.Results.KerrDeSitterAreaMetricEstimates
