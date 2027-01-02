module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCoulomb
public import TruthMines.Results.KerrDeSitterUniqueness.HorizontalEinstein
import Mathlib.Tactic

/-! # All four scalar Einstein equations and both Virasoro equations

Every equation in the flagship's two-dimensional reduced contract
is obtained here from the actual four-dimensional Ricci tensor.
The angular momentum is the normalized genuine global twist,
not an independently prescribed scalar. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular

theorem twist_dx_eq (S:Space)(T:GlobalTwist S){p:OrbitPlane}(hp:p∈Exterior):
    orbD 0 T.Y p=S.μ*weight S p*orbD 1 S.drag p:=by
  rw [T.dx,twistX_eq S (Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2).ne']

theorem twist_dy_eq (S:Space)(T:GlobalTwist S){p:OrbitPlane}(hp:p∈Exterior):
    orbD 1 T.Y p=-(S.μ⁻¹*weight S p)*orbD 0 S.drag p:=by
  rw [T.dy,twistY_eq S (Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2).ne']

private theorem twist_energy (S:Space)(T:GlobalTwist S){p:OrbitPlane}(hp:p∈Exterior):
    dot S.μ T.Y T.Y p=(weight S p)^2*dot S.μ S.drag S.drag p:=by
  unfold dot
  rw [twist_dx_eq S T hp,twist_dy_eq S T hp]
  field_simp [S.μ_pos.ne']
  ring

private theorem conformalDot_eq_dot (μ:ℝ)(f g:OrbitPlane→ℝ)(p:OrbitPlane):
    conformalDot μ f g p=dot μ f g p:=by
  change μ⁻¹^2*(orbD 0 f p*orbD 0 g p)+orbD 1 f p*orbD 1 g p=_
  ring

theorem scalar_V (S:Space)(T:GlobalTwist S){p:OrbitPlane}(hp:p∈Exterior):
    conformalEqV S.μ S.Λ S.U S.V S.a T.Y p=0:=by
  simp only [conformalEqV,conformalDot_eq_dot]
  change lap S.μ S.V p+dot S.μ S.U S.V p/S.U p+
    dot S.μ T.Y T.Y p/(2*S.V p^3)+S.Λ*Real.exp (2*S.a p)*S.V p=0
  rw [twist_energy S T hp]
  convert (cyclic_reduced S hp).1 using 1
  unfold weight
  field_simp [(U_pos S hp).ne',(V_pos S hp).ne']

theorem scalar_U (S:Space)(T:GlobalTwist S){p:OrbitPlane}(hp:p∈Exterior):
    conformalEqU S.μ S.Λ S.U S.V S.a T.Y p=0:=by
  simp only [conformalEqU,conformalDot_eq_dot]
  change lap S.μ S.U p+dot S.μ S.U S.V p/S.V p-
    S.U p*dot S.μ T.Y T.Y p/(2*S.V p^4)+S.Λ*Real.exp (2*S.a p)*S.U p=0
  rw [twist_energy S T hp]
  convert (cyclic_reduced S hp).2.2 using 1
  unfold weight
  field_simp [(U_pos S hp).ne',(V_pos S hp).ne']

theorem scalar_Y (S:Space)(T:GlobalTwist S){p:OrbitPlane}(hp:p∈Exterior):
    conformalEqY S.μ S.U S.V T.Y p=0:=by
  have X:(fun z=>S.U z/S.V z^3*orbD 0 T.Y z)=ᶠ[𝓝 p] fun z=>S.μ*orbD 1 S.drag z:=by
    filter_upwards [(regularBlocks S).isOpen.mem_nhds hp] with q hq
    rw [twist_dx_eq S T hq]
    unfold weight
    field_simp [(U_pos S hq).ne',(V_pos S hq).ne']
  have Y:(fun z=>S.U z/S.V z^3*orbD 1 T.Y z)=ᶠ[𝓝 p] fun z=>-S.μ⁻¹*orbD 0 S.drag z:=by
    filter_upwards [(regularBlocks S).isOpen.mem_nhds hp] with q hq
    rw [twist_dy_eq S T hq]
    unfold weight
    field_simp [(U_pos S hq).ne',(V_pos S hq).ne',S.μ_pos.ne']
  have dx:orbD 0 (fun z=>S.U z/S.V z^3*orbD 0 T.Y z) p=
    orbD 0 (fun z=>S.μ*orbD 1 S.drag z) p:=
    congrArg (fun D:OrbitPlane→L[ℝ]ℝ=>D (planarBasis 0)) X.fderiv_eq
  have dy:orbD 1 (fun z=>S.U z/S.V z^3*orbD 1 T.Y z) p=
    orbD 1 (fun z=>-S.μ⁻¹*orbD 0 S.drag z) p:=
    congrArg (fun D:OrbitPlane→L[ℝ]ℝ=>D (planarBasis 1)) Y.fderiv_eq
  change S.μ⁻¹^2*orbD 0 (fun z=>S.U z/S.V z^3*orbD 0 T.Y z) p+
    orbD 1 (fun z=>S.U z/S.V z^3*orbD 1 T.Y z) p=0
  rw [dx,dy,orbD_mul (hF:=contDiff_const) (orbD_smooth S.drag_smooth 1),
    orbD_mul (hF:=contDiff_const) (orbD_smooth S.drag_smooth 0)]
  have c0:orbD 0 (fun _=>S.μ) p=0:=by simp [orbD]
  have c1:orbD 1 (fun _=>-S.μ⁻¹) p=0:=by simp [orbD]
  rw [c0,c1,zero_mul,zero_mul,zero_add,zero_add]
  change S.μ⁻¹^2*(S.μ*orbDD 0 1 S.drag p)+(-S.μ⁻¹*orbDD 1 0 S.drag p)=0
  rw [orbDD_comm S.drag_smooth p 0 1]
  field_simp [S.μ_pos.ne']
  ring

private theorem horiz00 (S:Space){p:OrbitPlane}(hp:p∈Exterior):
    -(lap S.μ S.a p)*S.μ^2-
      (orbDD 0 0 S.U p-orbD 0 S.a p*orbD 0 S.U p+S.μ^2*orbD 1 S.a p*orbD 1 S.U p)/S.U p-
      (orbDD 0 0 S.V p-orbD 0 S.a p*orbD 0 S.V p+S.μ^2*orbD 1 S.a p*orbD 1 S.V p)/S.V p+
      S.V p^2*(orbD 0 S.drag p)^2/(2*S.U p^2)=S.Λ*Real.exp (2*S.a p)*S.μ^2:=by
  have H:=horizontal_einstein S hp 0 0
  rw [horizRic_eq] at H
  simp only [horizHess,Fin.sum_univ_two,horizGamma_eq] at H
  simp [conformalSymbols,Q,TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative.sym2] at H
  convert H using 1 <;> ring

private theorem horiz11 (S:Space){p:OrbitPlane}(hp:p∈Exterior):
    -(lap S.μ S.a p)-
      (orbDD 1 1 S.U p+S.μ⁻¹^2*orbD 0 S.a p*orbD 0 S.U p-orbD 1 S.a p*orbD 1 S.U p)/S.U p-
      (orbDD 1 1 S.V p+S.μ⁻¹^2*orbD 0 S.a p*orbD 0 S.V p-orbD 1 S.a p*orbD 1 S.V p)/S.V p+
      S.V p^2*(orbD 1 S.drag p)^2/(2*S.U p^2)=S.Λ*Real.exp (2*S.a p):=by
  have H:=horizontal_einstein S hp 1 1
  rw [horizRic_eq] at H
  simp only [horizHess,Fin.sum_univ_two,horizGamma_eq] at H
  simp [conformalSymbols,Q,TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative.sym2] at H
  convert H using 1; ring

theorem horiz01 (S:Space){p:OrbitPlane}(hp:p∈Exterior):
    -(orbDD 0 1 S.U p-orbD 1 S.a p*orbD 0 S.U p-orbD 0 S.a p*orbD 1 S.U p)/S.U p-
      (orbDD 0 1 S.V p-orbD 1 S.a p*orbD 0 S.V p-orbD 0 S.a p*orbD 1 S.V p)/S.V p+
      S.V p^2*orbD 0 S.drag p*orbD 1 S.drag p/(2*S.U p^2)=0:=by
  have H:=horizontal_einstein S hp 0 1
  rw [horizRic_eq] at H
  simp only [horizHess,Fin.sum_univ_two,horizGamma_eq] at H
  simp [conformalSymbols,Q,TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative.sym2] at H
  convert H using 1; ring

private theorem horizontal_trace (S:Space){p:OrbitPlane}(hp:p∈Exterior):
    -2*lap S.μ S.a p-lap S.μ S.U p/S.U p-lap S.μ S.V p/S.V p+
      S.V p^2/(2*S.U p^2)*dot S.μ S.drag S.drag p=2*S.Λ*Real.exp (2*S.a p):=by
  have H0:=horiz00 S hp
  have H1:=horiz11 S hp
  have u: S.U p≠0:=(U_pos S hp).ne'
  have v: S.V p≠0:=(V_pos S hp).ne'
  unfold lap at H0 H1
  unfold lap dot
  linear_combination (norm:= (field_simp [u,v,S.μ_pos.ne'];ring)) S.μ⁻¹^2*H0+H1

theorem scalar_A (S:Space)(T:GlobalTwist S){p:OrbitPlane}(hp:p∈Exterior):
    conformalEqA S.μ S.U S.V S.a T.Y p=0:=by
  have H:=horizontal_trace S hp
  have U: S.U p≠0:=(U_pos S hp).ne'
  have V: S.V p≠0:=(V_pos S hp).ne'
  have sum:lap S.μ S.U p/S.U p+lap S.μ S.V p/S.V p+
    2*dot S.μ S.U S.V p/(S.U p*S.V p)+2*S.Λ*Real.exp (2*S.a p)=0:=by
    linear_combination (norm:= (field_simp [U,V];ring))
      (S.U p)⁻¹*(cyclic_reduced S hp).2.2+(S.V p)⁻¹*(cyclic_reduced S hp).1
  simp only [conformalEqA,conformalDot_eq_dot]
  change lap S.μ S.a p-dot S.μ S.U S.V p/(S.U p*S.V p)-
    dot S.μ T.Y T.Y p/(4*S.V p^4)=0
  rw [twist_energy S T hp]
  unfold weight
  linear_combination (norm:= (field_simp [U,V];ring)) (-1/2:ℝ)*H+(-1/2:ℝ)*sum

theorem virasoro_real (S:Space)(T:GlobalTwist S){p:OrbitPlane}(hp:p∈Exterior):
    virasoroSym S.μ S.U S.V S.a T.Y p=0:=by
  change (S.U p*orbDD 1 1 S.V p+S.V p*orbDD 1 1 S.U p)-
    S.μ⁻¹^2*(S.U p*orbDD 0 0 S.V p+S.V p*orbDD 0 0 S.U p)+
    2*S.μ⁻¹^2*(orbD 0 S.U p*S.V p+S.U p*orbD 0 S.V p)*orbD 0 S.a p-
    2*(orbD 1 S.U p*S.V p+S.U p*orbD 1 S.V p)*orbD 1 S.a p-
    (S.U p/(2*S.V p^3))*(S.μ⁻¹^2*(orbD 0 T.Y p)^2-(orbD 1 T.Y p)^2)=0
  rw [twist_dx_eq S T hp,twist_dy_eq S T hp]
  unfold weight
  linear_combination (norm:= (field_simp [(U_pos S hp).ne',(V_pos S hp).ne',S.μ_pos.ne'];ring))
    S.U p*S.V p*S.μ⁻¹^2*(horiz00 S hp)-S.U p*S.V p*(horiz11 S hp)

theorem virasoro_imag (S:Space)(T:GlobalTwist S){p:OrbitPlane}(hp:p∈Exterior):
    virasoroIm S.μ S.U S.V S.a T.Y p=0:=by
  change S.μ⁻¹*(2*(S.U p*orbDD 0 1 S.V p+S.V p*orbDD 0 1 S.U p)-
    2*(orbD 0 S.U p*S.V p+S.U p*orbD 0 S.V p)*orbD 1 S.a p-
    2*(orbD 1 S.U p*S.V p+S.U p*orbD 1 S.V p)*orbD 0 S.a p+
    (S.U p/S.V p^3)*orbD 0 T.Y p*orbD 1 T.Y p)=0
  rw [twist_dx_eq S T hp,twist_dy_eq S T hp]
  unfold weight
  linear_combination (norm:= (field_simp [(U_pos S hp).ne',(V_pos S hp).ne',S.μ_pos.ne'];ring))
    -2*S.μ⁻¹*S.U p*S.V p*(horiz01 S hp)

end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
