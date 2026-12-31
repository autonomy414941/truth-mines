/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeOffShellHorizontalRicci
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Statement.HorizonModel
public import TruthMines.Results.KerrDeSitterUniqueness.ReducedConformalDefinitions
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import all TruthMines.Results.KerrDeSitterUniqueness.ScalarEinsteinEquations
import Mathlib.Tactic

/-! # Inverse conformal Einstein reduction

The actual scalar norm, Gauss curvature and two Virasoro residuals,
together with the smooth dual twist relation, recover every
coordinate Ricci component of the circular metric. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Matrix
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular.OffShell
namespace Fields

variable (S : Fields)

def dragWeight (p : OrbitPlane) : ℝ := S.V p^3/S.U p

/-- The inverse of the twist one-form equations on the open exterior. -/
def DualTwist (Y : OrbitPlane → ℝ) : Prop :=
  ∀ p ∈ Exterior,
    orbD 0 Y p=S.μ*S.dragWeight p*orbD 1 S.drag p ∧
    orbD 1 Y p=-(S.μ⁻¹*S.dragWeight p)*orbD 0 S.drag p

private theorem dual_energy {Y : OrbitPlane → ℝ} (h : S.DualTwist Y)
    {p : OrbitPlane} (hp : p ∈ Exterior) :
    dot S.μ Y Y p=(S.dragWeight p)^2*dot S.μ S.drag S.drag p := by
  unfold dot
  rw [(h p hp).1,(h p hp).2]
  field_simp [S.μ_pos.ne']
  ring

private theorem dragWeight_diff {p : OrbitPlane} (hp : p ∈ Exterior) :
    DifferentiableAt ℝ S.dragWeight p := by
  unfold dragWeight
  simp only [div_eq_mul_inv]
  exact ((S.V_smooth.pow 3).differentiable (by simp) p).mul
    ((hasDerivAt_inv (S.U_pos hp).ne').differentiableAt.comp p (S.U_smooth.differentiable (by simp) p))

private theorem dragWeight_first {p : OrbitPlane} (hp : p ∈ Exterior) (i : OrbitSlot) :
    orbD i S.dragWeight p=
    (3*S.V p^2*orbD i S.V p*S.U p-S.V p^3*orbD i S.U p)/(S.U p)^2 := by
  unfold dragWeight
  rw [orbD_div_at ((S.V_smooth.pow 3).differentiable (by simp) p)
    (S.U_smooth.differentiable (by simp) p) (S.U_pos hp).ne',orbD_pow S.V_smooth 3]
  norm_num

theorem drag_reduced_of_dual {Y : OrbitPlane → ℝ} (Ys : ContDiff ℝ ∞ Y)
    (h : S.DualTwist Y) {p : OrbitPlane} (hp : p ∈ Exterior) :
    lap S.μ S.drag p+3*dot S.μ S.V S.drag p/S.V p-dot S.μ S.U S.drag p/S.U p=0 := by
  have X : (fun z=>S.dragWeight z*orbD 0 S.drag z)=ᶠ[𝓝 p] fun z=>-S.μ*orbD 1 Y z := by
    filter_upwards [(regularBlocks S).isOpen.mem_nhds hp] with z hz
    rw [(h z hz).2]
    field_simp [S.μ_pos.ne']
  have Z : (fun z=>S.dragWeight z*orbD 1 S.drag z)=ᶠ[𝓝 p] fun z=>S.μ⁻¹*orbD 0 Y z := by
    filter_upwards [(regularBlocks S).isOpen.mem_nhds hp] with z hz
    rw [(h z hz).1]
    field_simp [S.μ_pos.ne']
  have dx : orbD 0 (fun z=>S.dragWeight z*orbD 0 S.drag z) p =
      orbD 0 (fun z=>-S.μ*orbD 1 Y z) p :=
    congrArg (fun D : OrbitPlane →L[ℝ] ℝ=>D (planarBasis 0)) X.fderiv_eq
  have dy : orbD 1 (fun z=>S.dragWeight z*orbD 1 S.drag z) p =
      orbD 1 (fun z=>S.μ⁻¹*orbD 0 Y z) p :=
    congrArg (fun D : OrbitPlane →L[ℝ] ℝ=>D (planarBasis 1)) Z.fderiv_eq
  rw [orbD_mul_at (S.dragWeight_diff hp)
    ((orbD_smooth S.drag_smooth 0).differentiable (by simp) p),
    orbD_mul (hF:=contDiff_const) (orbD_smooth Ys 1)] at dx
  rw [orbD_mul_at (S.dragWeight_diff hp)
    ((orbD_smooth S.drag_smooth 1).differentiable (by simp) p),
    orbD_mul (hF:=contDiff_const) (orbD_smooth Ys 0)] at dy
  have c0 : orbD 0 (fun _=>-S.μ) p=0 := by simp [orbD]
  have c1 : orbD 1 (fun _=>S.μ⁻¹) p=0 := by simp [orbD]
  rw [c0,zero_mul,zero_add,dragWeight_first S hp] at dx
  rw [c1,zero_mul,zero_add,dragWeight_first S hp] at dy
  have hcomm := orbDD_comm Ys p 1 0
  change orbD 1 (orbD 0 Y) p = orbD 0 (orbD 1 Y) p at hcomm
  rw [hcomm] at dy
  unfold lap dot dragWeight at *
  linear_combination
    (norm := (field_simp [S.μ_pos.ne',(S.U_pos hp).ne',(S.V_pos hp).ne'];ring))
    (S.U p/(S.V p)^3)*(S.μ⁻¹^2*dx+dy)

theorem cyclic_norm_residuals (Λ : ℝ) {Y : OrbitPlane → ℝ} (h : S.DualTwist Y)
    {p : OrbitPlane} (hp : p ∈ Exterior)
    (hV : conformalEqV S.μ Λ S.U S.V S.a Y p=0)
    (hU : conformalEqU S.μ Λ S.U S.V S.a Y p=0) :
    lap S.μ S.V p+dot S.μ S.U S.V p/S.U p+
      S.V p^3/(2*S.U p^2)*dot S.μ S.drag S.drag p+Λ*Real.exp (2*S.a p)*S.V p=0 ∧
    lap S.μ S.U p+dot S.μ S.U S.V p/S.V p-
      S.V p^2/(2*S.U p)*dot S.μ S.drag S.drag p+Λ*Real.exp (2*S.a p)*S.U p=0 := by
  simp only [conformalEqV,conformalEqU,conformalDot_eq_dot] at hV hU
  change lap S.μ S.V p+dot S.μ S.U S.V p/S.U p+dot S.μ Y Y p/(2*S.V p^3)+
    Λ*Real.exp (2*S.a p)*S.V p=0 at hV
  change lap S.μ S.U p+dot S.μ S.U S.V p/S.V p-S.U p*dot S.μ Y Y p/(2*S.V p^4)+
    Λ*Real.exp (2*S.a p)*S.U p=0 at hU
  rw [dual_energy S h hp] at hV hU
  unfold dragWeight at hV hU
  constructor
  · linear_combination (norm := (field_simp [(S.U_pos hp).ne',(S.V_pos hp).ne'];ring)) hV
  · linear_combination (norm := (field_simp [(S.U_pos hp).ne',(S.V_pos hp).ne'];ring)) hU

set_option maxHeartbeats 800000 in
theorem horizontal_ricci_of_reduced (Λ : ℝ) {Y : OrbitPlane → ℝ}
    (h : S.DualTwist Y) (q : Vec4) (hp : orbitProj q ∈ Exterior)
    (hV : conformalEqV S.μ Λ S.U S.V S.a Y (orbitProj q)=0)
    (hU : conformalEqU S.μ Λ S.U S.V S.a Y (orbitProj q)=0)
    (hA : conformalEqA S.μ S.U S.V S.a Y (orbitProj q)=0)
    (hRe : virasoroSym S.μ S.U S.V S.a Y (orbitProj q)=0)
    (hIm : virasoroIm S.μ S.U S.V S.a Y (orbitProj q)=0)
    (i j : OrbitSlot) :
    ricci4 (blockLift (Q S) (G S)) q (slotIndex (.inl i)) (slotIndex (.inl j)) =
      Λ*Q S (orbitProj q) i j := by
  let R (i j : OrbitSlot) := ricci4 (blockLift (Q S) (G S)) q (slotIndex (.inl i)) (slotIndex (.inl j))
  have hμ := S.μ_pos.ne'
  have hu := (S.U_pos hp).ne'
  have hv := (S.V_pos hp).ne'
  obtain ⟨v,u⟩ := S.cyclic_norm_residuals Λ h hp hV hU
  have a : lap S.μ S.a (orbitProj q)-dot S.μ S.U S.V (orbitProj q)/(S.U (orbitProj q)*S.V (orbitProj q))-
    S.V (orbitProj q)^2/(4*S.U (orbitProj q)^2)*dot S.μ S.drag S.drag (orbitProj q)=0 := by
    simp only [conformalEqA,conformalDot_eq_dot] at hA
    change lap S.μ S.a (orbitProj q)-dot S.μ S.U S.V (orbitProj q)/(S.U (orbitProj q)*S.V (orbitProj q))-
      dot S.μ Y Y (orbitProj q)/(4*S.V (orbitProj q)^4)=0 at hA
    rw [dual_energy S h hp] at hA
    unfold dragWeight at hA
    linear_combination (norm := (field_simp [hu,hv];ring)) hA
  have H0 := horizontal00 S q hp
  have H1 := horizontal11 S q hp
  have H01 := horizontal01 S q hp
  dsimp only at H0 H1 H01
  have tr : S.μ⁻¹^2*R 0 0+R 1 1=2*Λ*Real.exp (2*S.a (orbitProj q)) := by
    unfold R
    rw [←H0,←H1]
    unfold lap dot at v u a
    unfold lap
    linear_combination (norm := (field_simp [hu,hv,hμ];ring))
      -2*a-(S.U (orbitProj q))⁻¹*u-(S.V (orbitProj q))⁻¹*v
  have re : S.μ⁻¹^2*R 0 0-R 1 1=0 := by
    change (S.U (orbitProj q)*orbDD 1 1 S.V (orbitProj q)+S.V (orbitProj q)*orbDD 1 1 S.U (orbitProj q))-
      S.μ⁻¹^2*(S.U (orbitProj q)*orbDD 0 0 S.V (orbitProj q)+S.V (orbitProj q)*orbDD 0 0 S.U (orbitProj q))+
      2*S.μ⁻¹^2*(orbD 0 S.U (orbitProj q)*S.V (orbitProj q)+S.U (orbitProj q)*orbD 0 S.V (orbitProj q))*orbD 0 S.a (orbitProj q)-
      2*(orbD 1 S.U (orbitProj q)*S.V (orbitProj q)+S.U (orbitProj q)*orbD 1 S.V (orbitProj q))*orbD 1 S.a (orbitProj q)-
      (S.U (orbitProj q)/(2*S.V (orbitProj q)^3))*(S.μ⁻¹^2*(orbD 0 Y (orbitProj q))^2-(orbD 1 Y (orbitProj q))^2)=0 at hRe
    rw [(h (orbitProj q) hp).1,(h (orbitProj q) hp).2] at hRe
    unfold dragWeight at hRe
    unfold R
    rw [←H0,←H1]
    unfold lap
    linear_combination (norm := (field_simp [hu,hv,hμ];ring)) (S.U (orbitProj q)*S.V (orbitProj q))⁻¹*hRe
  have im : R 1 0=0 := by
    change S.μ⁻¹*(2*(S.U (orbitProj q)*orbDD 0 1 S.V (orbitProj q)+S.V (orbitProj q)*orbDD 0 1 S.U (orbitProj q))-
      2*(orbD 0 S.U (orbitProj q)*S.V (orbitProj q)+S.U (orbitProj q)*orbD 0 S.V (orbitProj q))*orbD 1 S.a (orbitProj q)-
      2*(orbD 1 S.U (orbitProj q)*S.V (orbitProj q)+S.U (orbitProj q)*orbD 1 S.V (orbitProj q))*orbD 0 S.a (orbitProj q)+
      (S.U (orbitProj q)/S.V (orbitProj q)^3)*orbD 0 Y (orbitProj q)*orbD 1 Y (orbitProj q))=0 at hIm
    rw [(h (orbitProj q) hp).1,(h (orbitProj q) hp).2] at hIm
    unfold dragWeight at hIm
    unfold R
    rw [←H01]
    linear_combination (norm := (field_simp [hu,hv,hμ];ring)) (-S.μ/(2*S.U (orbitProj q)*S.V (orbitProj q)))*hIm
  change R i j = _
  fin_cases i <;> fin_cases j
  · change R 0 0=Λ*(Real.exp (2*S.a (orbitProj q))*S.μ^2)
    linear_combination (norm := (field_simp [hμ];ring)) (S.μ^2/2)*(tr+re)
  · change R 0 1=Λ*0
    rw [mul_zero]
    exact (horizontal10 S q hp).trans im
  · simpa [Q,Ernst.CircularNative.sym2] using im
  · change R 1 1=Λ*Real.exp (2*S.a (orbitProj q))
    linarith only [tr,re]

/-- Every component of the true coordinate Ricci tensor is recovered. -/
theorem ricci_of_reduced (Λ : ℝ) {Y : OrbitPlane → ℝ}
    (Ys : ContDiff ℝ ∞ Y) (h : S.DualTwist Y)
    (q : Vec4) (hp : orbitProj q ∈ Exterior)
    (hV : conformalEqV S.μ Λ S.U S.V S.a Y (orbitProj q)=0)
    (hU : conformalEqU S.μ Λ S.U S.V S.a Y (orbitProj q)=0)
    (hA : conformalEqA S.μ S.U S.V S.a Y (orbitProj q)=0)
    (hRe : virasoroSym S.μ S.U S.V S.a Y (orbitProj q)=0)
    (hIm : virasoroIm S.μ S.U S.V S.a Y (orbitProj q)=0)
    (i j : Fin 4) :
    ricci4 (blockLift (Q S) (G S)) q i j = Λ*blockLift (Q S) (G S) q i j := by
  obtain ⟨i,rfl⟩ := slotIndex.surjective i
  obtain ⟨j,rfl⟩ := slotIndex.surjective j
  cases i <;> cases j
  · simpa [blockLift,Matrix.submatrix_apply] using horizontal_ricci_of_reduced S Λ h q hp hV hU hA hRe hIm _ _
  · rw [(mixed_ricci S q hp _ _).1]
    simp [blockLift]
  · rw [(mixed_ricci S q hp _ _).2]
    simp [blockLift]
  · obtain ⟨v,u⟩ := S.cyclic_norm_residuals Λ h hp hV hU
    simpa [blockLift,Matrix.submatrix_apply] using cyclic_ricci_of_reduced S Λ q hp v (S.drag_reduced_of_dual Ys h hp) u _ _

end Fields
end TruthMines.Results.KerrDeSitterUniqueness.RawCircular.OffShell
