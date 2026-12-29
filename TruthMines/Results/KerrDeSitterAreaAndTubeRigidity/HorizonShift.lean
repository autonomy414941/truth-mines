module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.HorizonEquations
public import TruthMines.Core.Geometry.Lorentzian.Ernst.WeylOrbitChart
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! # Reconstructing the frame-dragging potential, without an existence assumption

For the oriented rectangle, the twist equation is exactly closedness of
the inverse twist form. Its primitive is defined on the whole *open*
rectangle. Fields with equal axial/twist potentials and proportional
lapses give shifts differing only by this scaling and a rotating-frame
constant. No boundary value of the angular shift is needed. -/
@[expose] public noncomputable section
open Set Filter
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian

theorem shift_exists {μ Λ a b c d : ℝ} (hm : μ ≠ 0) {F : VacuumFields}
    (S : F.Solves μ Λ (Rect a b c d)) : ∃ angle, F.IsShift μ angle (Rect a b c d) := by
  let Ω := Rect a b c d
  have op : IsOpen Ω := isOpen_Ioo.prod isOpen_Ioo
  have cv : Convex ℝ Ω := (convex_Ioo a b).prod (convex_Ioo c d)
  let J := fun (i : Fin 2) (p : OrbitPlane) => F.lapse p / F.axial p ^ 3 * directional (directions i) F.twist p
  have jreg (i : Fin 2) (p : OrbitPlane) (ip : p∈Ω) : ContDiffAt ℝ 1 (J i) p := by
    have nh := op.mem_nhds ip
    exact (((S.Ureg.contDiffAt nh).of_le (by norm_num)).div
      (((S.Vreg.contDiffAt nh).of_le (by norm_num)).pow 3) (pow_ne_zero 3 (S.positive p ip).2.ne')).mul
      (directional_contDiffAt (n:=1) (directions i) (S.Yreg.contDiffAt nh))
  have areg (p : OrbitPlane) (ip : p∈Ω) : ContDiffAt ℝ 1 (F.dragForm μ) p :=
    ((contDiffAt_const.mul (jreg 1 p ip)).smul contDiffAt_const).add
      ((contDiffAt_const.mul (jreg 0 p ip)).smul contDiffAt_const)
  have diff : DifferentiableOn ℝ (F.dragForm μ) Ω := fun p ip =>
    ((areg p ip).differentiableAt (by norm_num)).differentiableWithinAt
  apply cv.exists_forall_hasFDerivAt_of_fderiv_symmetric op diff
  intro p ip
  apply WeylCoordinatesAux.bilinear_symmetric_of_cross
  let α := F.dragForm μ
  have val (v u : OrbitPlane) : fderiv ℝ α p v u = directional v (fun x => α x u) p :=
    (directional_compL v (ContinuousLinearMap.apply ℝ ℝ u)
      ((areg p ip).differentiableAt (by norm_num))).symm
  have X : (fun x => α x (1,0)) = fun x => μ * J 1 x := by
    funext x; simp [α, VacuumFields.dragForm,J,dyConformal]
  have Y : (fun x => α x (0,1)) = fun x => -μ⁻¹ * J 0 x := by
    funext x; simp [α, VacuumFields.dragForm,J,dxConformal]
  have aux (k : ℝ) (v : OrbitPlane) (i : Fin 2) :
      directional v (fun x => k*J i x) p = k*directional v (J i) p := by
    rw [directional_mul_real v (differentiableAt_const k) ((jreg i p ip).differentiableAt (by norm_num)),
        directional_const,zero_mul,zero_add]
  change fderiv ℝ α p (1,0) (0,1) = fderiv ℝ α p (0,1) (1,0)
  rw [val,val,Y,X,aux,aux]
  have e : μ⁻¹^2 * directional (1,0) (J 0) p + directional (0,1) (J 1) p = 0 :=
    S.equationY p ip
  field_simp [hm] at e ⊢
  linarith

theorem shifts_compare {F G : VacuumFields} {μ a b c d s : ℝ} {angle ψ : OrbitPlane → ℝ}
    (hangle : F.IsShift μ angle (Rect a b c d)) (hψ : G.IsShift μ ψ (Rect a b c d))
    (same : ∀ p ∈ Rect a b c d, G.axial p = F.axial p ∧ G.twist p = F.twist p ∧ G.lapse p = s*F.lapse p) :
    ∃ B : ℝ, ∀ p ∈ Rect a b c d, ψ p = s*angle p + B := by
  let Ω := Rect a b c d
  have op : IsOpen Ω := isOpen_Ioo.prod isOpen_Ioo
  have cv : Convex ℝ Ω := (convex_Ioo a b).prod (convex_Ioo c d)
  have e (p : OrbitPlane) (ip : p∈Ω) :
      G.dragForm μ p = s • F.dragForm μ p := by
    have tw : G.twist =ᶠ[𝓝 p] F.twist := by
      filter_upwards [op.mem_nhds ip] with q iq using (same q iq).2.1
    have x := directional_congr (directions 0) tw
    have y := directional_congr (directions 1) tw
    apply ContinuousLinearMap.ext
    intro v
    change μ*(G.lapse p/G.axial p^3*directional (directions 1) G.twist p)*v.1+
      -μ⁻¹*(G.lapse p/G.axial p^3*directional (directions 0) G.twist p)*v.2 =
      s*(μ*(F.lapse p/F.axial p^3*directional (directions 1) F.twist p)*v.1+
      -μ⁻¹*(F.lapse p/F.axial p^3*directional (directions 0) F.twist p)*v.2)
    rw [x,y,(same p ip).1,(same p ip).2.2]
    ring
  apply op.exists_eq_add_of_fderiv_eq cv.isPreconnected
    (fun p ip => (hψ p ip).differentiableAt.differentiableWithinAt)
    (fun p ip => ((hangle p ip).const_mul s).differentiableAt.differentiableWithinAt)
  intro p ip
  rw [(hψ p ip).fderiv,((hangle p ip).const_mul s).fderiv,e p ip]

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian
