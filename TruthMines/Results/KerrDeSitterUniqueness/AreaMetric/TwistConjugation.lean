module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.WeightedFieldEquations
import Mathlib.Tactic

/-! # Conjugating axial twist conservation by arbitrary powers of the axial radius

The same identity gives both the undrifted Jacobi potential and the
drifted fourth-order-axis comparison equation, without assuming either. -/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

private theorem invCubeDerivative {z : ℝ} (hz : z≠0) :
    HasDerivAt (fun x : ℝ=>(x^3)⁻¹) (-3/z^4) z := by
  convert (hasDerivAt_pow 3 z).inv (pow_ne_zero 3 hz) using 1 <;> field_simp [hz] <;> ring

theorem twist_drift {μ Λ : ℝ} {F : Fields} {Ω : Set OrbitPlane}
    (hΩ : IsOpen Ω) (hF : F.Solves μ Λ Ω) {p : OrbitPlane} (hp : p∈Ω) :
    drift μ (orbitRadius F) F.twist p = 4*conformalDot μ (logRadius F) F.twist p := by
  obtain ⟨u,v⟩:=hF.positive p hp
  have U:= (hF.Ureg.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by norm_num)
  have V:= (hF.Vreg.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by norm_num)
  have Y:= hF.Yreg.contDiffAt (hΩ.mem_nhds hp)
  have Z : DifferentiableAt ℝ (fun q=>(F.axial q^3)⁻¹) p :=
    (invCubeDerivative v.ne').differentiableAt.comp p V
  have raw:=hF.equationY p hp
  unfold conformalEqY at raw
  simp only [div_eq_mul_inv] at raw
  rw [div_expand μ (ρ:=fun q=>F.lapse q*(F.axial q^3)⁻¹) (U.mul Z) Y,dot_mul_left μ U Z,
      dot_comm μ (fun q=>(F.axial q ^ 3)⁻¹) F.twist,
      dot_chain_right μ F.twist V (invCubeDerivative v.ne'),dot_comm μ F.twist F.axial] at raw
  unfold drift orbitRadius logRadius
  rw [dot_mul_left μ U V,dot_comm μ (fun q=>Real.log (F.axial q)) F.twist,
      dot_chain_right μ F.twist V (Real.hasDerivAt_log v.ne'),dot_comm μ F.twist F.axial]
  field_simp [u.ne',v.ne'] at raw ⊢
  linear_combination raw

private theorem expScaleDeriv (m x : ℝ) :
    HasDerivAt (fun z : ℝ=>Real.exp (m*z)) (m*Real.exp (m*x)) x := by
  convert (((hasDerivAt_id x).const_mul m).exp) using 1 <;> simp [mul_comm]

private theorem expScaleDeriv' (m x : ℝ) :
    HasDerivAt (fun z : ℝ=>m*Real.exp (m*z)) (m^2*Real.exp (m*x)) x := by
  convert (expScaleDeriv m x).const_mul m using 1; ring

abbrev expWeight (m : ℝ) (w : OrbitPlane→ℝ) (q : OrbitPlane) := Real.exp (m*w q)

theorem expWeight_drift (μ m : ℝ) (ρ : OrbitPlane→ℝ) {w : OrbitPlane→ℝ} {p : OrbitPlane}
    (hw : ContDiffAt ℝ 2 w p) :
    drift μ ρ (expWeight m w) p = expWeight m w p *
      (m^2*conformalDot μ w w p+m*drift μ ρ w p) := by
  unfold expWeight
  rw [drift_chain μ ρ hw (φ:=fun z=>Real.exp (m*z)) (φ':=fun z=>m*Real.exp (m*z))
    (Eventually.of_forall (expScaleDeriv m)) (expScaleDeriv' m _)]
  ring

private theorem shifted_drift (μ c : ℝ) (ρ : OrbitPlane→ℝ) {f : OrbitPlane→ℝ} {p : OrbitPlane}
    (hf : ContDiffAt ℝ 2 f p) :
    drift μ ρ (fun q=>f q-c) p=drift μ ρ f p := by
  have a (z:ℝ) : HasDerivAt (fun t : ℝ=>t-c) 1 z := (hasDerivAt_id z).sub_const c
  rw [drift_chain μ ρ hf (φ:=fun t=>t-c) (φ':=fun _=>1)
    (Eventually.of_forall a) (hasDerivAt_const _ (1:ℝ))]
  ring

theorem twistConjugate (μ m c k : ℝ) {ρ w Y : OrbitPlane→ℝ} {p : OrbitPlane}
    (hw : ContDiffAt ℝ 2 w p) (hY : ContDiffAt ℝ 2 Y p)
    (hTwist : drift μ ρ Y p=4*conformalDot μ w Y p) :
    let η := fun q=>(Y q-c)*expWeight m w q
    drift μ ρ η p + k*conformalDot μ w η p =
      expWeight m w p * ((Y p-c)*(m*drift μ ρ w p+
        m*(m+k)*conformalDot μ w w p)+(4+2*m+k)*conformalDot μ w Y p) := by
  dsimp only
  have f : ContDiffAt ℝ 2 (fun q=>Y q-c) p := hY.sub contDiffAt_const
  have g : ContDiffAt ℝ 2 (expWeight m w) p := (contDiffAt_const.mul hw).exp
  have df:=f.differentiableAt (by norm_num)
  have dg:=g.differentiableAt (by norm_num)
  have dw:=hw.differentiableAt (by norm_num)
  have dy:=hY.differentiableAt (by norm_num)
  have dx : conformalDot μ w (fun q=>Y q-c) p = conformalDot μ w Y p := by
    rw [dot_chain_right μ w dy (φ:=fun z : ℝ=>z-c) ((hasDerivAt_id _).sub_const c)]
    ring
  have de (v : OrbitPlane→ℝ) : conformalDot μ v (expWeight m w) p =
      (m*expWeight m w p)*conformalDot μ v w p :=
    dot_chain_right μ v dw (expScaleDeriv m _)
  rw [drift_mul μ ρ f g,shifted_drift μ c ρ hY,hTwist,expWeight_drift μ m ρ hw,
    de (fun q=>Y q-c),dot_comm μ (fun q=>Y q-c) w,dx,
    dot_comm μ w (fun q=>(Y q-c)*expWeight m w q),dot_mul_left μ df dg,
    dot_comm μ (fun q=>Y q-c) w,dx,dot_comm μ (expWeight m w) w,de w]
  ring

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
