module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.TwistConjugation
import Mathlib.Tactic

/-! # Exact weighted Jacobi and maximum-principle equations for the rotation potential -/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

/-- The spin potential normalized by the indicated power of the axial norm.
No symmetry, smallness, or restriction on its value on either axis is used here. -/
def normalizedTwist (F : Fields) (c m : ℝ) (q : OrbitPlane) :=
  (F.twist q-c)*expWeight m (logRadius F) q

theorem normalizedTwist_eq_div (F : Fields) (c : ℝ) (n : ℕ) {p : OrbitPlane} (hv : 0<F.axial p) :
    normalizedTwist F c (-(n:ℝ)) p = (F.twist p-c)/(F.axial p)^n := by
  unfold normalizedTwist expWeight logRadius
  rw [neg_mul, Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hv n),div_eq_mul_inv]

/-- Flat conformal norm squared of the rotation one-form V⁻² dY. -/
def rotationSq (μ : ℝ) (F : Fields) (p : OrbitPlane) :=
  conformalDot μ F.twist F.twist p/(F.axial p)^4

/-- Formula R6, for the actual circle-invariant warped-metric Laplacian. -/
theorem normalizedTwist_warpedLap {μ Λ : ℝ} {F : Fields} {Ω : Set OrbitPlane}
    (hΩ : IsOpen Ω) (hF : F.Solves μ Λ Ω) {p : OrbitPlane} (hp : p∈Ω) (c : ℝ) :
    warpedLap μ F (normalizedTwist F c (-2)) p =
      normalizedTwist F c (-2) p *
      ((4*conformalDot μ (logRadius F) (logRadius F) p+rotationSq μ F p)/areaScale F p+
        2*Λ/(F.axial p)^2) := by
  obtain ⟨u,v⟩ := hF.positive p hp
  have U:=hF.Ureg.contDiffAt (hΩ.mem_nhds hp)
  have V:=hF.Vreg.contDiffAt (hΩ.mem_nhds hp)
  have Y:=hF.Yreg.contDiffAt (hΩ.mem_nhds hp)
  have w : ContDiffAt ℝ 2 (logRadius F) p := V.log v.ne'
  have N : ContDiffAt ℝ 2 (normalizedTwist F c (-2)) p :=
    (Y.sub contDiffAt_const).mul (contDiffAt_const.mul w).exp
  have H:=twistConjugate μ (-2) c 0 w Y (twist_drift hΩ hF hp)
  dsimp only at H
  rw [logRadius_drift hΩ hF hp] at H
  rw [warpedLap_eq_drift (U.differentiableAt (by norm_num)) (V.differentiableAt (by norm_num))
    (mul_ne_zero u.ne' v.ne') N]
  unfold normalizedTwist rotationSq
  rw [areaScale_eq F v]
  simp only [zero_mul,add_zero] at H
  rw [H]
  field_simp [v.ne',(Real.exp_pos (2*F.conformal p)).ne'] <;> ring

/-- Formula R7 before division by the area conformal factor. Its zeroth-order
coefficient is nonnegative for positive cosmological constant. -/
theorem normalizedTwist_fourth_drift {μ Λ : ℝ} {F : Fields} {Ω : Set OrbitPlane}
    (hΩ : IsOpen Ω) (hF : F.Solves μ Λ Ω) {p : OrbitPlane} (hp : p∈Ω) (c : ℝ) :
    drift μ (orbitRadius F) (normalizedTwist F c (-4)) p +
      4*conformalDot μ (logRadius F) (normalizedTwist F c (-4)) p =
      normalizedTwist F c (-4) p*(4*Λ*Real.exp (2*F.conformal p)+2*rotationSq μ F p) := by
  obtain ⟨_,v⟩:=hF.positive p hp
  have V:=hF.Vreg.contDiffAt (hΩ.mem_nhds hp)
  have Y:=hF.Yreg.contDiffAt (hΩ.mem_nhds hp)
  have w : ContDiffAt ℝ 2 (logRadius F) p := V.log v.ne'
  have H:=twistConjugate μ (-4) c 4 w Y (twist_drift hΩ hF hp)
  dsimp only at H
  rw [logRadius_drift hΩ hF hp] at H
  unfold normalizedTwist rotationSq
  rw [H]
  ring

/-- The divergence form of R7, including the vanishing axial density of
order five at a regular axis. The identity is asserted on the interior. -/
theorem normalizedTwist_fourth_flux {μ Λ : ℝ} {F : Fields} {Ω : Set OrbitPlane}
    (hΩ : IsOpen Ω) (hF : F.Solves μ Λ Ω) {p : OrbitPlane} (hp : p∈Ω) (c : ℝ) :
    let q := normalizedTwist F c (-4)
    conformalDiv μ (fun z=>orbitRadius F z * (F.axial z)^4) q p =
      orbitRadius F p*(F.axial p)^4*q p*(4*Λ*Real.exp (2*F.conformal p)+2*rotationSq μ F p) := by
  dsimp only
  obtain ⟨u,v⟩:=hF.positive p hp
  have U:=(hF.Ureg.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by norm_num)
  have V:=hF.Vreg.contDiffAt (hΩ.mem_nhds hp)
  have Y:=hF.Yreg.contDiffAt (hΩ.mem_nhds hp)
  have w : ContDiffAt ℝ 2 (logRadius F) p := V.log v.ne'
  let q:=normalizedTwist F c (-4)
  have N : ContDiffAt ℝ 2 q p :=
    (Y.sub contDiffAt_const).mul (contDiffAt_const.mul w).exp
  have dV:=V.differentiableAt (by norm_num)
  have dρ : DifferentiableAt ℝ (orbitRadius F) p:=U.mul dV
  have nρ : orbitRadius F p≠0:=mul_ne_zero u.ne' v.ne'
  have H:=normalizedTwist_fourth_drift hΩ hF hp c
  change drift μ (orbitRadius F) q p + 4*conformalDot μ (logRadius F) q p = q p*_ at H
  unfold drift logRadius at H
  rw [dot_comm μ (fun z=>Real.log (F.axial z)) q,dot_chain_right μ q dV (Real.hasDerivAt_log v.ne')] at H
  change conformalDiv μ (fun z=>orbitRadius F z*(F.axial z)^4) q p=_
  rw [div_expand μ (ρ:=fun z=>orbitRadius F z*(F.axial z)^4) (dρ.mul (dV.pow 4)) N,
    dot_mul_left μ dρ (g:=fun z=>(F.axial z)^4) (dV.pow 4),dot_comm μ (fun z=>(F.axial z)^4) q,
    dot_chain_right μ q dV (φ:=fun t=>t^4) (hasDerivAt_pow 4 _)]
  change _=orbitRadius F p*(F.axial p)^4*q p*_
  field_simp [nρ,v.ne'] at H
  norm_num only [Nat.cast_ofNat,Nat.reduceSub] at *
  linear_combination (F.axial p)^3*H

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
