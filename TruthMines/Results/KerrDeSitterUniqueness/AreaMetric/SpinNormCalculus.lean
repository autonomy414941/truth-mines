module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.MetricPairingDerivative
import Mathlib.Tactic

/-! # Weighted scalar product and conjugation rules for the actual spin norm -/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Bochner

theorem lap_eq_drift {μ : ℝ} {F : Fields} {p : OrbitPlane}
    (dρ : DifferentiableAt ℝ (orbitRadius F) p) (n : orbitRadius F p ≠ 0) (f : OrbitPlane→ℝ) :
    lap μ F.k (logDensity F) f p=scale F.k p*drift μ (orbitRadius F) f p := by
  unfold lap drift logDensity
  rw [dot_comm μ (fun q=>Real.log (orbitRadius F q)) f,
    dot_chain_right μ f dρ (Real.hasDerivAt_log n),dot_comm μ f (orbitRadius F)]
  ring

theorem square_weight (F : Fields) {p : OrbitPlane} (v : 0<F.axial p) :
    expWeight (-4) (logRadius F) p = ((F.axial p)^4)⁻¹ := by
  change Real.exp (-4*Real.log (F.axial p))=_
  rw [show (-4:ℝ)*Real.log (F.axial p)= -Real.log ((F.axial p)^4) by rw [Real.log_pow]; push_cast; ring,
    Real.exp_neg,Real.exp_log (pow_pos v 4)]

theorem spinSq_factor {μ : ℝ} {F : Fields} {p : OrbitPlane} (v : 0<F.axial p) :
    spinSq μ F p=expWeight (-4) (logRadius F) p*gradSq μ F.k F.twist p := by
  unfold spinSq rotationSq gradSq
  rw [square_weight F v]; ring

/-- The product rule with the actual fourth inverse power of the axial
radius. All coefficients are differentiated on an open neighborhood. -/
theorem spinSq_lap {μ Λ : ℝ} {F : Fields} {Ω : Set OrbitPlane} (hΩ : IsOpen Ω)
    (S : F.Solves μ Λ Ω) {p : OrbitPlane} (hp : p∈Ω) (Y3 : ContDiffAt ℝ 3 F.twist p) :
    let w:=logRadius F; let l:=logDensity F; let z:=gradSq μ F.k F.twist
    lap μ F.k l (spinSq μ F) p = expWeight (-4) w p*
      (lap μ F.k l z p + z p*(16*gradSq μ F.k w p - 4*lap μ F.k l w p)-
       8*pairing μ F w z p) := by
  let w:=logRadius F; let z:=gradSq μ F.k F.twist; let m:=expWeight (-4) w
  have N:=hΩ.mem_nhds hp
  have U:=S.Ureg.contDiffAt N; have V:=S.Vreg.contDiffAt N; have A:=S.Areg.contDiffAt N
  obtain ⟨u,v⟩:=S.positive _ hp
  have dρ : DifferentiableAt ℝ (orbitRadius F) p:=(U.mul V).differentiableAt (by norm_num)
  have nρ : orbitRadius F p≠0:=mul_ne_zero u.ne' v.ne'
  have dw : ContDiffAt ℝ 2 w p:=V.log v.ne'
  have dk : ContDiffAt ℝ 2 F.k p:=A.add dw
  have dz : ContDiffAt ℝ 2 z p:=(scale_C dk).mul (cd_dot μ (n:=2) Y3 Y3)
  have dm : ContDiffAt ℝ 2 m p:=(contDiffAt_const.mul dw).exp
  have E : spinSq μ F =ᶠ[𝓝 p] fun x=>m x*z x := by
    filter_upwards [N] with y hy
    exact spinSq_factor (S.positive _ hy).2
  have L : conformalLaplacian μ (spinSq μ F) p=conformalLaplacian μ (fun x=>m x*z x) p := by
    have dd (v : OrbitPlane) : directional v (directional v (spinSq μ F)) p =
        directional v (directional v (fun x=>m x*z x)) p :=
      directional_congr _ (E.eventuallyEq_nhds.mono fun q h=>directional_congr _ h)
    unfold conformalLaplacian dxConformal dyConformal; rw [dd,dd]
  have D (a : OrbitPlane→ℝ) : conformalDot μ a (spinSq μ F) p=conformalDot μ a (fun x=>m x*z x) p := by
    unfold conformalDot dxConformal dyConformal
    rw [directional_congr (Prolate.directions 0) E,directional_congr (Prolate.directions 1) E]
  have lin : lap μ F.k (logDensity F) (spinSq μ F) p =
      lap μ F.k (logDensity F) (fun x=>m x*z x) p := by unfold lap; rw [L,D]
  have de : HasDerivAt (fun t:ℝ=>Real.exp (-4*t)) ((-4)*m p) (w p) := by
    convert (((hasDerivAt_id (w p)).const_mul (-4:ℝ)).exp) using 1 <;> simp [m,expWeight,mul_comm]
  have dotm : conformalDot μ m z p=(-4*m p)*conformalDot μ w z p := by
    rw [dot_comm μ m z,dot_chain_right μ z (dw.differentiableAt (by norm_num)) de,dot_comm μ z w]
  dsimp only
  change lap μ F.k (logDensity F) (spinSq μ F) p=m p*(_+z p*(_-_)-8*pairing μ F w z p)
  rw [lin,lap_eq_drift dρ nρ,lap_eq_drift dρ nρ,lap_eq_drift dρ nρ,
    drift_mul μ (orbitRadius F) dm dz,expWeight_drift μ (-4) (orbitRadius F) dw,dotm]
  change _ = m p*(scale F.k p*drift μ (orbitRadius F) z p+z p*(_-_)-_)
  unfold gradSq pairing at *
  dsimp only [m] at *
  ring

theorem twist_lap {μ Λ : ℝ} {F : Fields} {Ω : Set OrbitPlane} (hΩ : IsOpen Ω)
    (S : F.Solves μ Λ Ω) {p : OrbitPlane} (hp : p∈Ω) :
    lap μ F.k (logDensity F) F.twist p=4*pairing μ F (logRadius F) F.twist p := by
  have N:=hΩ.mem_nhds hp
  have dρ : DifferentiableAt ℝ (orbitRadius F) p:=((S.Ureg.contDiffAt N).mul (S.Vreg.contDiffAt N)).differentiableAt (by norm_num)
  obtain ⟨u,v⟩:=S.positive _ hp
  rw [lap_eq_drift dρ (mul_ne_zero u.ne' v.ne'),twist_drift hΩ S hp]
  unfold pairing; ring

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Bochner
