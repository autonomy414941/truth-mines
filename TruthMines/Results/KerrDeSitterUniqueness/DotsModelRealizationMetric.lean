/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationKerrProfiles
public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationNariaiProfiles
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.Tactic

/-! # The actual coordinate metric and separated coordinate map.

Both model profiles give the same cyclic metric coefficients as the
frozen Boyer–Lindquist formulas everywhere in the rectangle. The
base entries are the true squared-Jacobian pullbacks. -/

@[expose] public noncomputable section
open Real Set Matrix
open scoped ContDiff
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization

def separatedMap (r u : ℝ→ℝ) (q : Vec4) : Vec4 := ![q 0,q 1,r (q 2),u (q 3)]

theorem separatedMap_jacobian (r u : ℝ→ℝ) (q : Vec4)
    (hr : DifferentiableAt ℝ r (q 2)) (hu : DifferentiableAt ℝ u (q 3)) :
    jacobianMat4 (separatedMap r u) q =
      Matrix.diagonal ![1,1,deriv r (q 2),deriv u (q 3)] := by
  have H (i : Fin 4) (f : ℝ→ℝ) (hf : DifferentiableAt ℝ f (q i)) (j : Fin 4) :
      pderiv4 j (fun z=>f (z i)) q = if i=j then deriv f (q i) else 0 := by
    have hproj : HasFDerivAt (fun z : Vec4=>z i) (ContinuousLinearMap.proj i) q :=
      (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 4=>ℝ) i).hasFDerivAt
    have hf' : HasFDerivAt f (ContinuousLinearMap.toSpanSingleton ℝ (deriv f (q i))) (q i) :=
      hf.hasDerivAt.hasFDerivAt
    have e := hf'.comp q hproj
    change (fderiv ℝ (f ∘ fun z:Vec4=>z i) q) (basisVec4 j) = _
    rw [e.fderiv]
    simp [basisVec4]
  have H0 (i j : Fin 4) : pderiv4 j (fun z=>z i) q = if i=j then 1 else 0 := by
    simpa using H i id (differentiableAt_id (𝕜:=ℝ)) j
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jacobianMat4,separatedMap,H0,H _ _ hr,H _ _ hu]

theorem separated_pullback_entry (r u : ℝ→ℝ) (g : Sym2Field4) (q : Vec4)
    (hr : DifferentiableAt ℝ r (q 2)) (hu : DifferentiableAt ℝ u (q 3)) (i j : Fin 4) :
    pullbackSym2_4 (separatedMap r u) g q i j =
      let d : Fin 4→ℝ := ![1,1,deriv r (q 2),deriv u (q 3)]
      d i * g (separatedMap r u q) i j * d j := by
  unfold pullbackSym2_4
  rw [separatedMap_jacobian r u q hr hu,Matrix.diagonal_transpose]
  simp [Matrix.diagonal_mul,Matrix.mul_diagonal]

theorem separatedMap_smoothAt {r u : ℝ→ℝ} {q : Vec4}
    (hr : ContDiffAt ℝ ∞ r (q 2)) (hu : ContDiffAt ℝ ∞ u (q 3)) (i : Fin 4) :
    ContDiffAt ℝ ∞ (fun z => separatedMap r u z i) q := by
  fin_cases i
  · change ContDiffAt ℝ ∞ (fun z : Vec4=>z 0) q
    fun_prop
  · change ContDiffAt ℝ ∞ (fun z : Vec4=>z 1) q
    fun_prop
  · change ContDiffAt ℝ ∞ (fun z : Vec4=>r (z 2)) q
    exact hr.comp q (by fun_prop)
  · change ContDiffAt ℝ ∞ (fun z : Vec4=>u (z 3)) q
    exact hu.comp q (by fun_prop)

namespace Kerr

variable (P : SubextremalKerrDeSitterParams) (C : RadialClock P) (D : AngleClock P)

def U2 (p : OrbitPt) := Δr P C p*Δu P D p*sig P C D p/((xi P)^2*A P C D p)
def V2 (p : OrbitPt) := (1-(u P D p)^2)*A P C D p/((xi P)^2*sig P C D p)

theorem U_sq (p : OrbitPt) : (sin p.1*u₀ P C D p)^2=U2 P C D p := by
  have e : sin p.1*u₀ P C D p =
      Radial.signedRoot P C p.1*sqrt (Δu P D p)*sqrt (sig P C D p)/(xi P*sqrt (A P C D p)) := by
    rw [Radial.root_factor P C]; unfold u₀; ring
  rw [e,U2,div_pow,mul_pow,mul_pow,mul_pow,
    sq_sqrt (A_pos P C D p).le,sq_sqrt (sig_pos P C D p).le,sq_sqrt (Δu_pos P D p).le,
    Radial.root_sq P C]
  rfl

theorem V_eq (p : OrbitPt) : sin p.2*v₀ P C D p =
    Polar.signedSin D p.2*sqrt (A P C D p)/(xi P*sqrt (sig P C D p)) := by
  rw [Polar.sine_factor D]; unfold v₀; ring

theorem V_sq (p : OrbitPt) : (sin p.2*v₀ P C D p)^2=V2 P C D p := by
  rw [V_eq,V2,div_pow,mul_pow,mul_pow,sq_sqrt (A_pos P C D p).le,
    sq_sqrt (sig_pos P C D p).le,Polar.sine_sq]
  rfl

theorem metric_entries (q : Vec4) :
    modelMetric P C D q =
      circularMetricSqMat4 (U2 P C D (q 2,q 3)) (V2 P C D (q 2,q 3)) (drag P C D (q 2,q 3))
        (clockScale C^2*sig P C D (q 2,q 3)) (clockScale D^2*sig P C D (q 2,q 3)) := by
  unfold modelMetric conformalCircularMetric4
  dsimp only
  rw [U_sq P C D (q 2,q 3),V_sq P C D (q 2,q 3),exp_two_a]
  congr 1
  unfold μ
  field_simp [(clockScale_pos D).ne']

theorem delta_pos {p : OrbitPt} (hp : p.1∈Ioo 0 π) : 0<Δr P C p := by
  unfold Δr r
  rw [← Radial.root_sq P C]
  exact sq_pos_of_pos (Radial.root_pos P C hp)

theorem axisFactor_pos {p : OrbitPt} (hp : p.2∈Ioo 0 π) : 0<1-(u P D p)^2 := by
  have h := Polar.interior D p.2 hp
  change |u P D p|<1 at h
  nlinarith [mul_pos (show 0<1-u P D p by linarith [(abs_lt.mp h).2])
    (show 0<1+u P D p by linarith [(abs_lt.mp h).1])]

theorem pullback_model (q : Vec4) (hq : q∈exteriorRectDomain4) :
    pullbackSym2_4 (separatedMap (Radial.r P C) (Polar.u D)) (kerrDeSitterMetric4 P) q =
      modelMetric P C D q := by
  have hr := (Radial.r_smooth P C).differentiable (by simp) (q 2)
  have hu := (Polar.u_smooth D (div_nonneg P.Λ_pos.le (by norm_num))).differentiable (by simp) (q 3)
  rw [metric_entries]
  have E : kerrDeSitterMetric4 P (separatedMap (Radial.r P C) (Polar.u D) q) =
      circularMetricSqMat4 (U2 P C D (q 2,q 3)) (V2 P C D (q 2,q 3)) (drag P C D (q 2,q 3))
      (sig P C D (q 2,q 3)/Δr P C (q 2,q 3))
      (sig P C D (q 2,q 3)/((1-(u P D (q 2,q 3))^2)*Δu P D (q 2,q 3))) := by
    rfl
  ext i j
  rw [separated_pullback_entry _ _ _ _ hr hu,E]
  fin_cases i <;> fin_cases j <;> simp [circularMetricSqMat4]
  · rw [show deriv (Radial.r P C) (q 2) * (sig P C D (q 2,q 3) / Δr P C (q 2,q 3)) *
        deriv (Radial.r P C) (q 2) =
        (sig P C D (q 2,q 3) / Δr P C (q 2,q 3)) * (deriv (Radial.r P C) (q 2))^2 by ring,
      Radial.r_rate_sq]
    change (sig P C D (q 2,q 3) / Δr P C (q 2,q 3)) * (clockScale C^2*Δr P C (q 2,q 3)) = _
    field_simp [(delta_pos P C (p:=(q 2,q 3)) hq.1).ne']
  · rw [show deriv (Polar.u D) (q 3) *
      (sig P C D (q 2,q 3) / ((1-(u P D (q 2,q 3))^2)*Δu P D (q 2,q 3))) *
      deriv (Polar.u D) (q 3) =
      (sig P C D (q 2,q 3) / ((1-(u P D (q 2,q 3))^2)*Δu P D (q 2,q 3))) *
      (deriv (Polar.u D) (q 3))^2 by ring,
      Polar.u_rate_sq D (div_nonneg P.Λ_pos.le (by norm_num))]
    change (sig P C D (q 2,q 3) / ((1-(u P D (q 2,q 3))^2)*Δu P D (q 2,q 3))) *
      (clockScale D^2*(1-(u P D (q 2,q 3))^2)*Δu P D (q 2,q 3))=_
    field_simp [(axisFactor_pos P D (p:=(q 2,q 3)) hq.2).ne',(Δu_pos P D (q 2,q 3)).ne']

end Kerr

namespace Nariai

variable (Q : KerrNariaiParams) (C : AngleClock Q)

def U2 (p : OrbitPt) := sin p.1^2*sig Q C p.2/((xi Q)^2*(R Q)^2)
def V2 (p : OrbitPt) := (1-(u Q C p.2)^2)*(R Q)^2*Δu Q C p.2/((xi Q)^2*sig Q C p.2)

theorem U_sq (p : OrbitPt) : (sin p.1*u₀ Q C p)^2=U2 Q C p := by
  unfold u₀ uP U2
  rw [mul_pow,div_pow,mul_pow,sq_sqrt (sig_pos Q C p.2).le]
  ring

theorem V_eq (p : OrbitPt) : sin p.2*v₀ Q C p =
    Polar.signedSin C p.2*R Q*sqrt (Δu Q C p.2)/(xi Q*sqrt (sig Q C p.2)) := by
  rw [Polar.sine_factor]; unfold v₀ vP; ring

theorem V_sq (p : OrbitPt) : (sin p.2*v₀ Q C p)^2=V2 Q C p := by
  rw [V_eq,V2,div_pow,mul_pow,mul_pow,mul_pow,sq_sqrt (Δu_pos Q C p.2).le,
    sq_sqrt (sig_pos Q C p.2).le,Polar.sine_sq]
  rfl

theorem metric_entries (q : Vec4) :
    modelMetric Q C q =
      circularMetricSqMat4 (U2 Q C (q 2,q 3)) (V2 Q C (q 2,q 3)) (drag Q (q 2,q 3))
        (sig Q C (q 3)/factorB Q) (clockScale C^2*sig Q C (q 3)) := by
  unfold modelMetric conformalCircularMetric4
  dsimp only
  rw [U_sq Q C (q 2,q 3),V_sq Q C (q 2,q 3),show a Q C (q 2,q 3) = aP Q C (q 3) from rfl,exp_two_aP]
  congr 1
  unfold μ
  rw [inv_pow,mul_pow,sq_sqrt (factorB_pos Q).le]
  field_simp [(clockScale_pos C).ne',(factorB_pos Q).ne']

theorem axisFactor_pos {y : ℝ} (hy : y∈Ioo 0 π) : 0<1-(u Q C y)^2 := by
  have h := Polar.interior C y hy
  change |u Q C y|<1 at h
  nlinarith [mul_pos (show 0<1-u Q C y by linarith [(abs_lt.mp h).2])
    (show 0<1+u Q C y by linarith [(abs_lt.mp h).1])]

theorem pullback_model (q : Vec4) (hq : q∈exteriorRectDomain4) :
    pullbackSym2_4 (separatedMap id (Polar.u C)) (kerrNariaiMetric4 Q) q = modelMetric Q C q := by
  have hu := (Polar.u_smooth C (polConst_pos Q).le).differentiable (by simp) (q 3)
  rw [metric_entries]
  have E : kerrNariaiMetric4 Q (separatedMap id (Polar.u C) q) =
      circularMetricSqMat4 (U2 Q C (q 2,q 3)) (V2 Q C (q 2,q 3)) (drag Q (q 2,q 3))
      (sig Q C (q 3)/factorB Q)
      (sig Q C (q 3)/((1-(u Q C (q 3))^2)*Δu Q C (q 3))) := by
    change circularMetricSqMat4
      (sin (q 2)^2 * sig Q C (q 3)/((xi Q)^2*(radiusSq Q)^2*(1+spinSq Q)^2))
      ((1-(u Q C (q 3))^2)*(radiusSq Q)^2*(1+spinSq Q)^2*
        ((3+spinSq Q+spinSq Q*(1-spinSq Q)*(u Q C (q 3))^2)/(3+spinSq Q))/
        ((xi Q)^2*sig Q C (q 3)))
      (drag Q (q 2,q 3)) (sig Q C (q 3)/factorB Q)
      (sig Q C (q 3)/((1-(u Q C (q 3))^2)*
        ((3+spinSq Q+spinSq Q*(1-spinSq Q)*(u Q C (q 3))^2)/(3+spinSq Q)))) = _
    rw [←Δu_formula Q C (q 3)]
    unfold U2 V2
    dsimp only
    rw [show (R Q)^2=(radiusSq Q)^2*(1+spinSq Q)^2 by unfold R; rw [mul_pow]]
    congr 1 <;> ring

  ext i j
  rw [separated_pullback_entry _ _ _ _ differentiableAt_id hu,E]
  fin_cases i <;> fin_cases j <;> simp [circularMetricSqMat4]
  rw [show deriv (Polar.u C) (q 3) * (sig Q C (q 3) / ((1-(u Q C (q 3))^2)*Δu Q C (q 3))) *
      deriv (Polar.u C) (q 3) =
      (sig Q C (q 3) / ((1-(u Q C (q 3))^2)*Δu Q C (q 3))) *
      (deriv (Polar.u C) (q 3))^2 by ring,
    Polar.u_rate_sq C (polConst_pos Q).le]
  change (sig Q C (q 3) / ((1-(u Q C (q 3))^2)*Δu Q C (q 3))) *
    (clockScale C^2*(1-(u Q C (q 3))^2)*Δu Q C (q 3))=_
  field_simp [(axisFactor_pos Q C hq.2).ne',(Δu_pos Q C (q 3)).ne']
end Nariai

end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization
