module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.RealBarrierAlgebra
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.WeightedOrbitDiameter
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.MetricPairingDerivative
import Mathlib.Tactic

/-! # Orthonormal surface calculus on the actual conformal orbit metric. -/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff Matrix
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open Bochner
local notation "Plane" => (ℝ × ℝ)

def orthoGrad (μ:ℝ)(k f:Plane→ℝ)(p:Plane):RVec:=
  (Real.exp (-k p)*(μ⁻¹*orbitD 0 f p),Real.exp (-k p)*orbitD 1 f p)

def orthoHess (μ:ℝ)(k f:Plane→ℝ)(p:Plane):OrthoHess:=
  ⟨scale k p*μ⁻¹^2*orbitHess (conformalBase μ k) f 0 0 p,
   scale k p*μ⁻¹*orbitHess (conformalBase μ k) f 0 1 p,
   scale k p*orbitHess (conformalBase μ k) f 1 1 p⟩

def orthoPair (μ:ℝ)(k f h:Plane→ℝ)(p:Plane):ℝ:=scale k p*conformalDot μ f h p

theorem scale_eq_sq (k:Plane→ℝ)(p:Plane):scale k p=(Real.exp (-k p))^2:=by
  unfold scale;rw [←Real.exp_nat_mul];congr 1;norm_num

theorem orthoPair_eq (μ:ℝ)(k f h:Plane→ℝ)(p:Plane):
    orthoPair μ k f h p=rdot (orthoGrad μ k f p) (orthoGrad μ k h p):=by
  unfold orthoPair orthoGrad rdot
  rw [scale_eq_sq,dot_forms]
  unfold dot d
  ring

theorem orthoNorm_eq (μ:ℝ)(k f:Plane→ℝ)(p:Plane):
    gradSq μ k f p=rsq (orthoGrad μ k f p):=orthoPair_eq _ _ _ _ _

theorem orbitHess_swap {μ:ℝ}(hm:μ≠0){k f:Plane→ℝ}{p:Plane}(hk:DifferentiableAt ℝ k p)
    (hf:ContDiffAt ℝ 2 f p):
    orbitHess (conformalBase μ k) f 1 0 p=orbitHess (conformalBase μ k) f 0 1 p:=by
  rw [conformal_orbitHess hm hk,conformal_orbitHess hm hk,orbitD_comm_of_C2 hf 1 0]
  simp [flatBaseEntry];ring

theorem orthoHess_trace {μ:ℝ}(hm:μ≠0){k:Plane→ℝ}{p:Plane}(hk:DifferentiableAt ℝ k p)(f:Plane→ℝ):
    (orthoHess μ k f p).xx+(orthoHess μ k f p).yy=scale k p*conformalLaplacian μ f p:=by
  simp only [orthoHess,conformal_orbitHess hm hk]
  simp [flatBaseEntry,dot_forms,dot,d]
  change _=scale k p*(μ⁻¹^2*orbitD 0 (orbitD 0 f) p+orbitD 1 (orbitD 1 f) p)
  field_simp [hm];ring

theorem orthoHess_pair {μ:ℝ}(hm:μ≠0){k f:Plane→ℝ}{p:Plane}
    (hk:DifferentiableAt ℝ k p)(hf:ContDiffAt ℝ 2 f p)(u v:Plane→ℝ):
    hessPair μ k f u v p=(orthoHess μ k f p).pair (orthoGrad μ k u p) (orthoGrad μ k v p):=by
  unfold hessPair OrthoHess.pair orthoHess orthoGrad contract dot d
  dsimp only
  rw [orbitHess_swap hm hk hf,scale_eq_sq]
  ring

theorem orthoPair_derivative {μ:ℝ}(hm:μ≠0){k f h:Plane→ℝ}{p:Plane}
    (hk:DifferentiableAt ℝ k p)(hf:ContDiffAt ℝ 2 f p)(hh:ContDiffAt ℝ 2 h p)(u:Plane→ℝ):
    orthoPair μ k u (orthoPair μ k f h) p=
      (orthoHess μ k f p).pair (orthoGrad μ k u p) (orthoGrad μ k h p)+
      (orthoHess μ k h p).pair (orthoGrad μ k u p) (orthoGrad μ k f p):=by
  let F:=orbitMetricFields k
  have E:=pairing_d_pairing hm (F:=F) (p:=p) (by rw [orbitMetricFields_k];exact hk) hf hh u
  unfold pairing at E
  rw [orbitMetricFields_k] at E
  change orthoPair μ k u (orthoPair μ k f h) p=hessPair μ k f u h p+hessPair μ k h u f p at E
  rw [E,orthoHess_pair hm hk hf,orthoHess_pair hm hk hh]

/-- Weighted surface Bochner, with no fictitious angular Hessian term. -/
theorem orthoSurface_bochner {μ:ℝ}(hm:μ≠0){k l f:Plane→ℝ}{p:Plane}
    (hk:ContDiffAt ℝ 2 k p)(hl:ContDiffAt ℝ 2 l p)(hf:ContDiffAt ℝ 3 f p):
    lap μ k l (gradSq μ k f) p/2=
      (orthoHess μ k f p).normSq+
      gaussianCurvature μ (orbitMetricFields k) p*gradSq μ k f p-
      (orthoHess μ k l p).pair (orthoGrad μ k f p) (orthoGrad μ k f p)+
      orthoPair μ k f (lap μ k l f) p:=by
  have C:=commutator μ hk hl hf
  unfold orthoPair
  rw [←sub_eq_iff_eq_add,C]
  unfold OrthoHess.normSq OrthoHess.pair orthoHess orthoGrad gaussianCurvature areaLap areaScale gradSq
  rw [orbitMetricFields_k]
  have dk:=hk.differentiableAt (by norm_num)
  simp only [conformal_orbitHess hm dk,dot_forms,dot,contract,sqnorm,d,dd]
  rw [orbitD_comm_of_C2 (hf.of_le (by norm_num):ContDiffAt ℝ 2 f p) 1 0,orbitD_comm_of_C2 hl 1 0]
  have A:Real.exp (2*k p)=(scale k p)⁻¹:=by
    unfold scale;rw [show (-2:ℝ)*k p=-(2*k p) by ring,Real.exp_neg,inv_inv]
  rw [A,div_inv_eq_mul,scale_eq_sq]
  simp only [flatBaseEntry]
  norm_num
  change _=_
  have Δ:conformalLaplacian μ f p=μ⁻¹^2*orbitD 0 (orbitD 0 f) p+orbitD 1 (orbitD 1 f) p:=rfl
  rw [Δ]
  field_simp [hm]
  ring

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
