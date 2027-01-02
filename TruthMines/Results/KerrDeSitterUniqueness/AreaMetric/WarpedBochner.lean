module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.BochnerExpansion
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.WarpedEinstein
import Mathlib.Tactic

/-! # Bochner identity for the genuine three-dimensional warped metric -/
@[expose] public noncomputable section
open Set Filter
open scoped Matrix Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Bochner

private theorem hess_log {Q : OrbitPlane→OrbitMatrix} {ρ : OrbitPlane→ℝ} {p : OrbitPlane}
    (h : ContDiffAt ℝ 2 ρ p) (nh : ρ p≠0) (i j : OrbitSlot) :
    orbitHess Q (fun y=>Real.log (ρ y)) i j p =
      orbitHess Q ρ i j p/ρ p - orbitD i (fun y=>Real.log (ρ y)) p*orbitD j (fun y=>Real.log (ρ y)) p := by
  have dlog (a : OrbitSlot) {x : OrbitPlane} (dx : DifferentiableAt ℝ ρ x) (hn : ρ x≠0) :
      orbitD a (fun y=>Real.log (ρ y)) x=orbitD a ρ x/ρ x := by
    have HH:=dir_chain (v:=planarBasis a) dx (Real.hasDerivAt_log hn)
    change orbitD a (fun y=>Real.log (ρ y)) x=(ρ x)⁻¹ * orbitD a ρ x at HH
    rw [HH]; ring
  have E : orbitD j (fun y=>Real.log (ρ y))=ᶠ[𝓝 p] fun y=>orbitD j ρ y/ρ y := by
    filter_upwards [h.eventually (by norm_num),h.continuousAt.tendsto.eventually (eventually_ne_nhds nh)] with y hy ny
    exact dlog j (hy.differentiableAt (by norm_num)) ny
  have Dlog (a:OrbitSlot):=dlog a (h.differentiableAt (by norm_num)) nh
  have EE : orbitD i (orbitD j (fun y=>Real.log (ρ y))) p=orbitD i (fun y=>orbitD j ρ y/ρ y) p :=
    directional_congr _ E
  simp only [orbitHess,Fin.sum_univ_two,EE,orbitD_ratio_rate h nh,Dlog]
  field_simp [nh]; ring

/-- The actual logarithmic Hessian of a nonvanishing scalar. The
rank-one term is essential in passing from the warped Ricci tensor
to the Bakry--Emery tensor on the base. -/
theorem orbitHess_log_eq {Q : OrbitPlane→OrbitMatrix} {ρ : OrbitPlane→ℝ} {p : OrbitPlane}
    (h : ContDiffAt ℝ 2 ρ p) (hn : ρ p≠0) (i j : OrbitSlot) :
    orbitHess Q (fun y=>Real.log (ρ y)) i j p =
      orbitHess Q ρ i j p/ρ p -
        orbitD i (fun y=>Real.log (ρ y)) p*orbitD j (fun y=>Real.log (ρ y)) p :=
  hess_log h hn i j

private theorem ricci_log {μ : ℝ} (hm : μ≠0) {k ρ : OrbitPlane→ℝ} {p : OrbitPlane}
    (hk : ContDiffAt ℝ 2 k p) (hr : ContDiffAt ℝ 2 ρ p) (nr : ρ p≠0) (i j : OrbitSlot) :
    WarpedChart.ricci (conformalBase μ k) ρ p (.inl i) (.inl j) =
      -(conformalLaplacian μ k p)*flatBaseEntry μ i j-
      orbitHess (conformalBase μ k) (fun y=>Real.log (ρ y)) i j p-
      orbitD i (fun y=>Real.log (ρ y)) p*orbitD j (fun y=>Real.log (ρ y)) p := by
  rw [WarpedChart.ricci_horizontal hr nr,conformal_base_ric hm hk,hess_log hr nr]
  unfold flatBaseEntry; ring

/-- Squared norm of the three-dimensional Hessian of an invariant scalar:
the angular slot contributes the last square, not zero. -/
def hessNorm (μ : ℝ) (k l f : OrbitPlane→ℝ) (p : OrbitPlane) :=
  (scale k p)^2*(sqnorm μ (fun i j=>orbitHess (conformalBase μ k) f i j p)+
    (conformalDot μ l f p)^2)

/-- The weighted plane formula is the full angularly invariant
Bochner identity: the curvature term uses the computed Ricci tensor
and the angular Hessian component remains in the norm. -/
theorem scalar_bochner {μ : ℝ} (hm : μ≠0) {k ρ f : OrbitPlane→ℝ} {p : OrbitPlane}
    (hk : ContDiffAt ℝ 2 k p) (hr : ContDiffAt ℝ 2 ρ p) (nr : ρ p≠0) (hf : ContDiffAt ℝ 3 f p) :
    let l:=fun y=>Real.log (ρ y)
    lap μ k l (gradSq μ k f) p/2 =
      hessNorm μ k l f p+(scale k p)^2*contract μ
        (fun i j=>WarpedChart.ricci (conformalBase μ k) ρ p (.inl i) (.inl j)) (d f p) (d f p)+
      scale k p*conformalDot μ f (lap μ k l f) p := by
  dsimp only
  have hl : ContDiffAt ℝ 2 (fun y=>Real.log (ρ y)) p:=hr.log nr
  have C:=commutator μ hk hl hf
  rw [←sub_eq_iff_eq_add]
  rw [C]
  unfold hessNorm
  have g00 : flatBaseEntry μ 0 0=μ^2:=rfl
  have g01 : flatBaseEntry μ 0 1=0:=rfl
  have g10 : flatBaseEntry μ 1 0=0:=rfl
  have g11 : flatBaseEntry μ 1 1=1:=rfl
  simp only [ricci_log hm hk hr nr,conformal_orbitHess hm (hk.differentiableAt (by norm_num)),dot_forms,
    dot,contract,sqnorm,d,dd,g00,g01,g10,g11]
  have S:=orbitD_comm_of_C2 (hf.of_le (by norm_num) : ContDiffAt ℝ 2 f p) 1 0
  rw [S]
  have Δ (z : OrbitPlane→ℝ): conformalLaplacian μ z p =
      μ⁻¹^2*orbitD 0 (orbitD 0 z) p+orbitD 1 (orbitD 1 z) p := rfl
  simp only [Δ]
  field_simp [hm]
  ring

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Bochner
