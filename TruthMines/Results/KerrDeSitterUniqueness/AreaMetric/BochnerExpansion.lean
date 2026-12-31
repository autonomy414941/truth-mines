module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.ConformalBochnerJets
import Mathlib.Tactic

/-! # Cancellation of the third derivatives in the weighted Bochner formula -/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Bochner

private theorem d_laplacian {μ : ℝ} {f : OrbitPlane→ℝ} {p : OrbitPlane} (h : ContDiffAt ℝ 3 f p) :
    DifferentiableAt ℝ (conformalLaplacian μ f) p := by
  have D (j:OrbitSlot) : DifferentiableAt ℝ (orbitD j (orbitD j f)) p :=
    (directional_contDiffAt (n:=1) (planarBasis j)
      (directional_contDiffAt (n:=2) (planarBasis j) h)).differentiableAt (by norm_num)
  exact ((D 0).const_mul (μ⁻¹^2)).add (D 1)

private theorem d_gradSq (μ : ℝ) {k f : OrbitPlane→ℝ} {p : OrbitPlane}
    (hk : DifferentiableAt ℝ k p) (hf : ContDiffAt ℝ 2 f p) (a : OrbitSlot) :
    orbitD a (gradSq μ k f) p = scale k p*(
      (-2*d k p a)*dot μ (d f p) (d f p)+2*dot μ (dd f p a) (d f p)) := by
  have da : DifferentiableAt ℝ (scale k) p:=(hasDerivAt_scaleScalar _).differentiableAt.comp p hk
  have dp : DifferentiableAt ℝ (conformalDot μ f f) p:=(cd_dot μ (n:=1) hf hf).differentiableAt (by norm_num)
  have H:=directional_mul_real (planarBasis a) (a:=scale k) (b:=conformalDot μ f f) da dp
  change orbitD a (gradSq μ k f) p=orbitD a (scale k) p*conformalDot μ f f p+scale k p*orbitD a (conformalDot μ f f) p at H
  rw [H,d_scale hk,d_dot μ hf hf,dot_forms μ f f]
  unfold dot d; ring

private theorem d_lap (μ : ℝ) {k l f : OrbitPlane→ℝ} {p : OrbitPlane}
    (hk : DifferentiableAt ℝ k p) (hl : ContDiffAt ℝ 2 l p) (hf : ContDiffAt ℝ 3 f p) (a : OrbitSlot) :
    orbitD a (lap μ k l f) p = scale k p*(
      (-2*d k p a)*(conformalLaplacian μ f p+dot μ (d l p) (d f p))+
      orbitD a (conformalLaplacian μ f) p+dot μ (dd l p a) (d f p)+dot μ (d l p) (dd f p a)) := by
  have h2 : ContDiffAt ℝ 2 f p:=hf.of_le (by norm_num)
  have da : DifferentiableAt ℝ (scale k) p:=(hasDerivAt_scaleScalar _).differentiableAt.comp p hk
  have ds:=d_laplacian (μ:=μ) hf
  have dt : DifferentiableAt ℝ (conformalDot μ l f) p:=(cd_dot μ (n:=1) hl h2).differentiableAt (by norm_num)
  have D:=directional_add_real (planarBasis a) (a:=conformalLaplacian μ f) (b:=conformalDot μ l f) ds dt
  have H:=directional_mul_real (planarBasis a) (a:=scale k) (b:=fun q=>conformalLaplacian μ f q+conformalDot μ l f q) da (ds.add dt)
  change orbitD a (lap μ k l f) p=orbitD a (scale k) p*_+scale k p*directional (planarBasis a) _ p at H
  rw [H,D]
  change orbitD a (scale k) p*(conformalLaplacian μ f p+conformalDot μ l f p)+
    scale k p*(orbitD a (conformalLaplacian μ f) p+orbitD a (conformalDot μ l f) p)=_
  rw [d_scale hk,d_dot μ hl h2,dot_forms μ l f]
  unfold d; ring

/-- Exact chart expansion of half the Laplacian of the metric gradient
norm minus its pairing with the gradient of the weighted Laplacian. -/
theorem commutator (μ : ℝ) {k l f : OrbitPlane→ℝ} {p : OrbitPlane}
    (hk : ContDiffAt ℝ 2 k p) (hl : ContDiffAt ℝ 2 l p) (hf : ContDiffAt ℝ 3 f p) :
    lap μ k l (gradSq μ k f) p/2-scale k p*conformalDot μ f (lap μ k l f) p =
      (scale k p)^2*(sqnorm μ (dd f p)-contract μ (dd l p) (d f p) (d f p)-
        4*contract μ (dd f p) (d k p) (d f p)+
        2*dot μ (d k p) (d f p)*(conformalLaplacian μ f p+dot μ (d l p) (d f p))+
        (2*dot μ (d k p) (d k p)-conformalLaplacian μ k p-dot μ (d l p) (d k p))*dot μ (d f p) (d f p)) := by
  have dk:=hk.differentiableAt (by norm_num)
  have h2 : ContDiffAt ℝ 2 f p:=hf.of_le (by norm_num)
  have DP (i:OrbitSlot):=d_gradSq μ dk h2 i
  have DL (i:OrbitSlot):=d_lap μ dk hl hf i
  have P (i:OrbitSlot):=d_dot μ h2 h2 i
  have K (i:OrbitSlot):=d_scale dk i
  have LP:=lap_mul μ (f:=scale k) (g:=conformalDot μ f f) (scale_C hk) (cd_dot μ (n:=2) hf hf)
  change conformalLaplacian μ (gradSq μ k f) p=_ at LP
  change scale k p*(conformalLaplacian μ (gradSq μ k f) p+conformalDot μ l (gradSq μ k f) p)/2-_=_
  rw [LP,lap_scale μ hk,lap_conformalDot_self μ hf]
  simp only [dot_forms,dot,contract,sqnorm,d,DP,DL,P,K,dd]
  rw [orbitD_comm_of_C2 h2 1 0]
  ring

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Bochner
