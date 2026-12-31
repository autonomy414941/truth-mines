module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.CurvatureEnergy
import Mathlib.Tactic

/-! # Differential rules for the divergence-form metric operator

Proved by differentiating the fields on the open orbit chart. -/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity

namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

theorem dir_chain {v : OrbitPlane} {f : OrbitPlane→ℝ} {φ : ℝ→ℝ} {p : OrbitPlane} {t : ℝ}
    (hd : DifferentiableAt ℝ f p) (hφ : HasDerivAt φ t (f p)) :
    directional v (fun q=>φ (f q)) p = t*directional v f p := by
  have hh := (hφ.comp_hasFDerivAt p hd.hasFDerivAt).fderiv
  unfold directional
  change (fderiv ℝ (φ ∘ f) p) v = _
  rw [hh]
  rfl

theorem dd_chain {v : OrbitPlane} {f : OrbitPlane→ℝ} {φ φ' : ℝ→ℝ} {p : OrbitPlane} {t : ℝ}
    (hf : ContDiffAt ℝ 2 f p)
    (hφ : ∀ᶠ z in 𝓝 (f p), HasDerivAt φ (φ' z) z)
    (hφ' : HasDerivAt φ' t (f p)) :
    directional v (directional v (fun q=>φ (f q))) p =
      t*(directional v f p)^2+φ' (f p)*directional v (directional v f) p := by
  have hfd := hf.differentiableAt (by norm_num)
  have hdv := (directional_contDiffAt (n:=1) v hf).differentiableAt (by norm_num)
  have hh : directional v (fun q=>φ (f q)) =ᶠ[𝓝 p]
      fun q=>φ' (f q)*directional v f q := by
    filter_upwards [hf.eventually (by norm_num),hfd.continuousAt.tendsto.eventually hφ] with q hq hq'
    exact dir_chain (hq.differentiableAt (by norm_num)) hq'
  rw [directional_congr v hh,
      directional_mul_real v (a:=fun q=>φ' (f q)) (hφ'.differentiableAt.comp p hfd) hdv,dir_chain hfd hφ']
  ring

theorem dot_chain_right (μ : ℝ) (g : OrbitPlane→ℝ)
    {f : OrbitPlane→ℝ} {φ : ℝ→ℝ} {p : OrbitPlane} {t : ℝ}
    (hf : DifferentiableAt ℝ f p) (hφ : HasDerivAt φ t (f p)) :
    conformalDot μ g (fun q=>φ (f q)) p = t*conformalDot μ g f p := by
  unfold conformalDot dxConformal dyConformal
  rw [dir_chain hf hφ, dir_chain hf hφ]
  ring

theorem lap_chain (μ : ℝ) {f : OrbitPlane→ℝ} {φ φ' : ℝ→ℝ} {p : OrbitPlane} {t : ℝ}
    (hf : ContDiffAt ℝ 2 f p)
    (hφ : ∀ᶠ z in 𝓝 (f p), HasDerivAt φ (φ' z) z)
    (hφ' : HasDerivAt φ' t (f p)) :
    conformalLaplacian μ (fun q=>φ (f q)) p =
      t*conformalDot μ f f p + φ' (f p)*conformalLaplacian μ f p := by
  unfold conformalLaplacian conformalDot dxConformal dyConformal
  rw [dd_chain hf hφ hφ',dd_chain hf hφ hφ']
  ring

theorem div_expand (μ : ℝ) {ρ f : OrbitPlane→ℝ} {p : OrbitPlane}
    (hρ : DifferentiableAt ℝ ρ p) (hf : ContDiffAt ℝ 2 f p) :
    conformalDiv μ ρ f p = ρ p*conformalLaplacian μ f p+conformalDot μ ρ f p := by
  unfold conformalDiv conformalLaplacian conformalDot dxConformal dyConformal
  rw [directional_mul_real (directions 0) hρ
      ((directional_contDiffAt (n:=1) _ hf).differentiableAt (by norm_num)),
      directional_mul_real (directions 1) hρ
      ((directional_contDiffAt (n:=1) _ hf).differentiableAt (by norm_num))]
  ring

theorem dot_mul_left (μ : ℝ) {f g h : OrbitPlane→ℝ} {p : OrbitPlane}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    conformalDot μ (fun q=>f q*g q) h p =
      g p*conformalDot μ f h p + f p*conformalDot μ g h p := by
  unfold conformalDot dxConformal dyConformal
  rw [directional_mul_real (directions 0) hf hg,directional_mul_real (directions 1) hf hg]
  ring

theorem dot_comm (μ : ℝ) (f g : OrbitPlane→ℝ) (p : OrbitPlane) :
    conformalDot μ f g p = conformalDot μ g f p := by unfold conformalDot; ring

theorem lap_mul (μ : ℝ) {f g : OrbitPlane→ℝ} {p : OrbitPlane}
    (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) :
    conformalLaplacian μ (fun q=> f q*g q) p =
      g p*conformalLaplacian μ f p+f p*conformalLaplacian μ g p+2*conformalDot μ f g p := by
  have H (v : OrbitPlane) : directional v (directional v (fun q=> f q*g q)) p =
      g p*directional v (directional v f) p+f p*directional v (directional v g) p+
        2*(directional v f p)*(directional v g p) := by
    have F:=hf.differentiableAt (by norm_num); have G:=hg.differentiableAt (by norm_num)
    have DF:=(directional_contDiffAt (n:=1) v hf).differentiableAt (by norm_num)
    have DG:=(directional_contDiffAt (n:=1) v hg).differentiableAt (by norm_num)
    have h : directional v (fun q=> f q*g q) =ᶠ[𝓝 p]
        fun q=> directional v f q*g q+f q*directional v g q := by
      filter_upwards [hf.eventually (by norm_num),hg.eventually (by norm_num)] with q F G
      exact directional_mul_real v (F.differentiableAt (by norm_num)) (G.differentiableAt (by norm_num))
    rw [directional_congr v h,directional_add_real v (a:=fun q=>directional v f q*g q) (b:=fun q=>f q*directional v g q) (DF.mul G) (F.mul DG),
        directional_mul_real v DF G,directional_mul_real v F DG]
    ring
  unfold conformalLaplacian conformalDot dxConformal dyConformal
  rw [H,H]
  ring

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
