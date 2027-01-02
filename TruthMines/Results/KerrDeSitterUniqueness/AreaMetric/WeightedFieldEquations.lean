module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.WeightedCalculus
import Mathlib.Tactic

/-! # The weighted scalar and twist equations before radius rescaling -/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

/-- The drift Laplacian before multiplication by the inverse conformal scale. -/
def drift (μ : ℝ) (ρ f : OrbitPlane→ℝ) (p : OrbitPlane) : ℝ :=
  conformalLaplacian μ f p + conformalDot μ ρ f p / ρ p

theorem div_eq_drift (μ : ℝ) {ρ f : OrbitPlane→ℝ} {p : OrbitPlane}
    (hρ : DifferentiableAt ℝ ρ p) (hf : ContDiffAt ℝ 2 f p) (hn : ρ p≠0) :
    conformalDiv μ ρ f p = ρ p*drift μ ρ f p := by
  rw [div_expand μ hρ hf]
  unfold drift
  field_simp [hn]

theorem drift_chain (μ : ℝ) (ρ : OrbitPlane→ℝ) {f : OrbitPlane→ℝ} {φ φ' : ℝ→ℝ}
    {p : OrbitPlane} {t : ℝ} (hf : ContDiffAt ℝ 2 f p)
    (hφ : ∀ᶠ z in 𝓝 (f p), HasDerivAt φ (φ' z) z) (hφ' : HasDerivAt φ' t (f p)) :
    drift μ ρ (fun q=>φ (f q)) p =
      t*conformalDot μ f f p+φ' (f p)*drift μ ρ f p := by
  unfold drift
  rw [lap_chain μ hf hφ hφ',dot_chain_right μ ρ (hf.differentiableAt (by norm_num))
    (hφ.self_of_nhds)]
  ring

theorem drift_mul (μ : ℝ) (ρ : OrbitPlane→ℝ) {f g : OrbitPlane→ℝ} {p : OrbitPlane}
    (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) :
    drift μ ρ (fun q=>f q*g q) p =
      g p*drift μ ρ f p+f p*drift μ ρ g p+2*conformalDot μ f g p := by
  unfold drift
  rw [lap_mul μ hf hg, dot_comm μ ρ _, dot_mul_left μ (hf.differentiableAt (by norm_num))
    (hg.differentiableAt (by norm_num)),dot_comm μ f ρ,dot_comm μ g ρ]
  ring

theorem warpedLap_eq_drift {μ : ℝ} {F : Fields} {f : OrbitPlane→ℝ} {p : OrbitPlane}
    (hU : DifferentiableAt ℝ F.lapse p) (hV : DifferentiableAt ℝ F.axial p)
    (hρ : orbitRadius F p ≠ 0) (hf : ContDiffAt ℝ 2 f p) :
    warpedLap μ F f p = drift μ (orbitRadius F) f p / areaScale F p := by
  unfold warpedLap
  rw [div_eq_drift μ (ρ:=orbitRadius F) (hU.mul hV) hf hρ]
  field_simp [hρ,(Real.exp_pos (2*F.k p)).ne',areaScale]

abbrev logRadius (F : Fields) (p : OrbitPlane) := Real.log (F.axial p)

theorem logRadius_drift {μ Λ : ℝ} {F : Fields} {Ω : Set OrbitPlane}
    (hΩ : IsOpen Ω) (hF : F.Solves μ Λ Ω) {p : OrbitPlane} (hp : p ∈ Ω) :
    drift μ (orbitRadius F) (logRadius F) p =
      -Λ*Real.exp (2*F.conformal p) - conformalDot μ F.twist F.twist p / (2*(F.axial p)^4) := by
  obtain ⟨u,v⟩:=hF.positive p hp
  have U:=hF.Ureg.contDiffAt (hΩ.mem_nhds hp)
  have V:=hF.Vreg.contDiffAt (hΩ.mem_nhds hp)
  have raw:=hF.equationV p hp
  unfold conformalEqV at raw
  have loglaw : ∀ᶠ z in 𝓝 (F.axial p), HasDerivAt Real.log z⁻¹ z := by
    filter_upwards [eventually_ne_nhds v.ne'] with z hz
    exact Real.hasDerivAt_log hz
  unfold logRadius
  rw [drift_chain μ (orbitRadius F) (φ':=fun z:ℝ=>z⁻¹) V loglaw (hasDerivAt_inv v.ne')]
  unfold drift orbitRadius
  rw [dot_mul_left μ (U.differentiableAt (by norm_num)) (V.differentiableAt (by norm_num))]
  field_simp [u.ne',v.ne'] at raw ⊢
  linear_combination raw

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
