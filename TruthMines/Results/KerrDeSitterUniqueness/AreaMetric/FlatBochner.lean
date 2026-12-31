module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.AreaHessian
import Mathlib.Tactic

/-! # Bochner calculation in the constant-modulus conformal coordinates

The third derivatives in the flat Bochner identity cancel by Schwarz's
theorem on a germ; no independent derivative or curvature variables are
introduced. -/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

theorem orbitD_linear (c : ℝ) {f g : OrbitPlane→ℝ} {p : OrbitPlane} (df : DifferentiableAt ℝ f p)
    (dg : DifferentiableAt ℝ g p) (i : OrbitSlot) :
    orbitD i (fun y=>c*f y+g y) p=c*orbitD i f p+orbitD i g p := by
  let v:=planarBasis i
  change directional v _ p=_
  rw [directional_add_real v (a:=fun y=>c*f y) (b:=g) (df.const_mul c) dg,
    directional_mul_real v (a:=fun _=>c) (b:=f) (differentiableAt_const c) df,directional_const]
  change 0*f p+c*orbitD i f p+orbitD i g p=_
  ring

theorem conformalLap_linear (μ c : ℝ) {f g : OrbitPlane→ℝ} {p : OrbitPlane}
    (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) :
    conformalLaplacian μ (fun x=>c*f x+g x) p = c*conformalLaplacian μ f p+conformalLaplacian μ g p := by
  have h (i:OrbitSlot) :
      orbitD i (orbitD i (fun y=>c*f y+g y)) p=c*orbitD i (orbitD i f) p+orbitD i (orbitD i g) p := by
    have eq : orbitD i (fun y=>c*f y+g y)=ᶠ[𝓝 p] fun y=>c*orbitD i f y+orbitD i g y := by
      filter_upwards [hf.eventually (by norm_num),hg.eventually (by norm_num)] with y f g
      exact orbitD_linear c (f.differentiableAt (by norm_num)) (g.differentiableAt (by norm_num)) i
    calc _=orbitD i (fun y=>c*orbitD i f y+orbitD i g y) p:=directional_congr _ eq
         _=_:=orbitD_linear c ((directional_contDiffAt (n:=1) (planarBasis i) hf).differentiableAt (by norm_num))
                      ((directional_contDiffAt (n:=1) (planarBasis i) hg).differentiableAt (by norm_num)) i
  change μ⁻¹^2*orbitD 0 (orbitD 0 _) p+orbitD 1 (orbitD 1 _) p=
    c*(μ⁻¹^2*orbitD 0 (orbitD 0 f) p+orbitD 1 (orbitD 1 f) p)+(μ⁻¹^2*orbitD 0 (orbitD 0 g) p+orbitD 1 (orbitD 1 g) p)
  rw [h,h]; ring

theorem drift_linear (μ c : ℝ) (ρ : OrbitPlane→ℝ) {f g : OrbitPlane→ℝ} {p : OrbitPlane}
    (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) :
    drift μ ρ (fun x=>c*f x+g x) p = c*drift μ ρ f p+drift μ ρ g p := by
  have E (i:OrbitSlot):=orbitD_linear c (hf.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num)) i
  have D : conformalDot μ ρ (fun x=>c*f x+g x) p=c*conformalDot μ ρ f p+conformalDot μ ρ g p := by
    change μ⁻¹^2*(orbitD 0 ρ p*orbitD 0 (fun x=>c*f x+g x) p)+orbitD 1 ρ p*orbitD 1 (fun x=>c*f x+g x) p=
      c*(μ⁻¹^2*(orbitD 0 ρ p*orbitD 0 f p)+orbitD 1 ρ p*orbitD 1 f p)+(μ⁻¹^2*(orbitD 0 ρ p*orbitD 0 g p)+orbitD 1 ρ p*orbitD 1 g p)
    rw [E,E]; ring
  unfold drift
  rw [conformalLap_linear μ c hf hg,D]; ring

private theorem third_perm {f : OrbitPlane→ℝ} {p : OrbitPlane} (h : ContDiffAt ℝ 3 f p) (i j : OrbitSlot) :
    orbitD i (orbitD j (orbitD j f)) p = orbitD j (orbitD j (orbitD i f)) p := by
  have dj : ContDiffAt ℝ 2 (orbitD j f) p := directional_contDiffAt (n:=2) (planarBasis j) h
  rw [orbitD_comm_of_C2 dj i j]
  apply directional_congr
  filter_upwards [h.eventually (by norm_num)] with y hy
  exact orbitD_comm_of_C2 (hy.of_le (by norm_num)) i j

theorem orbitD_conformalLap (μ : ℝ) {f : OrbitPlane→ℝ} {p : OrbitPlane}
    (h : ContDiffAt ℝ 3 f p) (i : OrbitSlot) :
    orbitD i (conformalLaplacian μ f) p=conformalLaplacian μ (orbitD i f) p := by
  have df (j : OrbitSlot) : DifferentiableAt ℝ (orbitD j (orbitD j f)) p :=
    (directional_contDiffAt (n:=1) (planarBasis j) (directional_contDiffAt (n:=2) (planarBasis j) h)).differentiableAt (by norm_num)
  change orbitD i (fun y=>μ⁻¹^2*orbitD 0 (orbitD 0 f) y+orbitD 1 (orbitD 1 f) y) p=_
  rw [orbitD_linear _ (df 0) (df 1),third_perm h i 0,third_perm h i 1]
  rfl

/-- Flat Bochner formula for the genuine second and third derivatives
in both orbit directions, with the rectangular conformal modulus. -/
theorem lap_conformalDot_self (μ : ℝ) {f : OrbitPlane→ℝ} {p : OrbitPlane}
    (h : ContDiffAt ℝ 3 f p) :
    conformalLaplacian μ (conformalDot μ f f) p =
      2*conformalDot μ f (conformalLaplacian μ f) p+
      2*(μ⁻¹^2*conformalDot μ (orbitD 0 f) (orbitD 0 f) p+
        conformalDot μ (orbitD 1 f) (orbitD 1 f) p) := by
  have d(i:OrbitSlot) : ContDiffAt ℝ 2 (orbitD i f) p:=directional_contDiffAt (n:=2) (planarBasis i) h
  have H:=conformalLap_linear μ (μ⁻¹^2) (f:=fun x=>orbitD 0 f x*orbitD 0 f x) (g:=fun x=>orbitD 1 f x*orbitD 1 f x)
    ((d 0).mul (d 0)) ((d 1).mul (d 1))
  change conformalLaplacian μ (conformalDot μ f f) p=_ at H
  rw [H,lap_mul μ (d 0) (d 0),lap_mul μ (d 1) (d 1)]
  have D : conformalDot μ f (conformalLaplacian μ f) p =
      μ⁻¹^2*(orbitD 0 f p*conformalLaplacian μ (orbitD 0 f) p)+orbitD 1 f p*conformalLaplacian μ (orbitD 1 f) p := by
    change μ⁻¹^2*(orbitD 0 f p*orbitD 0 (conformalLaplacian μ f) p)+orbitD 1 f p*orbitD 1 (conformalLaplacian μ f) p=_
    rw [orbitD_conformalLap μ h,orbitD_conformalLap μ h]
  rw [D]; ring

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
