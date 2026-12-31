module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.FlatBochner
import Mathlib.Tactic

/-! # Actual first and second jets in the conformal Bochner identity -/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Bochner

abbrev CoV := OrbitSlot → ℝ
abbrev Mat := OrbitSlot → CoV
abbrev d (f : OrbitPlane→ℝ) (p : OrbitPlane) : CoV := fun i=>orbitD i f p
abbrev dd (f : OrbitPlane→ℝ) (p : OrbitPlane) : Mat := fun i j=>orbitD i (orbitD j f) p

def dot (μ : ℝ) (u v : CoV) : ℝ:=μ⁻¹^2*(u 0*v 0)+u 1*v 1
def contract (μ : ℝ) (B : Mat) (u v : CoV) : ℝ:=dot μ u (fun i=>dot μ (B i) v)
def sqnorm (μ : ℝ) (B : Mat) : ℝ:=μ⁻¹^2*dot μ (B 0) (B 0)+dot μ (B 1) (B 1)

theorem dot_forms (μ : ℝ) (f g : OrbitPlane→ℝ) (p : OrbitPlane) :
    conformalDot μ f g p=dot μ (d f p) (d g p) := rfl

theorem cd_dot (μ : ℝ) {f g : OrbitPlane→ℝ} {p : OrbitPlane} {n : ℕ∞ω}
    (hf : ContDiffAt ℝ (n+1) f p) (hg : ContDiffAt ℝ (n+1) g p) :
    ContDiffAt ℝ n (conformalDot μ f g) p := by
  have x := (directional_contDiffAt (n:=n) (planarBasis 0) hf).mul (directional_contDiffAt (n:=n) (planarBasis 0) hg)
  have y := (directional_contDiffAt (n:=n) (planarBasis 1) hf).mul (directional_contDiffAt (n:=n) (planarBasis 1) hg)
  exact (contDiffAt_const.mul x).add y

theorem d_dot (μ : ℝ) {f g : OrbitPlane→ℝ} {p : OrbitPlane}
    (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) (i : OrbitSlot) :
    orbitD i (conformalDot μ f g) p =
      dot μ (dd f p i) (d g p)+dot μ (d f p) (dd g p i) := by
  have df (j:OrbitSlot) : DifferentiableAt ℝ (orbitD j f) p:=
    (directional_contDiffAt (n:=1) (planarBasis j) hf).differentiableAt (by norm_num)
  have dg (j:OrbitSlot) : DifferentiableAt ℝ (orbitD j g) p:=
    (directional_contDiffAt (n:=1) (planarBasis j) hg).differentiableAt (by norm_num)
  have E (j:OrbitSlot) : orbitD i (fun y=>orbitD j f y*orbitD j g y) p =
      dd f p i j*d g p j+d f p j*dd g p i j:=directional_mul_real _ (df j) (dg j)
  change orbitD i (fun y=>μ⁻¹^2*(orbitD 0 f y*orbitD 0 g y)+orbitD 1 f y*orbitD 1 g y) p=_
  rw [orbitD_linear (μ⁻¹^2) (f:=fun y=>orbitD 0 f y*orbitD 0 g y) (g:=fun y=>orbitD 1 f y*orbitD 1 g y)
    ((df 0).mul (dg 0)) ((df 1).mul (dg 1)),E,E]
  unfold dot; ring

def scale (k : OrbitPlane→ℝ) (p : OrbitPlane) := Real.exp (-2*k p)
def lap (μ : ℝ) (k l f : OrbitPlane→ℝ) (p : OrbitPlane) :=
  scale k p*(conformalLaplacian μ f p+conformalDot μ l f p)

def gradSq (μ : ℝ) (k f : OrbitPlane→ℝ) (p : OrbitPlane) := scale k p*conformalDot μ f f p

theorem scale_C {k : OrbitPlane→ℝ} {p : OrbitPlane} {n : ℕ∞ω}
    (hk : ContDiffAt ℝ n k p) : ContDiffAt ℝ n (scale k) p :=
  (contDiffAt_const.mul hk).exp

theorem hasDerivAt_scaleScalar (s : ℝ) : HasDerivAt (fun z:ℝ=>Real.exp (-2*z)) (-2*Real.exp (-2*s)) s := by
  convert (((hasDerivAt_id s).const_mul (-2:ℝ)).exp) using 1 <;> simp [mul_comm]

theorem d_scale {k : OrbitPlane→ℝ} {p : OrbitPlane} (hk : DifferentiableAt ℝ k p) (i : OrbitSlot) :
    orbitD i (scale k) p=(-2*scale k p)*orbitD i k p:=dir_chain (v:=planarBasis i) hk (hasDerivAt_scaleScalar _)

theorem lap_scale (μ : ℝ) {k : OrbitPlane→ℝ} {p : OrbitPlane} (hk : ContDiffAt ℝ 2 k p) :
    conformalLaplacian μ (scale k) p=scale k p*(4*conformalDot μ k k p-2*conformalLaplacian μ k p) := by
  have d2 : HasDerivAt (fun z:ℝ=> -2*Real.exp (-2*z)) (4*Real.exp (-2*k p)) (k p) := by
    convert (hasDerivAt_scaleScalar (k p)).const_mul (-2:ℝ) using 1 <;> ring
  have H:=lap_chain μ (φ':=fun z:ℝ=> -2*Real.exp (-2*z)) hk (Filter.Eventually.of_forall hasDerivAt_scaleScalar) d2
  change conformalLaplacian μ (scale k) p=(4*scale k p)*conformalDot μ k k p+(-2*scale k p)*conformalLaplacian μ k p at H
  rw [H]; ring

theorem lap_identifies_warped {F : Fields} {p : OrbitPlane} {μ : ℝ} {f : OrbitPlane→ℝ}
    (hU : DifferentiableAt ℝ F.lapse p) (hV : DifferentiableAt ℝ F.axial p)
    (hn : orbitRadius F p ≠ 0) (hf : ContDiffAt ℝ 2 f p) :
    lap μ F.k (fun y=>Real.log (orbitRadius F y)) f p=warpedLap μ F f p := by
  have dρ : DifferentiableAt ℝ (orbitRadius F) p:=hU.mul hV
  have H:=dot_chain_right μ f dρ (Real.hasDerivAt_log hn)
  rw [warpedLap_eq_drift hU hV hn hf]
  unfold lap
  rw [dot_comm μ (fun y=>Real.log (orbitRadius F y)) f,H,dot_comm μ f (orbitRadius F)]
  unfold scale drift areaScale
  rw [show -(2:ℝ)*F.k p=-(2*F.k p) by ring,Real.exp_neg]
  ring

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Bochner
