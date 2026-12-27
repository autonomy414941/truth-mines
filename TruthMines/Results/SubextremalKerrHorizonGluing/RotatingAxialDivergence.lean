module

public import TruthMines.Results.SubextremalKerrHorizonGluing.RotatingPulseMemory
public import TruthMines.Results.SubextremalKerrHorizonGluing.SphereIntegration

/-!
# Actual angular divergence of the rotation memory

In a regular stereographic frame the integrated antisymmetric
velocity is a scalar times the standard skew matrix. Its contribution
to the torsion primitive is the weighted rotated gradient of this
scalar. Evaluating this one-form on the axial vector field gives
precisely the two signed latitude operators in SignedAxialTransfer.
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Rotation

open TruthMines.BlackHoleUniqueness

def latitude (c : Bool) (p : Pt2) := stereoY c p.1 p.2

lemma latitude_smooth (c : Bool) : ContDiff ℝ smoothOrder (latitude c) :=
  (SmoothSphereFn.sphereOmega 2).smooth c

def radial (f : Pt2→ℝ) (p : Pt2) :=
  p.1*pderivX f p+p.2*pderivY f p

lemma radial_deriv {f : Pt2→ℝ} {p : Pt2} (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun t : ℝ=>f (t•p)) (radial f p) 1 := by
  have hi : HasDerivAt (fun t : ℝ=>t•p) p 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).smul_const p
  have h : HasFDerivAt f (fderiv ℝ f p) ((1:ℝ)•p) := by simpa using hf.hasFDerivAt
  change HasDerivAt (f ∘ fun t : ℝ=>t•p) (radial f p) 1
  simpa only [radial,fderiv_pt2_apply] using h.comp_hasDerivAt (1:ℝ) hi

lemma normSq2_radial (p : Pt2) (t : ℝ) : normSq2 (t•p)=t^2*normSq2 p := by
  simp [normSq2,Prod.smul_mk,smul_eq_mul]
  ring

lemma latitude_radial_deriv (c : Bool) (p : Pt2) :
    HasDerivAt (fun t : ℝ=>latitude c (t•p))
      (-4*poleSign c*normSq2 p/(1+normSq2 p)^2) 1 := by
  let N := normSq2 p
  have hn : 1+N≠0 := one_add_normSq2_ne_zero p
  have hN : HasDerivAt (fun t : ℝ=>t^2*N) (2*N) 1 := by
    simpa using ((hasDerivAt_id' (1:ℝ)).pow 2).mul_const N
  have hq := (((hasDerivAt_const (1:ℝ) (1:ℝ)).sub hN).const_mul (poleSign c)).div
    (hN.const_add 1) (by simpa using hn)
  convert hq using 1
  · funext t
    change poleSign c*(1-normSq2 (t•p))/(1+normSq2 (t•p))=_
    rw [normSq2_radial]
    rfl
  · simp only [id,Pi.sub_apply,one_pow,one_mul,zero_sub,N]
    field_simp [one_add_normSq2_ne_zero p]
    ring

lemma density_radial_deriv (p : Pt2) :
    HasDerivAt (fun t : ℝ=>roundAreaWeight2 (t•p))
      (-16*normSq2 p/(1+normSq2 p)^3) 1 := by
  let N := normSq2 p
  have hn : 1+N≠0 := one_add_normSq2_ne_zero p
  have hN : HasDerivAt (fun t : ℝ=>t^2*N) (2*N) 1 := by
    simpa using ((hasDerivAt_id' (1:ℝ)).pow 2).mul_const N
  have hq := (hasDerivAt_const (1:ℝ) (4:ℝ)).div
    ((hN.const_add 1).pow 2) (by simpa using pow_ne_zero 2 hn)
  convert hq using 1
  · funext t
    simp [roundAreaWeight2,normSq2_radial,N]
  · simp only [id,Pi.pow_apply,one_pow,one_mul,zero_mul,zero_sub,N]
    field_simp [one_add_normSq2_ne_zero p]
    ring

/-- The actual two components of minus the round weighted divergence
of half the antisymmetric memory matrix
`W * [[0,-1],[1,0]]`. -/
def axialMemoryX (c : Bool) (W : ℝ→ℝ) (p : Pt2) :=
  -pderivY (fun q=>roundAreaWeight2 q*W (latitude c q)) p/(2*roundAreaWeight2 p)

def axialMemoryY (c : Bool) (W : ℝ→ℝ) (p : Pt2) :=
  pderivX (fun q=>roundAreaWeight2 q*W (latitude c q)) p/(2*roundAreaWeight2 p)

def axialEvaluation (c : Bool) (W : ℝ→ℝ) (p : Pt2) :=
  -p.2*axialMemoryX c W p+p.1*axialMemoryY c W p

theorem axialEvaluation_eq {W : ℝ→ℝ} (hW : ContDiff ℝ ∞ W) (c : Bool) (p : Pt2) :
    axialEvaluation c W p=
      -poleSign c*AxialTransfer.axialOperator (-poleSign c) W (latitude c p) := by
  let z := latitude c p
  let N := normSq2 p
  let f := fun q=>roundAreaWeight2 q*W (latitude c q)
  have hf : DifferentiableAt ℝ f p := by
    exact (contDiff_roundAreaWeight2.differentiable (by simp [smoothOrder]) p).fun_mul
      ((hW.differentiable (by simp) z).comp p
        ((latitude_smooth c).differentiable (by simp [smoothOrder]) p))
  have hdW : HasDerivAt W (deriv W z) (latitude c ((1:ℝ)•p)) := by
    simpa only [one_smul,z] using (hW.differentiable (by simp) z).hasDerivAt
  have hd := hdW.comp (1:ℝ) (latitude_radial_deriv c p)
  have hprod := (density_radial_deriv p).fun_mul hd
  have hr := (radial_deriv hf).unique hprod
  have hr' : radial f p= -16*N/(1+N)^3*W z+
      roundAreaWeight2 p*(deriv W z*(-4*poleSign c*N/(1+N)^2)) := by
    simpa only [Function.comp_apply,one_smul,N,z,mul_comm,mul_left_comm,mul_assoc] using hr
  have he : axialEvaluation c W p=radial f p/(2*roundAreaWeight2 p) := by
    unfold axialEvaluation axialMemoryX axialMemoryY radial
    dsimp only [f]
    ring
  rw [he,hr']
  have hn : 1+N≠0 := one_add_normSq2_ne_zero p
  cases c <;>
    simp only [AxialTransfer.axialOperator,z,latitude,stereoY,poleSign,Bool.false_eq_true,
      ↓reduceIte,roundAreaWeight2,N,normSq2] <;>
    field_simp [one_add_normSq2_ne_zero p,hn] <;> ring

end TruthMines.SubextremalKerrHorizonGluing.Optics.Rotation
