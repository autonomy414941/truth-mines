module

public import TruthMines.Results.SubextremalKerrHorizonGluing.GeneratorReparameterization
public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrHorizon

/-!
# Exact Kerr homothety under physical mass scaling

Simultaneously scaling the mass, spin parameter, ingoing time,
and radius gives the constant metric homothety. In particular
the horizon radius and the physical generator have their
correct dimensions.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Matrix Finset
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

def massDilation4 (lam : ℝ) (z : Vec4) : Vec4 :=
  mkVec4 (lam*z 0) (lam*z 1) (z 2) (z 3)

lemma massDilation4_smooth (lam : ℝ) : ContDiff ℝ smoothOrder (massDilation4 lam) := by
  have he : massDilation4 lam=(fun z=>(lam*z 0)•basisVec4 0+(lam*z 1)•basisVec4 1+
      z 2•basisVec4 2+z 3•basisVec4 3) := by
    funext z; ext i; fin_cases i <;> simp [massDilation4,basisVec4_apply]
  rw [he]
  exact (((((contDiff_const.mul (coordCLM4 0).contDiff).smul contDiff_const).add
    ((contDiff_const.mul (coordCLM4 1).contDiff).smul contDiff_const)).add
    ((coordCLM4 2).contDiff.smul contDiff_const)).add
    ((coordCLM4 3).contDiff.smul contDiff_const))

lemma massDilation4_jac (lam : ℝ) (z : Vec4) :
    jacobianMat4 (massDilation4 lam) z=Matrix.diagonal ![lam,lam,1,1] := by
  have hD (i j : Fin 4) : pderiv4 j (fun w=>lam*w i) z=lam*pderiv4 j (fun w=>w i) z :=
    pderiv4_const_mul (differentiableAt_coord4 i z) lam j
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jacobianMat4,massDilation4,hD,pderiv4_coord,Matrix.diagonal]

lemma massDilation4_det (lam : ℝ) (z : Vec4) :
    (jacobianMat4 (massDilation4 lam) z).det=lam^2 := by
  rw [massDilation4_jac,Matrix.det_diagonal]
  simp [Fin.prod_univ_four,pow_two]

lemma massDilation4_comp (lam μ : ℝ) (z : Vec4) :
    massDilation4 lam (massDilation4 μ z)=massDilation4 (lam*μ) z := by
  ext i; fin_cases i <;> simp [massDilation4,mul_assoc]

lemma massDilation4_stereo (lam : ℝ) (z : Vec4) :
    massDilation4 lam (stereoTransition4 z)=stereoTransition4 (massDilation4 lam z) := by
  ext i; fin_cases i <;> simp [massDilation4,stereoTransition4]

lemma kerrSigma_scale (lam a r y : ℝ) :
    kerrSigma (lam*a) (lam*r) y=lam^2*kerrSigma a r y := by unfold kerrSigma; ring

lemma kerrDelta_scale (lam M a r : ℝ) :
    kerrDelta (lam*M) (lam*a) (lam*r)=lam^2*kerrDelta M a r := by unfold kerrDelta; ring

theorem kerrMassHomothety (lam : ℝ) (hlam : 0<lam) (M a : ℝ) (b : Bool)
    {z : Vec4} (hz : 0<z 1) :
    pullbackSym2_4 (massDilation4 lam) (kerrIngoingPolarMetric4 b (lam*M) (lam*a)) z=
      lam^2•kerrIngoingPolarMetric4 b M a z := by
  have hσ : kerrSigma a (z 1) (stereoY b (z 2) (z 3))≠0 := by
    unfold kerrSigma
    exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos hz) (mul_nonneg (sq_nonneg _) (sq_nonneg _))).ne'
  rw [pullbackSym2_4,massDilation4_jac]
  rw [Matrix.diagonal_transpose]
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.smul_apply]
  have hp : (1+(z 2)^2+(z 3)^2:ℝ)≠0 := by positivity
  have hp' : (1+((z 2)^2+(z 3)^2):ℝ)≠0 := by positivity
  cases b <;> fin_cases i <;> fin_cases j <;>
    simp [kerrIngoingPolarMetric4,stereoSym2OfPolarData4,kerrIngoingPolarData4,massDilation4,kerrSigma_scale,kerrDelta_scale,smul_eq_mul] <;>
    field_simp [hlam.ne',hσ,hp,hp'] <;> ring

lemma kerrRadius_scale (lam : ℝ) (hlam : 0<lam) (M a : ℝ) :
    kerrOuterHorizonRadius (lam*M) (lam*a)=lam*kerrOuterHorizonRadius M a := by
  unfold kerrOuterHorizonRadius
  rw [show (lam*M)^2-(lam*a)^2=lam^2*(M^2-a^2) by ring,
    Real.sqrt_mul (sq_nonneg lam),Real.sqrt_sq hlam.le]
  ring

lemma kerrAngularVelocity_scale (lam : ℝ) (hlam : 0<lam) (M a : ℝ) :
    kerrHorizonAngularVelocity (lam*M) (lam*a)=kerrHorizonAngularVelocity M a/lam := by
  unfold kerrHorizonAngularVelocity
  rw [kerrRadius_scale _ hlam]
  have he : 2*(lam*M)*(lam*kerrOuterHorizonRadius M a)=lam^2*(2*M*kerrOuterHorizonRadius M a) := by ring
  rw [he]
  field_simp [hlam.ne'] <;> ring

lemma kerrSurfaceGravity_scale (lam : ℝ) (hlam : 0<lam) (M a : ℝ) :
    kerrSurfaceGravity (lam*M) (lam*a)=kerrSurfaceGravity M a/lam := by
  unfold kerrSurfaceGravity
  rw [show (lam*M)^2-(lam*a)^2=lam^2*(M^2-a^2) by ring,
    Real.sqrt_mul (sq_nonneg lam),Real.sqrt_sq hlam.le,kerrRadius_scale _ hlam]
  have he : 2*(lam*M)*(lam*kerrOuterHorizonRadius M a)=lam^2*(2*M*kerrOuterHorizonRadius M a) := by ring
  rw [he]
  field_simp [hlam.ne'] <;> ring

end TruthMines.SubextremalKerrHorizonGluing
