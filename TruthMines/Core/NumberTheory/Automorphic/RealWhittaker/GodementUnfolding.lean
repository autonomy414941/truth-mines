module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.GodementSection
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.GenuineConvergence
/-! # Absolutely convergent Gaussian unfolding of the actual Jacquet integral

In the strict real chamber, the Gaussian inducing-section realization may be
integrated over the entire long-cell Jacquet integral and its order exchanged.
Absolute integrability is derived from the already evaluated section at the
real part of the spectral parameter, not assumed as a Fubini hypothesis. -/
@[expose] public section
noncomputable section
open MeasureTheory Matrix
open TruthMines.Core.LinearAlgebra TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open scoped BigOperators Matrix
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}

def spectralReal (a:Fin n→ℂ)(i:Fin n):ℂ:=(a i).re

private theorem nu_real (a:Fin (n+1)→ℂ)(i:Fin n):
    godementNu (spectralReal a) i=((godementNu a i).re:ℂ):=by
  simp [godementNu,spectralReal]

theorem nu_positive_of_chamber (a:Fin (n+1)→ℂ)(ha:StrictAnti (fun i=>(a i).re))(i:Fin n):
    0<(godementNu a i).re:=by
  have h: (0:Fin (n+1)) < i.castSucc.rev:=by
    change 0 < n+1-(i.val+1)
    omega
  have d:=ha h
  simp only [godementNu,Complex.sub_re,Complex.add_re,Complex.one_re]
  linarith

private theorem real_row_norm (M:Gn n ℝ)(i:Fin n)(z:ℂ)(p:ℝ×(Fin i.val→ℝ)):
    (‖originalGodementRow M i z p‖:ℂ)=originalGodementRow M i (z.re:ℂ) p:=by
  unfold originalGodementRow
  rw [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  simp only [Complex.ofReal_mul,Complex.ofReal_exp]

theorem godementSectionKernel_real_norm (M:Gn (n+1) ℝ)(a:Fin (n+1)→ℂ)(p:GodementRows n):
    (‖godementSectionKernel M a p‖:ℂ)=godementSectionKernel M (spectralReal a) p:=by
  unfold godementSectionKernel
  simp only [norm_prod,Complex.ofReal_prod,real_row_norm,nu_real]

private theorem root_det (x:UpperCoordinates n):(rootChart n x).val.val.det=1:=by
  let u:=Unitriangular.ofUpper x
  change u.toMatrix.det=1
  have hup:u.toMatrix.IsUpperTriangular:=fun _ _ h=>u.below_diag_zero h
  rw [Matrix.det_of_isUpperTriangular hup]
  simp

private theorem continuous_section_at_root (a:Fin (n+1)→ℂ)(g:Gn (n+1) ℝ):
    Continuous fun z:UpperCoordinates (n+1)×GodementRows n=>
      godementSectionKernel ((rootChart (n+1) z.1).val*g) a z.2:=by
  let G:=fun z:UpperCoordinates (n+1)×GodementRows n=>(rootChart (n+1) z.1).val*g
  have cg:Continuous fun z=>(G z).val:=
    ((continuous_rootMatrix (n+1)).comp continuous_fst).matrix_mul continuous_const
  have cp (i:Fin n) (j:Fin (n+1)):Continuous fun z:UpperCoordinates (n+1)×GodementRows n=>
      prefixCoefficients i.castSucc (z.2 i).2 (Real.exp (z.2 i).1) j:=by
    unfold prefixCoefficients
    split_ifs <;> fun_prop
  have cw (i:Fin n) (j:Fin (n+1)):Continuous fun z:UpperCoordinates (n+1)×GodementRows n=>
      (prefixCoefficients i.castSucc (z.2 i).2 (Real.exp (z.2 i).1) ᵥ* (G z).val) j:=by
    change Continuous fun z=>∑k:Fin (n+1),_ * (G z).val k j
    exact continuous_finsetSum _ (fun k _=>(cp i k).mul (cg.matrix_elem k j))
  unfold godementSectionKernel originalGodementRow
  apply continuous_finsetProd;intro i _
  apply Continuous.mul
  · fun_prop
  · apply Complex.continuous_ofReal.comp
    apply Real.continuous_exp.comp
    exact continuous_const.mul (continuous_finsetSum _ (fun j _=>(cw i j).pow 2))

private theorem root_inverse_character_continuous (n:ℕ):
    Continuous fun x:UpperCoordinates n=>(((realGenericCharacter n (rootChart n x))⁻¹:Circle):ℂ):=by
  have hu:Continuous (fun x:UpperCoordinates n=>StandardCharacter.simpleRootSum (rootChart n x)):=by
    unfold StandardCharacter.simpleRootSum
    exact continuous_finsetSum _ (fun p _=>(continuous_rootMatrix n).matrix_elem p.1 p.2)
  exact continuous_subtype_val.comp ((Real.continuous_fourierChar.comp hu).inv)

/-- The tensor of the true Jacquet phase with the rectangular Gaussian
section, in ordinary Lebesgue coordinates on the two actual matrix groups. -/
def godementJacquetKernel (a:Fin (n+1)→ℂ)(g:Gn (n+1) ℝ)
    (z:UpperCoordinates (n+1)×GodementRows n):ℂ:=
  godementSectionKernel ((rootChart (n+1) z.1).val*g) a z.2*
    (((realGenericCharacter (n+1) (rootChart (n+1) z.1))⁻¹:Circle):ℂ)

private theorem integral_section_norm (a:Fin (n+1)→ℂ)(ha:StrictAnti (fun i=>(a i).re))
    (g:Gn (n+1) ℝ):
    ∃C:ℝ,∀x:UpperCoordinates (n+1),
      (∫p:GodementRows n,‖godementSectionKernel ((rootChart (n+1) x).val*g) a p‖)=
        C*‖jacquetIntegrand (spectralReal a) g x‖:=by
  let b:=spectralReal a
  have hb:StrictAnti (fun i=>(b i).re):=ha
  let D:ℂ:=((|g.val.det|:ℝ):ℂ)^godementExponent b (Fin.last n)
  let w:ℂ:=2^n*D
  let gamma:=∏i:Fin n,Complex.Gammaℝ (godementNu b i)
  have pos : 0 < |g.val.det| :=by
    rw [←flagPivot_prod];exact Finset.prod_pos (fun i _=>flagPivot_pos g i)
  have wn:w≠0:=mul_ne_zero (pow_ne_zero _ (by norm_num))
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr pos.ne')))
  refine ⟨‖gamma/w‖,?_⟩
  intro x
  let M:=(rootChart (n+1) x).val*g
  have hd:M.val.det=g.val.det:=by
    change (((rootChart (n+1) x).val.val)*g.val).det=_
    rw [Matrix.det_mul,root_det,one_mul]
  have H:=(godement_spherical_section M b (nu_positive_of_chamber b hb)).2
  rw [hd] at H
  have mass:(((∫p:GodementRows n,‖godementSectionKernel M a p‖):ℝ):ℂ)=
      gamma/w*sphericalVector b (Gn.w0 (n+1) ℝ*M):=by
    rw [←integral_complex_ofReal]
    simp_rw [godementSectionKernel_real_norm]
    rw [show gamma/w*sphericalVector b (Gn.w0 (n+1) ℝ*M)=
           (gamma*sphericalVector b (Gn.w0 (n+1) ℝ*M))/w by ring]
    apply (eq_div_iff wn).mpr
    calc
      _= (2^n*(∫p:GodementRows n,godementSectionKernel M b p))*D:=by dsimp only [w,b];ring
      _=_:=H
  have h:=congrArg norm mass
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _=>norm_nonneg _)),norm_mul] at h
  simpa only [jacquetIntegrand,norm_mul,Circle.norm_coe,mul_one,mul_assoc] using h

/-- Joint integrability of all unipotent and Godement coordinates
simultaneously, in the sharp strict chamber and at arbitrary group elements. -/
theorem godementJacquetKernel_integrable (a:Fin (n+1)→ℂ)(ha:StrictAnti (fun i=>(a i).re))
    (g:Gn (n+1) ℝ):Integrable (godementJacquetKernel a g):=by
  let F:=godementJacquetKernel a g
  have cont:Continuous F:=(continuous_section_at_root a g).mul
    ((root_inverse_character_continuous (n+1)).comp continuous_fst)
  apply (integrable_prod_iff cont.aestronglyMeasurable).mpr
  constructor
  · apply Filter.Eventually.of_forall;intro x
    change Integrable (fun p:GodementRows n=>godementSectionKernel ((rootChart (n+1) x).val*g) a p*
      (((realGenericCharacter (n+1) (rootChart (n+1) x))⁻¹:Circle):ℂ))
    exact ((godement_spherical_section ((rootChart (n+1) x).val*g) a (nu_positive_of_chamber a ha)).1).mul_const _
  · obtain ⟨C,hC⟩:=integral_section_norm a ha g
    have hb:StrictAnti (fun i=>((spectralReal a) i).re):=ha
    have T:=((realJacquet_converges (spectralReal a) hb g).1.norm).const_mul C
    apply T.congr
    filter_upwards with x
    simp only [F,godementJacquetKernel,norm_mul,Circle.norm_coe,mul_one,hC]

/-- Swapping the long-cell integral with the Gaussian section is now an
equality of absolutely convergent integrals, with no formal analytic continuation.
It applies to each actual real invertible matrix. -/
theorem gaussian_unfolds_jacquet (a:Fin (n+1)→ℂ)(ha:StrictAnti (fun i=>(a i).re))
    (g:Gn (n+1) ℝ):
    (2^n*(∫p:GodementRows n,∫x:UpperCoordinates (n+1),godementJacquetKernel a g (x,p)))*
      ((|g.val.det|:ℝ):ℂ)^godementExponent a (Fin.last n)=
      (∏i:Fin n,Complex.Gammaℝ (godementNu a i))*sphericalJacquet a g:=by
  let F:=godementJacquetKernel a g
  have hF:=godementJacquetKernel_integrable a ha g
  have swap:(∫p:GodementRows n,∫x:UpperCoordinates (n+1),F (x,p))=
      ∫x:UpperCoordinates (n+1),∫p:GodementRows n,F (x,p):=by
    rw [←integral_prod_symm F hF,integral_prod F hF]
  rw [swap]
  let c:=((|g.val.det|:ℝ):ℂ)^godementExponent a (Fin.last n)
  let gam:=∏i:Fin n,Complex.Gammaℝ (godementNu a i)
  change (2^n*(∫x:UpperCoordinates (n+1),∫p:GodementRows n,F (x,p)))*c=
    gam*(∫x:UpperCoordinates (n+1),jacquetIntegrand a g x)
  rw [←integral_const_mul,←integral_mul_const,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  let M:=(rootChart (n+1) x).val*g
  have H:=(godement_spherical_section M a (nu_positive_of_chamber a ha)).2
  have hd:M.val.det=g.val.det:=by
    change (((rootChart (n+1) x).val.val)*g.val).det=_
    rw [Matrix.det_mul,root_det,one_mul]
  rw [hd] at H
  simp only [F,godementJacquetKernel,integral_mul_const]
  change (2^n*((∫p:GodementRows n,godementSectionKernel M a p)*_))*c=gam*(_*_)
  rw [show (2^n*((∫p:GodementRows n,godementSectionKernel M a p)*
       (((realGenericCharacter (n+1) (rootChart (n+1) x))⁻¹:Circle):ℂ)))*c=
       ((2^n*(∫p:GodementRows n,godementSectionKernel M a p))*c)*
       (((realGenericCharacter (n+1) (rootChart (n+1) x))⁻¹:Circle):ℂ) by ring,H]
  simp only [M,mul_assoc,gam]
end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.gaussian_unfolds_jacquet
