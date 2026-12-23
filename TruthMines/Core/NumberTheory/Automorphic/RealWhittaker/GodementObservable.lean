module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.GodementHaarBochner
/-! # The group observable for the real Jacquet propagation identity

The same left-orthogonally invariant observable can be integrated in the
lower Godement rows and, after inversion, the upper Iwasawa chart. -/
@[expose] public section
noncomputable section
open MeasureTheory Matrix Set
open TruthMines.Core.LinearAlgebra TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open scoped BigOperators Matrix ENNReal
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}

def godementFourier (r:Fin (n+1)→ℝ)(B:Gn n ℝ):ℂ:=
  ∫x:UpperCoordinates (n+1),matrixGaussian (rootRectSeed B r x)*
    (((realGenericCharacter (n+1) (rootChart (n+1) x))⁻¹:Circle):ℂ)

def godementObservable (a:Fin (n+1)→ℂ)(r:Fin (n+1)→ℝ)(B:Gn n ℝ):ℂ:=
  ((|B.val.det|:ℝ):ℂ)^godementLowerDetExponent a*
    sphericalVector (tailSpectral a) (Gn.w0 n ℝ*B⁻¹)*godementFourier r B

private theorem fourier_measurable (r:Fin (n+1)→ℝ):Measurable (godementFourier r):=by
  let X:=Gn n ℝ×UpperCoordinates (n+1)
  let T:=fun p:X=>rootRectSeed p.1 r p.2
  have hc:Continuous T:=by
    apply (Units.continuous_val.comp continuous_fst).matrix_mul
    have H:=((continuous_rootMatrix (n+1)).comp (continuous_snd (X:=Gn n ℝ))).matrix_mul
      (continuous_const (y:=Matrix.diagonal r))
    exact continuous_matrix (fun i j=>(H.matrix_elem i.castSucc j))
  have hch:Continuous fun u:UpperCoordinates (n+1)=>(((realGenericCharacter (n+1) (rootChart (n+1) u))⁻¹:Circle):ℂ):=by
    have hs:Continuous (fun u:UpperCoordinates (n+1)=>StandardCharacter.simpleRootSum (rootChart (n+1) u)):=by
      unfold StandardCharacter.simpleRootSum
      exact continuous_finsetSum _ (fun p _=>(continuous_rootMatrix (n+1)).matrix_elem p.1 p.2)
    exact continuous_subtype_val.comp ((Real.continuous_fourierChar.comp hs).inv)
  have hg:Continuous (fun p:X=>matrixGaussian (T p)):=by
    unfold matrixGaussian
    apply Complex.continuous_ofReal.comp;apply Real.continuous_exp.comp
    exact continuous_const.mul (continuous_finsetSum _ (fun i _=>
      continuous_finsetSum _ (fun j _=>(hc.matrix_elem i j).pow 2)))
  exact (hg.mul (hch.comp continuous_snd)).stronglyMeasurable.integral_prod_right'.measurable

theorem godementObservable_measurable (a:Fin (n+1)→ℂ)(r:Fin (n+1)→ℝ):
    Measurable (godementObservable a r):=by
  let W:=fun B:Gn n ℝ=>Gn.w0 n ℝ*B⁻¹
  have hW:Continuous fun B=>(W B).val:=continuous_const.matrix_mul Units.continuous_coe_inv
  have hS:Measurable (fun B:Gn n ℝ=>sphericalVector (tailSpectral a) (W B)):=by
    unfold sphericalVector;apply Finset.measurable_fun_prod;intro i _
    exact (Complex.continuous_ofReal.measurable.comp
      (continuous_diagonalCoordinate W hW i).measurable).pow_const _
  have hD:Continuous (fun B:Gn n ℝ=>|B.val.det|):=(Units.continuous_val.matrix_det).abs
  exact (((Complex.continuous_ofReal.measurable.comp hD.measurable).pow_const _).mul hS).mul (fourier_measurable r)

private theorem orth_det_abs (K:Gn n ℝ)(hK:K.val∈Matrix.orthogonalGroup (Fin n) ℝ):
    |K.val.det|=1:=by
  have H:=congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff _ _).mp hK)
  rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at H
  have hsq:|K.val.det|^2=1:=by rw [sq_abs,sq,H]
  nlinarith [abs_nonneg K.val.det]

theorem godementObservable_orth (a:Fin (n+1)→ℂ)(r:Fin (n+1)→ℝ)(k:orthInGL n)(B:Gn n ℝ):
    godementObservable a r (k.val*B)=godementObservable a r B:=by
  have hk:=(orthInGL_iff n k.val).mp k.property
  have hi:((k.val)⁻¹).val∈Matrix.orthogonalGroup (Fin n) ℝ:=(orthInGL_iff n (k⁻¹).val).mp (k⁻¹).property
  have hF:godementFourier r (k.val*B)=godementFourier r B:=by
    unfold godementFourier;apply integral_congr_ae;filter_upwards with x
    unfold rootRectSeed
    rw [Units.val_mul,Matrix.mul_assoc,matrixGaussian_left_orthogonal _ hk]
  unfold godementObservable
  rw [hF,Units.val_mul,Matrix.det_mul,abs_mul,orth_det_abs _ hk,one_mul,
    _root_.mul_inv_rev,←mul_assoc,sphericalVector_right_orthogonal (tailSpectral a) (Gn.w0 n ℝ*B⁻¹) k.val⁻¹ hi]

theorem godementObservable_row (a:Fin (n+1)→ℂ)(r:positiveDiagonal (n+1))(p:GodementRows n):
    (godementLowerDensity p:ℂ)*godementObservable a r.val (godementRowGroup p)=
      ∫x:UpperCoordinates (n+1),godementJacquetKernel a (positiveDiagonalGL r) (x,p):=by
  unfold godementObservable godementFourier
  rw [←mul_assoc,←mul_assoc,←godementWeight_eq_lowerSection,←integral_const_mul]
  apply integral_congr_ae;filter_upwards with x
  change _=godementSectionKernel ((rootChart (n+1) x).val*positiveDiagonalGL r) a p*_
  rw [godementSectionKernel_matrix,mul_assoc]
  rfl

theorem godementObservable_iwasawa (a:Fin (n+1)→ℂ)(r:positiveDiagonal (n+1))
    (t:positiveDiagonal n)(u:UpperCoordinates n)(k:orthInGL n):
    godementObservable a r.val (((rootChart n u).val*positiveDiagonalGL t)*k.val)⁻¹=
      ((|(positiveDiagonalGL t).val.det|:ℝ):ℂ)^(-godementLowerDetExponent a)*
        jacquetIntegrand (tailSpectral a) (positiveDiagonalGL t) u*
        rootRectValue (fun i=>(t.val i)⁻¹) r.val:=by
  let v:=rootChart n u
  let T:=positiveDiagonalGL t
  let g:=v.val*T*k.val
  let d:=fun i:Fin n=>Units.mk0 (t.val i) (t.property i).ne'
  have hk:=(orthInGL_iff n k.val).mp k.property
  have H:godementFourier r.val g⁻¹=
      (((realGenericCharacter n v)⁻¹:Circle):ℂ)*rootRectValue (fun i=>(t.val i)⁻¹) r.val:=by
    have h:=(root_rectangular_fourier_iwasawa v d k.val hk t.property r.val r.property).2
    rw [leadingUnipotent_character,map_inv] at h
    exact h
  have hv:v.val.val.det=1:=by
    let V:=Unitriangular.ofUpper u
    change V.toMatrix.det=1
    have hu:V.toMatrix.IsUpperTriangular:=fun _ _ h=>V.below_diag_zero h
    rw [Matrix.det_of_isUpperTriangular hu];simp
  have D:|g.val.det|=|T.val.det|:=by
    dsimp only [g];rw [Units.val_mul,Units.val_mul,Matrix.det_mul,Matrix.det_mul,
      hv,one_mul,abs_mul,orth_det_abs _ hk,mul_one]
  have Di:|(g⁻¹).val.det|=|T.val.det|⁻¹:=by
    have q:=map_inv (Matrix.GeneralLinearGroup.det: Gn n ℝ →* ℝˣ) g
    have q':(g⁻¹).val.det=g.val.det⁻¹:=by
      simpa only [Units.val_inv_eq_inv_val,Matrix.GeneralLinearGroup.val_det_apply] using congrArg (fun z:ℝˣ=>(z:ℝ)) q
    rw [q',abs_inv,D]
  change godementObservable a r.val g⁻¹=_
  unfold godementObservable
  rw [H,inv_inv,Di]
  have hn:0 < |T.val.det| := by rw [←flagPivot_prod];exact Finset.prod_pos (fun i _=>flagPivot_pos T i)
  have hp:((|T.val.det|⁻¹:ℝ):ℂ)^godementLowerDetExponent a=
      ((|T.val.det|:ℝ):ℂ)^(-godementLowerDetExponent a):=by
    rw [Complex.ofReal_inv,Complex.inv_cpow_ofReal_nonneg hn.le,Complex.cpow_neg]
  rw [hp]
  change _*sphericalVector _ (Gn.w0 n ℝ*(v.val*T*k.val))*_=_
  rw [←mul_assoc (Gn.w0 n ℝ) (v.val*T) k.val,sphericalVector_right_orthogonal _ _ _ hk,
    ←mul_assoc (Gn.w0 n ℝ) v.val T]
  unfold jacquetIntegrand;ring

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.godementObservable_iwasawa
