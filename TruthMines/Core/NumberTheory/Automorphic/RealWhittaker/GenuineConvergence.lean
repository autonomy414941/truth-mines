module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.ChamberJacquet
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.RealIwasawa
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.Jacquet
/-! # Sharp real Jacquet convergence on the whole general linear group

The absolute mass is the long-cell mass times the explicitly computed
diagonal modulus. Both unipotent coordinate changes and the positive
diagonal are derived from the actual real matrix. -/
@[expose] public section
noncomputable section
open MeasureTheory Matrix
open TruthMines.Core.LinearAlgebra TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open scoped BigOperators Matrix
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}

def reversedTorusWeight (a:Fin n→ℂ)(d:Fin n→ℝˣ):ℂ:=
  ∏i,((|(d i.rev:ℝ)|:ℝ):ℂ)^(a i+rootShift i)

private theorem norm_left_u (a:Fin n→ℂ)(u:inversionUnipotent ℝ (Fin.revPerm (n:=n)))
    (g:Gn n ℝ)(x:UpperCoordinates n):
    ‖jacquetIntegrand a (u.val*g) x‖=‖jacquetIntegrand a g (coordinateRight u x)‖:=by
  simp only [jacquetIntegrand,norm_mul,Circle.norm_coe,mul_one,rootChart_coordinateRight,
    Subgroup.coe_mul,mul_assoc]

private theorem norm_right_k (a:Fin n→ℂ)(g k:Gn n ℝ)
    (hk:k.val∈Matrix.orthogonalGroup (Fin n) ℝ)(x:UpperCoordinates n):
    ‖jacquetIntegrand a (g*k) x‖=‖jacquetIntegrand a g x‖:=by
  simp only [jacquetIntegrand,norm_mul,Circle.norm_coe,mul_one,
    ←mul_assoc (Gn.w0 n ℝ*(rootChart n x).val) g k,sphericalVector_right_orthogonal _ _ _ hk]

private theorem norm_diag (a:Fin n→ℂ)(d:Fin n→ℝˣ)(x:UpperCoordinates n):
    ‖jacquetIntegrand a (Gn.diag d) x‖=
      ‖reversedTorusWeight a d‖*‖jacquetIntegrand a 1 (rescaleEntries d x)‖:=by
  let D:=Gn.diag d
  let w:=Gn.w0 n ℝ
  let b:=Gn.diag (fun i=>d i.rev)
  let u:=(rootChart n x).val
  have G:w*u*D=b*(w*(rootChart n (rescaleEntries d x)).val):=by
    rw [rescaleEntries_group]
    change w*u*D=b*(w*(D⁻¹*u*D))
    calc
      _=w*D*(D⁻¹*u*D):=by group
      _=b*w*(D⁻¹*u*D):=by rw [show w*D=b*w from longWeyl_diagonal d]
      _=_:=by group
  have ht:b.val.IsUpperTriangular:=by
    intro i j h;rw [show b.val=Matrix.diagonal (fun l=>(d l.rev:ℝ)) from Gn.val_diag _]
    exact Matrix.diagonal_apply_ne _ (ne_of_gt (show j < i from h))
  simp only [jacquetIntegrand,mul_one,norm_mul,Circle.norm_coe]
  change ‖sphericalVector a (w*u*D)‖=_
  rw [G,sphericalVector_left_upper a b _ ht,norm_mul]
  congr 1
  unfold reversedTorusWeight
  change ‖∏i,((|(Gn.diag (fun j=>d j.rev)).val i i|:ℝ):ℂ)^(a i+rootShift i)‖=_
  simp only [Gn.val_diag,Matrix.diagonal_apply_eq]

/-- Explicit absolute mass at an arbitrary real point. It is neither an
analytic-continuation convention nor a hypothesis on the genuine Jacquet
functional. -/
theorem realJacquet_converges (a:Fin n→ℂ)(ha:StrictAnti (fun i=>(a i).re))(g:Gn n ℝ):
    Integrable (jacquetIntegrand a g) ∧
    (∫x:UpperCoordinates n,‖jacquetIntegrand a g x‖)=
      ‖reversedTorusWeight a (positiveTorus g)‖*|(rootJacobian (positiveTorus g))⁻¹| *
      rowMass n (reverseSpectralExponent a):=by
  obtain ⟨u,k,hk,eq⟩:=realIwasawa_exists g
  let d:=positiveTorus g
  let U:=longestUnipotentEquiv n ℝ u
  let D:=Gn.diag d
  let f:UpperCoordinates n→ℝ:=fun x=>‖jacquetIntegrand a 1 x‖
  let L:=‖reversedTorusWeight a d‖
  let T:=rescaleEntries d
  let R:=coordinateRight U
  let J:=|(rootJacobian d)⁻¹|
  have fm:Measurable f:=(jacquetIntegrand_measurable a 1).norm
  have h:=realJacquet_converges_at_one a ha
  have measT:Measurable T:=measurable_rescaleEntries d
  have measR:MeasurePreserving R volume volume:=coordinateRight_preserves_volume U
  have funEq:(fun x=>‖jacquetIntegrand a g x‖)=(fun x=>L*f (T (R x))):=by
    funext x
    calc
      _=‖jacquetIntegrand a (U.val*D*k) x‖:=by rw [←eq]
      _=‖jacquetIntegrand a (U.val*D) x‖:=norm_right_k _ _ _ hk _
      _=‖jacquetIntegrand a D (R x)‖:=norm_left_u _ U D x
      _=_:=norm_diag _ d _
  have mT:Measure.map T volume=ENNReal.ofReal J • volume:=map_rescaleEntries d
  have iT:Integrable (f ∘ T):=by
    apply Integrable.comp_measurable _ measT
    rw [mT];exact h.1.norm.smul_measure ENNReal.ofReal_ne_top
  have m:Measurable (fun x=>f (T x)):=fm.comp measT
  constructor
  · apply (integrable_norm_iff (jacquetIntegrand_measurable a g).aestronglyMeasurable).mp
    rw [funEq]
    exact (measR.integrable_comp_of_integrable iT).const_mul L
  · rw [show (∫x:UpperCoordinates n,‖jacquetIntegrand a g x‖)=
      ∫x:UpperCoordinates n,L*f (T (R x)) from congrArg (fun p:UpperCoordinates n→ℝ=>∫x,p x) funEq,
      integral_const_mul]
    have ir:(∫x,f (T (R x)))=∫x,f (T x):=by
      rw [←integral_map measR.measurable.aemeasurable m.aestronglyMeasurable,measR.map_eq]
    have it:(∫x,f (T x))=J*(∫x,f x):=by
      rw [←integral_map measT.aemeasurable fm.aestronglyMeasurable,mT,integral_smul_measure,
        ENNReal.toReal_ofReal (abs_nonneg _),smul_eq_mul]
    rw [ir,it,show (∫x,f x)=rowMass n (reverseSpectralExponent a) from h.2]
    change L*(J*_)=(L*J)*_
    ring

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.realJacquet_converges
