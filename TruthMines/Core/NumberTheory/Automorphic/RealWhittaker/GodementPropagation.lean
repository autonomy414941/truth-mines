module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.GodementObservable
/-! # Genuine Godement--Jacquet propagation on the positive real torus

Integration on the proper real matrix group, computed in two Haar charts,
propagates the original long-cell Jacquet integral down one rank. -/
@[expose] public section
noncomputable section
open MeasureTheory Matrix Set
open TruthMines.Core.LinearAlgebra TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open scoped BigOperators Matrix ENNReal
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}

theorem godement_unfolds_group (a:Fin (n+1)→ℂ)(ha:StrictAnti (fun i=>(a i).re))
    (r:positiveDiagonal (n+1)):
    Integrable (godementObservable a r.val) (realGLHaar n) ∧
    (∫B,godementObservable a r.val B ∂realGLHaar n)*
      ((|(positiveDiagonalGL r).val.det|:ℝ):ℂ)^godementExponent a (Fin.last n)=
      (∏i:Fin n,Complex.Gammaℝ (godementNu a i))*sphericalJacquet a (positiveDiagonalGL r):=by
  let F:=godementObservable a r.val
  let J:=godementJacquetKernel a (positiveDiagonalGL r)
  have hh:=godementHaar_bochner F (godementObservable_measurable a r.val)
    (godementObservable_orth a r.val)
  have row (p:GodementRows n):(((2:ℝ)^n*godementLowerDensity p:ℝ):ℂ)*F (godementRowGroup p)=
       (2:ℂ)^n*∫x:UpperCoordinates (n+1),J (x,p):=by
    rw [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat,mul_assoc,godementObservable_row]
  have hJ:=godementJacquetKernel_integrable a ha (positiveDiagonalGL r)
  constructor
  · apply hh.1.mpr
    exact (hJ.integral_prod_right.const_mul ((2:ℂ)^n)).congr
      (Filter.Eventually.of_forall (fun p=>(row p).symm))
  · have H:=hh.2
    simp_rw [row] at H
    rw [integral_const_mul] at H
    rw [H]
    exact gaussian_unfolds_jacquet a ha (positiveDiagonalGL r)

def upperTorusKernel (a:Fin (n+1)→ℂ)(r:positiveDiagonal (n+1))(t:positiveDiagonal n):ℂ:=
  ((|(positiveDiagonalGL t).val.det|:ℝ):ℂ)^(-godementLowerDetExponent a)*
    sphericalJacquet (tailSpectral a) (positiveDiagonalGL t)*
    rootRectValue (fun i=>(t.val i)⁻¹) r.val

theorem godement_group_upper (a:Fin (n+1)→ℂ)(ha:StrictAnti (fun i=>(a i).re))
    (r:positiveDiagonal (n+1)):
    let μ:=(positiveDiagonalLebesgue n).withDensity realIwasawaDensity
    Integrable (upperTorusKernel a r) μ ∧
    (∫B,godementObservable a r.val B ∂realGLHaar n)=∫t,upperTorusKernel a r t ∂μ:=by
  let :IsProbabilityMeasure (realCompactHaar n):=realCompactHaar_isProbability n
  let :MeasurableInv (Gn n ℝ):=⟨continuous_inv.measurable⟩
  let F:=godementObservable a r.val
  let A:=(positiveDiagonalLebesgue n).withDensity realIwasawaDensity
  let K:=realCompactHaar n
  letI : SigmaFinite (positiveDiagonalLebesgue n):=by
    apply SigmaFinite.of_map (positiveDiagonalLebesgue n) (measurable_subtype_coe (p:=fun x:Fin n→ℝ=>x∈positiveDiagonal n)).aemeasurable
    unfold positiveDiagonalLebesgue
    rw [map_comap_subtype_coe (isOpen_positiveDiagonal n).measurableSet]
    infer_instance
  letI : SigmaFinite A:=SigmaFinite.withDensity_of_ne_top' (fun _=>ENNReal.ofReal_ne_top)
  let P:=fun z:positiveDiagonal n×(UpperCoordinates n×orthInGL n)=>F (realIwasawaHomeomorph n z)⁻¹
  have H:=godement_unfolds_group a ha r
  have hFi:Integrable (fun g:Gn n ℝ=>F g⁻¹) (realGLHaar n):=
    (realGLHaar_inv_measurePreserving n).integrable_comp_of_integrable H.1
  have hP:Integrable P (A.prod (volume.prod K)):=
    (realGLHaar_integrable_iff n _).mp hFi
  let Q:=fun (t:positiveDiagonal n)(u:UpperCoordinates n)=>
    ((|(positiveDiagonalGL t).val.det|:ℝ):ℂ)^(-godementLowerDetExponent a)*
      jacquetIntegrand (tailSpectral a) (positiveDiagonalGL t) u*
      rootRectValue (fun i=>(t.val i)⁻¹) r.val
  have eq (t:positiveDiagonal n)(u:UpperCoordinates n)(k:orthInGL n):P (t,u,k)=Q t u:=by
    unfold P;rw [realIwasawaHomeomorph_apply]
    exact godementObservable_iwasawa a r t u k
  have h (t:positiveDiagonal n): (∫q:UpperCoordinates n×orthInGL n,P (t,q) ∂volume.prod K)=
      upperTorusKernel a r t:=by
    calc
      _ = ∫q:UpperCoordinates n×orthInGL n,Q t q.1*(1:ℂ) ∂volume.prod K:=by
        apply integral_congr_ae;filter_upwards with q
        rw [mul_one];exact eq t q.1 q.2
      _ = (∫u,Q t u)*(∫_:orthInGL n,(1:ℂ) ∂K):=integral_prod_mul (μ:=volume) (ν:=K) (Q t) (fun _:orthInGL n=>(1:ℂ))
      _ = upperTorusKernel a r t:=by
        simp only [K,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul,mul_one]
        unfold Q upperTorusKernel sphericalJacquet
        rw [integral_mul_const,integral_const_mul]
  constructor
  · exact hP.integral_prod_left.congr (Filter.Eventually.of_forall h)
  · calc
      _=∫B,F B⁻¹ ∂realGLHaar n:=((realGLHaar_inv_measurePreserving n).integral_comp measurableEmbedding_inv F).symm
      _=∫z,P z ∂A.prod (volume.prod K):=realGLHaar_integral n (fun g=>F g⁻¹)
      _=∫t,∫q,P (t,q) ∂volume.prod K ∂A:=integral_prod P hP
      _=_:=integral_congr_ae (Filter.Eventually.of_forall h)

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.godement_group_upper
