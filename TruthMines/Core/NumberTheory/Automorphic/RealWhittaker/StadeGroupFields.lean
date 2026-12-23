module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.OppositeWhittaker
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.QuotientRadialIntegration
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.SphericalStade
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicGeometry

/-! # Native real Rankin–Selberg fields and the quotient modulus

The last row and the compact spherical group are those of the underlying
real matrices. No equivariance, radial identity, or measurable-field
condition is carried as an assumption on the input Whittaker functions. -/
@[expose] public noncomputable section
open MeasureTheory Matrix
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open scoped BigOperators ComplexConjugate Matrix SchwartzMap
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}
local notation "U" => inversionUnipotent ℝ (Fin.revPerm (n:=n))

theorem continuous_giventalWhittaker (n:ℕ)(a:Fin n→ℂ):Continuous (giventalWhittaker n a):=by
  let c:=(realIwasawaHomeomorph n).symm
  let x:=fun (g:Gn n ℝ)(i:Fin n)=>Real.log ((c g).1.val i)
  have hx:Continuous x:=(positiveLogHomeomorph n).symm.continuous.comp (continuous_fst.comp c.continuous)
  have hd:Continuous (@radialDelta n):=by unfold radialDelta rhoPair;fun_prop
  have hc:Continuous (fun u:UpperCoordinates n=>(realGenericCharacter n (rootChart n u):ℂ)):=by
    simpa only [Function.comp_def,←Circle.coe_inv_eq_conj,inv_inv] using
      Complex.continuous_conj.comp (root_inverse_character_continuous n)
  exact (hc.comp (continuous_fst.comp (continuous_snd.comp c.continuous))).mul
    ((hd.comp hx).mul ((continuous_radialGivental n a).comp hx))

theorem continuous_oppositeWhittaker (n:ℕ)(a:Fin n→ℂ):Continuous (oppositeWhittaker n a):=
  Complex.continuous_conj.comp (continuous_giventalWhittaker n (fun i=>conj (a i)))

theorem continuous_positiveDiagonalMatrix (n:ℕ):Continuous (@positiveDiagonalGL n):=by
  have h:Continuous (fun a:positiveDiagonal n=>quotientSection (a,1)):=
    (continuous_quotientSection n).comp (continuous_id.prodMk continuous_const)
  simpa only [quotientSection_apply,Subgroup.coe_one,mul_one] using h

def modulusPower (s:ℂ)(g:Gn n ℝ):ℂ:=((|g.val.det|:ℝ):ℂ)^s

theorem modulusPower_measurable (s:ℂ):Measurable (@modulusPower n s):=
  (Complex.continuous_ofReal.measurable.comp (Units.continuous_val.matrix_det).abs.measurable).pow_const s

theorem modulusPower_unipotent (s:ℂ)(v:U)(g:Gn n ℝ):
    modulusPower s (v.val*g)=modulusPower s g:=by
  obtain ⟨u,rfl⟩:=(rootChart n).surjective v
  simp only [modulusPower,Units.val_mul,Matrix.det_mul,rootChart_det,one_mul]

theorem modulusPower_compact (s:ℂ)(g:Gn n ℝ)(k:orthInGL n):
    modulusPower s (g*k.val)=modulusPower s g:=by
  simp only [modulusPower,Units.val_mul,Matrix.det_mul,abs_mul,
    GodementJacquet.abs_det_of_realOrthogonal ((orthInGL_iff n k.val).mp k.property),mul_one]

theorem modulusPower_diagonal (s:ℂ)(h:Fin n→ℝ):
    modulusPower s (positiveDiagonalGL (expPositive h))=Complex.exp (((∑i,h i:ℝ):ℂ)*s):=by
  rw [modulusPower,logDiagonal_absDet,exp_cpow_real]

theorem quotient_modulus_pair (h:Fin n→ℝ):
    ((logUpperModulus h:ℝ):ℂ)*radialDelta h*radialDelta h=2^n:=by
  have z:((upperLinear h:ℝ):ℂ)+rhoPair h+rhoPair h=0:=by
    unfold upperLinear rhoPair rootShift
    push_cast
    rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _;ring
  calc
    _=(2:ℂ)^n*Complex.exp (((upperLinear h:ℝ):ℂ)+rhoPair h+rhoPair h):=by
      rw [logUpperModulus_exp];push_cast
      simp only [radialDelta,Complex.ofReal_exp,Complex.exp_add];ring
    _=_:=by rw [z,Complex.exp_zero,mul_one]

theorem character_times_opposite (u:U):(realGenericCharacter n u:ℂ)*(((realGenericCharacter n u)⁻¹:Circle):ℂ)=1:=by
  rw [←Circle.coe_mul,mul_inv_cancel,Circle.coe_one]

/-- The actual archimedean row test as a bundled Schwartz function. -/
def rowSchwartzGaussian (n:ℕ):𝓢(Fin n→ℝ,ℂ):=
  SchwartzMap.compCLMOfContinuousLinearEquiv (𝕜:=ℂ) (F:=ℂ) (EuclideanSpace.equiv (Fin n) ℝ).symm
    (TruthMines.Core.NumberTheory.Transcendence.Wave.schwartz (EuclideanSpace ℝ (Fin n)) Real.pi_pos)

theorem rowSchwartzGaussian_apply (x:Fin n→ℝ):rowSchwartzGaussian n x=(standardRowGaussian x:ℂ):=by
  rw [standardRowGaussian_eq]
  change (Real.exp (-Real.pi*‖(EuclideanSpace.equiv (Fin n) ℝ).symm x‖^2):ℂ)=_
  rw [←real_inner_self_eq_norm_sq,PiLp.inner_apply]
  simp only [Real.inner_apply,pow_two];rfl

def lastRowGaussian (g:Gn (n+1) ℝ):ℂ:=rowSchwartzGaussian (n+1) (lastMatrixRow g)

theorem lastRowGaussian_measurable : Measurable (@lastRowGaussian n):=by
  have hv : Continuous (fun g:Gn (n+1) ℝ=>(g.val:Matrix (Fin (n+1)) (Fin (n+1)) ℝ)):=Units.continuous_val
  have hL : Continuous (lastMatrixRow (F:=ℝ) (n:=n)):=continuous_pi (fun j=>hv.matrix_elem (Fin.last n) j)
  exact ((rowSchwartzGaussian _).continuous.comp hL).measurable

theorem lastRowGaussian_unipotent (u:inversionUnipotent ℝ (Fin.revPerm (n:=n+1)))(g:Gn (n+1) ℝ):
    lastRowGaussian (u.val*g)=lastRowGaussian g:=by
  have hu:u.val∈Gn.N (n+1) ℝ:=by simpa only [←Exhaustion.longestInversion_eq_upperUnipotent] using u.property
  simp only [lastRowGaussian,lastMatrixRow_mirabolic_mul (N_le_mirabolicSubgroup (n+1) ℝ hu)]

theorem lastRowGaussian_compact (g:Gn (n+1) ℝ)(k:orthInGL (n+1)):
    lastRowGaussian (g*k.val)=lastRowGaussian g:=by
  have hk:=(Matrix.mem_orthogonalGroup_iff _ _).1 ((orthInGL_iff _ k.val).mp k.property)
  have he:(g.val*k.val.val)*(g.val*k.val.val)ᵀ=g.val*g.valᵀ:=by
    rw [Matrix.transpose_mul,←mul_assoc,mul_assoc g.val k.val.val k.val.valᵀ,hk,mul_one]
  have row (A:Matrix (Fin (n+1)) (Fin (n+1)) ℝ):(∑i,(A (Fin.last n) i)^2)=(A*Aᵀ) (Fin.last n) (Fin.last n):=by simp only [Matrix.mul_apply,Matrix.transpose_apply,pow_two]
  simp only [lastRowGaussian,rowSchwartzGaussian_apply,standardRowGaussian_eq,lastMatrixRow,Units.val_mul,row,he]

theorem lastRowGaussian_diagonal (h:Fin (n+1)→ℝ):
    lastRowGaussian (positiveDiagonalGL (expPositive h))=(terminalGaussian h:ℂ):=by
  unfold lastRowGaussian
  rw [rowSchwartzGaussian_apply,standardRowGaussian_eq]
  change ((Real.exp (-Real.pi*(∑i:Fin (n+1),((Matrix.diagonal (fun j=>Real.exp (h j))) (Fin.last n) i)^2)):ℝ):ℂ)=_
  rw [Fin.sum_univ_castSucc]
  have hl (i:Fin n):Fin.last n≠i.castSucc:=(Fin.castSucc_lt_last i).ne'
  simp [hl,terminalGaussian,logEdge,two_mul,sq,Real.exp_add]

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
