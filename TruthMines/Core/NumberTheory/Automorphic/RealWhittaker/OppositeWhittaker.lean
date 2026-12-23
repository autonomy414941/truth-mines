module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.GiventalEntire
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
/-! # The spherical Whittaker function for the inverse real character

Conjugating the function and its independent spectral parameters switches
the simple-root character without conjugating the spectral variables in
the zeta factor. On the positive diagonal the two radial functions coincide. -/
@[expose] public noncomputable section
open MeasureTheory Matrix
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open scoped BigOperators ComplexConjugate
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}

private theorem radialGivental_conj (a:Fin n→ℂ)(x:Fin n→ℝ):
    conj (radialGivental n (fun i=>conj (a i)) x)=radialGivental n a x:=by
  rw [←(pathSection_integral n _ x).2,←(pathSection_integral n a x).2,←integral_conj]
  apply integral_congr_ae
  filter_upwards with p
  simp [pathSection,←Complex.exp_conj]

private theorem radialDelta_conj (x:Fin n→ℝ):conj (radialDelta x)=radialDelta x:=by
  simp [radialDelta,rhoPair,rootShift,←Complex.exp_conj,map_ofNat]

def oppositeWhittaker (n:ℕ)(a:Fin n→ℂ)(g:Gn n ℝ):ℂ:=
  conj (giventalWhittaker n (fun i=>conj (a i)) g)

/-- In true Iwasawa coordinates only the sign of the unipotent character
changes; the radial spherical function and spectral parameters do not. -/
theorem oppositeWhittaker_iwasawa (a:Fin n→ℂ)(g:Gn n ℝ):
    let c:=(realIwasawaHomeomorph n).symm g
    let h:=fun i=>Real.log (c.1.val i)
    oppositeWhittaker n a g=(((realGenericCharacter n (rootChart n c.2.1))⁻¹:Circle):ℂ)*
      (radialDelta h*radialGivental n a h):=by
  simp only [oppositeWhittaker,giventalWhittaker,map_mul,radialDelta_conj,radialGivental_conj,
    Circle.coe_inv_eq_conj]

/-- Joint entire continuation for the opposite Jacquet family, with the
spectral parameter unconjugated in the resulting holomorphic function. -/
theorem oppositeWhittaker_entire (n:ℕ)(g:Gn n ℝ):
    AnalyticOnNhd ℂ (fun a=>oppositeWhittaker n a g) Set.univ:=by
  simp_rw [oppositeWhittaker_iwasawa]
  exact analyticOnNhd_const.mul (analyticOnNhd_const.mul (radialGivental_spectral_analytic n _))

theorem oppositeWhittaker_diagonal (a:Fin n→ℂ)(x:Fin n→ℝ):
    oppositeWhittaker n a (positiveDiagonalGL (expPositive x))=
      giventalWhittaker n a (positiveDiagonalGL (expPositive x)):=by
  simp only [oppositeWhittaker,giventalWhittaker_diagonal,map_mul,radialDelta_conj,radialGivental_conj]

theorem oppositeWhittaker_unipotent (a:Fin n→ℂ)(u:inversionUnipotent ℝ (Fin.revPerm (n:=n)))(g:Gn n ℝ):
    oppositeWhittaker n a (u.val*g)=(((realGenericCharacter n u)⁻¹:Circle):ℂ)*oppositeWhittaker n a g:=by
  rw [Circle.coe_inv_eq_conj,oppositeWhittaker,giventalWhittaker_unipotent,map_mul]
  rfl

theorem oppositeWhittaker_compact (a:Fin n→ℂ)(g k:Gn n ℝ)
    (hk:k.val∈Matrix.orthogonalGroup (Fin n) ℝ):
    oppositeWhittaker n a (g*k)=oppositeWhittaker n a g:=by
  unfold oppositeWhittaker
  rw [giventalWhittaker_compact _ _ _ hk]

private theorem section_conj (a:Fin n→ℂ)(g:Gn n ℝ):
    conj (sphericalVector (fun i=>conj (a i)) g)=sphericalVector a g:=by
  unfold sphericalVector;rw [map_prod]
  apply Finset.prod_congr rfl;intro i _
  have h:(diagonalCoordinate g i:ℂ).arg≠Real.pi:=by
    rw [Complex.arg_ofReal_of_nonneg (diagonalCoordinate_pos _ _).le]
    exact Real.pi_ne_zero.symm
  have hr:conj (a i+rootShift i)=conj (a i)+rootShift i:=by simp [rootShift,map_ofNat]
  rw [←hr,←Complex.conj_cpow _ _ h,Complex.conj_ofReal]

private theorem gamma_conj (a:Fin n→ℂ):
    conj (jacquetGamma (fun i=>conj (a i)))=jacquetGamma a:=by
  simp [jacquetGamma,←Complex.Gammaℝ_conj]

def oppositeJacquetIntegrand (a:Fin n→ℂ)(g:Gn n ℝ)(x:UpperCoordinates n):ℂ:=
  sphericalVector a (Gn.w0 n ℝ*(rootChart n x).val*g)*(realGenericCharacter n (rootChart n x):ℂ)

theorem oppositeWhittaker_chamber (a:Fin n→ℂ)(ha:StrictAnti (fun i=>(a i).re))(g:Gn n ℝ):
    Integrable (oppositeJacquetIntegrand a g) ∧ oppositeWhittaker n a g=
      jacquetGamma a*(∫x,oppositeJacquetIntegrand a g x):=by
  let b:=fun i=>conj (a i)
  have hb:StrictAnti (fun i=>(b i).re):=ha
  have K:=giventalWhittaker_chamber b hb g
  have Q (x:UpperCoordinates n):conj (jacquetIntegrand b g x)=oppositeJacquetIntegrand a g x:=by
    unfold jacquetIntegrand oppositeJacquetIntegrand b
    simp only [map_mul,section_conj,←Circle.coe_inv_eq_conj,inv_inv]
  constructor
  · have hM:=Complex.continuous_conj.comp_aestronglyMeasurable K.1.aestronglyMeasurable
    have hh:Integrable (fun x=>conj (jacquetIntegrand b g x)):=(integrable_norm_iff hM).mp (by simpa using K.1.norm)
    exact hh.congr (Filter.Eventually.of_forall Q)
  · change conj (giventalWhittaker n b g)=_
    rw [K.2,sphericalWhittaker,sphericalJacquet,map_mul,gamma_conj,←integral_conj]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall Q)

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
