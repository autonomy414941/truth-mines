module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.FourierSynthesis
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic

/-! # The constant-modulus Poisson inverse on the actual flat torus

The smooth inverse is obtained from the genuine Fourier coefficients
of the periodic source. Nonzero modes are divided by the positive
elliptic symbol: the inherited rapid decay controls *every* derivative.
The zero mode is removed explicitly, not assumed absent. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff BigOperators
open Set Filter Complex
open TruthMines.Core.AlgebraicGeometry.Hodge
open TorusFourierCoordinates TorusFourierCoefficients TorusFourierWeights
open TorusFourierSynthesis TorusDirectional ExponentialSeries UnitAddTorus
namespace TruthMines.Results.KerrDeSitterUniqueness.PeriodicPoisson

abbrev Plane := ℝ×ℝ
private abbrev Mode := Fin 2→ℤ

private theorem period_pos : 0 < 2 * Real.pi:=by positivity

private def coordinate (i:Fin 2):Plane := Module.Basis.finTwoProd ℝ i

private def rBasis : Module.Basis (Fin 2) ℝ Plane :=
  (Module.Basis.finTwoProd ℝ).isUnitSMul (w:=fun _=>2*Real.pi)
    (fun _=>isUnit_iff_ne_zero.mpr period_pos.ne')

private theorem rBasis_apply(i:Fin 2):rBasis i=(2*Real.pi) • coordinate i :=
  Module.Basis.isUnitSMul_apply _ i

private abbrev periodLattice : Submodule ℤ Plane :=
  Submodule.span ℤ (Set.range rBasis)

private def zBasis : Module.Basis (Fin 2) ℤ periodLattice :=
  rBasis.restrictScalars ℤ

private theorem rBasis_eq : zBasis.ofZLatticeBasis ℝ periodLattice=rBasis := by
  apply Module.Basis.eq_of_apply_eq
  intro i
  rw [Module.Basis.ofZLatticeBasis_apply]
  simp [zBasis, Module.Basis.restrictScalars_apply]

private def phase (m:Mode) : Plane→L[ℝ]ℂ :=
  modeLinear periodLattice zBasis m

private theorem phase_re(m:Mode)(p:Plane): (phase m p).re=0 :=
  modeLinear_re periodLattice zBasis m p

private theorem basis_coordinate(i j:Fin 2):
    rBasis.equivFun (coordinate i) j = if i=j then (2*Real.pi)⁻¹ else 0 := by
  have E : coordinate i = (2*Real.pi)⁻¹ • rBasis i := by
    rw [rBasis_apply,smul_smul,inv_mul_cancel₀ period_pos.ne',one_smul]
  rw [E,map_smul,Pi.smul_apply,Module.Basis.equivFun_self]
  by_cases h:i=j <;> simp [h]

private theorem phase_coordinate(m:Mode)(i:Fin 2):phase m (coordinate i)=(m i:ℂ)*Complex.I := by
  apply Complex.ext
  · rw [phase_re]
    simp [Complex.mul_re]
  · change (modeLinear periodLattice zBasis m (coordinate i)).im=_
    rw [modeLinear_im,modeReal_apply,rBasis_eq]
    simp only [basis_coordinate]
    rw [Finset.sum_eq_single i]
    · simp [Complex.mul_im]
      field_simp [period_pos.ne']
    · intro j _ hj
      simp [Ne.symm hj]
    · simp

private def periodicDescend (f:Plane→ℂ)
    (hp:∀ v∈periodLattice,∀x,f (x+v)=f x) (q:ComplexTorus periodLattice):ℂ := by
  refine Quotient.liftOn' q f ?_
  intro x y hxy
  have h:QuotientAddGroup.mk (s:=periodLattice.toAddSubgroup) y=QuotientAddGroup.mk x:=
    (Quotient.sound' hxy).symm
  have hv:y-x∈periodLattice:=QuotientAddGroup.eq_iff_sub_mem.1 h
  simpa only [add_comm x (y-x),sub_add_cancel] using (hp (y-x) hv x).symm

private def smoothSource (f:Plane→ℂ)(hf:ContDiff ℝ ∞ f)
    (hp:∀ v∈periodLattice,∀x,f (x+v)=f x) : SmoothFunction periodLattice (F:=ℂ) where
  toFun:=periodicDescend f hp
  smooth:=hf

private def coefficient (f:SmoothFunction periodLattice (F:=ℂ)) : Mode→ℂ :=
  torusCoeff periodLattice zBasis f.toFun

private theorem coefficient_decay (f:SmoothFunction periodLattice (F:=ℂ)):
    RapidDecay (coefficient f) :=
  rapidDecay_torusCoeff periodLattice zBasis f

private def series (a:Mode→ℂ)(p:Plane):ℂ :=
  ∑' m,term (phase m) (a m) p

-- Use the public native Fourier synthesis in degree zero. Its scalar
-- evaluation is exactly the original Fourier series.
private theorem series_smooth {a:Mode→ℂ}(ha:RapidDecay a):ContDiff ℝ ∞ (series a) := by
  let e := ContinuousAlternatingMap.constOfIsEmptyLIE ℝ Plane ℂ (Fin 0)
  let aa : Mode → TorusHodge.Alt 0 Plane := fun m => e (a m)
  have ha' : RapidDecay aa := by
    intro n
    obtain ⟨C,hC,h⟩ := ha n
    exact ⟨C,hC,fun m=>by simpa [aa] using h m⟩
  let S := TorusFourierSynthesis.synthesize periodLattice zBasis aa ha'
  let ev := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have E : series a = fun p => ev (S.lift p) := by
    funext p
    change _ = ev ((TorusFourierSynthesis.synthesize periodLattice zBasis aa ha').lift p)
    rw [TorusFourierSynthesis.lift_synthesize]
    have hs : Summable (fun m => term (modeLinear periodLattice zBasis m) (aa m) p) :=
      summable_modes _ aa phase_re (rapidDecay_norm_summable ha') p
    rw [ev.map_tsum hs,series]
    apply tsum_congr
    intro m
    change _ = e.symm (term (phase m) (aa m) p)
    apply e.injective
    rw [e.apply_symm_apply]
    ext w
    simp [e,aa,term]
  rw [E]
  exact ev.contDiff.comp S.lift_contDiff

private theorem term_summable {a:Mode→ℂ}(ha:RapidDecay a)(p:Plane):
    Summable (fun m=>term (phase m) (a m) p):=by
  apply Summable.of_norm
  simpa [term,Complex.norm_exp,phase_re] using rapidDecay_norm_summable ha

private theorem phase_eq_weight (m:Mode)(p:Plane):
    phase m p=modeWeight periodLattice zBasis m p:=by
  apply Complex.ext
  · rw [phase_re]
    simp [modeWeight,Complex.mul_re,Complex.mul_im]
  · change (modeLinear periodLattice zBasis m p).im=_
    rw [modeLinear_im,modeReal_apply,Finset.mul_sum]
    simp [modeWeight,Complex.mul_re,Complex.mul_im]
    ring

private theorem character_cover_phase (m:Mode)(x:Plane):
    mFourier m (fourierCoordinateEquiv periodLattice zBasis (proj periodLattice x)) =
      Complex.exp (phase m x) := by
  rw [phase_eq_weight]
  simpa only [torusShift,one_smul] using character_shift_exp periodLattice zBasis m x 1

private theorem phase_period (m:Mode)(v:Plane)(hv:v∈periodLattice):
    Complex.exp (phase m v)=1:=by
  have hz:proj periodLattice v=0:=by
    change (QuotientAddGroup.mk' periodLattice.toAddSubgroup) v=0
    rw [← map_zero (QuotientAddGroup.mk' periodLattice.toAddSubgroup)]
    apply QuotientAddGroup.eq_iff_sub_mem.2
    simpa using hv
  rw [← character_cover_phase,hz,map_zero]
  simpa only [shift_zero,zero_smul,Complex.exp_zero] using character_shift_exp periodLattice zBasis m v 0

private theorem series_periodic (a:Mode→ℂ)(v:Plane)(hv:v∈periodLattice):
    ∀p,series a (p+v)=series a p := by
  intro p
  unfold series
  apply tsum_congr
  intro m
  simp only [term,map_add,Complex.exp_add,phase_period m v hv,mul_one]

private theorem invert_source (f:Plane→ℂ)(hf:ContDiff ℝ ∞ f)
    (hp:∀ v∈periodLattice,∀x,f (x+v)=f x):
    series (coefficient (smoothSource f hf hp))=f:=by
  funext p
  have H:=torus_fourier_inversion periodLattice zBasis (smoothSource f hf hp)
    (proj periodLattice p)
  change (∑' m,mFourier m (fourierCoordinateEquiv periodLattice zBasis (proj periodLattice p)) •
    coefficient (smoothSource f hf hp) m)=f p at H
  simpa only [character_cover_phase,series,term] using H

private def dModes (a:Mode→ℂ)(v:Plane)(m:Mode):ℂ:=
  phase m v * a m

private theorem dModes_decay {a:Mode→ℂ}(ha:RapidDecay a)(v:Plane):
    RapidDecay (dModes a v):=by
  intro k
  obtain ⟨C,hC,h⟩:=ha (k+1)
  let A:=phaseBound periodLattice zBasis
  have A0:0≤A:=phaseBound_nonneg periodLattice zBasis
  refine ⟨A*‖v‖*C,by positivity,fun m=>?_⟩
  have H : ‖phase m v‖ ≤ A*freqHeight m*‖v‖ :=
    ((phase m).le_opNorm v).trans (mul_le_mul_of_nonneg_right
      (modeLinear_norm_le periodLattice zBasis m) (norm_nonneg _))
  have hK:0≤(freqHeight m)^k:=by
    exact pow_nonneg (height_pos m).le _
  calc
    _ = (freqHeight m)^k*(‖phase m v‖*‖a m‖) := by rw [dModes,norm_mul]
    _ ≤ (freqHeight m)^k*((A*freqHeight m*‖v‖)*‖a m‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right H (norm_nonneg _)) hK
    _ = A*‖v‖*((freqHeight m)^(k+1)*‖a m‖) := by rw [pow_succ];ring
    _ ≤ A*‖v‖*C := mul_le_mul_of_nonneg_left (h m) (by positivity)

private def dirC(v:Plane)(f:Plane→ℂ)(p:Plane):ℂ:=(fderiv ℝ f p) v

private theorem dir_series {a:Mode→ℂ}(ha:RapidDecay a)(v:Plane):
    dirC v (series a)=series (dModes a v):=by
  funext p
  have H:=map_fderiv_series phase a phase_re (rapidDecay_norm_summable ha)
    (by simpa only [phase,pow_one] using weighted_phase_summable periodLattice zBasis ha 1)
    (ContinuousLinearMap.apply ℝ ℂ v) p
  unfold dirC series
  simpa [term,derivativeCoefficient,dModes,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.apply_apply,smul_eq_mul,mul_assoc] using H

private def symbol (μ:ℝ)(m:Mode):ℝ:=μ⁻¹^2*(m 0:ℝ)^2+(m 1:ℝ)^2

private theorem symbol_bound {μ:ℝ}(_hμ:μ≠0){m:Mode}(hm:m≠0):
    min (μ⁻¹^2) 1≤symbol μ m:=by
  by_cases h:m 0=0
  · have h1:m 1≠0:=fun h1=>hm (by funext i;fin_cases i <;> simp_all)
    have H:(1:ℝ)≤(m 1:ℝ)^2:=by
      exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs h1)
    exact (min_le_right _ _).trans (by simpa [symbol,h] using H)
  · have H:(1:ℝ)≤(m 0:ℝ)^2:=by
      exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs h)
    unfold symbol
    exact (min_le_left _ _).trans (calc
      μ⁻¹^2 = μ⁻¹^2*1 := by ring
      _ ≤ μ⁻¹^2*(m 0:ℝ)^2 := mul_le_mul_of_nonneg_left H (sq_nonneg _)
      _ ≤ _ := le_add_of_nonneg_right (sq_nonneg _))

private theorem symbol_pos {μ:ℝ}(hμ:μ≠0){m:Mode}(hm:m≠0):0<symbol μ m :=
  (lt_min (sq_pos_of_ne_zero (inv_ne_zero hμ)) zero_lt_one).trans_le (symbol_bound hμ hm)

private def inverseModes (μ:ℝ)(a:Mode→ℂ)(m:Mode):ℂ:=
  if m=0 then 0 else -(a m)/(symbol μ m:ℂ)

private theorem inverse_decay {μ:ℝ}(hμ:μ≠0){a:Mode→ℂ}(ha:RapidDecay a):
    RapidDecay (inverseModes μ a):=by
  intro k
  obtain ⟨C,hC,h⟩:=ha k
  let q:=min (μ⁻¹^2) 1
  have q0:0<q:=lt_min (sq_pos_of_ne_zero (inv_ne_zero hμ)) zero_lt_one
  refine ⟨C/q,div_nonneg hC q0.le,fun m=>?_⟩
  by_cases hm:m=0
  · simp [inverseModes,hm,div_nonneg hC q0.le]
  · rw [inverseModes,ite_eq_right hm,norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (symbol_pos hμ hm)]
    have hK:0≤(freqHeight m)^k:=pow_nonneg (height_pos m).le _
    calc
      _ ≤ (freqHeight m)^k*(‖a m‖/q) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (norm_nonneg _) q0 (symbol_bound hμ hm)) hK
      _ = ((freqHeight m)^k*‖a m‖)/q := by ring
      _ ≤ C/q := div_le_div_of_nonneg_right (h m) q0.le

private def lapC (μ:ℝ)(f:Plane→ℂ)(p:Plane):ℂ:=
  ((μ⁻¹^2 : ℝ):ℂ)*dirC (coordinate 0) (dirC (coordinate 0) f) p+
  dirC (coordinate 1) (dirC (coordinate 1) f) p

private theorem mode_lap {μ:ℝ}(hμ:μ≠0)(a:Mode→ℂ)(m:Mode):
    ((μ⁻¹^2:ℝ):ℂ)*dModes (dModes (inverseModes μ a) (coordinate 0)) (coordinate 0) m +
      dModes (dModes (inverseModes μ a) (coordinate 1)) (coordinate 1) m=
    if m=0 then 0 else a m :=by
  unfold dModes inverseModes
  by_cases hm:m=0
  · simp [hm]
  · simp only [ite_eq_right hm,phase_coordinate]
    have S:(symbol μ m:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (symbol_pos hμ hm).ne'
    have H : ((μ⁻¹^2:ℝ):ℂ)*(m 0:ℂ)^2+(m 1:ℂ)^2=(symbol μ m:ℂ) := by
      unfold symbol
      push_cast
      rfl
    calc _ = (((μ⁻¹^2:ℝ):ℂ)*(m 0:ℂ)^2+(m 1:ℂ)^2)*Complex.I^2*(-a m/(symbol μ m:ℂ)) := by ring
         _ = _ := by
           rw [H,Complex.I_sq]
           field_simp [S]

private theorem inverse_lap {μ:ℝ}(hμ:μ≠0){a:Mode→ℂ}(ha:RapidDecay a)(p:Plane):
    lapC μ (series (inverseModes μ a)) p=series a p-a 0:=by
  let c:=inverseModes μ a
  have hc:=inverse_decay hμ ha
  have h0:=dModes_decay (dModes_decay hc (coordinate 0)) (coordinate 0)
  have h1:=dModes_decay (dModes_decay hc (coordinate 1)) (coordinate 1)
  change lapC μ (series c) p=_
  unfold lapC
  rw [dir_series hc,dir_series (dModes_decay hc _),dir_series hc,dir_series (dModes_decay hc _)]
  unfold series
  rw [←tsum_mul_left,←((term_summable h0 p).mul_left _).tsum_add (term_summable h1 p)]
  have E (m:Mode):
      ((μ⁻¹^2:ℝ):ℂ)*term (phase m) (dModes (dModes c (coordinate 0)) (coordinate 0) m) p+
      term (phase m) (dModes (dModes c (coordinate 1)) (coordinate 1) m) p =
        if m=0 then 0 else term (phase m) (a m) p :=by
    have H:=mode_lap hμ a m
    change ((μ⁻¹^2:ℝ):ℂ)*dModes (dModes c (coordinate 0)) (coordinate 0) m+
      dModes (dModes c (coordinate 1)) (coordinate 1) m=_ at H
    unfold term
    simp only [smul_eq_mul]
    rw [show ((μ⁻¹^2:ℝ):ℂ)*(Complex.exp (phase m p)*dModes (dModes c (coordinate 0)) (coordinate 0) m)+
      Complex.exp (phase m p)*dModes (dModes c (coordinate 1)) (coordinate 1) m =
      Complex.exp (phase m p)*(((μ⁻¹^2:ℝ):ℂ)*dModes (dModes c (coordinate 0)) (coordinate 0) m+
        dModes (dModes c (coordinate 1)) (coordinate 1) m) by ring,H]
    by_cases hm:m=0 <;> simp [hm]
  change (∑' m:Mode, (((μ⁻¹^2:ℝ):ℂ)*term (phase m) (dModes (dModes c (coordinate 0)) (coordinate 0) m) p+
    term (phase m) (dModes (dModes c (coordinate 1)) (coordinate 1) m) p))=_
  rw [tsum_congr E]
  have H:=(term_summable ha p).tsum_eq_add_tsum_ite (0:Mode)
  have Z:term (phase 0) (a 0) p=a 0:=by
    unfold term phase
    rw [modeLinear_zero]
    simp
  rw [Z] at H
  exact (eq_sub_iff_add_eq).2 (by simpa [add_comm] using H.symm)

/-- Genuine smooth inverse modulo the constant mode on the flat
periodic rectangle, for any nonzero conformal modulus. -/
private theorem complex_periodic_inverse {μ:ℝ}(hμ:μ≠0)
    {f:Plane→ℂ}(hf:ContDiff ℝ ∞ f)
    (hp:∀ v∈periodLattice,∀p,f (p+v)=f p):
    ∃ u:Plane→ℂ,∃ c:ℂ,ContDiff ℝ ∞ u∧
      (∀ v∈periodLattice,∀p,u (p+v)=u p)∧
      ∀p,lapC μ u p=f p-c:=by
  let a:=coefficient (smoothSource f hf hp)
  have ha:=coefficient_decay (smoothSource f hf hp)
  refine ⟨series (inverseModes μ a),a 0,series_smooth (inverse_decay hμ ha),?_,?_⟩
  · intro v hv
    exact series_periodic _ v hv
  · intro p
    rw [inverse_lap hμ ha,show series a=f from invert_source f hf hp]

/-! ## Real odd-odd inverse

Take the real part of the complex solution and antisymmetrize in both
coordinates. This kills the constant mode without any extra Fourier
parity or zero-average hypothesis. -/

private def dirR(v:Plane)(f:Plane→ℝ)(p:Plane):ℝ:=(fderiv ℝ f p) v

private def lapR (μ:ℝ)(f:Plane→ℝ)(p:Plane):ℝ:=
  μ⁻¹^2*dirR (coordinate 0) (dirR (coordinate 0) f) p+
  dirR (coordinate 1) (dirR (coordinate 1) f) p

private theorem dir_smooth {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f:Plane→F}(hf:ContDiff ℝ ∞ f)(v:Plane):
    ContDiff ℝ ∞ (fun p=>(fderiv ℝ f p) v) :=
  (ContinuousLinearMap.apply ℝ F v).contDiff.comp (hf.fderiv_right (by simp))

private theorem dir_re {f:Plane→ℂ}(hf:ContDiff ℝ ∞ f)(v:Plane):
    dirR v (fun p=>(f p).re)=fun p=>(dirC v f p).re:=by
  funext p
  unfold dirR dirC
  have H:HasFDerivAt (fun p=>(f p).re) (Complex.reCLM.comp (fderiv ℝ f p)) p:=
    Complex.reCLM.hasFDerivAt.comp p (hf.differentiable (by simp) p).hasFDerivAt
  rw [H.fderiv]
  rfl

private theorem lap_re {f:Plane→ℂ}(hf:ContDiff ℝ ∞ f)(μ:ℝ)(p:Plane):
    lapR μ (fun p=>(f p).re) p=(lapC μ f p).re:=by
  unfold lapR lapC
  have h0 : ContDiff ℝ ∞ (dirC (coordinate 0) f):=dir_smooth hf _
  have h1 : ContDiff ℝ ∞ (dirC (coordinate 1) f):=dir_smooth hf _
  rw [dir_re hf (coordinate 0),dir_re h0 (coordinate 0),dir_re hf (coordinate 1),dir_re h1 (coordinate 1)]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

private theorem period_generator(i:Fin 2):rBasis i∈periodLattice :=
  Submodule.subset_span ⟨i,rfl⟩

private theorem coord0:coordinate 0=(1,0):=Module.Basis.finTwoProd_zero ℝ
private theorem coord1:coordinate 1=(0,1):=Module.Basis.finTwoProd_one ℝ

private theorem period0:(2*Real.pi,0)∈periodLattice:=by
  have H:=period_generator 0
  rw [rBasis_apply,coord0] at H
  simpa using H

private theorem period1:(0,2*Real.pi)∈periodLattice:=by
  have H:=period_generator 1
  rw [rBasis_apply,coord1] at H
  simpa using H

private theorem source_periodic {F:Type*}{f:Plane→F}
    (h0:Function.Periodic f (2*Real.pi,0))(h1:Function.Periodic f (0,2*Real.pi)):
    ∀ v∈periodLattice, Function.Periodic f v:=by
  intro v hv
  refine Submodule.span_induction (p:=fun v _=>Function.Periodic f v) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨i,rfl⟩
    fin_cases i
    · change Function.Periodic f (rBasis 0)
      rw [rBasis_apply,coord0]
      simpa using h0
    · change Function.Periodic f (rBasis 1)
      rw [rBasis_apply,coord1]
      simpa using h1
  · intro p; simp
  · intro x y _ _ hx hy p
    rw [←add_assoc,hy,hx]
  · intro n x _ hx
    exact hx.zsmul n

private theorem real_periodic_inverse {μ:ℝ}(hμ:μ≠0)
    {f:Plane→ℝ}(hf:ContDiff ℝ ∞ f)
    (h0:Function.Periodic f (2*Real.pi,0))(h1:Function.Periodic f (0,2*Real.pi)):
    ∃ u:Plane→ℝ,∃ c:ℝ,ContDiff ℝ ∞ u∧
      Function.Periodic u (2*Real.pi,0)∧Function.Periodic u (0,2*Real.pi)∧
      ∀p,lapR μ u p=f p-c:=by
  have hF:ContDiff ℝ ∞ (fun p=>(f p:ℂ)):=Complex.ofRealCLM.contDiff.comp hf
  have hp:∀v∈periodLattice,∀p,(f (p+v):ℂ)=(f p:ℂ):=by
    intro v hv p
    rw [source_periodic h0 h1 v hv p]
  obtain ⟨U,c,hU,hpU,h⟩:=complex_periodic_inverse hμ hF hp
  refine ⟨fun p=>(U p).re,c.re,Complex.reCLM.contDiff.comp hU,?_,?_,?_⟩
  · intro p
    exact congrArg Complex.re (hpU _ period0 p)
  · intro p
    exact congrArg Complex.re (hpU _ period1 p)
  · intro p
    rw [lap_re hU,h p,Complex.sub_re,Complex.ofReal_re]

private def flipX : Plane→L[ℝ]Plane :=
  (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

private def flipY : Plane→L[ℝ]Plane :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem flipX_apply(p:Plane):flipX p=(-p.1,p.2):=rfl
private theorem flipY_apply(p:Plane):flipY p=(p.1,-p.2):=rfl

private theorem dir_comp {f:Plane→ℝ}(hf:ContDiff ℝ ∞ f)(R:Plane→L[ℝ]Plane)(v:Plane):
    dirR v (fun p=>f (R p))=fun p=>dirR (R v) f (R p):=by
  funext p
  have H:=((hf.differentiable (by simp) (R p)).hasFDerivAt.comp p R.hasFDerivAt).fderiv
  unfold dirR
  change (fderiv ℝ (f ∘ R) p) v=_
  rw [H]
  rfl

private theorem dir_scale_direction (f:Plane→ℝ)(v:Plane)(s:ℝ):
    dirR (s•v) f=fun p=>s*dirR v f p:=by
  funext p
  simp [dirR,map_smul,smul_eq_mul]

private theorem dir_scale {f:Plane→ℝ}(hf:ContDiff ℝ ∞ f)(v:Plane)(s:ℝ):
    dirR v (fun p=>s*f p)=fun p=>s*dirR v f p:=by
  funext p
  have H:=((hf.differentiable (by simp) p).hasFDerivAt.const_mul s).fderiv
  unfold dirR
  rw [H]
  simp

private theorem dir_sub {f g:Plane→ℝ}(hf:ContDiff ℝ ∞ f)(hg:ContDiff ℝ ∞ g)(v:Plane):
    dirR v (fun p=>f p-g p)=fun p=>dirR v f p-dirR v g p:=by
  funext p
  have H:=((hf.differentiable (by simp) p).hasFDerivAt.sub
    (hg.differentiable (by simp) p).hasFDerivAt).fderiv
  unfold dirR
  change (fderiv ℝ (f-g) p) v=_
  rw [H]
  simp

private theorem dir_twice_reflect {f:Plane→ℝ}(hf:ContDiff ℝ ∞ f)
    (R:Plane→L[ℝ]Plane)(v:Plane){s:ℝ}(hR:R v=s•v)(hs:s^2=1):
    dirR v (dirR v (fun p=>f (R p)))=fun p=>dirR v (dirR v f) (R p):=by
  have hg:ContDiff ℝ ∞ (dirR (R v) f):=dir_smooth hf _
  have hv:ContDiff ℝ ∞ (dirR v f):=dir_smooth hf _
  rw [dir_comp hf R v,dir_comp hg R v]
  funext p
  rw [hR,dir_scale_direction (dirR (s•v) f) v s]
  rw [dir_scale_direction f v s,dir_scale hv v s]
  calc _ = s^2*dirR v (dirR v f) (R p) := by ring
       _ = _ := by rw [hs,one_mul]

private theorem lap_reflect {f:Plane→ℝ}(hf:ContDiff ℝ ∞ f)
    (R:Plane→L[ℝ]Plane){sx sy:ℝ}(hx:R (coordinate 0)=sx•coordinate 0)
    (hy:R (coordinate 1)=sy•coordinate 1)(hx2:sx^2=1)(hy2:sy^2=1)(μ:ℝ):
    lapR μ (fun p=>f (R p))=fun p=>lapR μ f (R p):=by
  funext p
  unfold lapR
  rw [dir_twice_reflect hf R _ hx hx2,dir_twice_reflect hf R _ hy hy2]

private theorem lap_flipX {f:Plane→ℝ}(hf:ContDiff ℝ ∞ f)(μ:ℝ):
    lapR μ (fun p=>f (flipX p))=fun p=>lapR μ f (flipX p):=
  lap_reflect hf flipX (sx:=-1) (sy:=1)
    (by rw [coord0,flipX_apply];norm_num) (by rw [coord1,flipX_apply];norm_num)
    (by norm_num) (by norm_num) μ

private theorem lap_flipY {f:Plane→ℝ}(hf:ContDiff ℝ ∞ f)(μ:ℝ):
    lapR μ (fun p=>f (flipY p))=fun p=>lapR μ f (flipY p):=
  lap_reflect hf flipY (sx:=1) (sy:=-1)
    (by rw [coord0,flipY_apply];norm_num) (by rw [coord1,flipY_apply];norm_num)
    (by norm_num) (by norm_num) μ

private theorem lap_sub {f g:Plane→ℝ}(hf:ContDiff ℝ ∞ f)(hg:ContDiff ℝ ∞ g)(μ:ℝ):
    lapR μ (fun p=>f p-g p)=fun p=>lapR μ f p-lapR μ g p:=by
  funext p
  unfold lapR
  have F0:ContDiff ℝ ∞ (dirR (coordinate 0) f):=dir_smooth hf _
  have F1:ContDiff ℝ ∞ (dirR (coordinate 1) f):=dir_smooth hf _
  have G0:ContDiff ℝ ∞ (dirR (coordinate 0) g):=dir_smooth hg _
  have G1:ContDiff ℝ ∞ (dirR (coordinate 1) g):=dir_smooth hg _
  rw [dir_sub hf hg (coordinate 0),dir_sub F0 G0 (coordinate 0),
    dir_sub hf hg (coordinate 1),dir_sub F1 G1 (coordinate 1)]
  ring

private theorem lap_scale {f:Plane→ℝ}(hf:ContDiff ℝ ∞ f)(μ s:ℝ):
    lapR μ (fun p=>s*f p)=fun p=>s*lapR μ f p:=by
  funext p
  unfold lapR
  have F0:ContDiff ℝ ∞ (dirR (coordinate 0) f):=dir_smooth hf _
  have F1:ContDiff ℝ ∞ (dirR (coordinate 1) f):=dir_smooth hf _
  rw [dir_scale hf (coordinate 0) s,dir_scale F0 (coordinate 0) s,
    dir_scale hf (coordinate 1) s,dir_scale F1 (coordinate 1) s]
  ring

private def oddify (R:Plane→L[ℝ]Plane)(u:Plane→ℝ)(p:Plane):ℝ:=
  (1/2:ℝ)*(u p-u (R p))

private theorem oddify_smooth (R:Plane→L[ℝ]Plane){u:Plane→ℝ}(hu:ContDiff ℝ ∞ u):
    ContDiff ℝ ∞ (oddify R u):=
  contDiff_const.mul (hu.sub (hu.comp R.contDiff))

private theorem lap_oddify {u:Plane→ℝ}(hu:ContDiff ℝ ∞ u)(R:Plane→L[ℝ]Plane)(μ:ℝ)
    (hr:lapR μ (fun p=>u (R p))=fun p=>lapR μ u (R p)):
    lapR μ (oddify R u)=oddify R (lapR μ u):=by
  have hR:ContDiff ℝ ∞ (fun p=>u (R p)):=hu.comp R.contDiff
  unfold oddify
  rw [lap_scale (hu.sub hR) μ (1/2),lap_sub hu hR μ,hr]

private theorem oddify_periodic {u:Plane→ℝ}(R:Plane→L[ℝ]Plane){v:Plane}
    (hu:Function.Periodic u v)(hr:Function.Periodic u (R v)):
    Function.Periodic (oddify R u) v:=by
  intro p
  unfold oddify
  rw [hu,map_add,hr]

/-- Solve the actual constant-coefficient positive-modulus Poisson equation
for an arbitrary smooth real source periodic in both coordinates and odd
under each reflection. The solution is smooth on the entire covering
plane, periodic, and odd under both reflections (not just zero on a finite
boundary grid). This is the required corner-compatible Coulomb primitive. -/
theorem odd_odd_periodic_poisson {μ:ℝ}(hμ:0<μ)
    {f:Plane→ℝ}(hf:ContDiff ℝ ∞ f)
    (px:Function.Periodic f (2*Real.pi,0))(py:Function.Periodic f (0,2*Real.pi))
    (ox:∀x y,f (-x,y) = -f (x,y))(oy:∀x y,f (x,-y) = -f (x,y)):
    ∃ lam:Plane→ℝ, ContDiff ℝ ∞ lam∧
      Function.Periodic lam (2*Real.pi,0)∧Function.Periodic lam (0,2*Real.pi)∧
      (∀x y,lam (-x,y) = -lam (x,y))∧(∀x y,lam (x,-y) = -lam (x,y))∧
      ∀ p, μ⁻¹^2*(fderiv ℝ (fun q=>(fderiv ℝ lam q) (1,0)) p) (1,0)+
        (fderiv ℝ (fun q=>(fderiv ℝ lam q) (0,1)) p) (0,1)=f p := by
  obtain ⟨u,c,hu,pux,puy,hEq⟩:=real_periodic_inverse hμ.ne' hf px py
  let U:=oddify flipX u
  let L:=oddify flipY U
  have hU:ContDiff ℝ ∞ U:=oddify_smooth flipX hu
  have hL:ContDiff ℝ ∞ L:=oddify_smooth flipY hU
  have pUx:Function.Periodic U (2*Real.pi,0) := oddify_periodic flipX pux (by
    rw [flipX_apply]
    simpa using pux.neg)
  have pUy:Function.Periodic U (0,2*Real.pi) := oddify_periodic flipX puy (by simpa [flipX_apply] using puy)
  refine ⟨L,hL,oddify_periodic flipY pUx (by simpa [flipY_apply] using pUx),
    oddify_periodic flipY pUy (by rw [flipY_apply];simpa using pUy.neg),?_,?_,?_⟩
  · intro x y
    simp [L,U,oddify,flipX_apply,flipY_apply]; ring
  · intro x y
    dsimp [L,U,oddify,flipX_apply,flipY_apply]
    ring
  · have H:lapR μ u=fun p=>f p-c:=funext hEq
    have h1:lapR μ U=f:=by
      rw [show U=oddify flipX u from rfl,lap_oddify hu flipX μ (lap_flipX hu μ),H]
      funext p
      rw [oddify,flipX_apply,ox]
      ring
    have h2:lapR μ L=f:=by
      rw [show L=oddify flipY U from rfl,lap_oddify hU flipY μ (lap_flipY hU μ),h1]
      funext p
      rw [oddify,flipY_apply,oy]
      ring
    intro p
    have h:=congrFun h2 p
    unfold lapR dirR at h
    rw [coord0,coord1] at h
    exact h

end TruthMines.Results.KerrDeSitterUniqueness.PeriodicPoisson
