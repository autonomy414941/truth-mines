/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialEuclidean
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-! # Elementary-flatness tensor algebra in the actual Cartesian chart

Smooth even signed profiles and the elementary-flatness trace are
explicit hypotheses. Twice applying the existing smooth transverse
division gives an even smooth coefficient of the quadratic radial
tensor. Its radial lift yields the actual Cartesian metric slots.
The off-axis quadratic form is precisely the corresponding polar
metric, and the axis matrix is positive definite.

No regularity or trace of any limiting physical solution, filled
manifold construction, or global completeness is asserted here. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Matrix
open scoped ContDiff Matrix BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

/-- Two genuine smooth transverse divisions of an even profile
vanishing on the axis. The smooth quotient remains even. -/
theorem even_vanishing_square_factor {f:OrbitPlane→ℝ}
    (fs:ContDiff ℝ ∞ f)(he:∀x y,f (-x,y)=f (x,y))(h0:∀y,f (0,y)=0):
    ∃H:OrbitPlane→ℝ,ContDiff ℝ ∞ H ∧ (∀x y,H (-x,y)=H (x,y)) ∧
      ∀p,f p=p.1^2*H p:=by
  let u:OrbitPlane→ℝ:=fun p=>f (p.2,p.1)
  have us:ContDiff ℝ ∞ u:=fs.comp (contDiff_snd.prodMk contDiff_fst)
  have u0:∀y,u (y,0)=0:=h0
  have u01:∀y,SmoothAxisDivision.orbitD 1 u (y,0)=0:=by
    intro y
    have Z:=orbD_signY us 1 (fun x t=>by rw [one_mul];exact he t x) 1 y 0
    norm_num at Z
    change orbD 1 u (y,0)=0
    linarith
  obtain ⟨A,As,Ae,Az⟩:=SmoothAxisDivision.smooth_transverse_division us u0
  obtain ⟨C,Cs,Ce,_⟩:=SmoothAxisDivision.smooth_transverse_division As (fun y=>(Az y).trans (u01 y))
  let H:OrbitPlane→ℝ:=fun p=>C (p.2,p.1)
  have Hs:ContDiff ℝ ∞ H:=Cs.comp (contDiff_snd.prodMk contDiff_fst)
  have fac(p:OrbitPlane):f p=p.1^2*H p:=by
    have J:=Ae (p.2,p.1)
    rw [Ce (p.2,p.1)] at J
    change f p=p.1*(p.1*H p) at J
    simpa only [pow_two,mul_assoc] using J
  refine ⟨H,Hs,?_,fac⟩
  intro x y
  by_cases hx:x=0
  · simp [hx]
  · have Z:=he x y
    rw [fac (-x,y),fac (x,y)] at Z
    change (-x)^2*H (-x,y)=x^2*H (x,y) at Z
    rw [neg_sq] at Z
    exact mul_left_cancel₀ (pow_ne_zero 2 hx) Z

/-- The literal Cartesian coefficient matrix of the rotationally
symmetric metric. The fourth coordinate is noncollapsing and the
coefficients are independent of it. -/
def elementaryFlatCartesianMetric (E P W H:OrbitPlane→ℝ)(z:E₃):Matrix (Fin 4) (Fin 4) ℝ:=
  !![lift3 P z+lift3 H z*(z 0)^2, lift3 H z*z 0*z 1, 0, 0;
    lift3 H z*z 1*z 0, lift3 P z+lift3 H z*(z 1)^2, 0, 0;
    0, 0, lift3 E z, 0;
    0, 0, 0, lift3 W z]

private theorem elementaryFlat_metric_symm (E P W H:OrbitPlane→ℝ)(z:E₃):
    (elementaryFlatCartesianMetric E P W H z).IsSymm:=by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [elementaryFlatCartesianMetric] <;> ring

private theorem elementaryFlat_metric_quadratic (E P W H:OrbitPlane→ℝ)(z:E₃)(v:Fin 4→ℝ):
    star v ⬝ᵥ (elementaryFlatCartesianMetric E P W H z *ᵥ v)=
      lift3 P z*(v 0^2+v 1^2)+lift3 H z*(z 0*v 0+z 1*v 1)^2+
        lift3 E z*v 2^2+lift3 W z*v 3^2:=by
  simp only [dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial,Fin.sum_univ_four]
  simp [elementaryFlatCartesianMetric]
  ring

private theorem elementaryFlat_metric_off_axis (E P W H:OrbitPlane→ℝ)
    (hfac:∀p,E p-P p=p.1^2*H p)(z:E₃)(hz:radialProj z≠0)(v:Fin 4→ℝ):
    star v ⬝ᵥ (elementaryFlatCartesianMetric E P W H z *ᵥ v)=
      lift3 E z*(((z 0*v 0+z 1*v 1)/‖radialProj z‖)^2+v 2^2)+
      ‖radialProj z‖^2*lift3 P z*((z 0*v 1-z 1*v 0)/‖radialProj z‖^2)^2+
      lift3 W z*v 3^2:=by
  let r:=‖radialProj z‖
  have hr:0<r:=norm_pos_iff.mpr hz
  have hr2:r^2=(z 0)^2+(z 1)^2:=radialNorm_sq z
  have hE:lift3 E z-lift3 P z=r^2*lift3 H z:=hfac (radialPoint z)
  have hH:lift3 H z=(lift3 E z-lift3 P z)/r^2:=
    (eq_div_iff (pow_ne_zero _ hr.ne')).2 (by rw [mul_comm,←hE])
  have hv:v 0^2+v 1^2=((z 0*v 0+z 1*v 1)^2+(z 0*v 1-z 1*v 0)^2)/r^2:=by
    apply (eq_div_iff (pow_ne_zero _ hr.ne')).2
    rw [hr2]
    ring
  rw [elementaryFlat_metric_quadratic,hH,hv]
  change _=lift3 E z*(((z 0*v 0+z 1*v 1)/r)^2+v 2^2)+
      r^2*lift3 P z*((z 0*v 1-z 1*v 0)/r^2)^2+lift3 W z*v 3^2
  field_simp [hr.ne']
  ring

private theorem positive_four_weighted_squares {a b c d u v w x:ℝ}
    (ha:0<a)(hb:0<b)(hc:0<c)(hd:0<d)
    (hn:u≠0∨v≠0∨w≠0∨x≠0):
    0<a*u^2+b*v^2+c*w^2+d*x^2:=by
  have h1:=mul_nonneg ha.le (sq_nonneg u)
  have h2:=mul_nonneg hb.le (sq_nonneg v)
  have h3:=mul_nonneg hc.le (sq_nonneg w)
  have h4:=mul_nonneg hd.le (sq_nonneg x)
  rcases hn with hu|hv|hw|hx
  · linarith only [mul_pos ha (sq_pos_of_ne_zero hu),h2,h3,h4]
  · linarith only [h1,mul_pos hb (sq_pos_of_ne_zero hv),h3,h4]
  · linarith only [h1,h2,mul_pos hc (sq_pos_of_ne_zero hw),h4]
  · linarith only [h1,h2,h3,mul_pos hd (sq_pos_of_ne_zero hx)]

private theorem nonzero_four_coordinates {v:Fin 4→ℝ}(hv:v≠0):
    v 0≠0∨v 1≠0∨v 2≠0∨v 3≠0:=by
  by_contra! h
  obtain ⟨h0,h1,h2,h3⟩:=h
  exact hv (funext fun i=>by fin_cases i <;> assumption)

private theorem nonzero_polar_coordinates (z:E₃)(hz:radialProj z≠0)
    {v:Fin 4→ℝ}(hv:v≠0):
    (z 0*v 0+z 1*v 1)/‖radialProj z‖≠0∨v 2≠0∨
      (z 0*v 1-z 1*v 0)/‖radialProj z‖^2≠0∨v 3≠0:=by
  by_contra! h
  obtain ⟨hD,h2,hC,h3⟩:=h
  let r:=‖radialProj z‖
  have hr:0<r:=norm_pos_iff.mpr hz
  have hdot:z 0*v 0+z 1*v 1=0:=(div_eq_zero_iff.mp hD).resolve_right hr.ne'
  have hcross:z 0*v 1-z 1*v 0=0:=(div_eq_zero_iff.mp hC).resolve_right (pow_ne_zero _ hr.ne')
  have h0:r^2*v 0=0:=by
    rw [radialNorm_sq z]
    linear_combination z 0*hdot-z 1*hcross
  have h1:r^2*v 1=0:=by
    rw [radialNorm_sq z]
    linear_combination z 1*hdot+z 0*hcross
  have hv0: v 0=0:=(mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hr.ne')
  have hv1: v 1=0:=(mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hr.ne')
  exact hv (funext fun i=>by fin_cases i <;> assumption)

private theorem elementaryFlat_metric_posDef (E P W H:OrbitPlane→ℝ)
    (hE:∀p,0<E p)(hP:∀p,0<P p)(hW:∀p,0<W p)
    (hfac:∀p,E p-P p=p.1^2*H p)(z:E₃):
    (elementaryFlatCartesianMetric E P W H z).PosDef:=by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (elementaryFlat_metric_symm E P W H z))
  intro v hv
  by_cases hz:radialProj z=0
  · obtain ⟨hx,hy⟩:=(radialAxis_zero_iff z).mp hz
    rw [elementaryFlat_metric_quadratic,hx,hy]
    have J:lift3 P z*(v 0^2+v 1^2)+lift3 H z*(0*v 0+0*v 1)^2+lift3 E z*v 2^2+lift3 W z*v 3^2=
        lift3 P z*v 0^2+lift3 P z*v 1^2+lift3 E z*v 2^2+lift3 W z*v 3^2:=by ring
    rw [J]
    exact positive_four_weighted_squares (hP _) (hP _) (hE _) (hW _) (nonzero_four_coordinates hv)
  · rw [elementaryFlat_metric_off_axis E P W H hfac z hz v,mul_add]
    exact positive_four_weighted_squares (hE _) (hE _)
      (mul_pos (sq_pos_of_ne_zero (norm_pos_iff.mpr hz).ne') (hP _)) (hW _)
      (nonzero_polar_coordinates z hz hv)

private theorem elementaryFlat_metric_axis (E P W H:OrbitPlane→ℝ)
    (hfac:∀p,E p-P p=p.1^2*H p)(z:E₃)(hz:radialProj z=0):
    elementaryFlatCartesianMetric E P W H z=Matrix.diagonal ![lift3 E z,lift3 E z,lift3 E z,lift3 W z]:=by
  obtain ⟨hx,hy⟩:=(radialAxis_zero_iff z).mp hz
  have Z:=hfac (radialPoint z)
  have hnorm:(radialPoint z).1=0:=by simp [radialPoint,hz]
  rw [hnorm] at Z
  have hEP:lift3 P z=lift3 E z:=by
    change P (radialPoint z)=E (radialPoint z)
    norm_num at Z
    linarith
  ext i j
  fin_cases i <;> fin_cases j <;> simp [elementaryFlatCartesianMetric,hx,hy,hEP]

/-- Given the explicit smooth even signed profiles and the actual
elementary-flatness trace, the Cartesian metric across the axis is
smooth and positive definite. The last two formulas exhibit its
axis value and its exact off-axis polar quadratic form, including the
collapsing angular warp r² P. -/
theorem elementaryFlat_cartesian_tensor_extension (σ h g:OrbitPlane→ℝ)
    (hσ:ContDiff ℝ ∞ σ)(hh:ContDiff ℝ ∞ h)(hg:ContDiff ℝ ∞ g)
    (hσe:∀x y,σ (-x,y)=σ (x,y))(hhe:∀x y,h (-x,y)=h (x,y))
    (hge:∀x y,g (-x,y)=g (x,y))(hgp:∀p,0<g p)
    (htrace:∀y,Real.exp (2*σ (0,y))=g (0,y)^2*Real.exp (-2*h (0,y))):
    let E:=fun p=>Real.exp (2*σ p)
    let P:=fun p=>g p^2*Real.exp (-2*h p)
    let W:=fun p=>Real.exp (2*h p)
    ∃H:OrbitPlane→ℝ,ContDiff ℝ ∞ H ∧ (∀x y,H (-x,y)=H (x,y)) ∧
      (∀p,E p-P p=p.1^2*H p) ∧
      (∀i j:Fin 4,ContDiff ℝ ∞ (fun z:E₃×ℝ=>elementaryFlatCartesianMetric E P W H z.1 i j)) ∧
      (∀z:E₃,(elementaryFlatCartesianMetric E P W H z).PosDef) ∧
      (∀z:E₃,radialProj z=0→elementaryFlatCartesianMetric E P W H z=
        Matrix.diagonal ![lift3 E z,lift3 E z,lift3 E z,lift3 W z]) ∧
      (∀(z:E₃),radialProj z≠0→∀v:Fin 4→ℝ,
        star v ⬝ᵥ (elementaryFlatCartesianMetric E P W H z *ᵥ v)=
        lift3 E z*(((z 0*v 0+z 1*v 1)/‖radialProj z‖)^2+v 2^2)+
        ‖radialProj z‖^2*lift3 P z*((z 0*v 1-z 1*v 0)/‖radialProj z‖^2)^2+
        lift3 W z*v 3^2):=by
  intro E P W
  have Es:ContDiff ℝ ∞ E:=Real.contDiff_exp.comp (contDiff_const.mul hσ)
  have Ps:ContDiff ℝ ∞ P:=(hg.pow 2).mul (Real.contDiff_exp.comp (contDiff_const.mul hh))
  have Ws:ContDiff ℝ ∞ W:=Real.contDiff_exp.comp (contDiff_const.mul hh)
  have Ee:∀x y,E (-x,y)=E (x,y):=by intro x y;unfold E;rw [hσe]
  have Pe:∀x y,P (-x,y)=P (x,y):=by intro x y;unfold P;rw [hhe,hge]
  have We:∀x y,W (-x,y)=W (x,y):=by intro x y;unfold W;rw [hhe]
  obtain ⟨H,Hs,He,Hfac⟩:=even_vanishing_square_factor (Es.sub Ps)
    (fun x y=>by change E (-x,y)-P (-x,y)=E (x,y)-P (x,y);rw [Ee,Pe])
    (fun y=>sub_eq_zero.mpr (htrace y))
  have hEpos(p:OrbitPlane):0<E p:=Real.exp_pos _
  have hPpos(p:OrbitPlane):0<P p:=mul_pos (sq_pos_of_ne_zero (hgp p).ne') (Real.exp_pos _)
  have hWpos(p:OrbitPlane):0<W p:=Real.exp_pos _
  refine ⟨H,Hs,He,Hfac,?_,elementaryFlat_metric_posDef E P W H hEpos hPpos hWpos Hfac,
    elementaryFlat_metric_axis E P W H Hfac,elementaryFlat_metric_off_axis E P W H Hfac⟩
  have eS:ContDiff ℝ ∞ (fun z:E₃×ℝ=>lift3 E z.1):=(lift3_smooth Es Ee).comp contDiff_fst
  have pS:ContDiff ℝ ∞ (fun z:E₃×ℝ=>lift3 P z.1):=(lift3_smooth Ps Pe).comp contDiff_fst
  have wS:ContDiff ℝ ∞ (fun z:E₃×ℝ=>lift3 W z.1):=(lift3_smooth Ws We).comp contDiff_fst
  have hS:ContDiff ℝ ∞ (fun z:E₃×ℝ=>lift3 H z.1):=(lift3_smooth Hs He).comp contDiff_fst
  have x0:ContDiff ℝ ∞ (fun z:E₃×ℝ=>z.1 0):=(EuclideanSpace.proj (0:Fin 3):E₃→L[ℝ]ℝ).contDiff.comp contDiff_fst
  have x1:ContDiff ℝ ∞ (fun z:E₃×ℝ=>z.1 1):=(EuclideanSpace.proj (1:Fin 3):E₃→L[ℝ]ℝ).contDiff.comp contDiff_fst
  intro i j
  fin_cases i <;> fin_cases j <;> simp [elementaryFlatCartesianMetric] <;> fun_prop

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
