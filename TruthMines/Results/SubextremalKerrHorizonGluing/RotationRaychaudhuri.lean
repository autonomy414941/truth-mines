module

public import TruthMines.Results.SubextremalKerrHorizonGluing.RotationWindowConstraint

/-!
# Exact lapse expense for rotating nonlinear shear

The conformal shape has determinant independent of generator time.
Its actual shear contraction gives the optical expense of the
exponential-area interval. No approximation of the lapse equation
or polarization is used.
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Rotation

open TruthMines.BlackHoleUniqueness

def expRadius (z : Vec4) := Real.exp (z 1/2)

lemma expRadius_pos (z : Vec4) : 0<expRadius z := Real.exp_pos _

lemma expRadius_smooth : ContDiff ℝ smoothOrder expRadius :=
  ((coordCLM4 1).contDiff.div_const 2).exp

lemma expRadius_sq (z : Vec4) : expRadius z^2=density z := by
  unfold expRadius density
  rw [← Real.exp_nat_mul]
  congr 1
  ring

lemma expRadius_time (z : Vec4) : pderiv4 1 expRadius z=expRadius z/2 := by
  have h := (((PD.time z).div (PD.const 2) (by norm_num)).exp).eq
  unfold expRadius
  convert h using 1 <;> ring

lemma expRadius_accel (z : Vec4) : pderiv4 1 (pderiv4 1 expRadius) z=expRadius z/4 := by
  have he : pderiv4 1 expRadius=fun p=>expRadius p/2 := funext expRadius_time
  rw [he,(Polarization.half (PD.of_diff 1 (expRadius_smooth.differentiable (by simp [smoothOrder]) z))).eq,
    expRadius_time]
  ring

def conformal (ρ χ : Vec4→ℝ) (i : Fin 3) (z : Vec4) :=
  roundWeight4 z*shape (ρ z) (χ z) i

def rotationEnergy (ρ χ : Vec4→ℝ) (z : Vec4) :=
  (pderiv4 1 ρ z)^2+(Real.sinh (ρ z))^2*(pderiv4 1 χ z)^2

variable {ρ χ : Vec4→ℝ} (hr : ContDiff ℝ smoothOrder ρ) (hc : ContDiff ℝ smoothOrder χ)

include hr hc

lemma conformal_smooth (i : Fin 3) : ContDiff ℝ smoothOrder (conformal ρ χ i) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  exact contDiff_roundWeight4.contDiffAt.mul (shape_regular hr.contDiffAt hc.contDiffAt i)

omit hr hc in
lemma conformal_pos (z : Vec4) : 0<conformal ρ χ 0 z :=
  mul_pos (roundWeight4_pos z) (shape_pos _ _)

omit hr hc in
lemma conformal_det (z : Vec4) :
    conformal ρ χ 0 z*conformal ρ χ 2 z-(conformal ρ χ 1 z)^2=(roundWeight4 z)^2 :=
  scaledShape_det (fun _=>1) roundWeight4 ρ χ z

lemma conformal_det_time (z : Vec4) :
    conformal ρ χ 2 z*pderiv4 1 (conformal ρ χ 0) z+
      conformal ρ χ 0 z*pderiv4 1 (conformal ρ χ 2) z-
        2*conformal ρ χ 1 z*pderiv4 1 (conformal ρ χ 1) z=0 := by
  have h (i : Fin 3) := (conformal_smooth hr hc i).differentiable (by simp [smoothOrder]) z
  have he := congrArg (fun f : Vec4→ℝ=>pderiv4 1 f z) (funext (conformal_det (ρ:=ρ) (χ:=χ)))
  simp only [sq] at he
  rw [pderiv4_sub ((h 0).fun_mul (h 2)) ((h 1).fun_mul (h 1)),
    pderiv4_mul (h 0) (h 2),pderiv4_mul (h 1) (h 1)] at he
  rw [((angular_weight z).mul (angular_weight z)).eq] at he
  linear_combination he
theorem conformal_energy (z : Vec4) :
    sphereMetricVShearSq4 (conformal ρ χ 0) (conformal ρ χ 1) (conformal ρ χ 2) z=
      2*rotationEnergy ρ χ z := by
  let A := scaledShape (fun _=>1) roundWeight4 ρ χ
  change sphereMetricVShearSq4 A.l A.m A.n z=_
  rw [Base.energy,scaledShape_contract contDiff_roundWeight4.contDiffAt
    (hr.contDiffAt.of_le (by simp [smoothOrder])) (hc.contDiffAt.of_le (by simp [smoothOrder]))
    (roundWeight4_ne_zero z) 1,(angular_weight z).eq]
  unfold rotationEnergy
  ring

def rotatingExpense (ρ χ : Vec4→ℝ) (z : Vec4) :=
  (1+rotationEnergy ρ χ z)/4

/-- A true stage-zero vacuum metric of exponential area has precisely
this logarithmic lapse derivative at every generator point. -/
theorem expense_of_vacuum {Ω : Vec4→ℝ} {a b : ℝ}
    (hΩ : ContDiffOn ℝ 2 Ω (cylH4 a b))
    (hpos : ∀ z∈cylH4 a b,0<Ω z)
    {z : Vec4} (hz : z∈cylH4 a b) (hz0 : z 0=0)
    (hRic : ricci4 (jetDoubleNullMetric4 (rotatingWindow Ω ρ χ).jet) z 1 1=0) :
    (rotatingWindow Ω ρ χ).logD 1 z=rotatingExpense ρ χ z := by
  have h2 (i : Fin 3) : ContDiffOn ℝ 2 (conformal ρ χ i) (cylH4 a b) :=
    ((conformal_smooth hr hc i).of_le (by simp [smoothOrder])).contDiffOn
  have he := ricci4_stage0_one_one hΩ (expRadius_smooth.of_le (by simp [smoothOrder])).contDiffOn
    (h2 0) (h2 1) (h2 2) hpos (fun w _=>expRadius_pos w) (fun w _=>conformal_pos w)
    (fun w _=>by rw [conformal_det]; exact sq_pos_of_ne_zero (roundWeight4_ne_zero w))
    (fun w _ _=>conformal_det_time hr hc w) hz hz0
  have hfield (i : Fin 3) :
      (fun w=>expRadius w^2*conformal ρ χ i w)=
      (fun w=>windowArea w*shape (ρ w) (χ w) i) := by
    funext w
    rw [expRadius_sq]
    unfold windowArea conformal
    ring
  dsimp only at he
  rw [hfield,hfield,hfield] at he
  change ricci4 (jetDoubleNullMetric4 (rotatingWindow Ω ρ χ).jet) z 1 1=_ at he
  rw [hRic,expRadius_time,expRadius_accel,conformal_energy hr hc] at he
  have hΩd := (hΩ.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz)).differentiableAt (by decide)
  let A := rotatingWindow Ω ρ χ
  have hq : A.q=fun w=> -2*(Ω w*Ω w) := by
    funext w
    unfold Base.q A rotatingWindow scaledShape
    ring
  have hl : A.logD 1 z=pderiv4 1 Ω z/Ω z := by
    unfold Base.logD
    rw [hq,pderiv4_const_mul (hΩd.fun_mul hΩd),pderiv4_mul hΩd hΩd]
    field_simp [(hpos z hz).ne']
    ring
  change A.logD 1 z=rotatingExpense ρ χ z
  rw [hl]
  have hnon := (expRadius_pos z).ne'
  field_simp [hnon,(hpos z hz).ne'] at he ⊢
  unfold rotatingExpense
  field_simp [(hpos z hz).ne']
  nlinarith [he]

end TruthMines.SubextremalKerrHorizonGluing.Optics.Rotation
