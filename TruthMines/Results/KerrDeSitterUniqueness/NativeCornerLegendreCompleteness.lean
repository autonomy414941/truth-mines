/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerLegendreModes
public import Mathlib.Algebra.Polynomial.Sequence
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic

/-! # Completeness of the actual weighted corner Legendre modes

The shifted Legendre polynomials form a polynomial sequence of
degrees 0,1,... and therefore span all real polynomials by the
native degree-induction theorem. A continuous angular slice
can be approximated uniformly by such polynomials evaluated at
(1-cos(2θ))/2, using the continuous inverse coordinate. The
vanishing weighted moments then force the true weighted squared
norm of the centered slice to be zero.

This is conditional on continuity and all positive-mode vanishing;
no regularity or boundedness of limiting fields is inferred.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Polynomial
open scoped Topology ContDiff Interval Polynomial
open TruthMines.Core.Algebra.Polynomial.ShiftedLegendre
open TruthMines.Core.Analysis.EllipticRegularity.Nodal

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private def cornerLegendreCoordinate (θ:ℝ):ℝ:=(1-Real.cos (2*θ))/2

private theorem cornerLegendreCoordinate_continuous:Continuous cornerLegendreCoordinate :=
  (continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id))).div_const _

private theorem cornerLegendreCoordinate_mem (θ:ℝ):cornerLegendreCoordinate θ∈Icc (0:ℝ) 1:=by
  unfold cornerLegendreCoordinate
  exact ⟨by linarith [Real.cos_le_one (2*θ)],by linarith [Real.neg_one_le_cos (2*θ)]⟩

private def cornerLegendreCoordinateInverse (x:ℝ):ℝ:=Real.arccos (1-2*x)/2

private theorem cornerLegendreCoordinateInverse_continuous:Continuous cornerLegendreCoordinateInverse:=
  (Real.continuous_arccos.comp (continuous_const.sub (continuous_const.mul continuous_id))).div_const _

private theorem cornerLegendreCoordinateInverse_mem (x:ℝ):
    cornerLegendreCoordinateInverse x∈Icc (0:ℝ) (Real.pi/2):=by
  unfold cornerLegendreCoordinateInverse
  exact ⟨by linarith [Real.arccos_nonneg (1-2*x)],by linarith [Real.arccos_le_pi (1-2*x)]⟩

private theorem cornerLegendreCoordinate_left_inverse {θ:ℝ}(hθ:θ∈Icc (0:ℝ) (Real.pi/2)):
    cornerLegendreCoordinateInverse (cornerLegendreCoordinate θ)=θ:=by
  unfold cornerLegendreCoordinateInverse cornerLegendreCoordinate
  rw [show 1-2*((1-Real.cos (2*θ))/2)=Real.cos (2*θ) by ring,
    Real.arccos_cos (by linarith [hθ.1]) (by linarith [hθ.2])]
  ring

private theorem cornerLegendreProfile_polynomial (j:ℕ)(θ:ℝ):
    cornerLegendreProfile j θ=(shiftedLegendreReal j).eval (cornerLegendreCoordinate θ):=rfl

/-- The actual normalized shifted Legendre polynomials span all
real polynomials; the native sequence theorem performs the
leading-degree cancellation induction. -/
theorem cornerShiftedLegendre_span :
    Submodule.span ℝ (Set.range shiftedLegendreReal)=⊤:=by
  let S:Polynomial.Sequence ℝ:=
    { elems' := shiftedLegendreReal
      degree_eq' := by
        intro j
        rw [shiftedLegendreReal,Polynomial.degree_map_eq_of_injective (Int.cast_injective (α:=ℝ)),
          Polynomial.degree_shiftedLegendre] }
  exact S.span (fun i=>isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr (S.ne_zero i)))

private theorem cornerLegendreProfile_zero_index : cornerLegendreProfile 0=fun _=>1:=by
  funext θ
  rw [cornerLegendreProfile_polynomial]
  simp [shiftedLegendreReal,Polynomial.shiftedLegendre]

private theorem cornerLegendreWeight_mass :
    (∫θ in (0:ℝ)..Real.pi/2,Real.sin (2*θ))=1:=by
  have D(θ:ℝ):HasDerivAt (fun y=> -Real.cos (2*y)/2) (Real.sin (2*θ)) θ:=by
    have H:HasDerivAt (fun y:ℝ=>2*y) 2 θ:=by simpa using (hasDerivAt_id θ).const_mul 2
    have J:=(((Real.hasDerivAt_cos (2*θ)).comp θ H).neg).div_const 2
    change HasDerivAt (fun y=> -Real.cos (2*y)/2) (-(-Real.sin (2*θ)*2)/2) θ at J
    convert J using 1
    ring
  have H:Continuous (fun θ:ℝ=>Real.sin (2*θ)):=Real.continuous_sin.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _=>D θ) (H.intervalIntegrable _ _)]
  rw [show 2*(Real.pi/2)=Real.pi by ring,Real.cos_pi,mul_zero,Real.cos_zero]
  norm_num

private theorem cornerLegendreWeight_nonneg {θ:ℝ}(hθ:θ∈Icc (0:ℝ) (Real.pi/2)):
    0≤Real.sin (2*θ):=Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2])

/-- A continuous slice with all weighted Legendre moments zero is
orthogonal to every polynomial pulled back by the actual angular
coordinate. -/
private theorem cornerLegendre_all_polynomial_moments_zero
    {g:ℝ→ℝ}(gc:ContinuousOn g (Icc 0 (Real.pi/2)))
    (hzero:∀j:ℕ,(∫θ in (0:ℝ)..Real.pi/2,Real.sin (2*θ)*cornerLegendreProfile j θ*g θ)=0):
    ∀p:ℝ[X],(∫θ in (0:ℝ)..Real.pi/2,Real.sin (2*θ)*g θ*p.eval (cornerLegendreCoordinate θ))=0:=by
  let F(p:ℝ[X])(θ:ℝ):ℝ:=Real.sin (2*θ)*g θ*p.eval (cornerLegendreCoordinate θ)
  have Fc(p:ℝ[X]):ContinuousOn (F p) (Icc 0 (Real.pi/2)):=
    (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn).mul gc).mul
      (p.continuous.comp cornerLegendreCoordinate_continuous).continuousOn
  have FI(p:ℝ[X]):IntervalIntegrable (F p) volume 0 (Real.pi/2):=
    (Fc p).intervalIntegrable_of_Icc (by positivity)
  let L:ℝ[X]→ₗ[ℝ]ℝ:=
    { toFun := fun p=>∫θ in (0:ℝ)..Real.pi/2,F p θ
      map_add' := by
        intro p q
        change (∫θ in (0:ℝ)..Real.pi/2,F (p+q) θ)=_+_
        rw [show F (p+q)=fun θ=>F p θ+F q θ by
          funext θ;unfold F;rw [Polynomial.eval_add];ring,intervalIntegral.integral_add (FI p) (FI q)]
      map_smul' := by
        intro a p
        change (∫θ in (0:ℝ)..Real.pi/2,F (a•p) θ)=a*(∫θ in (0:ℝ)..Real.pi/2,F p θ)
        rw [show F (a•p)=fun θ=>a*F p θ by
          funext θ;unfold F;rw [Polynomial.eval_smul,smul_eq_mul];ring,intervalIntegral.integral_const_mul] }
  have hJ(j:ℕ):L (shiftedLegendreReal j)=0:=by
    change (∫θ in (0:ℝ)..Real.pi/2,F (shiftedLegendreReal j) θ)=0
    rw [show F (shiftedLegendreReal j)=fun θ=>Real.sin (2*θ)*cornerLegendreProfile j θ*g θ by
      funext θ;unfold F;rw [cornerLegendreProfile_polynomial];ring]
    exact hzero j
  have hK:Submodule.span ℝ (Set.range shiftedLegendreReal)≤LinearMap.ker L:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact LinearMap.mem_ker.mpr (hJ j)
  rw [cornerShiftedLegendre_span] at hK
  intro p
  exact LinearMap.mem_ker.mp (hK (Submodule.mem_top (x:=p)))

/-- Completeness on the actual angular interval: under continuity
and vanishing positive weighted modes, the true slice equals its
sine-weighted mean at every angle, including both endpoints. -/
theorem cornerLegendre_slice_constant_of_positive_modes_zero
    {f:ℝ→ℝ}(fc:ContinuousOn f (Icc 0 (Real.pi/2)))
    (hzero:∀j:ℕ,0<j→(∫θ in (0:ℝ)..Real.pi/2,
      Real.sin (2*θ)*cornerLegendreProfile j θ*f θ)=0):
    EqOn f (fun _=>∫θ in (0:ℝ)..Real.pi/2,Real.sin (2*θ)*f θ) (Icc 0 (Real.pi/2)):=by
  let w:=fun θ:ℝ=>Real.sin (2*θ)
  let m:=∫θ in (0:ℝ)..Real.pi/2,w θ*f θ
  let g:=fun θ=>f θ-m
  have hw:Continuous w:=Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have gc:ContinuousOn g (Icc 0 (Real.pi/2)):=fc.sub continuousOn_const
  have hz(j:ℕ):(∫θ in (0:ℝ)..Real.pi/2,w θ*cornerLegendreProfile j θ*g θ)=0:=by
    let q:=cornerLegendreProfile j
    have qc:Continuous q:=(cornerLegendreProfile_smooth j).continuous
    have hI:IntervalIntegrable (fun θ=>w θ*q θ*f θ) volume 0 (Real.pi/2):=
      ((hw.mul qc).continuousOn.mul fc).intervalIntegrable_of_Icc (by positivity)
    have hC:IntervalIntegrable (fun θ=>m*(w θ*q θ)) volume 0 (Real.pi/2):=
      (continuous_const.mul (hw.mul qc)).intervalIntegrable _ _
    change (∫θ in (0:ℝ)..Real.pi/2,w θ*q θ*g θ)=0
    rw [show (fun θ=>w θ*q θ*g θ)=(fun θ=>w θ*q θ*f θ-m*(w θ*q θ)) by
      funext θ;unfold g;ring,intervalIntegral.integral_sub hI hC,intervalIntegral.integral_const_mul]
    cases j with
    | zero =>
      change (∫θ in (0:ℝ)..Real.pi/2,w θ*cornerLegendreProfile 0 θ*f θ)-
        m*(∫θ in (0:ℝ)..Real.pi/2,w θ*cornerLegendreProfile 0 θ)=0
      rw [cornerLegendreProfile_zero_index]
      simp only [mul_one]
      rw [show (∫θ in (0:ℝ)..Real.pi/2,w θ)=1 from cornerLegendreWeight_mass]
      change m-m*1=0
      ring
    | succ j =>
      rw [show (∫θ in (0:ℝ)..Real.pi/2,w θ*q θ*f θ)=0 from hzero (j+1) (Nat.succ_pos j),
        show (∫θ in (0:ℝ)..Real.pi/2,w θ*q θ)=0 from
          cornerLegendre_profile_weighted_mean_zero (j+1) (Nat.succ_pos j)]
      ring
  have hP:=cornerLegendre_all_polynomial_moments_zero gc hz
  let I:=∫θ in (0:ℝ)..Real.pi/2,w θ*(g θ)^2
  let J:=∫θ in (0:ℝ)..Real.pi/2,w θ*|g θ|
  have I0:0≤I:=intervalIntegral.integral_nonneg (by positivity)
    (fun _ hθ=>mul_nonneg (cornerLegendreWeight_nonneg hθ) (sq_nonneg _))
  have J0:0≤J:=intervalIntegral.integral_nonneg (by positivity)
    (fun _ hθ=>mul_nonneg (cornerLegendreWeight_nonneg hθ) (abs_nonneg _))
  have hI:I=0:=by
    by_contra hne
    have hip:0<I:=lt_of_le_of_ne I0 (Ne.symm hne)
    let ε:=I/(2*(J+1))
    have he:0<ε:=by dsimp [ε];positivity
    let G:=g∘cornerLegendreCoordinateInverse
    have Gc:ContinuousOn G (Icc (0:ℝ) 1):=
      gc.comp cornerLegendreCoordinateInverse_continuous.continuousOn (fun x _=>cornerLegendreCoordinateInverse_mem x)
    obtain ⟨p,hp⟩:=exists_polynomial_near_of_continuousOn 0 1 G Gc ε he
    have ha(θ:ℝ)(hθ:θ∈Icc 0 (Real.pi/2)):
        |p.eval (cornerLegendreCoordinate θ)-g θ|<ε:=by
      have H:=hp (cornerLegendreCoordinate θ) (cornerLegendreCoordinate_mem θ)
      change |p.eval (cornerLegendreCoordinate θ)-g (cornerLegendreCoordinateInverse (cornerLegendreCoordinate θ))|<ε at H
      rw [cornerLegendreCoordinate_left_inverse hθ] at H
      exact H
    have hc1:ContinuousOn (fun θ=>w θ*(g θ)^2) (Icc 0 (Real.pi/2)):=
      hw.continuousOn.mul (gc.pow 2)
    have hc2:ContinuousOn (fun θ=>w θ*g θ*p.eval (cornerLegendreCoordinate θ)) (Icc 0 (Real.pi/2)):=
      (hw.continuousOn.mul gc).mul (p.continuous.comp cornerLegendreCoordinate_continuous).continuousOn
    have hc3:ContinuousOn (fun θ=>ε*(w θ*|g θ|)) (Icc 0 (Real.pi/2)):=
      continuousOn_const.mul (hw.continuousOn.mul gc.abs)
    have H:(∫θ in (0:ℝ)..Real.pi/2,w θ*(g θ)^2)≤
        ∫θ in (0:ℝ)..Real.pi/2,w θ*g θ*p.eval (cornerLegendreCoordinate θ)+ε*(w θ*|g θ|):=by
      apply intervalIntegral.integral_mono_on (by positivity)
        (hc1.intervalIntegrable_of_Icc (by positivity)) ((hc2.add hc3).intervalIntegrable_of_Icc (by positivity))
      intro θ hθ
      have he':|g θ-p.eval (cornerLegendreCoordinate θ)|≤ε:=by
        rw [abs_sub_comm]
        exact (ha θ hθ).le
      have HH:g θ*(g θ-p.eval (cornerLegendreCoordinate θ))≤|g θ| * ε:=by
        calc
          _≤|g θ*(g θ-p.eval (cornerLegendreCoordinate θ))|:=le_abs_self _
          _=|g θ| * |g θ-p.eval (cornerLegendreCoordinate θ)|:=abs_mul _ _
          _≤_:=mul_le_mul_of_nonneg_left he' (abs_nonneg _)
      have P:=mul_le_mul_of_nonneg_left HH (cornerLegendreWeight_nonneg hθ)
      change w θ*(g θ*(g θ-p.eval (cornerLegendreCoordinate θ)))≤w θ*(|g θ| * ε) at P
      change w θ*(g θ)^2≤w θ*g θ*p.eval (cornerLegendreCoordinate θ)+ε*(w θ*|g θ|)
      nlinarith only [P]
    have hP0:(∫θ in (0:ℝ)..Real.pi/2,w θ*g θ*p.eval (cornerLegendreCoordinate θ))=0:=hP p
    rw [intervalIntegral.integral_add (hc2.intervalIntegrable_of_Icc (by positivity))
      (hc3.intervalIntegrable_of_Icc (by positivity)),intervalIntegral.integral_const_mul,hP0,zero_add] at H
    change I≤ε*J at H
    have E:ε*(J+1)=I/2:=by dsimp [ε];field_simp [show J+1≠0 by positivity]
    nlinarith only [E,H,he,hip]
  have hprod(θ:ℝ)(hθ:θ∈Ioo 0 (Real.pi/2)):g θ=0:=by
    by_contra hh
    have hpos:0<w θ*(g θ)^2:=mul_pos
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])) (sq_pos_of_ne_zero hh)
    have H:=intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by positivity:0<Real.pi/2) (f:=fun _=>0) (g:=fun y=>w y*(g y)^2)
      continuousOn_const (hw.continuousOn.mul (gc.pow 2))
      (fun y hy=>mul_nonneg (cornerLegendreWeight_nonneg ⟨hy.1.le,hy.2⟩) (sq_nonneg _))
      ⟨θ,Ioo_subset_Icc_self hθ,hpos⟩
    simp only [intervalIntegral.integral_zero] at H
    exact H.ne' hI
  have hgAE:g=ᵐ[volume.restrict (Ioo (0:ℝ) (Real.pi/2))] (fun _=>0):=
    (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hprod)
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hgAE
  have hg:=Measure.eqOn_Icc_of_ae_eq volume (show (0:ℝ)≠Real.pi/2 from ne_of_lt (by positivity))
    hgAE gc continuousOn_const
  intro θ hθ
  have H:g θ=0:=hg hθ
  exact sub_eq_zero.mp H

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
