/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0SignedLocalHolder
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskEvenStripGeometry
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0SignedLocalHolder
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPoissonHolder
import Mathlib.Topology.Piecewise
import Mathlib.Tactic

/-! # Genuine C¹ even reflection with zero normal derivative

The two genuine smooth-side derivatives agree at the axis because the
normal derivative of the given signed C¹ field vanishes there.
Little-o gluing establishes the actual Fréchet derivative, and its
Hölder estimate follows on an axis-centered ball. Separately the
even extension of a Hölder forcing is Hölder, by the actual
nonexpansive normal fold. No second derivative across the axis is
asserted here.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function Asymptotics
open scoped Topology ContDiff NNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

abbrev evenNormalReflect:E₂→L[ℝ]E₂:=polarAffineLinear true

theorem evenNormalReflect_coords (z:E₂):
    (evenNormalReflect z) 0=z 0∧(evenNormalReflect z) 1= -z 1:=by
  have H:=polarAffine_coords 0 0 true z
  have E:polarAffine 0 0 true z=evenNormalReflect z:=by
    unfold polarAffine
    have h:microscopicEuclidean (0,0)=(0:E₂):=by ext i;fin_cases i <;> rfl
    rw [h,zero_add]
  rw [E] at H
  simpa using H

theorem evenNormalReflect_angular (z:E₂):evenNormalReflect z=angularReflect 0 z:=by
  ext i
  fin_cases i
  · exact (evenNormalReflect_coords z).1.trans (angularReflect_coords 0 z).1.symm
  · change (evenNormalReflect z) 1=(angularReflect 0 z) 1
    rw [(evenNormalReflect_coords z).2,(angularReflect_coords 0 z).2]
    ring

private theorem evenNormalReflect_fixed {z:E₂}(hz:z 1=0):evenNormalReflect z=z:=by
  ext i
  fin_cases i
  · exact (evenNormalReflect_coords z).1
  · change (evenNormalReflect z) 1=z 1
    rw [(evenNormalReflect_coords z).2,hz,neg_zero]

private theorem evenNormalReflect_norm_le:‖evenNormalReflect‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro z
  rw [one_mul,polarAffineLinear_reflection_norm]

private theorem evenNormalReflect_dist (x y:E₂):dist (evenNormalReflect x) (evenNormalReflect y)=dist x y:=by
  rw [dist_eq_norm,dist_eq_norm,←map_sub,polarAffineLinear_reflection_norm]

private theorem evenNormalReflect_strip (r:ℝ):
    MapsTo evenNormalReflect (nativeCornerStrip (-r) r) (nativeCornerStrip (-r) r):=by
  intro z hz
  change -r<(evenNormalReflect z) 1∧(evenNormalReflect z) 1<r
  rw [(evenNormalReflect_coords z).2]
  exact ⟨by linarith [hz.2],by linarith [hz.1]⟩

private theorem evenNormalReflect_ball (s R:ℝ):
    MapsTo evenNormalReflect (closedBall (microscopicEuclidean (s,0)) R)
      (closedBall (microscopicEuclidean (s,0)) R):=by
  intro z hz
  have H:evenNormalReflect (microscopicEuclidean (s,0))=microscopicEuclidean (s,0):=
    evenNormalReflect_fixed rfl
  rw [mem_closedBall,←H,evenNormalReflect_dist]
  exact hz

private theorem evenNormalReflect_annihilator (L:E₂→L[ℝ]ℝ)(hL:L (stdBasis 1)=0):
    L.comp evenNormalReflect=L:=by
  ext z
  change L (polarAffineLinear true z)=L z
  have E:polarAffineLinear true z=z-(2*z 1) • stdBasis 1:=by
    unfold polarAffineLinear
    simp [ContinuousLinearMap.smulRight_apply,smul_smul]
  rw [E,map_sub,map_smul,hL,smul_zero,sub_zero]

/-- Literal fold into the closed positive half-plane. -/
def evenNormalFold (z:E₂):E₂:=microscopicEuclidean (z 0,|z 1|)

def evenLineExtension (f:E₂→ℝ)(z:E₂):ℝ:=f (evenNormalFold z)

theorem evenNormalFold_piecewise (z:E₂):
    evenNormalFold z=if z 1<0 then evenNormalReflect z else z:=by
  by_cases h:z 1<0
  · rw [ite_eq_left h]
    ext i
    fin_cases i
    · exact (evenNormalReflect_coords z).1.symm
    · change |z 1|=(evenNormalReflect z) 1
      rw [abs_of_neg h,(evenNormalReflect_coords z).2]
  · rw [ite_eq_right h]
    ext i
    fin_cases i
    · rfl
    · change |z 1|=z 1
      exact abs_of_nonneg (le_of_not_gt h)

theorem evenLineExtension_piecewise (f:E₂→ℝ)(z:E₂):
    evenLineExtension f z=if z 1<0 then f (evenNormalReflect z) else f z:=by
  unfold evenLineExtension
  rw [evenNormalFold_piecewise]
  split <;> rfl

theorem evenLineExtension_positive (f:E₂→ℝ){z:E₂}(hz:0≤z 1):evenLineExtension f z=f z:=by
  rw [evenLineExtension_piecewise,ite_eq_right (not_lt_of_ge hz)]

theorem evenLineExtension_reflect (f:E₂→ℝ)(z:E₂):
    evenLineExtension f (angularReflect 0 z)=evenLineExtension f z:=by
  unfold evenLineExtension
  rw [←evenNormalReflect_angular]
  congr 1
  unfold evenNormalFold
  rw [(evenNormalReflect_coords z).1,(evenNormalReflect_coords z).2,abs_neg]

theorem evenNormalFold_dist_le (x y:E₂):dist (evenNormalFold x) (evenNormalFold y)≤dist x y:=by
  rw [dist_eq_norm,dist_eq_norm,PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2]
  simp only [Fin.sum_univ_two,Real.norm_eq_abs]
  have E0:(evenNormalFold x-evenNormalFold y) 0=(x-y) 0:=rfl
  have E1:(evenNormalFold x-evenNormalFold y) 1=|x 1|-|y 1|:=rfl
  rw [E0,E1]
  apply Real.sqrt_le_sqrt
  exact add_le_add_left (pow_le_pow_left₀ (abs_nonneg (|x 1|-|y 1|))
    (abs_abs_sub_abs_le_abs_sub (x 1) (y 1)) 2) _

/-- Holder data on the actual positive side of a closed axis-centered
ball reflect evenly with the same Holder constant. -/
theorem evenLineExtension_holder {R:ℝ}{s:ℝ}{α K:ℝ≥0}(f:E₂→ℝ)
    (hf:HolderOnWith K α f (closedBall (microscopicEuclidean (s,0)) R∩{z:E₂|0≤z 1})):
    HolderOnWith K α (evenLineExtension f) (closedBall (microscopicEuclidean (s,0)) R):=by
  let o:=microscopicEuclidean (s,0)
  have hF(z:E₂)(hz:z∈closedBall o R):evenNormalFold z∈closedBall o R∩{z:E₂|0≤z 1}:=by
    refine ⟨?_,?_⟩
    · rw [evenNormalFold_piecewise]
      split
      · exact evenNormalReflect_ball s R hz
      · exact hz
    · change 0≤|z 1|
      exact abs_nonneg _
  apply holderOnWith_of_real_bound
  intro x hx y hy
  have J:=hf.dist_le (hF x hx) (hF y hy)
  change dist (f (evenNormalFold x)) (f (evenNormalFold y))≤(K:ℝ)*(dist x y)^(α:ℝ)
  exact J.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (evenNormalFold_dist_le x y) α.coe_nonneg) K.coe_nonneg)

def evenLineDerivative (f:E₂→ℝ)(z:E₂):E₂→L[ℝ]ℝ:=
  if z 1<0 then (fderiv ℝ f (evenNormalReflect z)).comp evenNormalReflect else fderiv ℝ f z

private theorem evenLine_axis_derivative {r:ℝ}(f:E₂→ℝ)
    (hf:ContDiffOn ℝ 1 f (nativeCornerStrip (-r) r))
    (hN:∀s:ℝ,partialDeriv 1 f (microscopicEuclidean (s,0))=0)
    {z:E₂}(hz:z∈nativeCornerStrip (-r) r)(h0:z 1=0):
    HasFDerivAt (evenLineExtension f) (fderiv ℝ f z) z:=by
  have hz0:z=microscopicEuclidean (z 0,0):=by
    ext i
    fin_cases i
    · rfl
    · exact h0
  have hN':fderiv ℝ f z (stdBasis 1)=0:=by rw [hz0];exact hN _
  have hfD:HasFDerivAt f (fderiv ℝ f z) z:=
    ((hf.contDiffAt ((nativeCornerStrip_open _ _).mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
  have hRz:evenNormalReflect z=z:=evenNormalReflect_fixed h0
  have hRD:HasFDerivAt (f∘evenNormalReflect) (fderiv ℝ f z) z:=by
    have J:HasFDerivAt f (fderiv ℝ f z) (evenNormalReflect z):=hRz.symm ▸ hfD
    have H:=J.comp z evenNormalReflect.hasFDerivAt
    rw [evenNormalReflect_annihilator _ hN'] at H
    exact H
  apply HasFDerivAt.of_isLittleO
  rw [isLittleO_iff]
  intro ε hε
  filter_upwards [(isLittleO_iff.mp hfD.isLittleO) hε,(isLittleO_iff.mp hRD.isLittleO) hε] with y hy hred
  rw [evenLineExtension_piecewise f y,evenLineExtension_positive f h0.ge]
  by_cases H:y 1<0
  · rw [ite_eq_left H]
    simpa only [Function.comp_apply,hRz] using hred
  · rw [ite_eq_right H]
    exact hy

/-- The actual even extension has the indicated derivative on the
entire signed strip, including the axis. -/
theorem evenLineExtension_hasFDerivAt {r:ℝ}(f:E₂→ℝ)
    (hf:ContDiffOn ℝ 1 f (nativeCornerStrip (-r) r))
    (hN:∀s:ℝ,partialDeriv 1 f (microscopicEuclidean (s,0))=0)
    {z:E₂}(hz:z∈nativeCornerStrip (-r) r):
    HasFDerivAt (evenLineExtension f) (evenLineDerivative f z) z:=by
  let U:=nativeCornerStrip (-r) r
  by_cases h:z 1<0
  · have he:evenLineExtension f=ᶠ[𝓝 z](f∘evenNormalReflect):=by
      filter_upwards [((isOpen_lt (EuclideanSpace.proj (𝕜:=ℝ) 1).continuous continuous_const).mem_nhds h)] with y hy
      change y 1<0 at hy
      rw [evenLineExtension_piecewise,ite_eq_left hy]
      rfl
    have hR:=evenNormalReflect_strip r hz
    have D:=((hf.contDiffAt ((nativeCornerStrip_open _ _).mem_nhds hR)).differentiableAt one_ne_zero).hasFDerivAt.comp z
      evenNormalReflect.hasFDerivAt
    rw [evenLineDerivative,ite_eq_left h]
    exact D.congr_of_eventuallyEq he
  · have h0:0≤z 1:=le_of_not_gt h
    rw [evenLineDerivative,ite_eq_right h]
    by_cases hz0:z 1=0
    · exact evenLine_axis_derivative f hf hN hz hz0
    · have hp:0<z 1:=lt_of_le_of_ne h0 (Ne.symm hz0)
      have he:evenLineExtension f=ᶠ[𝓝 z]f:=by
        filter_upwards [((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜:=ℝ) 1).continuous).mem_nhds hp)] with y hy
        change 0<y 1 at hy
        exact evenLineExtension_positive f hy.le
      exact (((hf.contDiffAt ((nativeCornerStrip_open _ _).mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt).congr_of_eventuallyEq he

theorem evenLineExtension_C1 {r:ℝ}(f:E₂→ℝ)
    (hf:ContDiffOn ℝ 1 f (nativeCornerStrip (-r) r))
    (hN:∀s:ℝ,partialDeriv 1 f (microscopicEuclidean (s,0))=0):
    ContDiffOn ℝ 1 (evenLineExtension f) (nativeCornerStrip (-r) r):=by
  let U:=nativeCornerStrip (-r) r
  have hU:IsOpen U:=nativeCornerStrip_open _ _
  have hD:ContinuousOn (fderiv ℝ f) U:=hf.continuousOn_fderiv_of_isOpen hU le_rfl
  have hDr:ContinuousOn (fun z=>(fderiv ℝ f (evenNormalReflect z)).comp evenNormalReflect) U:=
    (hD.comp evenNormalReflect.continuous.continuousOn (evenNormalReflect_strip r)).clm_comp continuousOn_const
  have hCont:ContinuousOn (evenLineDerivative f) U:=by
    unfold evenLineDerivative
    apply ContinuousOn.if
    · intro z hz
      have H:(EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)) z∈frontier (Iio (0:ℝ)):=
        (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).continuous.frontier_preimage_subset (Iio (0:ℝ)) hz.2
      rw [frontier_Iio] at H
      have h0:z 1=0:=H
      rw [evenNormalReflect_fixed h0]
      apply evenNormalReflect_annihilator
      have hz0:z=microscopicEuclidean (z 0,0):=by
        ext i
        fin_cases i
        · rfl
        · exact h0
      rw [hz0]
      exact hN _
    · exact hDr.mono inter_subset_left
    · exact hD.mono inter_subset_left
  rw [show (1:ℕ∞ω)=0+1 by simp,contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨fun z hz=>(evenLineExtension_hasFDerivAt f hf hN hz).differentiableAt.differentiableWithinAt,
    by simp,?_⟩
  exact (contDiffOn_zero.mpr hCont).congr (fun z hz=>(evenLineExtension_hasFDerivAt f hf hN hz).fderiv)

theorem evenLineExtension_normal_zero {r:ℝ}(hr:0<r)(f:E₂→ℝ)
    (hf:ContDiffOn ℝ 1 f (nativeCornerStrip (-r) r))
    (hN:∀s:ℝ,partialDeriv 1 f (microscopicEuclidean (s,0))=0)(s:ℝ):
    partialDeriv 1 (evenLineExtension f) (microscopicEuclidean (s,0))=0:=by
  let z:=microscopicEuclidean (s,0)
  have hz:z∈nativeCornerStrip (-r) r:=by change -r<0∧0<r;constructor <;> linarith
  change fderiv ℝ (evenLineExtension f) z (stdBasis 1)=0
  rw [(evenLineExtension_hasFDerivAt f hf hN hz).fderiv,evenLineDerivative]
  have h0:z 1=0:=rfl
  rw [h0,ite_eq_right (by norm_num:¬(0:ℝ)<0)]
  exact hN s

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
