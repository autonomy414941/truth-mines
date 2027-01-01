/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanRadialPowers
public import TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanWeyl
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! # Sharp-order Lp estimate for the actual singular gradient kernel

For the size and derivative bounds of a Newton gradient, the integral
against a genuine Lp and L1 scalar has the full exponent 1-n/p when
p>n. The actual near/far regions, translated radial moments and
convex-set derivative estimate yield the bound directly, as in
Viaclovsky, MIT 18.156 Lecture 8, Theorem 2 and Remark 1. No
distributional fundamental solution or weak regularity theorem is
assumed or asserted in this chapter.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Metric Function
open scoped Topology ENNReal NNReal ContDiff
namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

variable {n:ℕ} {F:Type*}[NormedAddCommGroup F][NormedSpace ℝ F][CompleteSpace F]

private theorem newton_exponents (hn:0<n){p q:ℝ}(hp:(n:ℝ)<p)(hpq:p.HolderConjugate q):
    let α:=1-(n:ℝ)/p
    let b:=1-(n:ℝ)
    let g:=-(n:ℝ)
    0<α∧α<1∧0<(n:ℝ)+b*q∧(n:ℝ)+g*q<0∧
      ((n:ℝ)+b*q)/q=α∧((n:ℝ)+g*q)/q=α-1:=by
  intro α b g
  have hnpos:(0:ℝ)<n:=by exact_mod_cast hn
  have hp0:=hpq.pos
  have hq0:=hpq.symm.pos
  have hα:0<α:=sub_pos.mpr ((div_lt_one hp0).2 hp)
  have hα1:α<1:=by dsimp [α];linarith [div_pos hnpos hp0]
  have H:=hpq.one_div_add_one_div
  norm_num at H
  have hInv:(n:ℝ)/q=(n:ℝ)-(n:ℝ)/p:=by linear_combination (n:ℝ)*H
  have hB:((n:ℝ)+b*q)/q=α:=by
    calc
      _=(n:ℝ)/q+b:=by field_simp [hq0.ne']
      _=_:=by rw [hInv];dsimp [b,α];ring
  have hG:((n:ℝ)+g*q)/q=α-1:=by
    calc
      _=(n:ℝ)/q+g:=by field_simp [hq0.ne']
      _=_:=by rw [hInv];dsimp [g,α];ring
  have hbpos:0<(n:ℝ)+b*q:=by
    have H0:((n:ℝ)+b*q)=α*q:=(div_eq_iff hq0.ne').mp hB
    rw [H0];positivity
  have hgneg:(n:ℝ)+g*q<0:=by
    rw [(div_eq_iff hq0.ne').mp hG]
    exact mul_neg_of_neg_of_pos (by linarith) hq0
  exact ⟨hα,hα1,hbpos,hgneg,hB,hG⟩

omit [CompleteSpace F] in
/-- On the genuine far region the derivative bound, integrated across
the straight segment, controls the kernel difference. -/
theorem singularKernel_far_difference
    {K:Euclidean n→F}{B:ℝ}(hB:0≤B)
    (hDiff:∀z≠0,DifferentiableAt ℝ K z)
    (hDer:∀z≠0,‖fderiv ℝ K z‖≤B*‖z‖^(-(n:ℝ)))
    {z w:Euclidean n}(hz:z≠0)(hfar:2*‖z-w‖≤‖z‖):
    ‖K z-K w‖≤B*2^n*‖z-w‖*‖z‖^(-(n:ℝ)):=by
  let δ:=‖z-w‖
  let D:=closedBall z δ
  have hδ:0≤δ:=norm_nonneg _
  have hzpos:0<‖z‖:=norm_pos_iff.mpr hz
  have h1:∀v∈D,‖z‖/2≤‖v‖:=by
    intro v hv
    have H:=norm_sub_norm_le z v
    rw [norm_sub_rev] at H
    rw [mem_closedBall,dist_eq_norm] at hv
    dsimp [δ] at hv
    linarith
  have h2:∀v∈D,v≠0:=by
    intro v hv H
    have J:=h1 v hv
    rw [H,norm_zero] at J
    linarith
  have hbd:∀v∈D,‖fderiv ℝ K v‖≤B*((‖z‖/2)^(-(n:ℝ))):=by
    intro v hv
    exact (hDer v (h2 v hv)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (half_pos hzpos) (h1 v hv) (neg_nonpos.mpr (Nat.cast_nonneg _))) hB)
  have hw:w∈D:=by rw [mem_closedBall,dist_eq_norm,norm_sub_rev]
  have H:‖K w-K z‖≤B*((‖z‖/2)^(-(n:ℝ)))*‖w-z‖:=
    (convex_closedBall z δ).norm_image_sub_le_of_norm_fderiv_le
      (fun v hv=>hDiff v (h2 v hv)) hbd (mem_closedBall_self hδ) hw
  have hrpow:(‖z‖/2)^(-(n:ℝ))=2^n*‖z‖^(-(n:ℝ)):=by
    rw [Real.div_rpow (norm_nonneg _) (by norm_num) _,Real.rpow_neg (by norm_num:0≤(2:ℝ)),
      Real.rpow_natCast,div_inv_eq_mul,mul_comm]
  rw [norm_sub_rev (K w) (K z),norm_sub_rev w z,hrpow] at H
  exact H.trans_eq (by ring)

private theorem kernelPair_integrable
    {p q:ℝ}(hpq:p.HolderConjugate q){f W:Euclidean n→ℝ}
    (hf:MemLp f (ENNReal.ofReal p) volume)(hW:MemLp W (ENNReal.ofReal q) volume):
    Integrable (fun y=>|f y| * W y):=by
  let :ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q):=hpq.ennrealOfReal
  have H:=hf.norm.integrable_mul hW
  change Integrable (fun y=>‖f y‖*W y) at H
  simpa only [Real.norm_eq_abs] using H

private theorem kernelPair_holder
    {p q:ℝ}(hpq:p.HolderConjugate q){f W:Euclidean n→ℝ}
    (hf:MemLp f (ENNReal.ofReal p) volume)(hW:MemLp W (ENNReal.ofReal q) volume)
    (hW0:∀y,0≤W y):
    (∫y,|f y| * W y)≤(∫y,|f y| ^p)^(1/p)*(∫y,‖W y‖^q)^(1/q):=by
  have J:=integral_mul_norm_le_Lp_mul_Lq hpq hf hW
  have E(y:Euclidean n):‖W y‖=W y:=Real.norm_of_nonneg (hW0 y)
  have H:(∫y,|f y| * W y)=∫y,‖f y‖*‖W y‖:=by
    simp_rw [E,Real.norm_eq_abs]
  rw [←H] at J
  simpa only [Real.norm_eq_abs] using J

variable [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

omit [CompleteSpace F] in
/-- For Lp∩L1 data the actual convolution with any measurable
Newton-gradient-sized kernel is absolutely integrable at every point. -/
theorem singularKernel_integrable (hn:0<n)
    {p q:ℝ}(hp:(n:ℝ)<p)(hpq:p.HolderConjugate q)
    {K:Euclidean n→F}(hK:Measurable K){A:ℝ}(hA:0≤A)
    (hSize:∀z≠0,‖K z‖ ≤A*‖z‖^(1-(n:ℝ)))
    {f:Euclidean n→ℝ}(hf:MemLp f (ENNReal.ofReal p) volume)(hfI:Integrable f)
    (x:Euclidean n):Integrable (fun y=>f y • K (x-y)):=by
  let :Nonempty (Fin n):=⟨⟨0,hn⟩⟩
  let :Nontrivial (Euclidean n):=inferInstance
  let b:=1-(n:ℝ)
  have hb: b≤0:=by dsimp [b];exact sub_nonpos.mpr (by exact_mod_cast hn)
  have hxpos:0<(n:ℝ)+b*q:=(newton_exponents hn hp hpq).2.2.1
  let W:=fun y:Euclidean n=>radialPower (Ioo 0 1) b (x-y)
  have hW:MemLp W (ENNReal.ofReal q) volume:=
    (radialPower_translated_Lq measurableSet_Ioo hpq.symm.pos (radialPower_inner hn zero_lt_one hxpos).1 x).1
  have hI:=kernelPair_integrable hpq hf hW
  apply ((hI.const_mul A).add (hfI.norm.const_mul A)).mono'
  · exact hf.aestronglyMeasurable.smul (hK.comp (continuous_const.sub continuous_id).measurable).aestronglyMeasurable
  · filter_upwards [(volume:Measure (Euclidean n)).ae_ne x] with y hy
    have hz:x-y≠0:=sub_ne_zero.mpr (Ne.symm hy)
    have hzpos:0<‖x-y‖:=norm_pos_iff.mpr hz
    rw [norm_smul,Real.norm_eq_abs]
    change |f y| * ‖K (x-y)‖≤A*(|f y| * W y)+A*|f y|
    by_cases h:‖x-y‖<1
    · have he:W y=‖x-y‖^b:=indicator_of_mem (show ‖x-y‖∈Ioo 0 1 from ⟨hzpos,h⟩) _
      rw [he]
      have J:=mul_le_mul_of_nonneg_left (hSize (x-y) hz) (abs_nonneg (f y))
      change |f y| * ‖K (x-y)‖≤|f y| * (A*‖x-y‖^b) at J
      linarith only [J,mul_nonneg hA (abs_nonneg (f y))]
    · have hpw:‖x-y‖^b≤1:=by
        simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (le_of_not_gt h) hb
      have hK1:‖K (x-y)‖≤A:=(hSize (x-y) hz).trans
        (by simpa [b] using mul_le_mul_of_nonneg_left hpw hA)
      have J:=mul_le_mul_of_nonneg_left hK1 (abs_nonneg (f y))
      have hW0:0≤W y:=radialPower_nonneg _ _ _
      linarith only [J,mul_nonneg hA (mul_nonneg (abs_nonneg (f y)) hW0)]

private theorem kernel_near_Lq (hn:0<n){p q:ℝ}(hp:(n:ℝ)<p)(hpq:p.HolderConjugate q)
    {r:ℝ}(hr:0<r)(x:Euclidean n):
    let b:=1-(n:ℝ)
    let α:=1-(n:ℝ)/p
    let a:=(n:ℝ)+b*q
    let W:=fun y=>radialPower (Ioo 0 r) b (x-y)
    MemLp W (ENNReal.ofReal q) volume∧
      (∫y,‖W y‖^q)^(1/q)=(euclideanSurfaceMass n/a)^(1/q)*r^α:=by
  intro b α a W
  have ha:0<a:=(newton_exponents hn hp hpq).2.2.1
  have hEq:a/q=α:=(newton_exponents hn hp hpq).2.2.2.2.1
  have H:=radialPower_inner (n:=n) hn hr (b:=b*q) ha
  obtain ⟨hm,hI⟩:=radialPower_translated_Lq measurableSet_Ioo hpq.symm.pos H.1 x
  refine ⟨hm,?_⟩
  change (∫y,‖radialPower (Ioo 0 r) b (x-y)‖^q)^(1/q)=_
  rw [hI,H.2]
  change (euclideanSurfaceMass n*(r^a/a))^(1/q)=_
  rw [show euclideanSurfaceMass n*(r^a/a)=(euclideanSurfaceMass n/a)*r^a by ring,
    Real.mul_rpow (by positivity [euclideanSurfaceMass_pos hn]) (Real.rpow_nonneg hr.le _),
    ←Real.rpow_mul hr.le,show a*(1/q)=α by rw [←hEq];ring]

private theorem kernel_far_Lq (hn:0<n){p q:ℝ}(hp:(n:ℝ)<p)(hpq:p.HolderConjugate q)
    {r:ℝ}(hr:0<r)(x:Euclidean n):
    let g:=-(n:ℝ)
    let α:=1-(n:ℝ)/p
    let a:=(n:ℝ)+g*q
    let W:=fun y=>radialPower (Ici r) g (x-y)
    MemLp W (ENNReal.ofReal q) volume∧
      (∫y,‖W y‖^q)^(1/q)=(euclideanSurfaceMass n/(-a))^(1/q)*r^(α-1):=by
  intro g α a W
  have ha:a<0:=(newton_exponents hn hp hpq).2.2.2.1
  have hEq:a/q=α-1:=(newton_exponents hn hp hpq).2.2.2.2.2
  have H:=radialPower_outer (n:=n) hn hr (b:=g*q) ha
  obtain ⟨hm,hI⟩:=radialPower_translated_Lq measurableSet_Ici hpq.symm.pos H.1 x
  refine ⟨hm,?_⟩
  change (∫y,‖radialPower (Ici r) g (x-y)‖^q)^(1/q)=_
  rw [hI,H.2]
  change (euclideanSurfaceMass n*(r^a/(-a)))^(1/q)=_
  rw [show euclideanSurfaceMass n*(r^a/(-a))=(euclideanSurfaceMass n/(-a))*r^a by ring,
    Real.mul_rpow (div_nonneg (euclideanSurfaceMass_pos hn).le (neg_nonneg.mpr ha.le)) (Real.rpow_nonneg hr.le _),
    ←Real.rpow_mul hr.le,show a*(1/q)=α-1 by rw [←hEq];ring]

omit [CompleteSpace F] in
/-- Full sharp Hölder order 1-n/p for the actual convolution with a
Newton-gradient-sized kernel. Both size and true derivative estimates
are explicit, and the data are genuine Lp∩L1. The uniform factor depends
only on the displayed dimension, conjugate exponents and kernel bounds. -/
theorem singularKernel_convolution_holder (hn:0<n)
    {p q:ℝ}(hp:(n:ℝ)<p)(hpq:p.HolderConjugate q)
    {K:Euclidean n→F}(hK:Measurable K)
    {A B:ℝ}(hA:0≤A)(hB:0≤B)
    (hSize:∀z≠0,‖K z‖ ≤A*‖z‖^(1-(n:ℝ)))
    (hDiff:∀z≠0,DifferentiableAt ℝ K z)
    (hDer:∀z≠0,‖fderiv ℝ K z‖≤B*‖z‖^(-(n:ℝ))):
    ∃C≥0,∀f:Euclidean n→ℝ,MemLp f (ENNReal.ofReal p) volume→Integrable f→
      (∀x:Euclidean n,Integrable (fun y=>f y • K (x-y)))∧
      ∀x x':Euclidean n,
        ‖euclideanConvolution f K x-euclideanConvolution f K x'‖≤
          C*(∫y,|f y| ^p)^(1/p)*‖x-x'‖^(1-(n:ℝ)/p):=by
  let :Nonempty (Fin n):=⟨⟨0,hn⟩⟩
  let :Nontrivial (Euclidean n):=inferInstance
  let α:=1-(n:ℝ)/p
  let b:=1-(n:ℝ)
  let g:=-(n:ℝ)
  let a:=(n:ℝ)+b*q
  let a':=(n:ℝ)+g*q
  have ha:0<a:=(newton_exponents hn hp hpq).2.2.1
  have ha':a'<0:=(newton_exponents hn hp hpq).2.2.2.1
  let L:=(euclideanSurfaceMass n/a)^(1/q)
  let M:=(euclideanSurfaceMass n/(-a'))^(1/q)
  have hL:0≤L:=by positivity [euclideanSurfaceMass_pos hn]
  have hM:0≤M:=Real.rpow_nonneg (div_nonneg (euclideanSurfaceMass_pos hn).le (neg_nonneg.mpr ha'.le)) _
  let C:=A*L*((2:ℝ)^α+3^α)+B*2^n*M*2^(α-1)
  have hC:0≤C:=by positivity
  refine ⟨C,hC,?_⟩
  intro f hf hfI
  have hI(x:Euclidean n):Integrable (fun y=>f y • K (x-y)):=
    singularKernel_integrable hn hp hpq hK hA hSize hf hfI x
  refine ⟨hI,?_⟩
  intro x x'
  let P:=(∫y,|f y| ^p)^(1/p)
  have hP:0≤P:=Real.rpow_nonneg (integral_nonneg fun _=>Real.rpow_nonneg (abs_nonneg _) _) _
  by_cases hx:x=x'
  · subst x'
    simp only [sub_self,norm_zero]
    exact mul_nonneg (mul_nonneg hC hP) (Real.rpow_nonneg le_rfl _)
  let δ:=‖x-x'‖
  have hδ:0<δ:=norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  let W1:=fun y:Euclidean n=>radialPower (Ioo 0 (2*δ)) b (x-y)
  let W2:=fun y:Euclidean n=>radialPower (Ioo 0 (3*δ)) b (x'-y)
  let W3:=fun y:Euclidean n=>radialPower (Ici (2*δ)) g (x-y)
  obtain ⟨hW1,hN1⟩:=kernel_near_Lq hn hp hpq (r:=2*δ) (by positivity) x
  obtain ⟨hW2,hN2⟩:=kernel_near_Lq hn hp hpq (r:=3*δ) (by positivity) x'
  obtain ⟨hW3,hN3⟩:=kernel_far_Lq hn hp hpq (r:=2*δ) (by positivity) x
  have hW1I:=kernelPair_integrable hpq hf hW1
  have hW2I:=kernelPair_integrable hpq hf hW2
  have hW3I:=kernelPair_integrable hpq hf hW3
  have hW10(y:Euclidean n):0≤W1 y:=radialPower_nonneg _ _ _
  have hW20(y:Euclidean n):0≤W2 y:=radialPower_nonneg _ _ _
  have hW30(y:Euclidean n):0≤W3 y:=radialPower_nonneg _ _ _
  have hH1:(∫y,|f y| * W1 y)≤P*(L*(2*δ)^α):=by
    have H:=kernelPair_holder hpq hf hW1 hW10
    exact H.trans_eq (congrArg (fun z=>P*z) hN1)
  have hH2:(∫y,|f y| * W2 y)≤P*(L*(3*δ)^α):=by
    have H:=kernelPair_holder hpq hf hW2 hW20
    exact H.trans_eq (congrArg (fun z=>P*z) hN2)
  have hH3:(∫y,|f y| * W3 y)≤P*(M*(2*δ)^(α-1)):=by
    have H:=kernelPair_holder hpq hf hW3 hW30
    exact H.trans_eq (congrArg (fun z=>P*z) hN3)
  let J:=B*2^n*δ
  have hJ:0≤J:=by positivity
  have hwise:∀ᵐ y∂volume,‖K (x-y)-K (x'-y)‖≤A*(W1 y+W2 y)+J*W3 y:=by
    filter_upwards [(volume:Measure (Euclidean n)).ae_ne x,(volume:Measure (Euclidean n)).ae_ne x'] with y hy hy'
    have hz:x-y≠0:=sub_ne_zero.mpr hy.symm
    have hz':x'-y≠0:=sub_ne_zero.mpr hy'.symm
    have hnz:=norm_pos_iff.mpr hz
    have hnz':=norm_pos_iff.mpr hz'
    by_cases H:‖x-y‖<2*δ
    · have H0:‖x'-y‖<3*δ:=by
        have Hd:=norm_add_le (x'-x) (x-y)
        rw [show x'-x+(x-y)=x'-y by abel,norm_sub_rev x' x] at Hd
        change ‖x'-y‖≤δ+‖x-y‖ at Hd
        linarith
      have E1:W1 y=‖x-y‖^b:=indicator_of_mem (show ‖x-y‖∈Ioo 0 (2*δ) from ⟨hnz,H⟩) _
      have E2:W2 y=‖x'-y‖^b:=indicator_of_mem (show ‖x'-y‖∈Ioo 0 (3*δ) from ⟨hnz',H0⟩) _
      have h1:‖K (x-y)‖≤A*W1 y:=by rw [E1];exact hSize _ hz
      have h2:‖K (x'-y)‖≤A*W2 y:=by rw [E2];exact hSize _ hz'
      have J0:=norm_sub_le (K (x-y)) (K (x'-y))
      linarith only [J0,h1,h2,mul_nonneg hJ (hW30 y)]
    · have Hdist:‖(x-y)-(x'-y)‖=δ:=by rw [show (x-y)-(x'-y)=x-x' by abel]
      have hfar:2*‖(x-y)-(x'-y)‖≤‖x-y‖:=by rw [Hdist];exact le_of_not_gt H
      have H0:=singularKernel_far_difference hB hDiff hDer hz hfar
      have E:W3 y=‖x-y‖^g:=indicator_of_mem (le_of_not_gt H) _
      rw [Hdist] at H0
      change ‖K (x-y)-K (x'-y)‖≤J*‖x-y‖^g at H0
      rw [←E] at H0
      exact H0.trans (le_add_of_nonneg_left (mul_nonneg hA (add_nonneg (hW10 y) (hW20 y))))
  have hprod:∀ᵐ y∂volume,‖f y • K (x-y)-f y • K (x'-y)‖≤
      A*(|f y| * W1 y)+A*(|f y| * W2 y)+J*(|f y| * W3 y):=by
    filter_upwards [hwise] with y hy
    rw [←smul_sub,norm_smul,Real.norm_eq_abs]
    have H:=mul_le_mul_of_nonneg_left hy (abs_nonneg (f y))
    exact H.trans_eq (by ring)
  have hBound:=integral_mono_ae ((hI x).sub (hI x')).norm
    ((hW1I.const_mul A).add (hW2I.const_mul A) |>.add (hW3I.const_mul J)) hprod
  change (∫y,‖f y • K (x-y)-f y • K (x'-y)‖)≤
    ∫y,A*(|f y| * W1 y)+A*(|f y| * W2 y)+J*(|f y| * W3 y) at hBound
  have hA1:Integrable (fun y=>A*(|f y| * W1 y)):=hW1I.const_mul A
  have hA2:Integrable (fun y=>A*(|f y| * W2 y)):=hW2I.const_mul A
  have hA3:Integrable (fun y=>J*(|f y| * W3 y)):=hW3I.const_mul J
  have hsum1:=integral_add (hA1.add hA2) hA3
  change (∫y,A*(|f y| * W1 y)+A*(|f y| * W2 y)+J*(|f y| * W3 y))=
    (∫y,A*(|f y| * W1 y)+A*(|f y| * W2 y))+(∫y,J*(|f y| * W3 y)) at hsum1
  have hsum2:=integral_add hA1 hA2
  change (∫y,A*(|f y| * W1 y)+A*(|f y| * W2 y))=
    (∫y,A*(|f y| * W1 y))+(∫y,A*(|f y| * W2 y)) at hsum2
  rw [hsum1,hsum2,integral_const_mul,integral_const_mul,integral_const_mul] at hBound
  change ‖euclideanConvolution f K x-euclideanConvolution f K x'‖≤C*P*δ^α
  unfold euclideanConvolution
  rw [←integral_sub (hI x) (hI x')]
  calc
    _≤∫y,‖f y • K (x-y)-f y • K (x'-y)‖:=norm_integral_le_integral_norm _
    _≤A*(∫y,|f y| * W1 y)+A*(∫y,|f y| * W2 y)+J*(∫y,|f y| * W3 y):=hBound
    _≤A*(P*(L*(2*δ)^α))+A*(P*(L*(3*δ)^α))+J*(P*(M*(2*δ)^(α-1))):=by
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hH1 hA)
        (mul_le_mul_of_nonneg_left hH2 hA)) (mul_le_mul_of_nonneg_left hH3 hJ)
    _=_:=by
      rw [Real.mul_rpow (by norm_num:0≤(2:ℝ)) hδ.le,
        Real.mul_rpow (by norm_num:0≤(3:ℝ)) hδ.le,
        Real.mul_rpow (by norm_num:0≤(2:ℝ)) hδ.le]
      have H:δ*δ^(α-1)=δ^α:=by
        calc
          δ*δ^(α-1)=δ^(1:ℝ)*δ^(α-1):=by rw [Real.rpow_one]
          _=δ^(1+(α-1)):=by rw [Real.rpow_add hδ]
          _=_:=by congr 1; ring
      dsimp [J,C]
      calc
        _=A*L*(2^α+3^α)*P*δ^α+B*2^n*M*2^(α-1)*P*(δ*δ^(α-1)):=by ring
        _=_:=by rw [H];ring

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
end
