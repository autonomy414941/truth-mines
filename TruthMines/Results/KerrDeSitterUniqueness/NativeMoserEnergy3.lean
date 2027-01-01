/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.EllipticRegularity.Frequency.StrongUniqueContinuation
public import TruthMines.Core.Analysis.EllipticRegularity.Caccioppoli
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic

/-! # Smooth positive scalar subsolutions in Euclidean three-space

The local boundedness iteration of Moser uses the energy estimate and the
Sobolev exponent six. Here positive integer powers of a smooth nonnegative
scalar subsolution are again subsolutions; thus ordinary compact smooth
tests suffice for the energy estimate. No derivatives of the ellipticity
coefficient enter its constant.

Reference: J. Moser, On Harnack's theorem for elliptic differential
equations, CPAM 14 (1961), 577--591; G. Jankowiak, PDE III (2023),
Section 3.1.2, especially Lemmas 3.19--3.20.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff NNReal ENNReal RealInnerProductSpace
open TruthMines.Core.Analysis
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency

namespace TruthMines.Results.KerrDeSitterUniqueness.MoserLocal

abbrev E:=EuclideanSpace ℝ (Fin 3)

private theorem partial_pow (i:Fin 3)(u:E→ℝ)(hu:ContDiff ℝ ∞ u)(m:ℕ)(x:E):
    partialDeriv i (fun y=>u y^m) x=(m:ℝ)*u x^(m-1)*partialDeriv i u x:=by
  have H:=((hu.differentiable (by simp) x).hasFDerivAt.pow m).fderiv
  unfold partialDeriv
  rw [H]
  simp [smul_eq_mul]

theorem conductivityDiv_pow_nonneg (a u:E→ℝ)(ha:ContDiff ℝ ∞ a)(hu:ContDiff ℝ ∞ u)
    (m:ℕ){x:E}(ha0:0≤a x)(hu0:0≤u x)(hD:0≤conductivityDiv a u x):
    0≤conductivityDiv a (fun y=>u y^m) x:=by
  cases m with
  | zero =>
    simp [conductivityDiv,partialDeriv_const]
  | succ k =>
    have h(i:Fin 3):partialDeriv i (fun y=>a y*partialDeriv i (fun z=>u z^(k+1)) y) x=
        (k+1:ℝ)*u x^k*partialDeriv i (fun y=>a y*partialDeriv i u y) x+
        (k+1:ℝ)*(k:ℝ)*u x^(k-1)*a x*(partialDeriv i u x)^2:=by
      have H:(fun y=>a y*partialDeriv i (fun z=>u z^(k+1)) y)=
          (fun y=>((k+1:ℝ)*u y^k)*(a y*partialDeriv i u y)):=by
        funext y
        rw [partial_pow i u hu]
        push_cast
        ring
      rw [H,partialDeriv_mul ((contDiff_const.mul (hu.pow k)).differentiable (by simp) x)
        ((ha.mul (partialDeriv_smooth hu i)).differentiable (by simp) x)]
      rw [partialDeriv_mul (differentiableAt_const (c:=(k+1:ℝ))) ((hu.pow k).differentiable (by simp) x),
        partialDeriv_const,partial_pow i u hu]
      ring
    unfold conductivityDiv at *
    simp_rw [h,Finset.sum_add_distrib,← Finset.mul_sum]
    exact add_nonneg (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hu0 _)) hD)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _=>sq_nonneg _))

private theorem gradSq_eq_norm (u:E→ℝ)(x:E):
    gradSq u x=‖fderiv ℝ u x‖^2:=by
  let L:=fderiv ℝ u x
  let v:E:=(InnerProductSpace.toDual ℝ _).symm L
  have hv:‖v‖=‖L‖:=(InnerProductSpace.toDual ℝ _).symm.norm_map L
  have hcoord(i:Fin 3):partialDeriv i u x=v i:=by
    have h:L (stdBasis i)=inner ℝ v (stdBasis i):=by simp [v]
    rw [partialDeriv,h,EuclideanSpace.inner_single_right]
    simp
  have hsum:∑ i:Fin 3,(partialDeriv i u x)^2=‖v‖^2:=by
    simp_rw [hcoord,EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _=>?_
    simp [Real.norm_eq_abs,sq_abs]
  exact hsum.trans (congrArg (fun t:ℝ=>t^2) hv)

/-- One coordinate of the compact-test energy estimate, with squared
ellipticity ratio. This equality-of-squares argument avoids any loss
depending on the power used in the subsequent iteration. -/
private theorem energy_pointwise {κ a A B:ℝ}
    (hκ:1≤κ)(ha:1/κ≤a)(ha':a≤κ):
    (A+B)^2≤4*κ*(a*A*(A+2*B))+(8*κ^2+2)*B^2:=by
  have hk:0<κ:=by linarith
  have a0:0≤a:=(div_nonneg zero_le_one hk.le).trans ha
  have kA:1≤κ*a:=by
    have H:1≤a*κ:=(div_le_iff₀ hk).mp ha
    linarith
  have e1:A^2≤κ*(a*A^2):=by
    nlinarith only [mul_nonneg (sub_nonneg.mpr kA) (sq_nonneg A)]
  have e2:a*A^2≤2*(a*A*(A+2*B))+4*a*B^2:=by
    nlinarith only [mul_nonneg a0 (sq_nonneg (A+2*B))]
  have e3:4*κ*a*B^2≤4*κ^2*B^2:=by
    rw [show 4*κ^2=4*κ*κ by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha' (by positivity)) (sq_nonneg B)
  have e4:κ*(a*A^2)≤κ*(2*(a*A*(A+2*B))+4*a*B^2):=
    mul_le_mul_of_nonneg_left e2 hk.le
  nlinarith only [e1,e3,e4,sq_nonneg (A-B)]

private theorem gradSq_continuous {u:E→ℝ}(hu:ContDiff ℝ ∞ u):
    Continuous (gradSq u):=continuous_finsetSum _ fun i _=>(partialDeriv_smooth hu i).continuous.pow 2

private theorem gradSq_compact {u:E→ℝ}(hu:HasCompactSupport u):
    HasCompactSupport (gradSq u):=by
  apply HasCompactSupport.of_support_subset_isCompact hu
  intro x hx
  by_contra hn
  have he:u=ᶠ[𝓝 x] fun _=>0:=by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with y hy
    exact notMem_support.mp fun h=>hy (subset_closure h)
  have hd:fderiv ℝ u x=0:=by rw [he.fderiv_eq]; simp
  apply hx
  unfold gradSq partialDeriv
  simp [hd]

private theorem gradSq_zero_of_notMem {K:Set E}{η:E→ℝ}(hη:IsSmoothTestOn K η)
    {x:E}(hx:x∉K):gradSq η x=0:=by
  unfold gradSq
  apply Finset.sum_eq_zero
  intro i _
  rw [(hη.partialDeriv_test i).eq_zero_of_notMem hx,zero_pow (by decide : (2:ℕ)≠0)]

/-- Actual compact-test estimate using the true conductivity divergence,
without any bound on derivatives of the scalar coefficient. -/
theorem compactTest_energy (a w η:E→ℝ)(ha:ContDiff ℝ ∞ a)(hw:ContDiff ℝ ∞ w)
    {K:Set E}(hη:IsSmoothTestOn K η){κ:ℝ}(hκ:1≤κ)
    (hp:∀x∈K,1/κ≤a x ∧ a x≤κ ∧ 0≤w x ∧ 0≤conductivityDiv a w x):
    (∫ x,gradSq (fun y=>η y*w y) x)≤(8*κ^2+2)*∫ x,w x^2*gradSq η x:=by
  let φ:=fun y=>η y^2*w y
  have hφ:IsSmoothTestOn K φ:=(hη.sq).mul_right_of_contDiff hw
  let I:=fun (i:Fin 3) (x:E)=>a x*partialDeriv i w x*partialDeriv i φ x
  let T:=fun x=>∑ i,I i x
  let J:=fun (i:Fin 3) (x:E)=>partialDeriv i (fun y=>a y*partialDeriv i w y) x*φ x
  have hI(i:Fin 3):Integrable (I i) volume:=
    ((hφ.partialDeriv_test i).mul_left_of_contDiff (ha.mul (partialDeriv_smooth hw i))).integrable
  have hJ(i:Fin 3):Integrable (J i) volume:=
    (hφ.mul_left_of_contDiff (partialDeriv_smooth (ha.mul (partialDeriv_smooth hw i)) i)).integrable
  have hT:Integrable T volume:=integrable_finsetSum _ fun i _=>hI i
  have hIbp(i:Fin 3):(∫ x,I i x)= -(∫ x,J i x):=
    (show IsC1TestOn K φ from ⟨hφ.contDiff_one,hφ.2⟩).integral_mul_fderiv
      (μ:=volume) ((ha.mul (partialDeriv_smooth hw i)).of_le (by simp)) (stdBasis i)
  have hTsign:(∫ x,T x)≤0:=by
    unfold T
    rw [integral_finsetSum _ (fun i _=>hI i)]
    simp_rw [hIbp]
    rw [Finset.sum_neg_distrib,←integral_finsetSum _ (fun i _=>hJ i)]
    simp_rw [J,←Finset.sum_mul]
    apply neg_nonpos.mpr
    apply integral_nonneg
    intro x
    change 0≤conductivityDiv a w x*φ x
    by_cases hx:x∈K
    · exact mul_nonneg (hp x hx).2.2.2 (mul_nonneg (sq_nonneg _) (hp x hx).2.2.1)
    · rw [hφ.eq_zero_of_notMem hx,mul_zero]
  let v:=fun y=>η y*w y
  let Q:=fun x=>w x^2*gradSq η x
  have hv:ContDiff ℝ ∞ v:=hη.1.mul hw
  have hvK:HasCompactSupport v:=hη.2.1.mul_right
  have hvI:Integrable (gradSq v) volume:=(gradSq_continuous hv).integrable_of_hasCompactSupport (gradSq_compact hvK)
  have hQ:Integrable Q volume:=((hw.continuous.pow 2).mul (gradSq_continuous hη.1)).integrable_of_hasCompactSupport
    (gradSq_compact hη.2.1).mul_left
  have point(x:E):gradSq v x≤4*κ*T x+(8*κ^2+2)*Q x:=by
    by_cases hx:x∈K
    · have H(i:Fin 3):(partialDeriv i v x)^2≤4*κ*I i x+(8*κ^2+2)*(w x^2*(partialDeriv i η x)^2):=by
        have Dv:partialDeriv i v x=η x*partialDeriv i w x+w x*partialDeriv i η x:=by
          unfold v
          rw [partialDeriv_mul (hη.1.differentiable (by simp) x) (hw.differentiable (by simp) x)]
          ring
        have Dφ:partialDeriv i φ x=η x*(η x*partialDeriv i w x+2*(w x*partialDeriv i η x)):=by
          unfold φ
          rw [partialDeriv_mul ((hη.1.pow 2).differentiable (by simp) x) (hw.differentiable (by simp) x),
            partialDeriv_sq (hη.1.differentiable (by simp) x)]
          ring
        rw [Dv,show I i x=a x*partialDeriv i w x*partialDeriv i φ x by rfl,Dφ]
        convert energy_pointwise hκ (hp x hx).1 (hp x hx).2.1
          (A:=η x*partialDeriv i w x) (B:=w x*partialDeriv i η x) using 1; ring
      have Hsum:=Finset.sum_le_sum fun i (_:i∈(Finset.univ:Finset (Fin 3)))=>H i
      simp only [Finset.sum_add_distrib,←Finset.mul_sum] at Hsum
      exact Hsum
    · have Nη:η x=0:=hη.eq_zero_of_notMem hx
      have Nηd(i:Fin 3):partialDeriv i η x=0:=(hη.partialDeriv_test i).eq_zero_of_notMem hx
      have Nv:gradSq v x=0:=by
        apply gradSq_zero_of_notMem (hη.mul_right_of_contDiff hw) hx
      have NT:T x=0:=by
        unfold T I
        apply Finset.sum_eq_zero
        intro i _
        rw [(hφ.partialDeriv_test i).eq_zero_of_notMem hx,mul_zero]
      rw [Nv,NT,show Q x=0 by unfold Q;rw [gradSq_zero_of_notMem hη hx,mul_zero]]
      simp
  have H:=integral_mono hvI ((hT.const_mul (4*κ)).add (hQ.const_mul (8*κ^2+2))) point
  change (∫ x,gradSq v x)≤∫ x,4*κ*T x+(8*κ^2+2)*Q x at H
  rw [integral_add (hT.const_mul _) (hQ.const_mul _),integral_const_mul,integral_const_mul] at H
  have kk:0≤4*κ:=by positivity
  exact H.trans (by linarith only [mul_nonpos_of_nonneg_of_nonpos kk hTsign])

def sobolevConstant3 : ℝ :=
  max 1 (SNormLESNormFDerivOfEqConst ℝ (volume:Measure E) 2:ℝ)

theorem sobolevConstant3_pos:0<sobolevConstant3:=
  zero_lt_one.trans_le (le_max_left _ _)

/-- The actual Mathlib Sobolev inequality with the three-dimensional
critical exponent, expressed in ordinary real integrals. -/
theorem sobolev_six_cube (v:E→ℝ)(hv:ContDiff ℝ ∞ v)(hK:HasCompactSupport v):
    (∫ x,v x^6)≤(sobolevConstant3^2*∫ x,gradSq v x)^3:=by
  have h1:ContDiff ℝ 1 v:=hv.of_le (by simp)
  have hD:Continuous (fderiv ℝ v):=h1.continuous_fderiv one_ne_zero
  have hKD:HasCompactSupport (fderiv ℝ v):=hK.fderiv ℝ
  have G:=eLpNorm_le_eLpNorm_fderiv_of_eq (volume:Measure E) h1 hK
    (p:=2) (p':=6) (by norm_num) (by simp) (by norm_num [E])
  have H:lpNorm v 6 volume≤(SNormLESNormFDerivOfEqConst ℝ (volume:Measure E) 2:ℝ)*
      lpNorm (fderiv ℝ v) 2 volume:=by
    have M:=hD.memLp_of_hasCompactSupport (μ:=(volume:Measure E)) (p:=2) hKD
    have htop: (↑(SNormLESNormFDerivOfEqConst ℝ (volume:Measure E) 2):ℝ≥0∞)*
      eLpNorm (fderiv ℝ v) 2 volume≠(⊤:ℝ≥0∞):=ENNReal.mul_ne_top ENNReal.coe_ne_top M.eLpNorm_ne_top
    have h:=ENNReal.toReal_mono htop G
    simpa only [ENNReal.toReal_mul,ENNReal.coe_toReal,toReal_eLpNorm,
      show ((6:ℝ≥0):ℝ≥0∞)=6 by norm_num] using h
  have H':lpNorm v 6 volume≤sobolevConstant3*lpNorm (fderiv ℝ v) 2 volume:=
    H.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) lpNorm_nonneg)
  let M6:=∫ x,v x^6
  let M2:=∫ x,gradSq v x
  have M6n:0≤M6:=integral_nonneg fun x=>by positivity
  have M2n:0≤M2:=integral_nonneg fun x=>Finset.sum_nonneg fun i _=>sq_nonneg _
  have E6:lpNorm v 6 volume=M6^(1/6:ℝ):=by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hv.continuous.aestronglyMeasurable]
    norm_num [Real.norm_eq_abs,Real.rpow_natCast,M6]
    congr 1
    apply integral_congr_ae (Eventually.of_forall fun x=>?_)
    rw [←abs_pow,abs_of_nonneg (by positivity : 0≤v x^6)]
  have E2:lpNorm (fderiv ℝ v) 2 volume=M2^(1/2:ℝ):=by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hD.aestronglyMeasurable]
    norm_num [Real.rpow_natCast,M2,gradSq_eq_norm]
  rw [E6,E2] at H'
  have hpow: (M6^(1/6:ℝ))^6≤(sobolevConstant3*M2^(1/2:ℝ))^6:=
    pow_le_pow_left₀ (Real.rpow_nonneg M6n _) H' _
  rw [mul_pow,←Real.rpow_mul_natCast M6n,←Real.rpow_mul_natCast M2n] at hpow
  norm_num at hpow
  change M6≤(sobolevConstant3^2*M2)^3
  calc M6≤sobolevConstant3^6*M2^3:=by simpa [Real.rpow_natCast] using hpow
    _=_:=by ring

end TruthMines.Results.KerrDeSitterUniqueness.MoserLocal
