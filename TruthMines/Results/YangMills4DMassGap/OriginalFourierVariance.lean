/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.ThermalFourierChord
public import TruthMines.Results.YangMills4DMassGap.GrowingCube.MidpointCovariance
import all TruthMines.Results.YangMills4DMassGap.TemporalGeometricChord
import Mathlib.Tactic

/-! # Fourier variance on the genuine periodic Wilson probability space

The Fourier observable has the counting-measure normalization 1/√p.
Its squared norm is the actual integral against the Wilson measure.
Translation invariance yields the covariance Fourier sum exactly.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open TruthMines.Core.MeasureTheory.GaugeTheory
open Finset MeasureTheory
open scoped BigOperators
namespace TruthMines.Results.YangMills4DMassGap
open RenyiAngle

def periodicPhase {p:ℕ}(z:ℂ)(t:ZMod p):ℂ:=z^t.val

theorem periodicPhase_add {p:ℕ}[NeZero p]{z:ℂ}(hzp:z^p=1)(s t:ZMod p):
    periodicPhase z (s+t)=periodicPhase z s*periodicPhase z t:=by
  unfold periodicPhase
  rw [ZMod.val_add,←pow_add]
  have h:z^((s.val+t.val)%p)=z^((s.val+t.val)%p)*(z^p)^((s.val+t.val)/p):=by
    rw [hzp,one_pow,mul_one]
  rw [←pow_mul,←pow_add,Nat.mod_add_div] at h
  exact h

theorem periodicPhase_norm {p:ℕ}{z:ℂ}(hz:‖z‖=1)(t:ZMod p):
    ‖periodicPhase z t‖=1:=by unfold periodicPhase;rw [norm_pow,hz,one_pow]

private theorem periodicPhase_difference {p:ℕ}[NeZero p]{z:ℂ}(hz:‖z‖=1)(hzp:z^p=1)
    (s t:ZMod p):periodicPhase z t*star (periodicPhase z s)=periodicPhase z (t-s):=by
  have h:=periodicPhase_add hzp (t-s) s
  rw [sub_add_cancel] at h
  rw [h,mul_assoc,root_mul_conj (periodicPhase_norm hz s),mul_one]

variable {S:Fin 3→ℕ}[∀i,NeZero (S i)]{N p:ℕ}[NeZero p]
local notation "Box"=>(Fin.cons p S:Fin 4→ℕ)
variable [∀ i : Fin 4, NeZero ((Fin.cons p S : Fin 4→ℕ) i)]

def originalFourierScore (b:ℝ)(z:ℂ)(U:GaugeConfig N Box):ℂ:=
  (∑t:ZMod p,(centeredOriginalScore b t U:ℂ)*periodicPhase z t)/(Real.sqrt (p:ℝ):ℂ)

def originalFourierVariance (b:ℝ)(z:ℂ):ℝ:=
  ∫U,‖originalFourierScore (N:=N) (S:=S) (p:=p) b z U‖^2 ∂wilsonMeasure N Box b

private theorem originalFourierScore_norm_sq (b:ℝ){z:ℂ}(hz:‖z‖=1)(hzp:z^p=1)
    (U:GaugeConfig N Box):
    ‖originalFourierScore b z U‖^2=
      (∑s:ZMod p,∑t:ZMod p,centeredOriginalScore b s U*centeredOriginalScore b t U*
        (periodicPhase z (t-s)).re)/(p:ℝ):=by
  let f:=fun t:ZMod p=>centeredOriginalScore b t U
  let X:=∑t:ZMod p,(f t:ℂ)*periodicPhase z t
  have hX:((‖X‖^2:ℝ):ℂ)=∑s:ZMod p,∑t:ZMod p,
      ((f s*f t:ℝ):ℂ)*periodicPhase z (t-s):=by
    rw [Complex.ofReal_pow,←Complex.conj_mul']
    unfold X
    rw [map_sum,sum_mul]
    refine sum_congr rfl fun s _=>?_
    rw [map_mul,Complex.conj_ofReal,mul_sum]
    refine sum_congr rfl fun t _=>?_
    have H:=periodicPhase_difference hz hzp s t
    change periodicPhase z t*(starRingEnd ℂ) (periodicPhase z s)=periodicPhase z (t-s) at H
    rw [←H,Complex.ofReal_mul]
    ring
  have hRe:=congrArg Complex.re hX
  simp only [Complex.ofReal_re,Complex.re_sum,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero] at hRe
  change ‖X/(Real.sqrt (p:ℝ):ℂ)‖^2=_
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  exact congrArg (fun u:ℝ=>u/(p:ℝ)) hRe

omit [NeZero p] in
private theorem scoreCenter_continuous (b:ℝ)(s:ZMod p):
    Continuous (centeredOriginalScore (N:=N) (S:=S) b s):=by
  unfold centeredOriginalScore
  exact (continuous_originalSlabScore s).sub continuous_const

/-- The actual Fourier norm integral equals the real covariance
Fourier sum, with no volume prefactor beyond the 1/√p normalization. -/
theorem originalFourierVariance_eq_covariance_sum (b:ℝ){z:ℂ}(hz:‖z‖=1)(hzp:z^p=1):
    originalFourierVariance (N:=N) (S:=S) (p:=p) b z=
      temporalFourierSum p (fun t=>originalScoreCovariance (N:=N) (S:=S) b (t:ZMod p)) z:=by
  let μ:=wilsonMeasure N Box b
  let C:=fun s:ZMod p=>originalScoreCovariance (N:=N) (S:=S) b s
  let f:=fun s:ZMod p=>centeredOriginalScore (N:=N) (S:=S) b s
  let F:=fun (s t:ZMod p) (U:GaugeConfig N Box)=>f s U*f t U*(periodicPhase z (t-s)).re
  have hI(s t:ZMod p):Integrable (F s t) μ:=by
    apply Continuous.integrable_of_hasCompactSupport
    · exact ((scoreCenter_continuous (N:=N) (S:=S) b s).mul (scoreCenter_continuous b t)).mul continuous_const
    · exact HasCompactSupport.of_compactSpace _
  have hE(s t:ZMod p):(∫U,F s t U ∂μ)=C (t-s)*(periodicPhase z (t-s)).re:=by
    unfold F μ C f
    rw [integral_mul_const,GrowingCube.original_centered_pair]
  have hSum(s:ZMod p):(∫U,∑t:ZMod p,F s t U ∂μ)=∑t:ZMod p,C (t-s)*(periodicPhase z (t-s)).re:=by
    rw [integral_finsetSum _ (fun t _=>hI s t)]
    simp_rw [hE]
  unfold originalFourierVariance
  simp_rw [originalFourierScore_norm_sq b hz hzp]
  change (∫U,(∑s:ZMod p,∑t:ZMod p,F s t U)/(p:ℝ) ∂μ)=_
  rw [integral_div,integral_finsetSum _ (fun s _=>integrable_finsetSum _ (fun t _=>hI s t))]
  simp_rw [hSum]
  have hs(s:ZMod p):(∑t:ZMod p,C (t-s)*(periodicPhase z (t-s)).re)=
      ∑t:ZMod p,C t*(periodicPhase z t).re:=
    Equiv.sum_comp (Equiv.subRight s) (fun t=>C t*(periodicPhase z t).re)
  simp_rw [hs]
  rw [sum_const,nsmul_eq_mul,card_univ,ZMod.card,mul_comm (p:ℝ),mul_div_cancel_right₀ _ (by exact_mod_cast (NeZero.ne p))]
  unfold temporalFourierSum
  rw [←Equiv.sum_comp (ZMod.finEquiv p).toEquiv]
  have hval(j:Fin p):(ZMod.finEquiv p j).val=j.val:=by cases p with
    | zero=>exact Fin.elim0 j
    | succ n=>rfl
  have hcast(j:Fin p):ZMod.finEquiv p j=(j.val:ZMod p):=by
    apply ZMod.val_injective p
    rw [hval,ZMod.val_natCast_of_lt j.isLt]
  change (∑j:Fin p,C (ZMod.finEquiv p j)*(periodicPhase z (ZMod.finEquiv p j)).re)=
    ∑t∈range p,C (t:ZMod p)*(z^t).re
  calc
    _=∑j:Fin p,C (j.val:ZMod p)*(z^j.val).re:=by
      refine sum_congr rfl fun j _=>?_
      unfold periodicPhase
      rw [hval,hcast]
    _=_:=Fin.sum_univ_eq_sum_range (fun t:ℕ=>C (t:ZMod p)*(z^t).re) p

/-- The unfiltered static Wilson Fourier variances satisfy the exact
zero/opposite-frequency interpolation. This does not assert a
corresponding comparison after applying the heat-bath filter. -/
theorem originalFourierVariance_chord {b:ℝ}(hb:0<b)(hp:4≤p)(he:Even p)
    {z:ℂ}(hz:‖z‖=1)(hzp:z^p=1):
    originalFourierVariance (N:=N) (S:=S) (p:=p) b z≤
      (1+z.re)/2*originalFourierVariance (N:=N) (S:=S) (p:=p) b 1+
      (1-z.re)/2*originalFourierVariance (N:=N) (S:=S) (p:=p) b (-1):=by
  rw [originalFourierVariance_eq_covariance_sum b hz hzp,
    originalFourierVariance_eq_covariance_sum b (z:=(1:ℂ)) (by norm_num) (by simp),
    originalFourierVariance_eq_covariance_sum b (z:=(-1:ℂ)) (by norm_num) he.neg_one_pow]
  exact originalScore_fourier_chord hb hp he hz hzp

end TruthMines.Results.YangMills4DMassGap
