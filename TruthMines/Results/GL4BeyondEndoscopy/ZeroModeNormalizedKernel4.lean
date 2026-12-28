-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.LogKernelMellinExchange4
public import TruthMines.Results.GL4BeyondEndoscopy.AnalyticOrbitalMoments4
public import TruthMines.Results.GL4BeyondEndoscopy.QuarticTraceAFE4
public import TruthMines.Results.GL4BeyondEndoscopy.ZeroModeContourGrowth4

/-! # Exact determinant-shell rescaling of the zero-frequency Mellin moments -/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory Complex
open scoped Classical BigOperators ENNReal Topology

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "V3" => Fin 3→ℝ

def rawLogAtNormalized4 (p k : ℕ) (ε : ℝ) (b : V3) : ℝ :=
  (3*(k:ℝ))*Real.log (p:ℝ)+logDisc4 ε b

def shellJacobian4 (p k : ℕ) : ℝ := (p:ℝ)^(3*(k:ℝ)/2)

theorem shellJacobian4_pos (p k : ℕ) (hp : p.Prime) : 0<shellJacobian4 p k :=
  Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _

theorem rescaleQuarticCoeff4_map (p k : ℕ) (hp : p.Prime) :
    Measure.map (rescaleQuarticCoeff4 p k) volume =
      ENNReal.ofReal (shellJacobian4 p k) • (volume : Measure V3) := by
  let r := (p:ℝ)^(-(k:ℝ)/4)
  have hpR : 0<(p:ℝ) := by exact_mod_cast hp.pos
  have hr : 0<r := Real.rpow_pos_of_pos hpR _
  rw [show rescaleQuarticCoeff4 p k=quarticCoefficientScaleLinear4 r from funext fun b=>by
    rw [rescaleQuarticCoeff4_eq_dilation p k hp,quarticCoefficientScaleLinear4_apply],
    quarticCoefficientScaleLinear4_map r hr]
  congr 2
  unfold r shellJacobian4
  rw [←Real.rpow_mul_natCast hpR.le,←Real.rpow_neg hpR.le]
  congr 1
  ring

theorem raw_normalized_disc4 (p k : ℕ) (hp : p.Prime) (ε : ℝ) (x : V3) :
    quarticDiscPoly x (ε*(p:ℝ)^k)=(p:ℝ)^(3*k)*quarticDiscPoly (rescaleQuarticCoeff4 p k x) ε := by
  let r := (p:ℝ)^(-(k:ℝ)/4)
  have hpR : 0<(p:ℝ) := by exact_mod_cast hp.pos
  have hr : 0<r := Real.rpow_pos_of_pos hpR _
  have h := quarticDiscPoly_dilate4 r x (ε*(p:ℝ)^k)
  rw [quarticRootDilation4_det p k hp ε,←rescaleQuarticCoeff4_eq_dilation p k hp] at h
  have hr' : r^12=((p:ℝ)^(3*k))⁻¹ := by
    unfold r
    rw [←Real.rpow_mul_natCast hpR.le,←Real.rpow_natCast,←Real.rpow_neg hpR.le]
    congr 1
    push_cast
    ring
  rw [hr'] at h
  rw [h]
  field_simp [hpR.ne']

theorem rawLogAtNormalized4_measurable (p k : ℕ) (ε : ℝ) : Measurable (rawLogAtNormalized4 p k ε) :=
  measurable_const.add (logDisc4_measurable ε)

theorem rawLogAtNormalized4_eq (p k : ℕ) (hp : p.Prime) (ε : ℝ) (x : V3)
    (hD : quarticDiscPoly x (ε*(p:ℝ)^k)≠0) :
    rawLogAtNormalized4 p k ε (rescaleQuarticCoeff4 p k x)=Real.log |quarticDiscPoly x (ε*(p:ℝ)^k)| := by
  have hpR : 0<(p:ℝ) := by exact_mod_cast hp.pos
  have hD' : quarticDiscPoly (rescaleQuarticCoeff4 p k x) ε≠0 := by
    rw [raw_normalized_disc4 p k hp ε x] at hD
    exact fun h=>hD (by rw [h,mul_zero])
  unfold rawLogAtNormalized4 logDisc4
  rw [raw_normalized_disc4 p k hp ε x,abs_mul,abs_of_pos (pow_pos hpR _),
    Real.log_mul (pow_ne_zero _ hpR.ne') (abs_ne_zero.mpr hD'),Real.log_pow]
  push_cast
  ring

theorem rawLogMoment4 (f : RealGL4→ℂ) (p k : ℕ) (hp : p.Prime) (ε : ℝ) (r : ℕ) (w : ℂ) :
    (∫ b : V3,weightedLaplaceIntegrand4 (maskedOrbital4 f ε r) (rawLogAtNormalized4 p k ε) w b)=
      (p:ℂ)^(((3*(k:ℝ):ℝ):ℂ)*w)*archDiscMomentBySig4 f ε r w := by
  have hpR : 0<(p:ℝ) := by exact_mod_cast hp.pos
  have he (b : V3) :
      weightedLaplaceIntegrand4 (maskedOrbital4 f ε r) (rawLogAtNormalized4 p k ε) w b=
      (p:ℂ)^(((3*(k:ℝ):ℝ):ℂ)*w)*weightedLaplaceIntegrand4 (maskedOrbital4 f ε r) (logDisc4 ε) w b := by
    unfold rawLogAtNormalized4 weightedLaplaceIntegrand4
    have hExp : (p:ℂ)^(((3*(k:ℝ):ℝ):ℂ)*w)=
        Complex.exp (w*((3*(k:ℝ)*Real.log (p:ℝ):ℝ):ℂ)) := by
      rw [←Complex.ofReal_natCast,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpR.ne'),
        ←Complex.ofReal_log hpR.le]
      congr 1
      push_cast
      ring
    rw [hExp,Complex.ofReal_add,mul_add,Complex.exp_add]
    ring
  simp_rw [he,integral_const_mul,archDiscMomentBySig4_eq_laplace]

theorem rawLogMoment4_integrable (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (p k : ℕ) (ε : ℝ) (he : |ε|=1) (r : ℕ) (a : ℝ) (ha : -(3:ℝ)/4<a) :
    Integrable (fun b : V3=>‖maskedOrbital4 f ε r b‖*Real.exp (a*rawLogAtNormalized4 p k ε b)) := by
  have h := (maskedOrbitalMoment4_integrable f hf ε he r a ha).const_mul
    (Real.exp (a*(3*(k:ℝ)*Real.log (p:ℝ))))
  apply h.congr
  filter_upwards with b
  unfold rawLogAtNormalized4
  rw [mul_add,Real.exp_add,mul_left_comm]

def zeroPrimaryKernel4 (f : RealGL4→ℂ) (p k : ℕ) (ε : ℝ) (r : ℕ) (α m : ℝ) : V3→ℂ :=
  logWeightedKernel4 (maskedOrbital4 f ε r) (rawLogAtNormalized4 p k ε) 0 α
    (fun y=>(gaussianCutoffF y:ℂ)) m

def zeroDualKernel4 (f : RealGL4→ℂ) (p k : ℕ) (ε : ℝ) (r : ℕ) (α m : ℝ) : V3→ℂ :=
  logWeightedKernel4 (maskedOrbital4 f ε r) (rawLogAtNormalized4 p k ε) (-1/2) (1-α)
    (dualArchKernel4 r) m

theorem smoothedAFEKernel4_normalizedSplit (f : RealGL4→ℂ) (p k m : ℕ) (hp : p.Prime)
    (ε : ℤ) (α : ℝ) (x : V3) :
    smoothedAFEKernel4 f p k m ε α x=
      ∑ r∈Finset.range 3,(zeroPrimaryKernel4 f p k ε r α m (rescaleQuarticCoeff4 p k x)+
        (m:ℂ)*zeroDualKernel4 f p k ε r α m (rescaleQuarticCoeff4 p k x)) := by
  let c := (ε:ℝ)*(p:ℝ)^k
  let b := rescaleQuarticCoeff4 p k x
  let D := |quarticDiscPoly x c|
  by_cases hD : quarticDiscPoly x c=0
  · have hn : quarticDiscPoly b (ε:ℝ)=0 := by
      change quarticDiscPoly (rescaleQuarticCoeff4 p k x) (ε:ℝ)=0
      rw [raw_normalized_disc4 p k hp (ε:ℝ) x] at hD
      exact (mul_eq_zero.mp hD).resolve_left (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))
    unfold smoothedAFEKernel4 zeroPrimaryKernel4 zeroDualKernel4 logWeightedKernel4 weightedLaplaceIntegrand4 maskedOrbital4
    simp [c,hD,b,hn]
  have hDpos : 0<D := abs_pos.mpr hD
  have hDn : quarticDiscPoly b (ε:ℝ)≠0 := by
    rw [raw_normalized_disc4 p k hp (ε:ℝ) x] at hD
    exact fun h=>hD (by change _*quarticDiscPoly b (ε:ℝ)=0; rw [h,mul_zero])
  have hg : rawLogAtNormalized4 p k (ε:ℝ) b=Real.log D := rawLogAtNormalized4_eq p k hp (ε:ℝ) x hD
  have hR (a : ℝ) : Real.exp (a*rawLogAtNormalized4 p k (ε:ℝ) b)=D^a := by rw [hg,Real.rpow_def_of_pos hDpos,mul_comm]
  have hSig : quarticRealSignatureR2 b (ε:ℝ)∈Finset.range 3 := Finset.mem_range.mpr (by have := quarticRealSignatureR2_le4 b (ε:ℝ); omega)
  rw [Finset.sum_eq_single (quarticRealSignatureR2 b (ε:ℝ))]
  · unfold smoothedAFEKernel4 zeroPrimaryKernel4 zeroDualKernel4 logWeightedKernel4 weightedLaplaceIntegrand4 maskedOrbital4
    dsimp only
    change (if D=0 then _ else _)=_
    rw [ite_eq_right hDpos.ne']
    simp only [show rescaleQuarticCoeff4 p k x=b from rfl,hDn,and_self,ite_true,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one,
      ←Complex.ofReal_mul,←Complex.ofReal_exp]
    rw [hR α,hR (1-α),hR (-1/2),show (-1/2:ℝ)= -(1/2) by ring,Real.rpow_neg hDpos.le,←Real.sqrt_eq_rpow]
    push_cast
    simp [hDn,D,c]
    ring
  · intro r hr hne
    unfold zeroPrimaryKernel4 zeroDualKernel4 logWeightedKernel4 weightedLaplaceIntegrand4 maskedOrbital4
    simp [b,Ne.symm hne]
  · exact fun h=>(h hSig).elim

end TruthMines.Results.GL4BeyondEndoscopy
