module

public import Mathlib.Topology.Instances.EReal.Lemmas
public import TruthMines.Core.InformationTheory.Quantum.StrongSubadditivity

/-!
# Quantum Relative Entropy Data Processing

Finite-dimensional Lindblad data processing for the Umegaki relative entropy of
positive semidefinite matrices. The extended-real value uses the usual support
condition and handles arbitrary traces and zero eigenvalues.

First extend faithful partial-trace monotonicity to a semidefinite first argument by
approximating it along its eigenbasis. The supremum over positive identity shifts of
the reference then commutes with the common scaling of the shifts under partial
trace. In the reference eigenbasis, the divergent logarithmic weight is zero
exactly when its kernel is contained in the first matrix's kernel. After identifying
the supremum with the supported trace-log expression, the CPTP statement follows
from the existing Stinespring theorem and isometric invariance.

Reference: G. Lindblad, *Completely positive maps and entropy inequalities*,
Commun. Math. Phys. **40** (1975), 147–151, <https://doi.org/10.1007/BF01609396>.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
open Filter

namespace TruthMines.Core.InformationTheory.Quantum

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The support of `P` is contained in the support of `Q` if every null vector of `Q`
is also a null vector of `P`. -/
def relativeEntropySupported (P Q : Matrix ι ι ℂ) : Prop :=
  ∀ v : ι → ℂ, Q *ᵥ v = 0 → P *ᵥ v = 0

open scoped Classical in
/-- Umegaki relative entropy on positive semidefinite matrices. The definition is total on
complex square matrices, but its entropy interpretation and data-processing theorem apply
to positive semidefinite inputs. On supported pairs its value is the real trace-log
expression, with the scalar logarithm set to zero at zero eigenvalues. Otherwise its value
is positive infinity, not the real trace-log calculation. -/
noncomputable def matrixUmegakiRelativeEntropy (P Q : Matrix ι ι ℂ) : EReal :=
  if relativeEntropySupported P Q then (posDefRelativeEntropy P Q : EReal) else ⊤

/-- On a supported pair the extended-real entropy is its finite trace-log value. -/
theorem matrixUmegakiRelativeEntropy_of_supported {P Q : Matrix ι ι ℂ}
    (h : relativeEntropySupported P Q) :
    matrixUmegakiRelativeEntropy P Q = (posDefRelativeEntropy P Q : EReal) := by
  classical
  simp [matrixUmegakiRelativeEntropy, h]

/-- A support mismatch gives positive infinity. -/
theorem matrixUmegakiRelativeEntropy_of_not_supported {P Q : Matrix ι ι ℂ}
    (h : ¬ relativeEntropySupported P Q) :
    matrixUmegakiRelativeEntropy P Q = ⊤ := by
  classical
  simp [matrixUmegakiRelativeEntropy, h]

private theorem cfc_shift {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (f : ℝ → ℝ) (t : ℝ) :
    cfc f (M + t • (1 : Matrix ι ι ℂ)) = cfc (fun x : ℝ => f (x + t)) M := by
  have hAffine : cfc (fun x : ℝ => x + t) M = M + t • 1 := by
    rw [cfc_add_const t (fun x : ℝ => x) M continuous_id.continuousOn hM.isSelfAdjoint,
      cfc_id' ℝ M hM.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
  rw [← hAffine]
  exact (cfc_comp' f (fun x => x + t) M
    ((M.finite_real_spectrum.image _).continuousOn _)
    (continuous_id.add continuous_const).continuousOn hM.isSelfAdjoint).symm

private theorem raw_eq_entropy_sub {P : Matrix ι ι ℂ} (hP : P.IsHermitian)
    (Q : Matrix ι ι ℂ) :
    posDefRelativeEntropy P Q = -matrixVonNeumannTraceEntropy P - (P * CFC.log Q).trace.re := by
  rw [posDefRelativeEntropy, mul_sub, Matrix.trace_sub, Complex.sub_re, mul_cfc_log_eq_neg_cfc_negMulLog hP,
    Matrix.trace_neg, Complex.neg_re, matrixVonNeumannTraceEntropy]

private theorem traceEntropy_shift_continuous {P : Matrix ι ι ℂ} (hP : P.IsHermitian) :
    Continuous (fun t : ℝ => matrixVonNeumannTraceEntropy (P + t • 1)) := by
  simp_rw [matrixVonNeumannTraceEntropy, cfc_shift hP, trace_realCfc_spectrum hP]
  fun_prop

private theorem raw_first_shift_continuous {P : Matrix ι ι ℂ} (hP : P.IsHermitian)
    (Q : Matrix ι ι ℂ) :
    Continuous (fun t : ℝ => posDefRelativeEntropy (P + t • 1) Q) := by
  have hHerm (t : ℝ) : (P + t • 1).IsHermitian :=
    hP.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all t))
  have hf : Continuous (fun t : ℝ => ((P + t • 1) * CFC.log Q).trace.re) := by
    simp only [Matrix.trace, Complex.re_sum]
    fun_prop
  have e : (fun t : ℝ => posDefRelativeEntropy (P + t • 1) Q) =
      (- (fun t : ℝ => matrixVonNeumannTraceEntropy (P + t • 1)) -
        fun t : ℝ => ((P + t • 1) * CFC.log Q).trace.re) :=
    funext (fun t => raw_eq_entropy_sub (hHerm t) Q)
  rw [e]
  exact (traceEntropy_shift_continuous hP).neg.sub hf

omit [Fintype ι] in
private theorem partialTraceRight_shift (M : Matrix (ι × κ) (ι × κ) ℂ) (t : ℝ) :
    partialTraceRight (M + t • 1) =
      partialTraceRight M + (t * (Fintype.card κ : ℝ)) • 1 := by
  have hI : partialTraceRight (1 : Matrix (ι × κ) (ι × κ) ℂ) =
      (Fintype.card κ : ℂ) • (1 : Matrix ι ι ℂ) := by
    rw [← Matrix.one_kronecker_one, partialTraceRight_kronecker, Matrix.trace_one]
  change partialTraceRight (M + (t : ℂ) • 1) =
    partialTraceRight M + (((t * (Fintype.card κ : ℝ)) : ℝ) : ℂ) • 1
  rw [partialTraceRight_add, partialTraceRight_smul, hI, smul_smul, Complex.ofReal_mul,
    Complex.ofReal_natCast]

omit [Fintype ι] in
private theorem posDef_shift {P : Matrix ι ι ℂ} (hP : P.PosSemidef) {t : ℝ} (ht : 0 < t) :
    (P + t • 1).PosDef := by
  rw [add_comm]
  change (((t : ℂ) • (1 : Matrix ι ι ℂ)) + P).PosDef
  exact (Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr ht)).add_posSemidef hP

private theorem raw_partialTraceRight_le_of_psd_pd (P Q : Matrix (ι × κ) (ι × κ) ℂ)
    (hP : P.PosSemidef) (hQ : Q.PosDef) :
    posDefRelativeEntropy (partialTraceRight P) (partialTraceRight Q) ≤
      posDefRelativeEntropy P Q := by
  let d : ℝ := (Fintype.card κ : ℝ)
  have hPL := posSemidef_partialTraceRight hP
  have hLeft : Continuous
      (fun t : ℝ => posDefRelativeEntropy (partialTraceRight P + (t * d) • 1)
        (partialTraceRight Q)) :=
    (raw_first_shift_continuous hPL.isHermitian _).comp (continuous_id.mul continuous_const)
  have hRight := raw_first_shift_continuous hP.isHermitian Q
  have hLt : Tendsto (fun t : ℝ => posDefRelativeEntropy (partialTraceRight P + (t * d) • 1)
        (partialTraceRight Q)) (𝓝[>] (0 : ℝ))
      (𝓝 (posDefRelativeEntropy (partialTraceRight P) (partialTraceRight Q))) := by
    simpa only [zero_mul, zero_smul, add_zero] using
      (hLeft.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hRt : Tendsto (fun t : ℝ => posDefRelativeEntropy (P + t • 1) Q) (𝓝[>] (0 : ℝ))
      (𝓝 (posDefRelativeEntropy P Q)) := by
    simpa only [zero_smul, add_zero] using
      (hRight.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hLt hRt ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simpa only [partialTraceRight_shift, d] using
    posDefRelativeEntropy_partialTraceRight_le (posDef_shift hP (show 0 < t from ht)) hQ

/-- Relative entropy as an upper envelope of positive reference regularizations. -/
private noncomputable def regularizedRelativeEntropy (P Q : Matrix ι ι ℂ) : EReal :=
  ⨆ t : {t : ℝ // 0 < t}, (posDefRelativeEntropy P (Q + t.1 • 1) : EReal)

private theorem regularizedRelativeEntropy_partialTraceRight_le
    (P Q : Matrix (ι × κ) (ι × κ) ℂ) (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    regularizedRelativeEntropy (partialTraceRight P) (partialTraceRight Q) ≤
      regularizedRelativeEntropy P Q := by
  by_cases hi : Nonempty κ
  · let d : ℝ := Fintype.card κ
    have hd : 0 < d := by
      change 0 < (Fintype.card κ : ℝ)
      exact_mod_cast Fintype.card_pos_iff.mpr hi
    refine iSup_le fun t => ?_
    let u : {t : ℝ // 0 < t} := ⟨t.1 / d, div_pos t.2 hd⟩
    have hu : u.1 * d = t.1 := div_mul_cancel₀ t.1 hd.ne'
    have h := raw_partialTraceRight_le_of_psd_pd P (Q + u.1 • 1) hP
      (posDef_shift hQ u.2)
    rw [partialTraceRight_shift, hu] at h
    exact (EReal.coe_le_coe_iff.mpr h).trans
      (le_iSup (fun v : {t : ℝ // 0 < t} => (posDefRelativeEntropy P (Q + v.1 • 1) : EReal)) u)
  · let _ : IsEmpty κ := not_nonempty_iff.mp hi
    have hp : P = 0 := Subsingleton.elim P 0
    have hq : Q = 0 := Subsingleton.elim Q 0
    rw [hp, hq, partialTraceRight_zero]
    simp [regularizedRelativeEntropy, posDefRelativeEntropy]

private noncomputable def rotatedDiag (P : Matrix ι ι ℂ) {Q : Matrix ι ι ℂ}
    (hQ : Q.IsHermitian) (j : ι) : ℝ :=
  let U : Matrix ι ι ℂ := ↑hQ.eigenvectorUnitary
  (Uᴴ * P * U) j j |>.re

private theorem rotatedDiag_nonneg {P Q : Matrix ι ι ℂ} (hP : P.PosSemidef)
    (hQ : Q.IsHermitian) (i : ι) : 0 ≤ rotatedDiag P hQ i := by
  let U : Matrix ι ι ℂ := ↑hQ.eigenvectorUnitary
  have hR : (Uᴴ * P * U).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose] using hP.mul_mul_conjTranspose_same Uᴴ
  exact (RCLike.nonneg_iff.mp (hR.diag_nonneg (i := i))).1

private theorem weighted_trace_cfc (P : Matrix ι ι ℂ) {Q : Matrix ι ι ℂ}
    (hQ : Q.IsHermitian) (f : ℝ → ℝ) :
    (P * cfc f Q).trace.re = ∑ i, rotatedDiag P hQ i * f (hQ.eigenvalues i) := by
  let U : Matrix ι ι ℂ := ↑hQ.eigenvectorUnitary
  let Δ : Matrix ι ι ℂ := Matrix.diagonal fun i => (f (hQ.eigenvalues i) : ℂ)
  have hstar : (star hQ.eigenvectorUnitary : Matrix ι ι ℂ) = Uᴴ := rfl
  rw [hQ.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, hstar]
  change (P * (U * Δ * Uᴴ)).trace.re = _
  rw [← Matrix.mul_assoc P (U * Δ) Uᴴ, ← Matrix.mul_assoc P U Δ,
    Matrix.trace_mul_comm (P * U * Δ) Uᴴ, ← Matrix.mul_assoc Uᴴ (P * U) Δ,
    ← Matrix.mul_assoc Uᴴ P U]
  simp [Δ, rotatedDiag, U, Matrix.trace, Matrix.mul_diagonal, Complex.re_sum, Complex.mul_re]

private noncomputable def kernelWeight (P : Matrix ι ι ℂ) {Q : Matrix ι ι ℂ}
    (hQ : Q.IsHermitian) : ℝ :=
  ∑ i, if hQ.eigenvalues i = 0 then rotatedDiag P hQ i else 0

private noncomputable def finitePart (P : Matrix ι ι ℂ) {Q : Matrix ι ι ℂ}
    (hQ : Q.IsHermitian) (t : ℝ) : ℝ :=
  -matrixVonNeumannTraceEntropy P -
    ∑ i, if hQ.eigenvalues i = 0 then 0 else
      rotatedDiag P hQ i * Real.log (hQ.eigenvalues i + t)

private theorem raw_second_shift_split {P Q : Matrix ι ι ℂ} (hP : P.IsHermitian)
    (hQ : Q.IsHermitian) (t : ℝ) :
    posDefRelativeEntropy P (Q + t • 1) = finitePart P hQ t - kernelWeight P hQ * Real.log t := by
  rw [raw_eq_entropy_sub hP]
  change -matrixVonNeumannTraceEntropy P - (P * cfc Real.log (Q + t • 1)).trace.re = _
  rw [cfc_shift hQ, weighted_trace_cfc P hQ]
  have hsum :
      (∑ i, rotatedDiag P hQ i * Real.log (hQ.eigenvalues i + t)) =
        (∑ i, if hQ.eigenvalues i = 0 then 0 else
          rotatedDiag P hQ i * Real.log (hQ.eigenvalues i + t)) +
        kernelWeight P hQ * Real.log t := by
    rw [kernelWeight, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : hQ.eigenvalues i = 0 <;> simp [hi]
  rw [hsum, finitePart]
  ring

private theorem finitePart_zero_eq_raw {P Q : Matrix ι ι ℂ} (hP : P.IsHermitian)
    (hQ : Q.IsHermitian) : finitePart P hQ 0 = posDefRelativeEntropy P Q := by
  simpa using (raw_second_shift_split hP hQ 0).symm

private theorem finitePart_at_zero {P Q : Matrix ι ι ℂ} (hQ : Q.IsHermitian) :
    ContinuousAt (finitePart P hQ) 0 := by
  unfold finitePart
  refine continuousAt_const.sub ?_
  apply tendsto_finsetSum
  intro i _
  by_cases hi : hQ.eigenvalues i = 0
  · simp only [hi, ↓reduceIte]
    exact continuousAt_const
  · simp only [hi, ↓reduceIte]
    apply continuousAt_const.mul
    have hc : ContinuousAt (fun t : ℝ => hQ.eigenvalues i + t) 0 :=
      continuousAt_const.add continuousAt_id
    exact hc.log (by simpa using hi)

private theorem finitePart_le_zero_value {P Q : Matrix ι ι ℂ} (hP : P.PosSemidef)
    (hQ : Q.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    finitePart P hQ.isHermitian t ≤ finitePart P hQ.isHermitian 0 := by
  unfold finitePart
  apply sub_le_sub_left
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : hQ.isHermitian.eigenvalues i = 0
  · simp only [hi, ↓reduceIte]
    exact le_rfl
  · simp only [hi, ↓reduceIte, add_zero]
    apply mul_le_mul_of_nonneg_left _ (rotatedDiag_nonneg hP _ i)
    exact Real.log_le_log (lt_of_le_of_ne (hQ.eigenvalues_nonneg i) (Ne.symm hi))
      (le_add_of_nonneg_right ht)

private theorem kernelWeight_nonneg {P Q : Matrix ι ι ℂ} (hP : P.PosSemidef)
    (hQ : Q.IsHermitian) : 0 ≤ kernelWeight P hQ := by
  unfold kernelWeight
  apply Finset.sum_nonneg
  intro i _
  split
  · exact rotatedDiag_nonneg hP hQ i
  · exact le_rfl

private theorem regularizedRelativeEntropy_eq_raw_of_weight_zero {P Q : Matrix ι ι ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hw : kernelWeight P hQ.isHermitian = 0) :
    regularizedRelativeEntropy P Q = (posDefRelativeEntropy P Q : EReal) := by
  have hval (t : ℝ) :
      posDefRelativeEntropy P (Q + t • 1) = finitePart P hQ.isHermitian t := by
    rw [raw_second_shift_split hP.isHermitian hQ.isHermitian, hw, zero_mul, sub_zero]
  refine le_antisymm (iSup_le fun t => ?_) ?_
  · apply EReal.coe_le_coe_iff.mpr
    rw [hval, ← finitePart_zero_eq_raw hP.isHermitian hQ.isHermitian]
    exact finitePart_le_zero_value hP hQ t.2.le
  · have hlim : Tendsto (fun t : ℝ => ((posDefRelativeEntropy P (Q + t • 1)) : EReal))
        (𝓝[>] (0 : ℝ)) (𝓝 (posDefRelativeEntropy P Q : EReal)) := by
      rw [← finitePart_zero_eq_raw hP.isHermitian hQ.isHermitian]
      simpa only [hval] using EReal.tendsto_coe.mpr
        ((finitePart_at_zero hQ.isHermitian (P := P)).tendsto.mono_left nhdsWithin_le_nhds)
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact le_iSup (fun v : {t : ℝ // 0 < t} => (posDefRelativeEntropy P (Q + v.1 • 1) : EReal))
      ⟨t, ht⟩

private theorem regularizedRelativeEntropy_eq_top_of_weight_pos {P Q : Matrix ι ι ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hw : 0 < kernelWeight P hQ.isHermitian) :
    regularizedRelativeEntropy P Q = ⊤ := by
  let w := kernelWeight P hQ.isHermitian
  let F := finitePart P hQ.isHermitian
  have hf : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (F 0)) :=
    (finitePart_at_zero hQ.isHermitian).tendsto.mono_left nhdsWithin_le_nhds
  have hd : Tendsto (fun t : ℝ => -(w * Real.log t)) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.const_mul_atBot hw)
  have hh : Tendsto (fun t : ℝ => posDefRelativeEntropy P (Q + t • 1)) (𝓝[>] (0 : ℝ)) atTop := by
    refine tendsto_atTop.2 fun b => ?_
    have hlow : ∀ᶠ t in 𝓝[>] (0 : ℝ), F 0 - 1 < F t :=
      hf.eventually (lt_mem_nhds (by linarith))
    filter_upwards [hlow, (tendsto_atTop.1 hd) (b - (F 0 - 1))] with t ht hu
    rw [raw_second_shift_split hP.isHermitian hQ.isHermitian]
    change b ≤ F t - w * Real.log t
    linarith
  apply top_unique
  refine le_of_tendsto (EReal.tendsto_coe_nhds_top_iff.mpr hh) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact le_iSup (fun v : {t : ℝ // 0 < t} => (posDefRelativeEntropy P (Q + v.1 • 1) : EReal)) ⟨t, ht⟩

omit [DecidableEq κ] in
private theorem relativeEntropySupported_conj_isometry (V : Matrix κ ι ℂ) (hV : Vᴴ * V = 1)
    (P Q : Matrix ι ι ℂ) :
    relativeEntropySupported (V * P * Vᴴ) (V * Q * Vᴴ) ↔ relativeEntropySupported P Q := by
  have hmul (B : Matrix ι ι ℂ) (x : κ → ℂ) :
      (V * B * Vᴴ) *ᵥ x = V *ᵥ (B *ᵥ (Vᴴ *ᵥ x)) := by
    simp [Matrix.mul_assoc]
  have hleft (x : ι → ℂ) : Vᴴ *ᵥ (V *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
  have hzero {x : ι → ℂ} (hx : V *ᵥ x = 0) : x = 0 := by
    simpa only [hleft, Matrix.mulVec_zero] using congrArg (fun y => Vᴴ *ᵥ y) hx
  constructor
  · intro h v hv
    have hq : (V * Q * Vᴴ) *ᵥ (V *ᵥ v) = 0 := by
      rw [hmul, hleft, hv, Matrix.mulVec_zero]
    have hp := h (V *ᵥ v) hq
    rw [hmul, hleft] at hp
    exact hzero hp
  · intro h v hv
    rw [hmul] at hv ⊢
    rw [h (Vᴴ *ᵥ v) (hzero hv), Matrix.mulVec_zero]

private theorem relativeEntropySupported_diagonal_iff {R : Matrix ι ι ℂ} (eig : ι → ℝ) :
    relativeEntropySupported R (Matrix.diagonal fun i => (eig i : ℂ)) ↔
      ∀ i, eig i = 0 → R.col i = 0 := by
  constructor
  · intro h i hi
    have hz : (Matrix.diagonal (fun j => (eig j : ℂ))) *ᵥ Pi.single i 1 = 0 := by
      rw [Matrix.diagonal_mulVec_single]
      simp [hi]
    simpa only [Matrix.mulVec_single_one] using h (Pi.single i 1) hz
  · intro h v hv
    ext j
    change (∑ i, R j i * v i) = 0
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : eig i = 0
    · have hz := congrFun (h i hi) j
      change R j i = 0 at hz
      rw [hz, zero_mul]
    · have hvi := congrFun hv i
      rw [Matrix.mulVec_diagonal] at hvi
      have hprod : (eig i : ℂ) * v i = 0 := hvi
      obtain heig | hz := mul_eq_zero.mp hprod
      · exact (hi (Complex.ofReal_eq_zero.mp heig)).elim
      · rw [hz, mul_zero]

private theorem kernelWeight_zero_iff_supportedOn {P Q : Matrix ι ι ℂ}
    (hP : P.PosSemidef) (hQ : Q.IsHermitian) :
    kernelWeight P hQ = 0 ↔ relativeEntropySupported P Q := by
  let U : Matrix ι ι ℂ := ↑hQ.eigenvectorUnitary
  let R := Uᴴ * P * U
  let Δ := Matrix.diagonal fun i => (hQ.eigenvalues i : ℂ)
  have hL : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hQ.eigenvectorUnitary.2
  have hR : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hQ.eigenvectorUnitary.2
  have hRp : R.PosSemidef := by
    simpa only [R, Matrix.conjTranspose_conjTranspose] using hP.mul_mul_conjTranspose_same Uᴴ
  have hdiag : Uᴴ * Q * U = Δ := by
    calc Uᴴ * Q * U = Uᴴ * (U * Δ * Uᴴ) * U :=
          congrArg (fun X => Uᴴ * X * U) hQ.spectral_theorem
      _ = (Uᴴ * U) * Δ * (Uᴴ * U) := by noncomm_ring
      _ = Δ := by rw [hL, one_mul, mul_one]
  have hT := relativeEntropySupported_conj_isometry Uᴴ
    (by rw [Matrix.conjTranspose_conjTranspose, hR]) P Q
  rw [Matrix.conjTranspose_conjTranspose, hdiag] at hT
  change relativeEntropySupported R Δ ↔ relativeEntropySupported P Q at hT
  rw [← hT, relativeEntropySupported_diagonal_iff]
  constructor
  · intro hw i hi
    have hsum := (Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ) (f := fun j =>
        if hQ.eigenvalues j = 0 then rotatedDiag P hQ j else 0)
      (fun j _ => by split; exact rotatedDiag_nonneg hP hQ j; exact le_rfl)).mp hw
    have hrr : (R i i).re = 0 := by simpa [hi, rotatedDiag, R, U] using hsum i (by simp)
    have hri : R i i = 0 :=
      Complex.ext hrr (RCLike.nonneg_iff.mp (hRp.diag_nonneg (i := i))).2
    let v : ι → ℂ := Pi.single i (1 : ℂ)
    have hv : star v = v := by
      ext j
      by_cases hj : j = i <;> simp [v, hj]
    have hx : star v ⬝ᵥ (R *ᵥ v) = 0 := by
      rw [hv]
      dsimp [v]
      rw [single_dotProduct, Matrix.mulVec_single_one]
      simpa [Matrix.col] using hri
    simpa only [v, Matrix.mulVec_single_one] using hRp.dotProduct_mulVec_zero_iff.mp hx
  · intro h
    unfold kernelWeight
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : hQ.eigenvalues i = 0
    · have hz := congrFun (h i hi) i
      change R i i = 0 at hz
      simpa [hi, rotatedDiag, R, U] using congrArg Complex.re hz
    · simp [hi]

private theorem regularizedRelativeEntropy_eq_matrixUmegakiRelativeEntropy {P Q : Matrix ι ι ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    regularizedRelativeEntropy P Q = matrixUmegakiRelativeEntropy P Q := by
  classical
  by_cases h : relativeEntropySupported P Q
  · rw [matrixUmegakiRelativeEntropy_of_supported h]
    exact regularizedRelativeEntropy_eq_raw_of_weight_zero hP hQ
      ((kernelWeight_zero_iff_supportedOn hP hQ.isHermitian).mpr h)
  · rw [matrixUmegakiRelativeEntropy_of_not_supported h]
    apply regularizedRelativeEntropy_eq_top_of_weight_pos hP hQ
    exact lt_of_le_of_ne (kernelWeight_nonneg hP hQ.isHermitian) (by
      intro he
      exact h ((kernelWeight_zero_iff_supportedOn hP hQ.isHermitian).mp he.symm))

/-- Umegaki relative entropy is invariant under embedding the pair by the same isometry. -/
theorem matrixUmegakiRelativeEntropy_conj_isometry (V : Matrix κ ι ℂ) (hVV : Vᴴ * V = 1)
    {P Q : Matrix ι ι ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    matrixUmegakiRelativeEntropy (V * P * Vᴴ) (V * Q * Vᴴ) =
      matrixUmegakiRelativeEntropy P Q := by
  classical
  rw [matrixUmegakiRelativeEntropy, matrixUmegakiRelativeEntropy,
    relativeEntropySupported_conj_isometry V hVV P Q,
    posDefRelativeEntropy_conj_isometry V hVV hP.isHermitian hQ.isHermitian]

/-- Support-aware monotonicity of Umegaki relative entropy under a partial trace. -/
theorem matrixUmegakiRelativeEntropy_partialTraceRight_le
    (P Q : Matrix (ι × κ) (ι × κ) ℂ) (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    matrixUmegakiRelativeEntropy (partialTraceRight P) (partialTraceRight Q) ≤
      matrixUmegakiRelativeEntropy P Q := by
  rw [← regularizedRelativeEntropy_eq_matrixUmegakiRelativeEntropy hP hQ,
    ← regularizedRelativeEntropy_eq_matrixUmegakiRelativeEntropy (posSemidef_partialTraceRight hP)
      (posSemidef_partialTraceRight hQ)]
  exact regularizedRelativeEntropy_partialTraceRight_le P Q hP hQ

/-- **Lindblad's data-processing inequality** (1975), in finite dimensions:
applying the same completely positive trace-preserving map to both arguments
cannot increase Umegaki relative entropy. No faithfulness or trace-one assumption
is imposed on either input. -/
theorem QuantumChannel.matrixUmegakiRelativeEntropy_le (Φ : QuantumChannel ι κ)
    {P Q : Matrix ι ι ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    matrixUmegakiRelativeEntropy (Φ.map P) (Φ.map Q) ≤ matrixUmegakiRelativeEntropy P Q := by
  obtain ⟨r, V, _, hV, hΦ⟩ :=
    (isCPTP_iff_exists_isometry_stinespring Φ.map).mp ⟨Φ.cp, Φ.tp⟩
  calc
    _ = matrixUmegakiRelativeEntropy (partialTraceRight (V * P * Vᴴ))
      (partialTraceRight (V * Q * Vᴴ)) := by rw [hΦ P, hΦ Q]
    _ ≤ matrixUmegakiRelativeEntropy (V * P * Vᴴ) (V * Q * Vᴴ) :=
      matrixUmegakiRelativeEntropy_partialTraceRight_le _ _
        (hP.mul_mul_conjTranspose_same V) (hQ.mul_mul_conjTranspose_same V)
    _ = _ := matrixUmegakiRelativeEntropy_conj_isometry V hV hP hQ

end TruthMines.Core.InformationTheory.Quantum
