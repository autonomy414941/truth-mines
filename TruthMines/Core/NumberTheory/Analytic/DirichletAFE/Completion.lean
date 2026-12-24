module

public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.GammaRatio
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Reflection
import TruthMines.Core.NumberTheory.Analytic.LargeSieve.Multiplicative
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Native Dirichlet completions and the even pole-cancelling test function

The conductor is incorporated in the actual primitive Dirichlet functional
equation.  The even Gaussian test function cancels both possible poles of
the conductor-one completion, including their multiplicities in powers.
-/
@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic.DirichletAFE

open Complex DirichletCharacter
open scoped Classical ComplexConjugate

variable {q:ℕ} [NeZero q]

/-- The actual archimedean and conductor factor of the native Dirichlet L-function. -/
noncomputable def archFactor (χ:DirichletCharacter ℂ q) (s:ℂ) : ℂ :=
  (q:ℂ)^(s/2)*gammaFactor χ s

/-- Native completed L-function with the conductor power included. -/
noncomputable def normalizedCompletion (χ:DirichletCharacter ℂ q) (s:ℂ) : ℂ :=
  (q:ℂ)^(s/2)*completedLFunction χ s

private theorem cast_q_ne_zero : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
private theorem cast_q_pos : 0<(q:ℝ) := by exact_mod_cast NeZero.pos q

omit [NeZero q] in
theorem gammaFactor_inv (χ:DirichletCharacter ℂ q) (s:ℂ) : gammaFactor χ⁻¹ s=gammaFactor χ s := by
  have he : χ⁻¹.Even ↔ χ.Even := by
    unfold DirichletCharacter.Even
    rw [MulChar.inv_apply_eq_inv', inv_eq_one]
  simp [gammaFactor,he]

theorem archFactor_ne_zero (χ:DirichletCharacter ℂ q) {s:ℂ} (hs:0<s.re) : archFactor χ s≠0 :=
  mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl cast_q_ne_zero)) (gammaFactor_ne_of_re_pos χ hs)

theorem normalizedCompletion_eq (χ:DirichletCharacter ℂ q) {s:ℂ} (hs:0<s.re) :
    normalizedCompletion χ s=archFactor χ s*LFunction χ s := by
  have hz : s≠0 := by intro hz; simp [hz] at hs
  rw [normalizedCompletion,archFactor,LFunction_eq_completed_div_gammaFactor χ s (Or.inl hz)]
  field_simp [gammaFactor_ne_of_re_pos χ hs]

/-- The normalized native primitive functional equation. -/
theorem normalizedCompletion_fe {χ:DirichletCharacter ℂ q} (hχ:χ.IsPrimitive) (s:ℂ) :
    normalizedCompletion χ s=rootNumber χ*normalizedCompletion χ⁻¹ (1-s) := by
  have he := hχ.completedLFunction_one_sub (1-s)
  rw [show 1-(1-s)=s by ring] at he
  rw [normalizedCompletion,normalizedCompletion,he]
  calc _ = (q:ℂ)^(s/2)*(q:ℂ)^(1-s-1/2)*rootNumber χ*completedLFunction χ⁻¹ (1-s) := by ring
    _ = (q:ℂ)^(s/2+(1-s-1/2))*rootNumber χ*completedLFunction χ⁻¹ (1-s) := by
      rw [cpow_add _ _ cast_q_ne_zero]
    _ = _ := by rw [show s/2+(1-s-1/2)=(1-s)/2 by ring]; ring

theorem norm_rootNumber (χ:DirichletCharacter ℂ q) (hχ:χ.IsPrimitive) :
    ‖rootNumber χ‖=1 := by
  have hG := TruthMines.Core.NumberTheory.Analytic.LargeSieve.norm_gaussSum_sq hχ
  have hq := cast_q_pos (q:=q)
  unfold rootNumber
  rw [norm_div,norm_div,norm_pow,norm_I,one_pow,div_one,
    show (q:ℂ)=((q:ℝ):ℂ) by push_cast; rfl, norm_cpow_eq_rpow_re_of_pos hq]
  have hhalf : (1/2:ℂ).re=1/2 := by norm_num [div_ofNat_re]
  rw [hhalf,← Real.sqrt_eq_rpow]
  apply (div_eq_iff (Real.sqrt_ne_zero'.mpr hq)).mpr
  have hs:=Real.sq_sqrt hq.le
  nlinarith [norm_nonneg (gaussSum χ ZMod.stdAddChar),Real.sqrt_pos.2 hq]

/-- Native factor multiplying the dual L-function in the primitive functional equation. -/
noncomputable def dualMultiplier (χ:DirichletCharacter ℂ q) (s:ℂ) : ℂ :=
  rootNumber χ*archFactor χ⁻¹ (1-s)/archFactor χ s

theorem dualMultiplier_explicit (χ:DirichletCharacter ℂ q) {s:ℂ} (hs:0<s.re) :
    dualMultiplier χ s=rootNumber χ*(q:ℂ)^(1/2-s)*gammaFactor χ⁻¹ (1-s)/gammaFactor χ s := by
  unfold dualMultiplier archFactor
  rw [show (1/2-s:ℂ)=(1-s)/2-s/2 by ring,cpow_sub _ _ cast_q_ne_zero]
  have hn : (q:ℂ)^(s/2)≠0 := cpow_ne_zero_iff.mpr (Or.inl cast_q_ne_zero)
  field_simp [hn,gammaFactor_ne_of_re_pos χ hs]

omit [NeZero q] in
/-- The two native archimedean parity factors respect complex conjugation. -/
theorem gammaFactor_conj (χ:DirichletCharacter ℂ q) (s:ℂ) :
    gammaFactor χ (conj s)=conj (gammaFactor χ s) := by
  rcases χ.even_or_odd with h|h
  · rw [h.gammaFactor_def,h.gammaFactor_def,Gammaℝ_conj]
  · rw [h.gammaFactor_def,h.gammaFactor_def,← Gammaℝ_conj]
    congr 1
    simp

theorem norm_dualMultiplier_critical (χ:DirichletCharacter ℂ q) (hχ:χ.IsPrimitive) {s:ℂ}
    (hs:s.re=1/2) : ‖dualMultiplier χ s‖=1 := by
  have hz : 0<s.re := by linarith
  have hc : 1-s=conj s := by apply Complex.ext <;> norm_num [hs,sub_re]
  have hγ : gammaFactor χ⁻¹ (1-s)=conj (gammaFactor χ s) := by
    rw [gammaFactor_inv,hc,gammaFactor_conj]
  rw [dualMultiplier_explicit χ hz,norm_div,norm_mul,norm_mul,norm_rootNumber χ hχ,hγ,norm_conj,
    show (q:ℂ)=((q:ℝ):ℂ) by push_cast; rfl, norm_cpow_eq_rpow_re_of_pos (cast_q_pos (q:=q))]
  rw [show (1/2-s:ℂ).re=0 by simp [sub_re,hs],
    Real.rpow_zero,one_mul,one_mul]
  exact div_self (norm_ne_zero_iff.mpr (gammaFactor_ne_of_re_pos χ hz))

/-- Entire completion obtained by clearing the possible simple poles at zero and one.
This is defined using the native entire part, not by assigning a value to a pole. -/
noncomputable def entireCompletion (χ:DirichletCharacter ℂ q) (z:ℂ) : ℂ :=
  (q:ℂ)^(z/2)*(z*(1-z)*ZMod.completedLFunction₀ χ z
    -(q:ℂ)^(-z)*χ 0*(1-z)-(q:ℂ)^(-z)*(∑ j:ZMod q,χ j)*z)

theorem differentiable_entireCompletion (χ:DirichletCharacter ℂ q) :
    Differentiable ℂ (entireCompletion χ) := by
  unfold entireCompletion
  have hc (f:ℂ→ℂ) (hf:Differentiable ℂ f) : Differentiable ℂ (fun z=>(q:ℂ)^f z) :=
    hf.const_cpow (Or.inl cast_q_ne_zero)
  apply (hc _ (by fun_prop)).mul
  have h := ZMod.differentiable_completedLFunction₀ (χ:ZMod q→ℂ)
  have hn := hc (fun z=>-z) (by fun_prop)
  exact (((differentiable_id.mul ((differentiable_const _).sub differentiable_id)).mul h).sub
    ((hn.mul_const (χ 0)).mul ((differentiable_const _).sub differentiable_id))).sub
    ((hn.mul_const _).mul differentiable_id)

theorem entireCompletion_eq (χ:DirichletCharacter ℂ q) {z:ℂ} (h0:z≠0) (h1:z≠1) :
    entireCompletion χ z=z*(1-z)*normalizedCompletion χ z := by
  have hn : 1-z≠0 := sub_ne_zero.mpr h1.symm
  rw [entireCompletion,normalizedCompletion,completedLFunction,ZMod.completedLFunction_eq]
  field_simp

/-- Even Gaussian kernel, normalized at zero. For positive k it vanishes at all
four locations needed to cancel the completion's possible poles; when k=0
no pole cancellation is needed. -/
noncomputable def testKernel (s:ℂ) (k:ℕ) (w:ℂ) : ℂ :=
  exp (w^2)*((1-w^2/s^2)*(1-w^2/(1-s)^2))^k

theorem testKernel_zero {s:ℂ} (k:ℕ) : testKernel s k 0=1 := by simp [testKernel]

theorem testKernel_neg (s:ℂ) (k:ℕ) (w:ℂ) : testKernel s k (-w)=testKernel s k w := by
  simp [testKernel]

theorem testKernel_one_sub (s:ℂ) (k:ℕ) (w:ℂ) : testKernel (1-s) k w=testKernel s k w := by
  rw [testKernel,testKernel,show 1-(1-s)=s by ring,mul_comm (1-w^2/(1-s)^2)]

theorem differentiable_testKernel (s:ℂ) (k:ℕ) : Differentiable ℂ (testKernel s k) := by
  unfold testKernel
  fun_prop

/-- The entire product of the even test function and the kth power of the native completion,
with the singularities removed algebraically. -/
noncomputable def completedKernel (χ:DirichletCharacter ℂ q) (s:ℂ) (k:ℕ) (w:ℂ) : ℂ :=
  exp (w^2)*(((s-w)*(1-s+w)/(s^2*(1-s)^2))*entireCompletion χ (s+w))^k

theorem differentiable_completedKernel (χ:DirichletCharacter ℂ q) (s:ℂ) (k:ℕ) :
    Differentiable ℂ (completedKernel χ s k) := by
  unfold completedKernel
  have h : Differentiable ℂ (fun w=>entireCompletion χ (s+w)) :=
    (differentiable_entireCompletion χ).comp (by fun_prop)
  fun_prop

theorem completedKernel_eq (χ:DirichletCharacter ℂ q) {s w:ℂ} (k:ℕ)
    (hs:s≠0) (hs1:s≠1) (h0:s+w≠0) (h1:s+w≠1) :
    completedKernel χ s k w=testKernel s k w*(normalizedCompletion χ (s+w))^k := by
  have hh : 1-s≠0 := sub_ne_zero.mpr hs1.symm
  have he : (s-w)*(1-s+w)/(s^2*(1-s)^2)*((s+w)*(1-(s+w)))=
      (1-w^2/s^2)*(1-w^2/(1-s)^2) := by
    field_simp [hs,hh]
    ring
  have he' : (s-w)*(1-s+w)/(s^2*(1-s)^2)*((s+w)*(1-(s+w))*normalizedCompletion χ (s+w))=
      ((1-w^2/s^2)*(1-w^2/(1-s)^2))*normalizedCompletion χ (s+w) := by
    rw [← he]; ring
  rw [completedKernel,testKernel,entireCompletion_eq χ h0 h1,he',mul_pow,mul_assoc]

end TruthMines.Core.NumberTheory.Analytic.DirichletAFE
