-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.DirichletMellinFubini4
public import TruthMines.Results.GL4BeyondEndoscopy.QuarticAFEWeights4

/-! # The exact overorder-free AFE at one for the actual reduced quartic series

Both Mellin contours are expanded via the genuine Dirichlet coefficients.
Only the simple pole of the Gaussian Mellin transform is crossed. The
reflection uses the true entire completed functional equation proved
for the same monogenic order.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open NumberField Set Filter MeasureTheory Complex
open scoped Classical Topology BigOperators
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

namespace TruthMines.Results.GL4BeyondEndoscopy

private theorem cpow_real_rpow4 (D : ℝ) (hD : 0<D) (α : ℝ) (z : ℂ) :
    (D:ℂ)^((α:ℂ)*z)=((D^α:ℝ):ℂ)^z := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hD.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hD _).ne'),
    ←Complex.ofReal_log hD.le,←Complex.ofReal_log (Real.rpow_pos_of_pos hD _).le,
    Real.log_rpow hD]
  push_cast
  congr 1
  ring

private theorem cpow_real_div4 (m D : ℝ) (hm : 0<m) (hD : 0<D) (z : ℂ) :
    ((m/D:ℝ):ℂ)^(-z)=(D:ℂ)^z/(m:ℂ)^z := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hm hD).ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hm.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hD.ne'),
    ←Complex.ofReal_log (div_pos hm hD).le,←Complex.ofReal_log hm.le,←Complex.ofReal_log hD.le,
    Real.log_div hm.ne' hD.ne',←Complex.exp_sub]
  push_cast
  congr 1
  ring

private theorem primary_weight_integrable4 (D α : ℝ) (hD : 0<D) :
    Integrable (fun t : ℝ=>(D:ℂ)^((α:ℂ)*vertical4 2 t)*gaussianMellinTilde (vertical4 2 t)) := by
  have hR := integrable_gaussianMellin_vertical4 2 (by norm_num)
  have hC : Continuous (fun t : ℝ=>(D:ℂ)^((α:ℂ)*vertical4 2 t)) := by
    simp_rw [cpow_real_rpow4 D hD]
    exact (by fun_prop : Continuous (fun t : ℝ=>vertical4 2 t)).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hD α).ne'))
  refine (hR.norm.const_mul ((D^α)^2)).mono'
    (hC.aestronglyMeasurable.mul hR.aestronglyMeasurable) (Filter.Eventually.of_forall fun t=>?_ )
  rw [norm_mul,cpow_real_rpow4 D hD,Complex.norm_cpow_eq_rpow_re_of_pos (Real.rpow_pos_of_pos hD α)]
  simp [vertical4,Real.rpow_two]

private theorem dual_weight_eq4 (r : ℕ) (D α : ℝ) (hD : 0<D) (u : ℂ) :
    (D:ℂ)^((1-α:ℝ)*u)*(quarticYunGamma r u/quarticYunGamma r (1-u))*gaussianMellinTilde u =
      dualArchComplexIntegrand4 r ((D^(1-α))⁻¹) u := by
  rw [cpow_real_rpow4 D hD,dualArchComplexIntegrand4,
    ←one_div,cpow_real_div4 1 (D^(1-α)) zero_lt_one (Real.rpow_pos_of_pos hD _)]
  simp only [Complex.ofReal_one,Complex.one_cpow,div_one]
  ring

private theorem mixed_kernel_horizontal4 (F : ℂ→ℂ) (D α : ℝ) (hD : 0<D)
    (C M : ℝ) (hC : 0<C) (hM : 0≤M)
    (h : ∀ s : ℂ, -1≤s.re → s.re≤3 → quarticHorizontalPhase4 s →
      ‖F s‖≤C*Real.exp (M*|s.im|)) :
    ∃ B : ℝ, 0≤B ∧ ∀ x : ℝ, x∈Icc (-2:ℝ) 2 → ∀ n : ℕ, ∀ sgn : ℝ, sgn^2=1 →
      ‖(F (1+vertical4 x (sgn*horizontalHeight4 n))*(D:ℂ)^((α:ℂ)*vertical4 x (sgn*horizontalHeight4 n)))*
        Complex.exp ((vertical4 x (sgn*horizontalHeight4 n))^2)‖≤
          B*Real.exp (-(1/2:ℝ)*(horizontalHeight4 n)^2) := by
  let E := D^α
  have hE : 0<E := Real.rpow_pos_of_pos hD _
  let Q := max (E^(-2:ℝ)) (E^(2:ℝ))
  have hQ : 0<Q := (Real.rpow_pos_of_pos hE _).trans_le (le_max_left _ _)
  refine ⟨C*Q*Real.exp (4+M^2/2),by positivity,fun x hx n sgn hsgn=>?_⟩
  let z := vertical4 x (sgn*horizontalHeight4 n)
  have hr : z.re=x := by simp [z,vertical4]
  have hi : z.im=sgn*horizontalHeight4 n := by simp [z,vertical4]
  have habs : |sgn|=1 := by nlinarith [sq_abs sgn,abs_nonneg sgn]
  have hiabs : |z.im|=horizontalHeight4 n := by
    rw [hi,abs_mul,habs,one_mul,abs_of_nonneg (horizontalHeight4_pos n).le]
  have hphase : quarticHorizontalPhase4 (1+z) := by
    have h₂ : sgn=1 ∨ sgn= -1 := by rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsgn.trans (one_pow 2).symm) with h|h <;> simp_all
    have hphase' : quarticHorizontalPhase4 z := by
      rcases h₂ with h₁|h₁
      · subst sgn; simpa only [z,one_mul] using horizontalHeight4_phase x n
      · subst sgn; simpa only [z,neg_one_mul] using horizontalHeight4_phase_neg x n
    unfold quarticHorizontalPhase4 at *
    simpa only [Complex.add_im,Complex.one_im,zero_add] using hphase'
  have hZ := h (1+z) (by simp [hr]; linarith [hx.1]) (by simp [hr]; linarith [hx.2]) hphase
  simp only [Complex.add_im,Complex.one_im,zero_add,hiabs] at hZ
  have hP : ‖(D:ℂ)^((α:ℂ)*z)‖≤Q := by
    rw [cpow_real_rpow4 D hD,Complex.norm_cpow_eq_rpow_re_of_pos hE,hr]
    rcases le_total 1 E with h₁|h₁
    · exact (Real.rpow_le_rpow_of_exponent_le h₁ hx.2).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_exponent_ge hE h₁ hx.1).trans (le_max_left _ _)
  have hGauss : ‖Complex.exp (z^2)‖≤Real.exp (4-(horizontalHeight4 n)^2) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    rw [pow_two,Complex.mul_re,hr,hi,←pow_two (sgn*horizontalHeight4 n),mul_pow,hsgn,one_mul]
    nlinarith [mul_nonneg (show 0≤2-x by linarith [hx.2]) (show 0≤2+x by linarith [hx.1])]
  change ‖(F (1+z)*(D:ℂ)^((α:ℂ)*z))*Complex.exp (z^2)‖≤_
  rw [norm_mul,norm_mul]
  calc
    _ ≤ C*Real.exp (M*horizontalHeight4 n)*Q*Real.exp (4-(horizontalHeight4 n)^2) :=
      mul_le_mul (mul_le_mul hZ hP (norm_nonneg _) (by positivity)) hGauss (norm_nonneg _) (by positivity)
    _ = C*Q*Real.exp (M*horizontalHeight4 n+4-(horizontalHeight4 n)^2) := by
      rw [show M*horizontalHeight4 n+4-(horizontalHeight4 n)^2=
        M*horizontalHeight4 n+(4-(horizontalHeight4 n)^2) by ring,Real.exp_add]
      ring
    _ ≤ C*Q*Real.exp ((4+M^2/2)-(1/2:ℝ)*(horizontalHeight4 n)^2) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
      nlinarith [sq_nonneg (horizontalHeight4 n-M)]
    _ = _ := by rw [Real.exp_sub,div_eq_mul_inv,←Real.exp_neg]; ring

/-- Exact AFE for the frozen quartic coefficients and true archimedean
dual kernel, for every positive discriminant of an actual field order. -/
theorem quarticYun_afe4 (a : Fin 3→ℤ) (c : ℤ)
    [Fact (Irreducible ((steinbergCharPoly 4 a c).map (algebraMap ℤ ℚ)))]
    [NumberField (monogenicRationalAlgebra4 (steinbergCharPoly 4 a c))]
    (α : ℝ) (L Λ : ℂ→ℂ) (hL : Differentiable ℂ L) (hΛ : Differentiable ℂ Λ)
    (hcomp : ∀ s : ℂ, 0<s.re → Λ s=completedQuarticYunL a c L s)
    (href : ∀ s : ℂ, Λ s=Λ (1-s))
    (hS : ∀ s : ℂ,1<s.re → HasSum (fun m : ℕ=>(quarticReducedCoeffZ a c (m+1):ℂ)/
      ((m+1:ℕ):ℂ)^s) (L s)) :
    HasSum (fun m : ℕ=>(quarticReducedCoeffZ a c (m+1):ℂ)/((m+1:ℕ):ℂ)*
      quarticAFEWeight4 (quarticRealSignatureR2 (fun i=>(a i:ℝ)) (c:ℝ)) ((m+1:ℕ):ℝ)
        |quarticDiscPoly (fun i=>(a i:ℝ)) (c:ℝ)| α) (L 1) := by
  let D := |quarticDiscPoly (fun i=>(a i:ℝ)) (c:ℝ)|
  let r := quarticRealSignatureR2 (fun i=>(a i:ℝ)) (c:ℝ)
  have hD : 0<D := abs_pos.mpr (quarticFieldDiscriminant4_ne_zero a c)
  have hr : r≤3 := by dsimp [r]; unfold quarticRealSignatureR2; split_ifs <;> decide
  let N : ℂ := ((2*Real.pi:ℝ):ℂ)⁻¹
  let A : ℕ→ℂ := fun m=>(quarticReducedCoeffZ a c (m+1):ℂ)
  let F : ℂ→ℂ := fun z=>L (1+z)*(D:ℂ)^((α:ℂ)*z)
  let H (t : ℝ) := (D:ℂ)^((α:ℂ)*vertical4 2 t)*gaussianMellinTilde (vertical4 2 t)
  let J (t : ℝ) := (D:ℂ)^((1-α:ℝ)*vertical4 2 t)*(quarticYunGamma r (vertical4 2 t)/
    quarticYunGamma r (1-vertical4 2 t))*gaussianMellinTilde (vertical4 2 t)
  have hH : Integrable H := primary_weight_integrable4 D α hD
  have hJ : Integrable J := by
    simp_rw [J,dual_weight_eq4 r D α hD]
    exact integrable_dualArchVertical4 r hr (inv_pos.mpr (Real.rpow_pos_of_pos hD _)) (by norm_num)
  have hF : Differentiable ℂ F := by
    apply (hL.comp (differentiable_const _ |>.add differentiable_id)).mul
    exact (differentiable_id.const_mul (α:ℂ)).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hD.ne'))
  have hS₁ (t : ℝ) : HasSum (quarticDirichletTerm4 A (vertical4 3 t)) (L (vertical4 3 t)) :=
    hS _ (by simp [vertical4])
  have hS₂ (t : ℝ) : HasSum (quarticDirichletTerm4 A (vertical4 2 t)) (L (vertical4 2 t)) :=
    hS _ (by simp [vertical4])
  obtain ⟨hI₁,hSum₁⟩ := dirichletMellin_exchange4 A L 3 (hL.continuous.comp (by fun_prop)) hS₁ H hH
  obtain ⟨hI₂,hSum₂⟩ := dirichletMellin_exchange4 A L 2 (hL.continuous.comp (by fun_prop)) hS₂ J hJ
  have hlin (t : ℝ) : 1+vertical4 2 t=vertical4 3 t := by simp [vertical4]; ring
  have hleft (t : ℝ) : F (vertical4 2 t)*gaussianMellinTilde (vertical4 2 t)=H t*L (vertical4 3 t) := by
    dsimp [F,H]
    rw [hlin]
    ring
  have hright (t : ℝ) : F (vertical4 (-2) t)*gaussianMellinTilde (vertical4 (-2) t)=
      -((Real.sqrt D:ℝ):ℂ)⁻¹*(J (-t)*L (vertical4 2 (-t))) := by
    let u := vertical4 2 (-t)
    have hu : vertical4 (-2) t= -u := by simp [u,vertical4]; ring
    rw [hu]
    dsimp [F]
    rw [gaussianMellin_neg4,show (1+ -u)=1-u by ring,
      quarticYunL_reflect4 D hD r L Λ hL hΛ hcomp href (1-u) (by simp [u,vertical4]),sub_sub_cancel]
    have hpow : (D:ℂ)^((1-2*(1-u))/2)*(D:ℂ)^((α:ℂ)*(-u))=
        ((Real.sqrt D:ℝ):ℂ)⁻¹*(D:ℂ)^((1-α:ℝ)*u) := by
      have hD0 : (D:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hD.ne'
      have hsqrt : ((Real.sqrt D:ℝ):ℂ)=(D:ℂ)^((1/2:ℝ):ℂ) := by
        rw [Real.sqrt_eq_rpow]
        simpa using (cpow_real_rpow4 D hD (1/2) 1).symm
      rw [←Complex.cpow_add _ _ hD0,hsqrt,←Complex.cpow_neg,←Complex.cpow_add _ _ hD0]
      congr 1
      push_cast
      ring
    change _= -((Real.sqrt D:ℝ):ℂ)⁻¹*(((D:ℂ)^((1-α:ℝ)*u)*
      (quarticYunGamma r u/quarticYunGamma r (1-u))*gaussianMellinTilde u)*L u)
    calc _ = -((D:ℂ)^((1-2*(1-u))/2)*(D:ℂ)^((α:ℂ)*(-u)))*
        ((D:ℂ)^0*(quarticYunGamma r u/quarticYunGamma r (1-u))*gaussianMellinTilde u*L u) := by simp; ring
      _ = _ := by rw [hpow]; simp; ring
  have hB₁ : Integrable (fun t : ℝ=>F (vertical4 2 t)*gaussianMellinTilde (vertical4 2 t)) := by
    simp_rw [hleft]
    exact hI₁
  have hB₂ : Integrable (fun t : ℝ=>F (vertical4 (-2) t)*gaussianMellinTilde (vertical4 (-2) t)) := by
    simp_rw [hright]
    exact (hI₂.comp_neg).const_mul _
  obtain ⟨C,M,hC,hM,hGrow⟩ := quarticYun_fullHorizontal4 a c L Λ hL hΛ hcomp href hS (-1) 3
  obtain ⟨B,hB,hbound⟩ := mixed_kernel_horizontal4 L D α hD C M hC hM hGrow
  have hShift := gaussianMellin_shift_residue4 F 2 (by norm_num) hF hB₁ hB₂ B hB hbound
  simp_rw [hleft,hright,integral_const_mul] at hShift
  rw [integral_neg_eq_self (fun t : ℝ=>J t*L (vertical4 2 t)) volume] at hShift
  have hF0 : F 0=L 1 := by simp [F]
  rw [hF0] at hShift
  have hEq₁ (m : ℕ) : N*(∫ t : ℝ,H t*quarticDirichletTerm4 A (vertical4 3 t) m)=
      (A m/((m+1:ℕ):ℂ))*(gaussianCutoffF (((m+1:ℕ):ℝ)/D^α):ℂ) := by
    have hm : 0<((m+1:ℕ):ℝ) := by positivity
    let q := ((m+1:ℕ):ℝ)
    have hq : (q:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hm.ne'
    have hterm (t : ℝ) : H t*quarticDirichletTerm4 A (vertical4 3 t) m=
        (A m/(q:ℂ))*((q/D^α:ℝ):ℂ)^(-vertical4 2 t)*gaussianMellinTilde (vertical4 2 t) := by
      rw [show vertical4 3 t=1+vertical4 2 t from (hlin t).symm]
      unfold H quarticDirichletTerm4
      rw [←Complex.ofReal_natCast,Complex.cpow_add _ _ hq,Complex.cpow_one,
        cpow_real_rpow4 D hD,cpow_real_div4 q (D^α) hm (Real.rpow_pos_of_pos hD _)]
      ring
    simp_rw [hterm,mul_assoc (A m/(q:ℂ)),integral_const_mul]
    rw [mul_left_comm N]
    dsimp [N]
    rw [←gaussianCutoffF_eq_mellinIntegral4 2 (q/D^α) (by norm_num) (div_pos hm (Real.rpow_pos_of_pos hD _))]
    simp [q]
  have hEq₂ (m : ℕ) : N*(∫ t : ℝ,J t*quarticDirichletTerm4 A (vertical4 2 t) m)=
      A m*dualArchKernel4 r (((m+1:ℕ):ℝ)/D^(1-α)) := by
    have hm : 0<((m+1:ℕ):ℝ) := by positivity
    have hw (t : ℝ) : J t*quarticDirichletTerm4 A (vertical4 2 t) m=
        A m*dualArchComplexIntegrand4 r (((m+1:ℕ):ℝ)/D^(1-α)) (vertical4 2 t) := by
      dsimp [J,quarticDirichletTerm4,dualArchComplexIntegrand4]
      rw [cpow_real_rpow4 D hD,cpow_real_div4 _ _ hm (Real.rpow_pos_of_pos hD _),Complex.ofReal_natCast]
      ring
    simp_rw [hw,integral_const_mul]
    rw [mul_left_comm N]
    dsimp [N]
    rw [dualArchKernel4_eq_shifted r hr (div_pos hm (Real.rpow_pos_of_pos hD _)) (by norm_num : (1:ℝ)/4≤2)]
    simp [vertical4]
  have hsum₁ := (hSum₁.mul_left N).congr_fun fun m=>(hEq₁ m).symm
  have hsum₂ := (hSum₂.mul_left N).congr_fun fun m=>(hEq₂ m).symm
  have hsum := hsum₁.add (hsum₂.mul_left (((Real.sqrt D:ℝ):ℂ)⁻¹))
  have htarget : (N*(∫ t : ℝ,H t*L (vertical4 3 t)))+
      ((Real.sqrt D:ℝ):ℂ)⁻¹*(N*(∫ t : ℝ,J t*L (vertical4 2 t)))=L 1 := by
    dsimp [N] at *
    linear_combination hShift
  rw [htarget] at hsum
  apply hsum.congr_fun
  intro m
  dsimp [quarticAFEWeight4,r,D,A]
  push_cast
  field_simp

end TruthMines.Results.GL4BeyondEndoscopy
