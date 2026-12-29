-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.MellinKernelDerivatives4

/-! # Uniform rapidly decreasing AFE weights on bounded discriminants -/

@[expose] public noncomputable section
set_option autoImplicit false

open scoped Classical
namespace TruthMines.Results.GL4BeyondEndoscopy

/-- The actual scalar multiplying the normalized orbital function in
the zero-extended quartic AFE. -/
def quarticAFEWeight4 (r₂ : ℕ) (m D α : ℝ) : ℂ :=
  (gaussianCutoffF (m/D^α):ℂ)+((m/Real.sqrt D:ℝ):ℂ)*
    dualArchKernel4 r₂ (m/D^(1-α))

theorem gaussianCutoffF_rapid_decay_pos4 (N : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ y : ℝ, 0<y → |gaussianCutoffF y|≤C*y^(-(N:ℝ)) := by
  obtain ⟨C,hC,h⟩ := exists_gaussianCutoffF_rapid_decay N
  refine ⟨max C 1,lt_of_lt_of_le hC (le_max_left _ _),fun y hy=>?_⟩
  by_cases h1 : 1≤y
  · exact (h y h1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hy.le _))
  · have h' := gaussianCutoffF_nonneg_and_le_one y
    rw [abs_of_nonneg h'.1]
    exact h'.2.trans (by
      have hp := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy (le_of_not_ge h1) (neg_nonpos.mpr (Nat.cast_nonneg N))
      have hM : 1≤max C 1 := le_max_right _ _
      nlinarith)

/-- Both AFE weights admit an arbitrary inverse polynomial bound in the
positive integer size. The small-discriminant factor is harmless once
the contour is far enough right; this holds for all three signatures. -/
theorem quarticAFEWeight4_uniform_decay (B α : ℝ) (hB : 1≤B)
    (hα : 0<α) (hα' : α<1) (N : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ (r₂ : ℕ) (m D : ℝ),
      r₂≤2 → 1≤m → 0<D → D≤B →
      ‖quarticAFEWeight4 r₂ m D α‖≤C*m^(-(N:ℝ)) := by
  let β := 1-α
  have hβ : 0<β := by dsimp [β]; linarith
  obtain ⟨C₀,hC₀,h₀⟩ := gaussianCutoffF_rapid_decay_pos4 N
  obtain ⟨J,hJ⟩ := exists_nat_ge (max ((N:ℝ)+2) (1/(2*β)))
  let s : ℝ := (J:ℝ)+1/4
  have hNs : (N:ℝ)+2≤s := (le_max_left _ _).trans (hJ.trans (by dsimp [s]; linarith))
  have hsβ : 0≤β*s-1/2 := by
    have hJs : 1/(2*β)≤s := (le_max_right _ _).trans (hJ.trans (by dsimp [s]; linarith))
    have h := (div_le_iff₀ (by positivity : 0<2*β)).mp hJs
    nlinarith
  have hCs (r : Fin 3) : ∃ C : ℝ, 0<C ∧ ∀ y : ℝ, 0<y →
      ‖dualArchKernel4 r.val y‖≤C*y^(-s) := by
    exact exists_dualArchKernel4_rapid_decay r.val (by omega) J
  choose C hC hK using hCs
  let C₁ := ∑ r : Fin 3,C r
  have hC₁ : 0<C₁ := Finset.sum_pos (fun r _=>hC r) Finset.univ_nonempty
  let U := C₀*B^(α*(N:ℝ))
  let V := C₁*B^(β*s-1/2)
  refine ⟨U+V,by dsimp [U,V]; positivity,fun r m D hr hm hD hDB=>?_⟩
  have hm0 : 0<m := zero_lt_one.trans_le hm
  have hpowα : 0<D^α := Real.rpow_pos_of_pos hD _
  have hpowβ : 0<D^β := Real.rpow_pos_of_pos hD _
  have hP : |gaussianCutoffF (m/D^α)| ≤ U*m^(-(N:ℝ)) := by
    calc
      _ ≤ C₀*(m/D^α)^(-(N:ℝ)) := h₀ _ (div_pos hm0 hpowα)
      _ = (C₀*D^(α*(N:ℝ)))*m^(-(N:ℝ)) := by
        rw [Real.div_rpow hm0.le hpowα.le,←Real.rpow_mul hD.le,show α*(-(N:ℝ))= -(α*(N:ℝ)) by ring,
          Real.rpow_neg hD.le,div_inv_eq_mul]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hm0.le _)
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hD.le hDB (by positivity)) hC₀.le
  let ri : Fin 3 := ⟨r,by omega⟩
  have hrC : C ri≤C₁ := Finset.single_le_sum (fun i _=>(hC i).le) (Finset.mem_univ ri)
  have hQ : (m/Real.sqrt D)*‖dualArchKernel4 r (m/D^β)‖≤V*m^(-(N:ℝ)) := by
    calc
      _ ≤ (m/Real.sqrt D)*(C ri*(m/D^β)^(-s)) :=
        mul_le_mul_of_nonneg_left (hK ri _ (div_pos hm0 hpowβ)) (by positivity)
      _ = (C ri*D^(β*s-1/2))*m^(1-s) := by
        rw [Real.div_rpow hm0.le hpowβ.le,←Real.rpow_mul hD.le,show β*(-s)= -(β*s) by ring,
          Real.rpow_neg hD.le,div_inv_eq_mul,Real.rpow_sub hD,Real.rpow_sub hm0,
          Real.rpow_one,Real.sqrt_eq_rpow,Real.rpow_neg hm0.le]
        ring
      _ ≤ (C₁*B^(β*s-1/2))*m^(1-s) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hm0.le _)
        exact mul_le_mul hrC (Real.rpow_le_rpow hD.le hDB hsβ) (Real.rpow_nonneg hD.le _) hC₁.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm (by linarith))
        (by positivity)
  unfold quarticAFEWeight4
  calc
    _ ≤ ‖(gaussianCutoffF (m/D^α):ℂ)‖+‖((m/Real.sqrt D:ℝ):ℂ)*dualArchKernel4 r (m/D^β)‖ :=
      norm_add_le _ _
    _ = |gaussianCutoffF (m/D^α)|+(m/Real.sqrt D)*‖dualArchKernel4 r (m/D^β)‖ := by
      rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity : 0<m/Real.sqrt D)]
    _ ≤ U*m^(-(N:ℝ))+V*m^(-(N:ℝ)) := add_le_add hP hQ
    _ = _ := by ring

theorem measurable_gaussianCutoffF4 : Measurable gaussianCutoffF := by
  have h : gaussianCutoffF = fun y => if 0<y then gaussianCutoffF (Real.exp (Real.log y)) else 0 := by
    funext y
    by_cases hy : 0<y
    · rw [ite_eq_left hy,Real.exp_log hy]
    · simp [gaussianCutoffF,hy]
  rw [h]
  exact (contDiff_gaussianLogCutoff4.continuous.measurable.comp Real.measurable_log).ite
    measurableSet_Ioi measurable_const

theorem measurable_dualArchKernel4 (r₂ : ℕ) (hr₂ : r₂≤3) : Measurable (dualArchKernel4 r₂) := by
  have h : dualArchKernel4 r₂ = fun y => if 0<y then dualArchKernel4 r₂ (Real.exp (Real.log y)) else 0 := by
    funext y
    by_cases hy : 0<y
    · rw [ite_eq_left hy,Real.exp_log hy]
    · simp [dualArchKernel4,hy]
  rw [h]
  exact ((contDiff_dualArchLogKernel4 r₂ hr₂).continuous.measurable.comp Real.measurable_log).ite
    measurableSet_Ioi measurable_const

end TruthMines.Results.GL4BeyondEndoscopy
