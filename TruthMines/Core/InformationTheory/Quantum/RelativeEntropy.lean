module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Data.Matrix.PEquiv
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
public import TruthMines.Core.InformationTheory.Quantum.LiebConcavity
public import TruthMines.Core.InformationTheory.Quantum.ComplementTwirl
public import TruthMines.Core.LinearAlgebra.Unitary

/-!
# Positive-Definite Umegaki Quantum Relative Entropy: Joint Convexity and Klein's Inequality

Finite-dimensional formalization of **Umegaki quantum relative entropy** for
positive-definite operators, towards Target 2 (*Lieb concavity & strong subadditivity of von
Neumann entropy*) of the approved `quantum-many-body-info` Core track. This module proves the
positive-definite theory (joint convexity, partial-trace monotonicity, and Klein's
inequality). `StrongSubadditivity.lean` uses this theory for the Lieb–Ruskai entropy inequalities.
`RelativeEntropyDataProcessing.lean` extends the entropy to arbitrary positive
semidefinite matrices and proves data processing under general CPTP maps.

Results in this module:
- Functional-calculus bridges for isometric conjugation and right tensoring with the identity
  (`cfc_log_conj_isometry`, `cfc_kronecker_one_right`);
- Positive-definite Umegaki relative entropy
  `posDefRelativeEntropy A B = Re Tr(A (CFC.log A - CFC.log B))`, its `h → 0⁺` power-difference
  limit from `LiebConcavity.lieb_concavity_trace_mul`, **Joint Convexity**
  (`posDefRelativeEntropy_convex`), signed-permutation unitary twirling from `ComplementTwirl`,
  **Partial-Trace Monotonicity** (`posDefRelativeEntropy_partialTraceRight_le`,
  `posDefRelativeEntropy_partialTraceLeft_le`), and the **equal-trace case of Klein's inequality**
  (`posDefRelativeEntropy_nonneg_of_trace_eq`).
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker ComplexOrder
open Filter Topology

namespace TruthMines.Core.InformationTheory.Quantum

/-! ## Functional calculus for isometric conjugation and tensoring with the identity -/

section FunctionalCalculusBridges

variable {ι κ α : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype α] [DecidableEq α]

private def isometryNonUnitalStarAlgHom (V : Matrix α ι ℂ) (hV : Vᴴ * V = 1) :
    Matrix ι ι ℂ →⋆ₙₐ[ℝ] Matrix α α ℂ where
  toFun X := V * X * Vᴴ
  map_smul' r X := by simp [Matrix.mul_smul, Matrix.smul_mul]
  map_zero' := by simp
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_mul' X Y := by
    calc V * (X * Y) * Vᴴ = V * X * (Vᴴ * V) * Y * Vᴴ := by
          rw [hV]; simp only [Matrix.mul_assoc, one_mul]
      _ = (V * X * Vᴴ) * (V * Y * Vᴴ) := by simp only [Matrix.mul_assoc]
  map_star' X := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Isometric conjugation `X ↦ V X Vᴴ` (`Vᴴ * V = 1`) commutes with `cfc f` for every
`f : ℝ → ℝ` satisfying `f 0 = 0`. -/
theorem cfc_conj_isometry (V : Matrix α ι ℂ) (hV : Vᴴ * V = 1)
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {f : ℝ → ℝ} (hf0 : f 0 = 0) :
    cfc f (V * H * Vᴴ) = V * cfc f H * Vᴴ := by
  let φ := isometryNonUnitalStarAlgHom V hV
  have hcont_φ : Continuous φ := by
    change Continuous (fun X : Matrix ι ι ℂ => V * X * Vᴴ)
    refine continuous_matrix fun a₁ a₂ => ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine continuous_finsetSum _ fun i₂ _ => ?_
    refine (continuous_finsetSum _ fun i₁ _ => ?_).mul continuous_const
    exact continuous_const.mul ((continuous_apply i₂).comp (continuous_apply i₁))
  have hcont_f : ContinuousOn f (quasispectrum ℝ H) := by
    rw [quasispectrum_eq_spectrum_union_zero ℝ H, continuousOn_iff_continuous_domRestrict]
    fun_prop
  have hcont_f' : ContinuousOn f (quasispectrum ℝ (φ H)) := by
    rw [quasispectrum_eq_spectrum_union_zero ℝ (φ H), continuousOn_iff_continuous_domRestrict]
    fun_prop
  have hφH : IsSelfAdjoint (φ H) := by
    change (V * H * Vᴴ)ᴴ = V * H * Vᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hH.eq, Matrix.mul_assoc]
  rw [← cfcₙ_eq_cfc (a := H) hcont_f hf0]
  change cfc f (φ H) = φ (cfcₙ f H)
  rw [← cfcₙ_eq_cfc (a := φ H) hcont_f' hf0]
  exact (NonUnitalStarAlgHomClass.map_cfcₙ (S := ℝ) φ f H hcont_f hf0 hcont_φ
    hH.isSelfAdjoint hφH).symm

/-- Isometric conjugation `X ↦ V X Vᴴ` (`Vᴴ * V = 1`) commutes with `CFC.log` on Hermitian
matrices (using `Real.log 0 = 0`). -/
theorem cfc_log_conj_isometry (V : Matrix α ι ℂ) (hV : Vᴴ * V = 1)
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    CFC.log (V * H * Vᴴ) = V * CFC.log H * Vᴴ :=
  cfc_conj_isometry V hV hH Real.log_zero

/-- Right tensoring with the identity `H ↦ H ⊗ₖ 1` commutes with `cfc f` on Hermitian matrices. -/
theorem cfc_kronecker_one_right {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (f : ℝ → ℝ) :
    cfc f (H ⊗ₖ (1 : Matrix κ κ ℂ)) = cfc f H ⊗ₖ (1 : Matrix κ κ ℂ) := by
  let φ : Matrix ι ι ℂ →⋆ₐ[ℝ] Matrix (ι × κ) (ι × κ) ℂ :=
    { toFun := fun X => X ⊗ₖ (1 : Matrix κ κ ℂ)
      map_one' := Matrix.one_kronecker_one
      map_mul' := fun X Y => by rw [← Matrix.mul_kronecker_mul, mul_one]
      map_zero' := Matrix.zero_kronecker _
      map_add' := fun X Y => by ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩; simp [add_mul]
      commutes' := fun r => by
        ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
        simp [Algebra.algebraMap_eq_smul_one, Complex.real_smul, Matrix.one_apply, Prod.ext_iff]
        by_cases hi : i₁ = i₂ <;> by_cases hk : k₁ = k₂ <;> simp [hi, hk]
      map_star' := fun X => by
        ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
        by_cases hk : k₁ = k₂
        · subst hk; simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
        · simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, hk, Ne.symm hk] }
  have hcont_φ : Continuous φ := by
    change Continuous (fun X : Matrix ι ι ℂ => X ⊗ₖ (1 : Matrix κ κ ℂ))
    refine continuous_matrix fun p q => ?_
    exact (((continuous_apply q.1).comp (continuous_apply p.1)).mul continuous_const)
  have hcont_f : ContinuousOn f (spectrum ℝ H) := by
    rw [continuousOn_iff_continuous_domRestrict]; fun_prop
  have hφH : IsSelfAdjoint (φ H) := by
    change (H ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ = H ⊗ₖ (1 : Matrix κ κ ℂ)
    rw [Matrix.conjTranspose_kronecker, hH.eq, Matrix.conjTranspose_one]
  exact (StarAlgHomClass.map_cfc (S := ℝ) φ f H hcont_f hcont_φ hH.isSelfAdjoint hφH).symm

/-- The real trace of a real function of a Hermitian matrix is the sum of its values at
the eigenvalues. -/
theorem trace_realCfc_spectrum {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) (g : ℝ → ℝ) :
    (cfc g M).trace.re = ∑ i, g (hM.eigenvalues i) := by
  rw [hM.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  let U : Matrix ι ι ℂ := ↑hM.eigenvectorUnitary
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hM.eigenvectorUnitary.2
  have hstar : (star hM.eigenvectorUnitary : Matrix ι ι ℂ) = Uᴴ := rfl
  rw [hstar, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, one_mul, Matrix.trace_diagonal,
    Complex.re_sum]
  simp [Function.comp_apply]

/-- The product `M * log M` agrees with the negative scalar entropy functional calculus,
including at zero eigenvalues. -/
theorem mul_cfc_log_eq_neg_cfc_negMulLog {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    M * CFC.log M = -cfc Real.negMulLog M := by
  have hprod : cfc (fun x : ℝ => x * Real.log x) M = M * CFC.log M := by
    rw [cfc_mul (f := fun x : ℝ => x) (g := Real.log) M continuous_id.continuousOn
      (M.finite_real_spectrum.continuousOn _), cfc_id' ℝ M hM.isSelfAdjoint]
    rfl
  have hform : (fun x : ℝ => -(Real.negMulLog x)) = (fun x : ℝ => x * Real.log x) := by
    funext x
    simp [Real.negMulLog_def]
  rw [← cfc_neg, hform, hprod]

end FunctionalCalculusBridges

/-! ## Positive-definite Umegaki relative entropy, joint convexity, and partial-trace monotonicity -/

section PosDefRelativeEntropyAndTwirling

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The real trace-log expression `Re Tr(A (log A - log B))` on complex matrices.
It gives the finite value of `matrixUmegakiRelativeEntropy` for positive semidefinite pairs
whose first support is contained in the reference support, including singular supported
pairs. For unsupported pairs this expression does not represent relative entropy: use the
extended-real definition in `RelativeEntropyDataProcessing.lean`, which returns positive
infinity there. -/
noncomputable def posDefRelativeEntropy (A B : Matrix ι ι ℂ) : ℝ :=
  (A * (CFC.log A - CFC.log B)).trace.re

private theorem trace_re_real_smul {m : Type*} [Fintype m] (a : ℝ) (X : Matrix m m ℂ) :
    (a • X).trace.re = a * X.trace.re := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.trace_smul, smul_eq_mul]
  simp [Complex.mul_re]

private theorem cfc_rpow_sub_one_eq {X : Matrix ι ι ℂ} (hX : X.PosDef) (h : ℝ) :
    cfc (fun x : ℝ => h⁻¹ * (x ^ h - 1)) X = h⁻¹ • (X ^ h - (1 : Matrix ι ι ℂ)) := by
  let h1 := hX.posSemidef.isHermitian
  let U : Matrix ι ι ℂ := (h1.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUU_r : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp h1.eigenvectorUnitary.2
  have hlhs :
      cfc (fun x : ℝ => h⁻¹ * (x ^ h - 1)) X =
        U * Matrix.diagonal (fun i => ((h⁻¹ * (h1.eigenvalues i ^ h - 1) : ℝ) : ℂ)) * Uᴴ := by
    rw [h1.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    rfl
  have hrpow :
      X ^ h = U * Matrix.diagonal (fun i => ((h1.eigenvalues i ^ h : ℝ) : ℂ)) * Uᴴ :=
    cfc_rpow_eq_spectral hX.posSemidef h
  have hid : (1 : Matrix ι ι ℂ) = U * (1 : Matrix ι ι ℂ) * Uᴴ := by rw [mul_one, hUU_r]
  rw [hlhs, hrpow]
  conv_rhs => rw [hid]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Complex.real_smul]
  · simp [Matrix.diagonal, hij]

/-- Right-derivative representation of Umegaki relative entropy:
`h⁻¹ (Re Tr A - Re Tr(A^{1-h} B^h)) → D(A ‖ B)` as `h → 0⁺` for positive-definite `A, B`. -/
theorem tendsto_rpow_diff_posDefRelativeEntropy
    {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    Tendsto (fun h : ℝ => h⁻¹ * (A.trace.re - ((A ^ (1 - h)) * (B ^ h)).trace.re))
      (𝓝[>] (0 : ℝ)) (𝓝 (posDefRelativeEntropy A B)) := by
  have hlogA : Tendsto (fun h : ℝ => h⁻¹ • (A ^ h - (1 : Matrix ι ι ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (CFC.log A)) := by
    simpa only [cfc_rpow_sub_one_eq hA] using
      CFC.tendsto_cfc_rpow_sub_one_log hA.isStrictlyPositive
  have hlogB : Tendsto (fun h : ℝ => h⁻¹ • (B ^ h - (1 : Matrix ι ι ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (CFC.log B)) := by
    simpa only [cfc_rpow_sub_one_eq hB] using
      CFC.tendsto_cfc_rpow_sub_one_log hB.isStrictlyPositive
  have hA1h : Tendsto (fun h : ℝ => A ^ (1 - h)) (𝓝[>] (0 : ℝ)) (𝓝 A) := by
    have hc : Continuous (fun h : ℝ => A ^ (1 - h)) :=
      (continuous_rpow_exp_of_posDef hA).comp (continuous_const.sub continuous_id)
    have h0 : A ^ (1 - (0 : ℝ)) = A := by
      rw [sub_zero, CFC.rpow_one A hA.posSemidef.nonneg]
    have ht : Tendsto (fun h : ℝ => A ^ (1 - h)) (𝓝[>] (0 : ℝ)) (𝓝 (A ^ (1 - (0 : ℝ)))) :=
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    rwa [h0] at ht
  have hMat :
      Tendsto (fun h : ℝ =>
          (A ^ (1 - h)) * (h⁻¹ • (A ^ h - (1 : Matrix ι ι ℂ)) -
            h⁻¹ • (B ^ h - (1 : Matrix ι ι ℂ))))
        (𝓝[>] (0 : ℝ)) (𝓝 (A * (CFC.log A - CFC.log B))) :=
    hA1h.mul (hlogA.sub hlogB)
  have hTrCont : Continuous (fun M : Matrix ι ι ℂ => M.trace.re) := by
    change Continuous (fun M : Matrix ι ι ℂ => (∑ i : ι, M i i).re)
    refine Complex.continuous_re.comp (continuous_finsetSum _ fun i _ => ?_)
    exact (continuous_apply i).comp (continuous_apply i)
  have hTr :
      Tendsto (fun h : ℝ =>
          ((A ^ (1 - h)) * (h⁻¹ • (A ^ h - (1 : Matrix ι ι ℂ)) -
            h⁻¹ • (B ^ h - (1 : Matrix ι ι ℂ)))).trace.re)
        (𝓝[>] (0 : ℝ)) (𝓝 (posDefRelativeEntropy A B)) :=
    (hTrCont.tendsto _).comp hMat
  refine hTr.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h _
  have hA_split : (A ^ (1 - h)) * (A ^ h) = A := by
    rw [← CFC.rpow_add hA.isUnit, sub_add_cancel, CFC.rpow_one A hA.posSemidef.nonneg]
  have hAlg :
      (A ^ (1 - h)) * (h⁻¹ • (A ^ h - (1 : Matrix ι ι ℂ)) -
          h⁻¹ • (B ^ h - (1 : Matrix ι ι ℂ))) =
        h⁻¹ • (A - (A ^ (1 - h)) * (B ^ h)) := by
    rw [← smul_sub, Matrix.mul_smul, sub_sub_sub_cancel_right, Matrix.mul_sub, hA_split]
  rw [hAlg]
  rw [trace_re_real_smul, Matrix.trace_sub, Complex.sub_re]

/-- **Joint Convexity of Umegaki Quantum Relative Entropy on Positive-Definite Operators
(Lieb & Ruskai 1973; Lindblad 1974)**:
For positive-definite `A₁, A₂, B₁, B₂ ∈ M_ι(ℂ)` and `t ∈ [0, 1]`,
`D((1 - t) A₁ + t A₂ ‖ (1 - t) B₁ + t B₂) ≤ (1 - t) D(A₁ ‖ B₁) + t D(A₂ ‖ B₂)`. -/
theorem posDefRelativeEntropy_convex
    {A₁ A₂ B₁ B₂ : Matrix ι ι ℂ}
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef) (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    posDefRelativeEntropy ((1 - t) • A₁ + t • A₂) ((1 - t) • B₁ + t • B₂) ≤
      (1 - t) * posDefRelativeEntropy A₁ B₁ + t * posDefRelativeEntropy A₂ B₂ := by
  let A : Matrix ι ι ℂ := (1 - t) • A₁ + t • A₂
  let B : Matrix ι ι ℂ := (1 - t) • B₁ + t • B₂
  have hA : A.PosDef := posDef_convex_comb hA₁ hA₂ ht0 ht1
  have hB : B.PosDef := posDef_convex_comb hB₁ hB₂ ht0 ht1
  have htL := tendsto_rpow_diff_posDefRelativeEntropy hA hB
  have htR :
      Tendsto (fun h : ℝ =>
          (1 - t) * (h⁻¹ * (A₁.trace.re - ((A₁ ^ (1 - h)) * (B₁ ^ h)).trace.re)) +
            t * (h⁻¹ * (A₂.trace.re - ((A₂ ^ (1 - h)) * (B₂ ^ h)).trace.re)))
        (𝓝[>] (0 : ℝ))
        (𝓝 ((1 - t) * posDefRelativeEntropy A₁ B₁ + t * posDefRelativeEntropy A₂ B₂)) :=
    ((tendsto_rpow_diff_posDefRelativeEntropy hA₁ hB₁).const_mul (1 - t)).add
      ((tendsto_rpow_diff_posDefRelativeEntropy hA₂ hB₂).const_mul t)
  refine le_of_tendsto_of_tendsto htL htR ?_
  have hwin : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), 0 < h ∧ h < 1 :=
    (nhdsGT_basis (0 : ℝ)).mem_of_mem zero_lt_one
  filter_upwards [hwin] with h ⟨hh0, hh1⟩
  have hlieb := lieb_concavity_trace_mul
    hA₁.posSemidef.nonneg hA₂.posSemidef.nonneg hB₁.posSemidef.nonneg hB₂.posSemidef.nonneg
    (p := 1 - h) (t := t) (by linarith) (by linarith) ht0 ht1
  have hexp : 1 - (1 - h) = h := by ring
  rw [hexp] at hlieb
  have htrA : A.trace.re = (1 - t) * A₁.trace.re + t * A₂.trace.re := by
    dsimp [A]
    rw [Matrix.trace_add, Complex.add_re, trace_re_real_smul, trace_re_real_smul]
  have hsub :
      A.trace.re - ((A ^ (1 - h)) * (B ^ h)).trace.re ≤
        (1 - t) * (A₁.trace.re - ((A₁ ^ (1 - h)) * (B₁ ^ h)).trace.re) +
          t * (A₂.trace.re - ((A₂ ^ (1 - h)) * (B₂ ^ h)).trace.re) := by
    dsimp [A, B] at htrA ⊢
    linarith
  have hinv_pos : 0 ≤ h⁻¹ := inv_nonneg.mpr hh0.le
  calc h⁻¹ * (A.trace.re - ((A ^ (1 - h)) * (B ^ h)).trace.re)
      ≤ h⁻¹ * ((1 - t) * (A₁.trace.re - ((A₁ ^ (1 - h)) * (B₁ ^ h)).trace.re) +
          t * (A₂.trace.re - ((A₂ ^ (1 - h)) * (B₂ ^ h)).trace.re)) :=
        mul_le_mul_of_nonneg_left hsub hinv_pos
    _ = (1 - t) * (h⁻¹ * (A₁.trace.re - ((A₁ ^ (1 - h)) * (B₁ ^ h)).trace.re)) +
          t * (h⁻¹ * (A₂.trace.re - ((A₂ ^ (1 - h)) * (B₂ ^ h)).trace.re)) := by ring

/-- Finite uniform-average Jensen inequality for `posDefRelativeEntropy`. -/
theorem posDefRelativeEntropy_uniform_sum_le
    {γ : Type*} [Fintype γ] [Nonempty γ]
    {A B : γ → Matrix ι ι ℂ}
    (hA : ∀ g : γ, (A g).PosDef) (hB : ∀ g : γ, (B g).PosDef) :
    posDefRelativeEntropy
        ((Fintype.card γ : ℝ)⁻¹ • ∑ g : γ, A g)
        ((Fintype.card γ : ℝ)⁻¹ • ∑ g : γ, B g) ≤
      (Fintype.card γ : ℝ)⁻¹ * ∑ g : γ, posDefRelativeEntropy (A g) (B g) := by
  classical
  let S : Set (Matrix ι ι ℂ × Matrix ι ι ℂ) := {p | p.1.PosDef ∧ p.2.PosDef}
  let F : Matrix ι ι ℂ × Matrix ι ι ℂ → ℝ := fun p => posDefRelativeEntropy p.1 p.2
  have hS : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    have hb1 : b ≤ 1 := by linarith
    have ha' : a=1-b := by linarith
    subst a
    exact ⟨posDef_convex_comb hx.1 hy.1 hb hb1, posDef_convex_comb hx.2 hy.2 hb hb1⟩
  have hF : ConvexOn ℝ S F := by
    refine ⟨hS, ?_⟩
    intro x hx y hy a b ha hb hab
    have hb1 : b ≤ 1 := by linarith
    have ha' : a=1-b := by linarith
    subst a
    exact posDefRelativeEntropy_convex hx.1 hy.1 hx.2 hy.2 hb hb1
  let c : ℝ := (Fintype.card γ : ℝ)⁻¹
  have hc : ∑ _ : γ, c = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hj := hF.map_sum_le (t := Finset.univ) (p := fun g => (A g, B g))
    (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)) hc (fun g _ => ⟨hA g,hB g⟩)
  simp only [F, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, ← Finset.smul_sum] at hj
  simpa only [smul_eq_mul] using hj

/-- The real trace-log expression is invariant under a common isometric embedding of
Hermitian matrices. -/
theorem posDefRelativeEntropy_conj_isometry
    (V : Matrix κ ι ℂ) (hVV : Vᴴ * V = 1)
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    posDefRelativeEntropy (V * A * Vᴴ) (V * B * Vᴴ) = posDefRelativeEntropy A B := by
  unfold posDefRelativeEntropy
  rw [cfc_log_conj_isometry V hVV hA, cfc_log_conj_isometry V hVV hB,
    ← Matrix.sub_mul, ← Matrix.mul_sub]
  have hmul :
      (V * A * Vᴴ) * (V * (CFC.log A - CFC.log B) * Vᴴ) =
        V * (A * (CFC.log A - CFC.log B)) * Vᴴ := by
    calc V * A * Vᴴ * (V * (CFC.log A - CFC.log B) * Vᴴ)
        = V * (A * (Vᴴ * V) * (CFC.log A - CFC.log B)) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * (A * (CFC.log A - CFC.log B)) * Vᴴ := by rw [hVV, mul_one]
  rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVV, one_mul]

/-- Unitary invariance of `posDefRelativeEntropy`. -/
theorem posDefRelativeEntropy_conj_unitary
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    posDefRelativeEntropy (U * A * Uᴴ) (U * B * Uᴴ) = posDefRelativeEntropy A B :=
  posDefRelativeEntropy_conj_isometry U ((Matrix.mem_unitaryGroup_iff').mp hU) hA hB

/-- Scaling and tensoring with the maximally mixed identity on a nonempty ancilla `κ` preserves
`posDefRelativeEntropy`. -/
theorem posDefRelativeEntropy_inv_card_kronecker_one [Nonempty κ]
    {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    posDefRelativeEntropy
        (((Fintype.card κ : ℝ)⁻¹ • A) ⊗ₖ (1 : Matrix κ κ ℂ))
        (((Fintype.card κ : ℝ)⁻¹ • B) ⊗ₖ (1 : Matrix κ κ ℂ)) =
      posDefRelativeEntropy A B := by
  let c : ℝ := (Fintype.card κ : ℝ)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hcA : (c • A).IsHermitian := (hA.posSemidef.smul hc_pos.le).isHermitian
  have hcB : (c • B).IsHermitian := (hB.posSemidef.smul hc_pos.le).isHermitian
  unfold posDefRelativeEntropy
  change (((c • A) ⊗ₖ (1 : Matrix κ κ ℂ)) *
      (cfc Real.log ((c • A) ⊗ₖ (1 : Matrix κ κ ℂ)) -
        cfc Real.log ((c • B) ⊗ₖ (1 : Matrix κ κ ℂ)))).trace.re = _
  rw [cfc_kronecker_one_right hcA Real.log, cfc_kronecker_one_right hcB Real.log]
  change (((c • A) ⊗ₖ (1 : Matrix κ κ ℂ)) *
      ((CFC.log (c • A)) ⊗ₖ (1 : Matrix κ κ ℂ) -
        (CFC.log (c • B)) ⊗ₖ (1 : Matrix κ κ ℂ))).trace.re = _
  have hsub_k :
      (CFC.log (c • A)) ⊗ₖ (1 : Matrix κ κ ℂ) - (CFC.log (c • B)) ⊗ₖ (1 : Matrix κ κ ℂ) =
        (CFC.log A - CFC.log B) ⊗ₖ (1 : Matrix κ κ ℂ) := by
    have hdiff : CFC.log (c • A) - CFC.log (c • B) = CFC.log A - CFC.log B := by
      rw [CFC.log_smul' A hc_pos hA.isStrictlyPositive,
        CFC.log_smul' B hc_pos hB.isStrictlyPositive]
      abel
    rw [← hdiff]
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    simp [sub_mul]
  rw [hsub_k, ← Matrix.mul_kronecker_mul, mul_one, Matrix.trace_kronecker]
  have htr1 : (1 : Matrix κ κ ℂ).trace = (Fintype.card κ : ℂ) := by simp
  have hrc : c • A = ((c : ℝ) : ℂ) • A := by ext i j; simp [Complex.real_smul]
  rw [htr1, hrc, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hcancel :
      ((c : ℝ) : ℂ) * (A * (CFC.log A - CFC.log B)).trace * (Fintype.card κ : ℂ) =
        (A * (CFC.log A - CFC.log B)).trace := by
    have hne : (Fintype.card κ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    dsimp [c]
    push_cast
    field_simp [hne]
  rw [hcancel]

/-- **Partial-Trace Monotonicity of Umegaki Relative Entropy on Positive-Definite Matrices
(Lindblad 1975; Uhlmann 1977)**:
For any positive-definite `A, B ∈ M_{ι × κ}(ℂ)`,
`D(Tr_κ A ‖ Tr_κ B) ≤ D(A ‖ B)`. -/
theorem posDefRelativeEntropy_partialTraceRight_le
    {A B : Matrix (ι × κ) (ι × κ) ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    posDefRelativeEntropy (partialTraceRight A) (partialTraceRight B) ≤
      posDefRelativeEntropy A B := by
  by_cases hκ : Nonempty κ
  · have : Nonempty κ := hκ
    obtain ⟨W, hW, hAvg⟩ := exists_complement_twirl (m := ι) (n := κ)
    let G := Equiv.Perm κ × (κ → Bool)
    let U : G → Matrix (ι × κ) (ι × κ) ℂ := fun g => (1 : Matrix ι ι ℂ) ⊗ₖ W g
    have hU_unit (g : G) : U g ∈ Matrix.unitaryGroup (ι × κ) ℂ :=
      TruthMines.Core.LinearAlgebra.kronecker_mem_unitaryGroup
        (Matrix.mem_unitaryGroup_iff.mpr (by simp)) (hW g)
    have htwirl (M : Matrix (ι × κ) (ι × κ) ℂ) :
        (Fintype.card G : ℝ)⁻¹ • ∑ g : G, U g * M * (U g)ᴴ =
          ((Fintype.card κ : ℝ)⁻¹ • partialTraceRight M) ⊗ₖ (1 : Matrix κ κ ℂ) := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ) ((Fintype.card G : ℝ)⁻¹),
        RCLike.real_smul_eq_coe_smul (K := ℂ) ((Fintype.card κ : ℝ)⁻¹)]
      simpa only [RCLike.ofReal_inv, RCLike.ofReal_natCast,
        Matrix.star_eq_conjTranspose, G, U] using (hAvg M).symm
    have hUG_posDef : ∀ (X : Matrix (ι × κ) (ι × κ) ℂ),
        X.PosDef → ∀ g : G, (U g * X * (U g)ᴴ).PosDef := by
      intro X hX g
      have hunit : IsUnit (U g) :=
        Unitary.isUnit_coe (U := ⟨U g, hU_unit g⟩)
      exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hunit).mpr hX
    calc posDefRelativeEntropy (partialTraceRight A) (partialTraceRight B)
        = posDefRelativeEntropy
            (((Fintype.card κ : ℝ)⁻¹ • partialTraceRight A) ⊗ₖ (1 : Matrix κ κ ℂ))
            (((Fintype.card κ : ℝ)⁻¹ • partialTraceRight B) ⊗ₖ (1 : Matrix κ κ ℂ)) :=
          (posDefRelativeEntropy_inv_card_kronecker_one (posDef_partialTraceRight hA) (posDef_partialTraceRight hB)).symm
      _ = posDefRelativeEntropy
            ((Fintype.card G : ℝ)⁻¹ • ∑ g : G, U g * A * (U g)ᴴ)
            ((Fintype.card G : ℝ)⁻¹ • ∑ g : G, U g * B * (U g)ᴴ) := by
          rw [htwirl A, htwirl B]
      _ ≤ (Fintype.card G : ℝ)⁻¹ *
            ∑ g : G, posDefRelativeEntropy (U g * A * (U g)ᴴ) (U g * B * (U g)ᴴ) :=
          posDefRelativeEntropy_uniform_sum_le (hUG_posDef A hA) (hUG_posDef B hB)
      _ = posDefRelativeEntropy A B := by
          have heach : ∀ g : G,
              posDefRelativeEntropy (U g * A * (U g)ᴴ) (U g * B * (U g)ᴴ) =
                posDefRelativeEntropy A B :=
            fun g => posDefRelativeEntropy_conj_unitary (hU_unit g) hA.isHermitian hB.isHermitian
          simp_rw [heach, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hG_ne : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          field_simp [hG_ne]
  · have : IsEmpty κ := not_nonempty_iff.mp hκ
    have : IsEmpty (ι × κ) := ⟨fun p => IsEmpty.false p.2⟩
    have hpt0 : ∀ X : Matrix (ι × κ) (ι × κ) ℂ, partialTraceRight X = 0 := by
      intro X; ext i₁ i₂; simp [partialTraceRight]
    rw [hpt0 A, hpt0 B]
    have h0 : posDefRelativeEntropy (0 : Matrix ι ι ℂ) 0 = 0 := by
      simp [posDefRelativeEntropy]
    have hAB0 : posDefRelativeEntropy A B = 0 := by
      simp [posDefRelativeEntropy, Matrix.trace]
    rw [h0, hAB0]

/-- Reindexing invariance of `posDefRelativeEntropy` under any bijection `e : κ ≃ ι`. -/
theorem posDefRelativeEntropy_submatrix_equiv (e : κ ≃ ι)
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    posDefRelativeEntropy (A.submatrix e e) (B.submatrix e e) =
      posDefRelativeEntropy A B := by
  let V : Matrix κ ι ℂ := e.toPEquiv.toMatrix
  have hVstar : Vᴴ = (e.symm.toPEquiv.toMatrix : Matrix ι κ ℂ) := by
    ext i j
    simp [V, Matrix.conjTranspose_apply, PEquiv.toMatrix_apply, Equiv.eq_symm_apply, eq_comm]
  have hV_iso : Vᴴ * V = 1 := by
    rw [hVstar, PEquiv.toMatrix_toPEquiv_mul]
    ext i j
    simp [V, Matrix.submatrix_apply, PEquiv.toMatrix_apply, Matrix.one_apply]
  have hsub (X : Matrix ι ι ℂ) : X.submatrix e e = V * X * Vᴴ := by
    rw [hVstar]
    unfold V
    rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    rfl
  rw [hsub A, hsub B]
  exact posDefRelativeEntropy_conj_isometry V hV_iso hA hB

/-- Left partial-trace monotonicity of `posDefRelativeEntropy`:
`D(Tr_ι A ‖ Tr_ι B) ≤ D(A ‖ B)` for positive-definite `A, B ∈ M_{ι × κ}(ℂ)`. -/
theorem posDefRelativeEntropy_partialTraceLeft_le
    {A B : Matrix (ι × κ) (ι × κ) ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    posDefRelativeEntropy (partialTraceLeft A) (partialTraceLeft B) ≤
      posDefRelativeEntropy A B := by
  let e : κ × ι ≃ ι × κ := Equiv.prodComm κ ι
  have hpt : ∀ M : Matrix (ι × κ) (ι × κ) ℂ,
      partialTraceRight (M.submatrix e e) = partialTraceLeft M := by
    intro M; ext k₁ k₂; rfl
  rw [← hpt A, ← hpt B, ← posDefRelativeEntropy_submatrix_equiv e hA.isHermitian hB.isHermitian]
  exact posDefRelativeEntropy_partialTraceRight_le (hA.submatrix e.injective)
    (hB.submatrix e.injective)

/-- **Equal-trace case of Klein's inequality**: if `A, B ∈ M_ι(ℂ)` are positive definite
with `Tr(A) = Tr(B)`, then `0 ≤ D(A ‖ B)`. -/
theorem posDefRelativeEntropy_nonneg_of_trace_eq
    {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) (htr : A.trace = B.trace) :
    0 ≤ posDefRelativeEntropy A B := by
  let e : Unit × ι ≃ ι := Equiv.punitProd ι
  have hle := posDefRelativeEntropy_partialTraceRight_le
    (hA.submatrix e.injective) (hB.submatrix e.injective)
  rw [posDefRelativeEntropy_submatrix_equiv e hA.isHermitian hB.isHermitian] at hle
  have hpt_eq : partialTraceRight (A.submatrix e e) = partialTraceRight (B.submatrix e e) := by
    ext u₁ u₂
    cases u₁; cases u₂
    change (∑ i : ι, A i i) = ∑ i : ι, B i i
    exact htr
  rw [hpt_eq] at hle
  have hzero : ∀ X : Matrix Unit Unit ℂ, posDefRelativeEntropy X X = 0 := by
    intro X; simp [posDefRelativeEntropy]
  rwa [hzero] at hle

end PosDefRelativeEntropyAndTwirling

end TruthMines.Core.InformationTheory.Quantum
