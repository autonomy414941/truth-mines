-- SPDX-License-Identifier: MIT
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalQuotient
public import TruthMines.Results.GL4BeyondEndoscopy.Statement

/-!
# Non-Vacuity of Admissible Archimedean Test Functions and Representation Traces on $\mathrm{GL}_4(\mathbb{R})$

Constructs an explicit smooth `O(4)`-conjugation-invariant, `Z_+`-invariant, compactly-supported-mod-`Z_+`
test function `witnessArchTest4 : RealGL4 → ℂ` via `f_∞(g) = χ(‖((det g)^2)^{-1/8} g - I_4‖_F^2)`
(`χ : ContDiffBump 0` with `rIn = 1/16`, `rOut = 1/4`) and proves Clause (1) of
`Claim.gl4_beyond_endoscopy_isolation`:
* `IsAdmissibleArchTest4 witnessArchTest4`,
* `archTrivialTrace4 witnessArchTest4 ≠ 0`, and
* `archPrincipalSeriesTrace4 witnessArchTest4 ≠ 0`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.GL4BeyondEndoscopy

open Filter Matrix MeasureTheory MeasureTheory.Measure Set Topology
open scoped BigOperators Classical ENNReal Matrix Matrix.Norms.Operator Topology
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.MeasureTheory
open TruthMines.Core.MeasureTheory.CompactOpenWeil
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Global
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker

noncomputable section

/-- Smooth 1D bump function `χ ∈ C_c^∞(ℝ)` with `χ(x) = 1` on `|x| ≤ 1/16` and `χ(x) = 0` on `|x| ≥ 1/4`. -/
def witnessBump4 : ContDiffBump (0 : ℝ) :=
  ⟨(1 : ℝ) / 16, (1 : ℝ) / 4, by norm_num, by norm_num⟩

/-- Frobenius distance squared `‖M - I_4‖_F^2 = ∑_{i, j} (M_{i, j} - δ_{i, j})^2` on `Mat_4(ℝ)`. -/
def frobDistSq4 (M : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, (M i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j) ^ 2

/-- Scale-invariant matrix projection `S(A) = ((det A)^2)^{-1/8} A` (`det(S(A)) = ±1` for `det A ≠ 0`). -/
def normedMat4 (A : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ((A.det ^ 2 : ℝ) ^ (-(1 : ℝ) / 8)) • A

/-- Real-valued ambient extension `F_ℝ(A) = χ(‖S(A) - I_4‖_F^2)` on `Mat_4(ℝ)`. -/
def witnessRealExt4 (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  witnessBump4 (frobDistSq4 (normedMat4 A))

/-- Complex-valued ambient extension `F(A) = (F_ℝ(A) : ℂ)` on `Mat_4(ℝ)`. -/
def witnessExt4 (A : Matrix (Fin 4) (Fin 4) ℝ) : ℂ :=
  (witnessRealExt4 A : ℂ)

/-- Explicit admissible archimedean test function `f_∞ : GL_4(ℝ) → ℂ`. -/
def witnessArchTest4 (g : RealGL4) : ℂ :=
  witnessExt4 g.val

lemma frobDistSq4_nonneg (M : Matrix (Fin 4) (Fin 4) ℝ) : 0 ≤ frobDistSq4 M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma entry_sq_le_frobDistSq4 (M : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    (M i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j) ^ 2 ≤ frobDistSq4 M := by
  unfold frobDistSq4
  have h1 : (M i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j) ^ 2 ≤
      ∑ j' : Fin 4, (M i j' - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j') ^ 2 :=
    Finset.single_le_sum
      (f := fun j' : Fin 4 => (M i j' - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j') ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  exact h1.trans (Finset.single_le_sum
    (f := fun i' : Fin 4 => ∑ j' : Fin 4, (M i' j' - (1 : Matrix (Fin 4) (Fin 4) ℝ) i' j') ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

lemma frobDistSq4_eq_trace (M : Matrix (Fin 4) (Fin 4) ℝ) :
    frobDistSq4 M = ((M - 1)ᵀ * (M - 1)).trace := by
  unfold frobDistSq4 Matrix.trace
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma frobDistSq4_orth_conj (k : orthInGL 4) (M : Matrix (Fin 4) (Fin 4) ℝ) :
    frobDistSq4 (k.val⁻¹.val * M * k.val.val) = frobDistSq4 M := by
  have hk_mem : k.val.val ∈ Matrix.orthogonalGroup (Fin 4) ℝ :=
    (orthInGL_iff 4 k.val).mp k.2
  have hk_t_mul : k.val.valᵀ * k.val.val = 1 := hk_mem.1
  have hk_mul_t : k.val.val * k.val.valᵀ = 1 := hk_mem.2
  have hk_inv_mul : k.val⁻¹.val * k.val.val = 1 :=
    show (k.val⁻¹ * k.val).val = 1 by simp
  have hkinv : k.val⁻¹.val = k.val.valᵀ := by
    calc k.val⁻¹.val = k.val⁻¹.val * (k.val.val * k.val.valᵀ) := by rw [hk_mul_t, Matrix.mul_one]
      _ = (k.val⁻¹.val * k.val.val) * k.val.valᵀ := by rw [Matrix.mul_assoc]
      _ = k.val.valᵀ := by rw [hk_inv_mul, Matrix.one_mul]
  have hsub : k.val⁻¹.val * M * k.val.val - 1 = k.val.valᵀ * (M - 1) * k.val.val := by
    calc k.val⁻¹.val * M * k.val.val - 1
        = k.val.valᵀ * M * k.val.val - k.val.valᵀ * k.val.val := by rw [hkinv, hk_t_mul]
      _ = k.val.valᵀ * (M - 1) * k.val.val := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  rw [frobDistSq4_eq_trace, frobDistSq4_eq_trace, hsub]
  have htr : (k.val.valᵀ * (M - 1) * k.val.val)ᵀ * (k.val.valᵀ * (M - 1) * k.val.val) =
      k.val.valᵀ * (((M - 1)ᵀ * (M - 1)) * k.val.val) := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    congr 2
    rw [← Matrix.mul_assoc k.val.val k.val.valᵀ, hk_mul_t, Matrix.one_mul]
  rw [htr, Matrix.trace_mul_comm]
  have hcancel : ((M - 1)ᵀ * (M - 1) * k.val.val) * k.val.valᵀ = (M - 1)ᵀ * (M - 1) := by
    rw [Matrix.mul_assoc ((M - 1)ᵀ * (M - 1)) k.val.val k.val.valᵀ, hk_mul_t, Matrix.mul_one]
  rw [hcancel]

lemma normedMat4_one : normedMat4 (1 : Matrix (Fin 4) (Fin 4) ℝ) = 1 := by
  simp [normedMat4]

lemma witnessRealExt4_one : witnessRealExt4 (1 : Matrix (Fin 4) (Fin 4) ℝ) = 1 := by
  unfold witnessRealExt4
  rw [normedMat4_one]
  have hf0 : frobDistSq4 1 = 0 := by simp [frobDistSq4]
  rw [hf0]
  exact witnessBump4.one_of_mem_closedBall (by simp [witnessBump4])

lemma witnessRealExt4_nonneg (A : Matrix (Fin 4) (Fin 4) ℝ) : 0 ≤ witnessRealExt4 A :=
  witnessBump4.nonneg

lemma witnessRealExt4_eq_zero_of_ge {A : Matrix (Fin 4) (Fin 4) ℝ}
    (h : (1 : ℝ) / 4 ≤ frobDistSq4 (normedMat4 A)) : witnessRealExt4 A = 0 := by
  unfold witnessRealExt4
  exact witnessBump4.zero_of_le_dist (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (frobDistSq4_nonneg _)]
    exact h)

lemma normedMat4_pos_smul {ρ : ℝ} (hρ : 0 < ρ) (A : Matrix (Fin 4) (Fin 4) ℝ) :
    normedMat4 (ρ • A) = normedMat4 A := by
  unfold normedMat4
  rw [Matrix.det_smul, Fintype.card_fin]
  have hsq : (ρ ^ 4 * A.det) ^ 2 = ρ ^ 8 * A.det ^ 2 := by ring
  rw [hsq, Real.mul_rpow (pow_nonneg hρ.le 8) (sq_nonneg A.det)]
  have hρ8 : (ρ ^ (8 : ℕ) : ℝ) ^ (-(1 : ℝ) / 8) = ρ⁻¹ := by
    rw [← Real.rpow_natCast ρ 8, ← Real.rpow_mul hρ.le]
    norm_num
    exact Real.rpow_neg_one ρ
  rw [hρ8, mul_comm ρ⁻¹, mul_smul, inv_smul_smul₀ hρ.ne']

lemma witnessArchTest4_center_inv (z : posCenterSubgroup4) (g : RealGL4) :
    witnessArchTest4 (z.val * g) = witnessArchTest4 g := by
  rcases z.2 with ⟨u, hu, hzu⟩
  rw [← hzu]
  have hu' : (0 : ℝ) < (u : ℝ) := hu
  have hmul : ((scalarGL4Hom u) * g).val = (u : ℝ) • g.val := by
    change Matrix.scalar (Fin 4) (u : ℝ) * g.val = (u : ℝ) • g.val
    ext i j; simp [Matrix.scalar_apply]
  unfold witnessArchTest4 witnessExt4 witnessRealExt4
  rw [hmul, normedMat4_pos_smul hu']

lemma contDiff_matrix_entry4 (i j : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun A : Matrix (Fin 4) (Fin 4) ℝ => A i j) := by
  let L₁ : Matrix (Fin 4) (Fin 4) ℝ →L[ℝ] (Fin 4 → ℝ) :=
    ContinuousLinearMap.proj (R := ℝ) i
  let L₂ : (Fin 4 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) j
  exact (L₂.comp L₁).contDiff

lemma contDiff_matrix_det4 :
    ContDiff ℝ (⊤ : ℕ∞) (fun A : Matrix (Fin 4) (Fin 4) ℝ => A.det) := by
  have heq : (fun A : Matrix (Fin 4) (Fin 4) ℝ => A.det) =
      fun A => ∑ σ : Equiv.Perm (Fin 4),
        (Equiv.Perm.sign σ : ℝ) * (A (σ 0) 0 * A (σ 1) 1 * A (σ 2) 2 * A (σ 3) 3) := by
    funext A
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Fin.prod_univ_four]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, mul_assoc]
  rw [heq]
  refine ContDiff.sum fun σ _ => contDiff_const.mul ?_
  exact (((contDiff_matrix_entry4 (σ 0) 0).mul (contDiff_matrix_entry4 (σ 1) 1)).mul
    (contDiff_matrix_entry4 (σ 2) 2)).mul (contDiff_matrix_entry4 (σ 3) 3)

lemma contDiffOn_witnessExt4 :
    ContDiffOn ℝ (⊤ : ℕ∞) witnessExt4 {A : Matrix (Fin 4) (Fin 4) ℝ | A.det ≠ 0} := by
  intro A hA
  have hdet_ne : A.det ^ 2 ≠ 0 := pow_ne_zero 2 hA
  have hdet_sq : ContDiffAt ℝ (⊤ : ℕ∞) (fun M : Matrix (Fin 4) (Fin 4) ℝ => M.det ^ 2) A :=
    (contDiff_matrix_det4.pow 2).contDiffAt
  have hrpow : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun M : Matrix (Fin 4) (Fin 4) ℝ => (M.det ^ 2 : ℝ) ^ (-(1 : ℝ) / 8)) A :=
    hdet_sq.rpow_const_of_ne hdet_ne
  have hnormed : ContDiffAt ℝ (⊤ : ℕ∞) normedMat4 A :=
    hrpow.smul contDiffAt_id
  have hfrob : ContDiff ℝ (⊤ : ℕ∞) frobDistSq4 := by
    unfold frobDistSq4
    refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
    exact ((contDiff_matrix_entry4 i j).sub contDiff_const).pow 2
  have hreal : ContDiffAt ℝ (⊤ : ℕ∞) witnessRealExt4 A :=
    witnessBump4.contDiff.contDiffAt.comp A (hfrob.contDiffAt.comp A hnormed)
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp A hreal).contDiffWithinAt

lemma posCenterSubgroup4_normal : posCenterSubgroup4.Normal := by
  constructor
  intro z hz g
  rcases hz with ⟨u, hu, rfl⟩
  refine ⟨u, hu, ?_⟩
  apply Units.ext
  change (scalarGL4Hom u).val = g.val * (scalarGL4Hom u).val * g⁻¹.val
  have hcomm : g.val * (scalarGL4Hom u).val = (scalarGL4Hom u).val * g.val := by
    change g.val * Matrix.scalar (Fin 4) (u : ℝ) = Matrix.scalar (Fin 4) (u : ℝ) * g.val
    ext i j; simp [Matrix.scalar_apply, mul_comm]
  have hginv : g.val * g⁻¹.val = 1 := show (g * g⁻¹).val = 1 by simp
  rw [hcomm, Matrix.mul_assoc, hginv, Matrix.mul_one]

lemma posCenterSubgroup4_isClosed : IsClosed (posCenterSubgroup4 : Set RealGL4) := by
  have hcont (i j : Fin 4) : Continuous (fun g : RealGL4 => g.val i j) := by
    fun_prop
  have hEq : (posCenterSubgroup4 : Set RealGL4) =
      {g : RealGL4 | 0 ≤ g.val 0 0} ∩
        ⋂ i : Fin 4, ⋂ j : Fin 4,
          {g : RealGL4 | g.val i j = if i = j then g.val 0 0 else 0} := by
    ext g
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu' : (0 : ℝ) < (u : ℝ) := hu
      have h00 : (scalarGL4Hom u).val 0 0 = (u : ℝ) := by simp [scalarGL4Hom]
      refine ⟨h00 ▸ le_of_lt hu', fun i j => ?_⟩
      rw [h00]
      by_cases h : i = j <;> simp [scalarGL4Hom, h]
    · rintro ⟨h0, hall⟩
      have hval : g.val = Matrix.scalar (Fin 4) (g.val 0 0) := by
        ext i j; rw [hall i j]; by_cases h : i = j <;> simp [h]
      have hne : g.val 0 0 ≠ 0 := fun hz => g.det_ne_zero (by rw [hval, hz]; simp)
      have hpos : (0 : ℝ) < g.val 0 0 := lt_of_le_of_ne h0 hne.symm
      exact ⟨Units.mk0 (g.val 0 0) hne, hpos, Units.ext (by simpa [scalarGL4Hom] using hval.symm)⟩
  rw [hEq]
  refine (isClosed_le continuous_const (hcont 0 0)).inter
    (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (hcont i j) ?_)
  by_cases h : i = j
  · simp only [ite_eq_left h]; exact hcont 0 0
  · simp only [ite_eq_right h]; exact continuous_const

/-- Normalization element `z(g) = ((det g)^2)^{1/8} I_4 ∈ Z_+` so `(z(g)⁻¹ * g).val = normedMat4 g.val`. -/
def detCenterFactor4 (g : RealGL4) : posCenterSubgroup4 :=
  let ρ : ℝ := (g.val.det ^ 2 : ℝ) ^ ((1 : ℝ) / 8)
  have hρ : 0 < ρ := Real.rpow_pos_of_pos (sq_pos_of_ne_zero g.det_ne_zero) _
  ⟨scalarGL4Hom (Units.mk0 ρ hρ.ne'), ⟨Units.mk0 ρ hρ.ne', hρ, rfl⟩⟩

lemma detCenterFactor4_inv_mul_val (g : RealGL4) :
    ((detCenterFactor4 g).val⁻¹ * g).val = normedMat4 g.val := by
  let ρ : ℝ := (g.val.det ^ 2 : ℝ) ^ ((1 : ℝ) / 8)
  have hρ : 0 < ρ := Real.rpow_pos_of_pos (sq_pos_of_ne_zero g.det_ne_zero) _
  have hinv : ρ⁻¹ = (g.val.det ^ 2 : ℝ) ^ (-(1 : ℝ) / 8) := by
    dsimp [ρ]
    rw [← Real.rpow_neg (sq_nonneg g.val.det)]
    ring_nf
  change Matrix.scalar (Fin 4) ρ⁻¹ * g.val = normedMat4 g.val
  unfold normedMat4
  rw [← hinv]
  ext i j; simp [Matrix.scalar_apply]

lemma normedMat4_det_sq (g : RealGL4) : (normedMat4 g.val).det ^ 2 = 1 := by
  unfold normedMat4
  rw [Matrix.det_smul, Fintype.card_fin]
  have hpos : 0 < g.val.det ^ 2 := sq_pos_of_ne_zero g.det_ne_zero
  calc (((g.val.det ^ 2 : ℝ) ^ (-(1 : ℝ) / 8)) ^ 4 * g.val.det) ^ 2
      = ((g.val.det ^ 2 : ℝ) ^ (-(1 : ℝ) / 8)) ^ (8 : ℕ) * g.val.det ^ 2 := by ring
    _ = ((g.val.det ^ 2 : ℝ) ^ (-1 : ℝ)) * g.val.det ^ 2 := by
          rw [← Real.rpow_natCast ((g.val.det ^ 2 : ℝ) ^ (-(1 : ℝ) / 8)) 8,
              ← Real.rpow_mul hpos.le]
          norm_num
    _ = (g.val.det ^ 2)⁻¹ * g.val.det ^ 2 := by rw [Real.rpow_neg_one]
    _ = 1 := inv_mul_cancel₀ hpos.ne'

lemma witnessArchTest4_compact_mod_center :
    HasCompactSupport (InverseCoset.descend posCenterSubgroup4 witnessArchTest4
      witnessArchTest4_center_inv) := by
  let _ : IsClosed (posCenterSubgroup4 : Set RealGL4) := posCenterSubgroup4_isClosed
  let B_mat : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
    Set.pi Set.univ fun _ : Fin 4 => Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-2 : ℝ) 2
  have hB_comp : IsCompact B_mat :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  let S_mat : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
    {M | M.det ^ 2 = 1 ∧ frobDistSq4 M ≤ 1}
  have hS_closed : IsClosed S_mat := by
    have hdet_c : Continuous (fun M : Matrix (Fin 4) (Fin 4) ℝ => M.det ^ 2) :=
      (contDiff_matrix_det4.pow 2).continuous
    have hfrob_c : Continuous frobDistSq4 := by
      unfold frobDistSq4
      fun_prop
    exact (isClosed_eq hdet_c continuous_const).inter (isClosed_le hfrob_c continuous_const)
  have hS_sub : S_mat ⊆ B_mat := by
    intro M hM i _ j _
    have hsq : (M i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j) ^ 2 ≤ 1 :=
      (entry_sq_le_frobDistSq4 M i j).trans hM.2
    have habs : |M i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j| ≤ 1 := by
      simpa using Real.sqrt_le_sqrt hsq
    have h1 : |(1 : Matrix (Fin 4) (Fin 4) ℝ) i j| ≤ 1 := by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    have hMij : |M i j| ≤ 2 := by
      calc |M i j| = |(M i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j) +
              (1 : Matrix (Fin 4) (Fin 4) ℝ) i j| := by ring_nf
        _ ≤ |M i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j| +
              |(1 : Matrix (Fin 4) (Fin 4) ℝ) i j| := abs_add_le _ _
        _ ≤ 1 + 1 := add_le_add habs h1
        _ = 2 := by norm_num
    exact abs_le.mp hMij
  have hS_comp : IsCompact S_mat := hB_comp.of_isClosed_subset hS_closed hS_sub
  let emb := realGL_chart 4
  let K_gl : Set RealGL4 := (fun g : RealGL4 => g.val) ⁻¹' S_mat
  have hK_img : (fun g : RealGL4 => g.val) '' K_gl = S_mat := by
    apply Set.image_preimage_eq_iff.mpr
    intro M hM
    have hne : M.det ≠ 0 := fun hz => by
      have h1 := hM.1; rw [hz] at h1; norm_num at h1
    exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M hne, rfl⟩
  have hK_comp : IsCompact K_gl := by
    rw [emb.isEmbedding.isInducing.isCompact_iff, hK_img]
    exact hS_comp
  let C_quot : Set (RealGL4 ⧸ posCenterSubgroup4) :=
    inverseCoset posCenterSubgroup4 '' K_gl
  have hC_comp : IsCompact C_quot := hK_comp.image (continuous_inverseCoset posCenterSubgroup4)
  refine HasCompactSupport.of_support_subset_isCompact hC_comp ?_
  intro q hq
  obtain ⟨g, rfl⟩ := inverseCoset_surj posCenterSubgroup4 q
  rw [Function.mem_support, descend_inverseCoset] at hq
  have hfrob_lt : frobDistSq4 (normedMat4 g.val) < (1 : ℝ) / 4 := by
    by_contra hge
    push Not at hge
    apply hq
    unfold witnessArchTest4 witnessExt4
    rw [witnessRealExt4_eq_zero_of_ge hge, Complex.ofReal_zero]
  let g₁ : RealGL4 := (detCenterFactor4 g).val⁻¹ * g
  have hg₁_val : g₁.val = normedMat4 g.val := detCenterFactor4_inv_mul_val g
  have hg₁_mem : g₁ ∈ K_gl := by
    change g₁.val ∈ S_mat
    rw [hg₁_val]
    exact ⟨normedMat4_det_sq g, hfrob_lt.le.trans (by norm_num)⟩
  refine ⟨g₁, hg₁_mem, ?_⟩
  exact inverseCoset_subgroup_mul posCenterSubgroup4 ((detCenterFactor4 g)⁻¹) g

theorem witnessArchTest4_isAdmissible : IsAdmissibleArchTest4 witnessArchTest4 where
  center_inv := witnessArchTest4_center_inv
  smooth_ext := ⟨witnessExt4, contDiffOn_witnessExt4, fun _ => rfl⟩
  compact_mod_center := witnessArchTest4_compact_mod_center

lemma witnessReal_continuous : Continuous (fun g : RealGL4 => witnessRealExt4 g.val) := by
  have hcont_on : ContinuousOn witnessExt4 {A : Matrix (Fin 4) (Fin 4) ℝ | A.det ≠ 0} :=
    contDiffOn_witnessExt4.continuousOn
  have hsub : Continuous (fun g : RealGL4 => witnessExt4 g.val) :=
    hcont_on.comp_continuous (realGL_chart 4).continuous (fun g => g.det_ne_zero)
  exact Complex.continuous_re.comp hsub

lemma archTrivialTrace4_witness_ne_zero : archTrivialTrace4 witnessArchTest4 ≠ 0 := by
  let _ : LocallyCompactSpace (Matrix (Fin 4) (Fin 4) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin 4 → Fin 4 → ℝ))
  let _ : LocallyCompactSpace RealGL4 := (realGL_chart 4).locallyCompactSpace
  let _ : SecondCountableTopology RealGL4 := generalLinearGroup_secondCountable 4
  have hClosed : IsClosed (posCenterSubgroup4 : Set RealGL4) := posCenterSubgroup4_isClosed
  let _ : IsClosed (posCenterSubgroup4 : Set RealGL4) := hClosed
  let _ : PolishSpace RealGL4 := polish_of_lcsc_group RealGL4
  let _ : BorelSpace (RealGL4 ⧸ posCenterSubgroup4) := CosetSpace.borelSpace
  have hRealInv : ∀ (z : posCenterSubgroup4) (g : RealGL4),
      witnessRealExt4 (z.val * g).val = witnessRealExt4 g.val := by
    intro z g
    have h := congrArg Complex.re (witnessArchTest4_center_inv z g)
    simpa [witnessArchTest4, witnessExt4] using h
  let fQ : RealGL4 ⧸ posCenterSubgroup4 → ℝ :=
    InverseCoset.descend posCenterSubgroup4 (fun g => witnessRealExt4 g.val) hRealInv
  have hfQ_cont : Continuous fQ :=
    Continuous.quotient_lift (witnessReal_continuous.comp continuous_inv) _
  have hfQ_supp : HasCompactSupport fQ := by
    have heq : Function.support fQ =
        Function.support (InverseCoset.descend posCenterSubgroup4 witnessArchTest4
          witnessArchTest4_center_inv) := by
      ext q
      obtain ⟨g, rfl⟩ := inverseCoset_surj posCenterSubgroup4 q
      simp [fQ, witnessArchTest4, witnessExt4]
    rw [HasCompactSupport, tsupport, heq]
    exact witnessArchTest4_compact_mod_center
  -- Establish `IsFiniteMeasureOnCompacts archCenterQuotientMeasure4` and open positivity around `1`
  let _ : LocallyCompactSpace posCenterSubgroup4 :=
    hClosed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let _ : BorelSpace posCenterSubgroup4 := Subtype.borelSpace _
  let μ0 : Measure posCenterSubgroup4 := Measure.haar
  let Bz : Set posCenterSubgroup4 := {z | z.val.val.det ∈ Set.Icc (1 : ℝ) (Real.exp 1)}
  let cz : ℝ := Place.positiveOrOne (1 * (μ0.real Bz)⁻¹)
  let η : Measure posCenterSubgroup4 := ENNReal.ofReal cz • μ0
  have hcz0 : ENNReal.ofReal cz ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Place.positiveOrOne_pos _)).ne'
  let _ : IsHaarMeasure η := Measure.IsHaarMeasure.smul μ0 hcz0 ENNReal.ofReal_ne_top
  have hComm : ∀ x y : posCenterSubgroup4, x * y = y * x := by
    rintro ⟨_, a, _, rfl⟩ ⟨_, b, _, rfl⟩
    apply Subtype.ext; simp only [Subgroup.coe_mul, ← map_mul, mul_comm]
  let _ : IsMulRightInvariant η := ⟨fun g => by
    have hL : Measure.map (g * ·) η = η := map_mul_left_eq_self η g
    have hEq : (· * g : posCenterSubgroup4 → posCenterSubgroup4) = (g * ·) :=
      funext fun x => hComm x g
    rwa [hEq]⟩
  have hμ_haar : IsHaarMeasure (realGLWeighted 4) := by
    obtain ⟨c, hcFin, hcEq⟩ := exists_realGLHaar_eq_smul_matrixDensity 4
    let _ : IsHaarMeasure (realGLHaar 4) := realGLHaar_isHaar 4
    have hc0 : c ≠ 0 := fun h0 => by
      have hu : (realGLHaar 4) Set.univ = 0 := by rw [hcEq, h0, zero_smul]; simp
      exact (measure_pos_of_nonempty_interior (realGLHaar 4)
        (by simp : (interior (Set.univ : Set RealGL4)).Nonempty)).ne' hu
    have hinv : realGLWeighted 4 = c⁻¹ • realGLHaar 4 := by
      rw [hcEq, smul_smul, ENNReal.inv_mul_cancel hc0 hcFin, one_smul]
    rw [hinv]
    exact Measure.IsHaarMeasure.smul (realGLHaar 4)
      (ENNReal.inv_ne_zero.mpr hcFin) (ENNReal.inv_ne_top.mpr hc0)
  let _ : IsHaarMeasure (realGLWeighted 4) := hμ_haar
  have hQuotEq : archCenterQuotientMeasure4 =
      Weil.quotientMeasureLCSC posCenterSubgroup4 (realGLWeighted 4) η hClosed := rfl
  let _ : IsFiniteMeasureOnCompacts archCenterQuotientMeasure4 := by
    rw [hQuotEq]
    exact Weil.quotientMeasureLCSC_finiteOnCompacts posCenterSubgroup4 (realGLWeighted 4) η hClosed
  have hfQ_int : Integrable fQ archCenterQuotientMeasure4 :=
    hfQ_cont.integrable_of_hasCompactSupport hfQ_supp
  -- Open neighborhood `U₀ = {q | 1/2 < fQ q}` has finite, strictly positive measure
  let U₀ : Set (RealGL4 ⧸ posCenterSubgroup4) := {q | (1 : ℝ) / 2 < fQ q}
  have hU₀_open : IsOpen U₀ := isOpen_lt continuous_const hfQ_cont
  have h1_U₀ : inverseCoset posCenterSubgroup4 1 ∈ U₀ := by
    change (1 : ℝ) / 2 < fQ (inverseCoset posCenterSubgroup4 1)
    dsimp only [fQ]
    rw [descend_inverseCoset]
    change (1 : ℝ) / 2 < witnessRealExt4 (1 : Matrix (Fin 4) (Fin 4) ℝ)
    rw [witnessRealExt4_one]; norm_num
  have hU₀_sub : U₀ ⊆ tsupport fQ := fun q hq =>
    subset_tsupport fQ (ne_of_gt (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hq))
  have hU₀_fin : archCenterQuotientMeasure4 U₀ < ⊤ :=
    (measure_mono hU₀_sub).trans_lt hfQ_supp.measure_lt_top
  have hU₀_pos : 0 < archCenterQuotientMeasure4 U₀ := by
    let V₀ : Set RealGL4 := (inverseCoset posCenterSubgroup4) ⁻¹' U₀
    have hV₀_open : IsOpen V₀ := hU₀_open.preimage (continuous_inverseCoset posCenterSubgroup4)
    have h1_V₀ : (1 : RealGL4) ∈ V₀ := h1_U₀
    obtain ⟨K₀, hK₀_comp, hK₀_int, hK₀_sub⟩ :=
      exists_compact_subset hV₀_open h1_V₀
    have hK₀_pos : 0 < (realGLWeighted 4) K₀ :=
      measure_pos_of_nonempty_interior (realGLWeighted 4) ⟨1, hK₀_int⟩
    let t0 : RealGL4 → ℝ≥0∞ := K₀.indicator 1
    have ht0_m : Measurable t0 := measurable_const.indicator hK₀_comp.measurableSet
    have hweil := Weil.lintegral_quotientMeasureLCSC posCenterSubgroup4
      (realGLWeighted 4) η hClosed ht0_m
    rw [← hQuotEq, lintegral_indicator_one hK₀_comp.measurableSet] at hweil
    by_contra hzero
    have hU₀_eq0 : archCenterQuotientMeasure4 U₀ = 0 :=
      le_antisymm (not_lt.mp hzero) bot_le
    have hae0 : ∀ᵐ q ∂archCenterQuotientMeasure4,
        leftAverage posCenterSubgroup4 η t0 q = 0 := by
      rw [ae_iff]
      refine le_antisymm ((measure_mono ?_).trans_eq hU₀_eq0) bot_le
      intro q hq
      dsimp at hq
      by_contra hnotU
      apply hq
      change (∫⁻ u : posCenterSubgroup4, t0 (u.val * q.out⁻¹) ∂η) = 0
      have hfun0 : ∀ u : posCenterSubgroup4, t0 (u.val * q.out⁻¹) = 0 := by
        intro u
        apply Set.indicator_of_notMem
        intro hmem
        have hV := hK₀_sub hmem
        change inverseCoset posCenterSubgroup4 (u.val * q.out⁻¹) ∈ U₀ at hV
        rw [inverseCoset_subgroup_mul, inverseCoset_out_inv] at hV
        exact hnotU hV
      simp only [hfun0, lintegral_zero]
    rw [lintegral_congr_ae hae0, lintegral_zero] at hweil
    exact hK₀_pos.ne hweil
  have hInt_pos : 0 < ∫ q, fQ q ∂archCenterQuotientMeasure4 := by
    have h_on : IntegrableOn fQ U₀ archCenterQuotientMeasure4 := hfQ_int.integrableOn
    have h_const_int : IntegrableOn (fun _ : RealGL4 ⧸ posCenterSubgroup4 => (1 : ℝ) / 2)
        U₀ archCenterQuotientMeasure4 :=
      integrableOn_const hU₀_fin.ne
    have h_le1 : (∫ _ in U₀, ((1 : ℝ) / 2) ∂archCenterQuotientMeasure4) ≤
        ∫ q in U₀, fQ q ∂archCenterQuotientMeasure4 :=
      setIntegral_mono_on h_const_int h_on hU₀_open.measurableSet (fun _ hq => le_of_lt hq)
    have h_le2 : (∫ q in U₀, fQ q ∂archCenterQuotientMeasure4) ≤
        ∫ q, fQ q ∂archCenterQuotientMeasure4 :=
      setIntegral_le_integral hfQ_int (Filter.Eventually.of_forall fun q => by
        obtain ⟨g, rfl⟩ := inverseCoset_surj posCenterSubgroup4 q
        change (0 : ℝ) ≤ fQ (inverseCoset posCenterSubgroup4 g)
        dsimp only [fQ]
        rw [descend_inverseCoset]
        exact witnessRealExt4_nonneg g.val)
    rw [setIntegral_const, smul_eq_mul] at h_le1
    have h_pos : 0 < (archCenterQuotientMeasure4.real U₀) * ((1 : ℝ) / 2) :=
      mul_pos (ENNReal.toReal_pos hU₀_pos.ne' hU₀_fin.ne) (by norm_num)
    exact lt_of_lt_of_le h_pos (h_le1.trans h_le2)
  unfold archTrivialTrace4
  rw [dite_eq_left witnessArchTest4_center_inv]
  have hEqDesc : InverseCoset.descend posCenterSubgroup4 witnessArchTest4
      witnessArchTest4_center_inv = fun q => (fQ q : ℂ) := by
    funext q
    obtain ⟨g, rfl⟩ := inverseCoset_surj posCenterSubgroup4 q
    simp [fQ, witnessArchTest4, witnessExt4]
  rw [hEqDesc, integral_complex_ofReal]
  exact Complex.ofReal_ne_zero.mpr hInt_pos.ne'

lemma witnessReal_neg_det_slice_zero (u : Fin 3 → ℝ)
    (hu : u 0 ≠ 0 ∧ u 1 ≠ 0 ∧ u 2 ≠ 0) (n : Fin 6 → ℝ) :
    witnessRealExt4
      ((splitSliceDiag4 (-1 : ℝ) (by norm_num) u hu * upperUnitriangularGL4 n).val) = 0 := by
  let a := splitSliceDiag4 (-1 : ℝ) (by norm_num) u hu
  let g := a * upperUnitriangularGL4 n
  have hdet_a : a.val.det = -1 := by
    dsimp [a, splitSliceDiag4, splitTorusHom4]
    rw [Matrix.det_diagonal, Fin.prod_univ_four]
    dsimp
    have hp : u 0 * u 1 * u 2 ≠ 0 := mul_ne_zero (mul_ne_zero hu.1 hu.2.1) hu.2.2
    field_simp [hu.1, hu.2.1, hu.2.2]
  have hdet_n : (upperUnitriangularGL4 n).val.det = 1 := by
    have htri : (upperUnitriangularMat4 n).IsUpperTriangular := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp at hij <;> try omega
      all_goals rfl
    change (upperUnitriangularMat4 n).det = 1
    rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_four]
    norm_num [upperUnitriangularMat4]
  have hdet_g : g.val.det ^ 2 = 1 := by
    change (a.val * (upperUnitriangularGL4 n).val).det ^ 2 = 1
    rw [Matrix.det_mul, hdet_a, hdet_n]; norm_num
  have hnorm_g : normedMat4 g.val = g.val := by
    unfold normedMat4; rw [hdet_g]; simp
  apply witnessRealExt4_eq_zero_of_ge
  rw [hnorm_g]
  -- At least one of `u 0, u 1, u 2, -(u 0 * u 1 * u 2)⁻¹` is strictly negative!
  have hdiag0 : g.val 0 0 = u 0 := by
    change (a.val * upperUnitriangularMat4 n) 0 0 = u 0
    rw [Matrix.mul_apply, Fin.sum_univ_four]; simp [a, splitSliceDiag4, splitTorusHom4, upperUnitriangularMat4]
  have hdiag1 : g.val 1 1 = u 1 := by
    change (a.val * upperUnitriangularMat4 n) 1 1 = u 1
    rw [Matrix.mul_apply, Fin.sum_univ_four]; simp [a, splitSliceDiag4, splitTorusHom4, upperUnitriangularMat4]
  have hdiag2 : g.val 2 2 = u 2 := by
    change (a.val * upperUnitriangularMat4 n) 2 2 = u 2
    rw [Matrix.mul_apply, Fin.sum_univ_four]; simp [a, splitSliceDiag4, splitTorusHom4, upperUnitriangularMat4]
  have hdiag3 : g.val 3 3 = -(u 0 * u 1 * u 2)⁻¹ := by
    change (a.val * upperUnitriangularMat4 n) 3 3 = -(u 0 * u 1 * u 2)⁻¹
    rw [Matrix.mul_apply, Fin.sum_univ_four]; simp [a, splitSliceDiag4, splitTorusHom4, upperUnitriangularMat4]
  have hex_neg : ∃ i : Fin 4, g.val i i < 0 := by
    by_contra hall
    push Not at hall
    have hp0 : 0 < u 0 := lt_of_le_of_ne (hdiag0 ▸ hall 0) hu.1.symm
    have hp1 : 0 < u 1 := lt_of_le_of_ne (hdiag1 ▸ hall 1) hu.2.1.symm
    have hp2 : 0 < u 2 := lt_of_le_of_ne (hdiag2 ▸ hall 2) hu.2.2.symm
    have hp3 : 0 ≤ -(u 0 * u 1 * u 2)⁻¹ := hdiag3 ▸ hall 3
    have hpos_inv : 0 < (u 0 * u 1 * u 2)⁻¹ := inv_pos.mpr (mul_pos (mul_pos hp0 hp1) hp2)
    linarith
  rcases hex_neg with ⟨i, hi⟩
  have h1i : (1 : Matrix (Fin 4) (Fin 4) ℝ) i i = 1 := by simp
  have hsq : (1 : ℝ) / 4 ≤ (g.val i i - (1 : Matrix (Fin 4) (Fin 4) ℝ) i i) ^ 2 := by
    rw [h1i]; nlinarith
  exact hsq.trans (entry_sq_le_frobDistSq4 g.val i i)

private def innerReal4 (u : Fin 3 → ℝ) (n : Fin 6 → ℝ) : ℝ :=
  if hu : u 0 ≠ 0 ∧ u 1 ≠ 0 ∧ u 2 ≠ 0 then
    witnessRealExt4 ((splitSliceDiag4 1 (by norm_num) u hu * upperUnitriangularGL4 n).val)
  else 0

private def outerReal4 (u : Fin 3 → ℝ) : ℝ :=
  if _hu : u 0 ≠ 0 ∧ u 1 ≠ 0 ∧ u 2 ≠ 0 then
    let a₃ := (1 : ℝ) * (u 0 * u 1 * u 2)⁻¹
    (borelModulusSqrt4 (u 0) (u 1) (u 2) a₃ / |u 0 * u 1 * u 2|) *
      ∫ n : Fin 6 → ℝ, innerReal4 u n
  else 0

private def matPos4 (u : Fin 3 → ℝ) (n : Fin 6 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![u 0, u 0 * n 0, u 0 * n 1, u 0 * n 2;
     0,   u 1,       u 1 * n 3, u 1 * n 4;
     0,   0,         u 2,       u 2 * n 5;
     0,   0,         0,         (u 0 * u 1 * u 2)⁻¹]

private def cutoffU4 : ContDiffBump (1 : ℝ) :=
  ⟨(3 : ℝ) / 4, (7 : ℝ) / 8, by norm_num, by norm_num⟩

private lemma matPos4_eq (u : Fin 3 → ℝ) (hu : u 0 ≠ 0 ∧ u 1 ≠ 0 ∧ u 2 ≠ 0) (n : Fin 6 → ℝ) :
    (splitSliceDiag4 1 (by norm_num) u hu * upperUnitriangularGL4 n).val = matPos4 u n := by
  ext i j
  change ((splitSliceDiag4 1 (by norm_num) u hu).val * upperUnitriangularMat4 n) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [splitSliceDiag4, splitTorusHom4, upperUnitriangularMat4, matPos4]

private lemma matPos4_norm (u : Fin 3 → ℝ) (hu : u 0 ≠ 0 ∧ u 1 ≠ 0 ∧ u 2 ≠ 0) (n : Fin 6 → ℝ) :
    normedMat4 (matPos4 u n) = matPos4 u n := by
  have htri : (matPos4 u n).IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp at hij <;> try omega
    all_goals rfl
  have hdet : (matPos4 u n).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_four]
    have h0 : matPos4 u n 0 0 = u 0 := rfl
    have h1 : matPos4 u n 1 1 = u 1 := rfl
    have h2 : matPos4 u n 2 2 = u 2 := rfl
    have h3 : matPos4 u n 3 3 = (u 0 * u 1 * u 2)⁻¹ := rfl
    rw [h0, h1, h2, h3]
    have hp : u 0 * u 1 * u 2 ≠ 0 := mul_ne_zero (mul_ne_zero hu.1 hu.2.1) hu.2.2
    exact mul_inv_cancel₀ hp
  unfold normedMat4; rw [hdet]; simp

private lemma innerReal4_supp_bounds (u : Fin 3 → ℝ) (n : Fin 6 → ℝ) (hne : innerReal4 u n ≠ 0) :
    (∀ i : Fin 3, u i ∈ Set.Icc ((1 : ℝ) / 2) ((3 : ℝ) / 2)) ∧
    (∀ r : Fin 6, n r ∈ Set.Icc (-1 : ℝ) 1) := by
  have h_u_box {x : ℝ} (hx : (x - 1) ^ 2 ≤ (1 : ℝ) / 4) :
      x ∈ Set.Icc ((1 : ℝ) / 2) ((3 : ℝ) / 2) := by
    constructor <;> nlinarith
  have h_n_box {x y : ℝ} (hx : (1 : ℝ) / 2 ≤ x) (hxy : (x * y - 0) ^ 2 ≤ (1 : ℝ) / 4) :
      y ∈ Set.Icc (-1 : ℝ) 1 := by
    have habs : |x * y| ≤ (1 : ℝ) / 2 := by
      have hsq : |x * y| ^ 2 ≤ ((1 : ℝ) / 2) ^ 2 := by
        rw [sq_abs]; nlinarith
      nlinarith [abs_nonneg (x * y)]
    rw [abs_mul, abs_of_pos (by linarith)] at habs
    have hy_abs : |y| ≤ 1 := by nlinarith [abs_nonneg y]
    exact abs_le.mp hy_abs
  dsimp only [innerReal4] at hne
  by_cases hu : u 0 ≠ 0 ∧ u 1 ≠ 0 ∧ u 2 ≠ 0
  · rw [dite_eq_left hu, matPos4_eq u hu n] at hne
    have hfrob : frobDistSq4 (matPos4 u n) < (1 : ℝ) / 4 := by
      by_contra hge; push Not at hge
      apply hne
      have hge' : (1 : ℝ) / 4 ≤ frobDistSq4 (normedMat4 (matPos4 u n)) := by
        rwa [matPos4_norm u hu n]
      exact witnessRealExt4_eq_zero_of_ge hge'
    have hui0 : u 0 ∈ Set.Icc ((1 : ℝ) / 2) ((3 : ℝ) / 2) :=
      h_u_box (by simpa [matPos4] using (entry_sq_le_frobDistSq4 (matPos4 u n) 0 0).trans hfrob.le)
    have hui1 : u 1 ∈ Set.Icc ((1 : ℝ) / 2) ((3 : ℝ) / 2) :=
      h_u_box (by simpa [matPos4] using (entry_sq_le_frobDistSq4 (matPos4 u n) 1 1).trans hfrob.le)
    have hui2 : u 2 ∈ Set.Icc ((1 : ℝ) / 2) ((3 : ℝ) / 2) :=
      h_u_box (by simpa [matPos4] using (entry_sq_le_frobDistSq4 (matPos4 u n) 2 2).trans hfrob.le)
    have hui (i : Fin 3) : u i ∈ Set.Icc ((1 : ℝ) / 2) ((3 : ℝ) / 2) := by
      fin_cases i
      · exact hui0
      · exact hui1
      · exact hui2
    have hnr0 : n 0 ∈ Set.Icc (-1 : ℝ) 1 :=
      h_n_box hui0.1 (by
        simpa [matPos4, Matrix.one_apply] using
          (entry_sq_le_frobDistSq4 (matPos4 u n) 0 1).trans hfrob.le)
    have hnr1 : n 1 ∈ Set.Icc (-1 : ℝ) 1 :=
      h_n_box hui0.1 (by
        simpa [matPos4, Matrix.one_apply] using
          (entry_sq_le_frobDistSq4 (matPos4 u n) 0 2).trans hfrob.le)
    have hnr2 : n 2 ∈ Set.Icc (-1 : ℝ) 1 :=
      h_n_box hui0.1 (by
        simpa [matPos4, Matrix.one_apply] using
          (entry_sq_le_frobDistSq4 (matPos4 u n) 0 3).trans hfrob.le)
    have hnr3 : n 3 ∈ Set.Icc (-1 : ℝ) 1 :=
      h_n_box hui1.1 (by
        simpa [matPos4, Matrix.one_apply] using
          (entry_sq_le_frobDistSq4 (matPos4 u n) 1 2).trans hfrob.le)
    have hnr4 : n 4 ∈ Set.Icc (-1 : ℝ) 1 :=
      h_n_box hui1.1 (by
        simpa [matPos4, Matrix.one_apply] using
          (entry_sq_le_frobDistSq4 (matPos4 u n) 1 3).trans hfrob.le)
    have hnr5 : n 5 ∈ Set.Icc (-1 : ℝ) 1 :=
      h_n_box hui2.1 (by
        simpa [matPos4, Matrix.one_apply] using
          (entry_sq_le_frobDistSq4 (matPos4 u n) 2 3).trans hfrob.le)
    refine ⟨hui, fun r => ?_⟩
    fin_cases r
    · exact hnr0
    · exact hnr1
    · exact hnr2
    · exact hnr3
    · exact hnr4
    · exact hnr5
  · rw [dite_eq_right hu] at hne; exact absurd rfl hne

private lemma innerReal4_continuous :
    Continuous (fun p : (Fin 3 → ℝ) × (Fin 6 → ℝ) => innerReal4 p.1 p.2) := by
  have hinner_eq (u : Fin 3 → ℝ) (n : Fin 6 → ℝ) :
      innerReal4 u n =
        (∏ i : Fin 3, cutoffU4 (u i)) * witnessBump4 (frobDistSq4 (matPos4 u n)) := by
    by_cases hne : innerReal4 u n ≠ 0
    · obtain ⟨hui, -⟩ := innerReal4_supp_bounds u n hne
      have hu : u 0 ≠ 0 ∧ u 1 ≠ 0 ∧ u 2 ≠ 0 :=
        ⟨by linarith [(hui 0).1], by linarith [(hui 1).1], by linarith [(hui 2).1]⟩
      have hcut (i : Fin 3) : cutoffU4 (u i) = 1 :=
        cutoffU4.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, Real.dist_eq]
          have := hui i
          have hrin : cutoffU4.rIn = (3 : ℝ) / 4 := rfl
          rw [hrin, abs_le]; constructor <;> linarith [this.1, this.2])
      have hprod : (∏ i : Fin 3, cutoffU4 (u i)) = 1 :=
        Finset.prod_eq_one fun i _ => hcut i
      dsimp only [innerReal4]
      rw [dite_eq_left hu, matPos4_eq u hu n, hprod, one_mul]
      unfold witnessRealExt4
      rw [matPos4_norm u hu n]
    · push Not at hne
      rw [hne]
      by_cases hall_pos : ∀ i : Fin 3, (1 : ℝ) / 8 ≤ u i
      · have hu : u 0 ≠ 0 ∧ u 1 ≠ 0 ∧ u 2 ≠ 0 :=
          ⟨by linarith [hall_pos 0], by linarith [hall_pos 1], by linarith [hall_pos 2]⟩
        dsimp only [innerReal4] at hne
        rw [dite_eq_left hu, matPos4_eq u hu n] at hne
        unfold witnessRealExt4 at hne
        rw [matPos4_norm u hu n] at hne
        rw [hne, mul_zero]
      · push Not at hall_pos
        rcases hall_pos with ⟨i₀, hi₀⟩
        have hcut0 : cutoffU4 (u i₀) = 0 :=
          cutoffU4.zero_of_le_dist (by
            rw [Real.dist_eq]
            have hrout : cutoffU4.rOut = (7 : ℝ) / 8 := rfl
            rw [hrout, abs_of_neg (by linarith)]
            linarith)
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hcut0, zero_mul]
  have heq_p : (fun p : (Fin 3 → ℝ) × (Fin 6 → ℝ) => innerReal4 p.1 p.2) =
      fun p => (∏ i : Fin 3, cutoffU4 (p.1 i)) *
        witnessBump4 (frobDistSq4 (
          let u := p.1; let n := p.2
          !![u 0, u 0 * n 0, u 0 * n 1, u 0 * n 2;
             0,   u 1,       u 1 * n 3, u 1 * n 4;
             0,   0,         u 2,       u 2 * n 5;
             0,   0,         0,         (max (u 0) ((1 : ℝ) / 16) *
                                          max (u 1) ((1 : ℝ) / 16) *
                                          max (u 2) ((1 : ℝ) / 16))⁻¹])) := by
    funext ⟨u, n⟩
    rw [hinner_eq u n]
    by_cases hall : ∀ i : Fin 3, (1 : ℝ) / 8 ≤ u i
    · have hm0 : max (u 0) ((1 : ℝ) / 16) = u 0 := max_eq_left (by linarith [hall 0])
      have hm1 : max (u 1) ((1 : ℝ) / 16) = u 1 := max_eq_left (by linarith [hall 1])
      have hm2 : max (u 2) ((1 : ℝ) / 16) = u 2 := max_eq_left (by linarith [hall 2])
      dsimp only []
      rw [hm0, hm1, hm2]; rfl
    · push Not at hall
      rcases hall with ⟨i₀, hi₀⟩
      have hcut0 : cutoffU4 (u i₀) = 0 :=
        cutoffU4.zero_of_le_dist (by
          rw [Real.dist_eq]
          have hrout : cutoffU4.rOut = (7 : ℝ) / 8 := rfl
          rw [hrout, abs_of_neg (by linarith)]
          linarith)
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hcut0, zero_mul, zero_mul]
  rw [heq_p]
  have hcut_c : Continuous cutoffU4 := (cutoffU4.contDiff : ContDiff ℝ (⊤ : ℕ∞) cutoffU4).continuous
  have hbump_c : Continuous witnessBump4 :=
    (witnessBump4.contDiff : ContDiff ℝ (⊤ : ℕ∞) witnessBump4).continuous
  refine (continuous_finsetProd _ fun i _ =>
    hcut_c.comp ((continuous_apply i).comp continuous_fst)).mul ?_
  refine hbump_c.comp ?_
  unfold frobDistSq4
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  refine Continuous.pow (Continuous.sub ?_ continuous_const) 2
  fin_cases i <;> fin_cases j
  · change Continuous fun p : (Fin 3 → ℝ) × (Fin 6 → ℝ) => p.1 0
    exact (continuous_apply 0).comp continuous_fst
  · change Continuous fun p : (Fin 3 → ℝ) × (Fin 6 → ℝ) => p.1 0 * p.2 0
    exact ((continuous_apply 0).comp continuous_fst).mul ((continuous_apply 0).comp continuous_snd)
  · change Continuous fun p : (Fin 3 → ℝ) × (Fin 6 → ℝ) => p.1 0 * p.2 1
    exact ((continuous_apply 0).comp continuous_fst).mul ((continuous_apply 1).comp continuous_snd)
  · change Continuous fun p : (Fin 3 → ℝ) × (Fin 6 → ℝ) => p.1 0 * p.2 2
    exact ((continuous_apply 0).comp continuous_fst).mul ((continuous_apply 2).comp continuous_snd)
  · exact continuous_const
  · change Continuous fun p : (Fin 3 → ℝ) × (Fin 6 → ℝ) => p.1 1
    exact (continuous_apply 1).comp continuous_fst
  · change Continuous fun p : (Fin 3 → ℝ) × (Fin 6 → ℝ) => p.1 1 * p.2 3
    exact ((continuous_apply 1).comp continuous_fst).mul ((continuous_apply 3).comp continuous_snd)
  · change Continuous fun p : (Fin 3 → ℝ) × (Fin 6 → ℝ) => p.1 1 * p.2 4
    exact ((continuous_apply 1).comp continuous_fst).mul ((continuous_apply 4).comp continuous_snd)
  · exact continuous_const
  · exact continuous_const
  · change Continuous fun p : (Fin 3 → ℝ) × (Fin 6 → ℝ) => p.1 2
    exact (continuous_apply 2).comp continuous_fst
  · change Continuous fun p : (Fin 3 → ℝ) × (Fin 6 → ℝ) => p.1 2 * p.2 5
    exact ((continuous_apply 2).comp continuous_fst).mul ((continuous_apply 5).comp continuous_snd)
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · change Continuous fun p : (Fin 3 → ℝ) × (Fin 6 → ℝ) =>
      (max (p.1 0) ((1 : ℝ) / 16) * max (p.1 1) ((1 : ℝ) / 16) * max (p.1 2) ((1 : ℝ) / 16))⁻¹
    refine Continuous.inv₀
      (((((continuous_apply 0).comp continuous_fst).max continuous_const).mul
        (((continuous_apply 1).comp continuous_fst).max continuous_const)).mul
        (((continuous_apply 2).comp continuous_fst).max continuous_const))
      (fun p => by
        have h0 : (1 : ℝ) / 16 ≤ max (p.1 0) ((1 : ℝ) / 16) := le_max_right _ _
        have h1 : (1 : ℝ) / 16 ≤ max (p.1 1) ((1 : ℝ) / 16) := le_max_right _ _
        have h2 : (1 : ℝ) / 16 ≤ max (p.1 2) ((1 : ℝ) / 16) := le_max_right _ _
        positivity)

private lemma innerReal4_integrable (u : Fin 3 → ℝ) : Integrable (innerReal4 u) volume := by
  let Kn : Set (Fin 6 → ℝ) := Set.pi Set.univ fun _ : Fin 6 => Set.Icc (-1 : ℝ) 1
  have hKn_comp : IsCompact Kn := isCompact_univ_pi fun _ => isCompact_Icc
  have hc : Continuous (innerReal4 u) :=
    innerReal4_continuous.comp (continuous_const.prodMk continuous_id)
  have hsupp : HasCompactSupport (innerReal4 u) :=
    HasCompactSupport.of_support_subset_isCompact hKn_comp fun n hn =>
      fun r _ => (innerReal4_supp_bounds u n hn).2 r
  exact hc.integrable_of_hasCompactSupport hsupp

private lemma outerReal4_integrable : Integrable outerReal4 volume := by
  let Kn : Set (Fin 6 → ℝ) := Set.pi Set.univ fun _ : Fin 6 => Set.Icc (-1 : ℝ) 1
  have hKn_comp : IsCompact Kn := isCompact_univ_pi fun _ => isCompact_Icc
  let Ku : Set (Fin 3 → ℝ) := Set.pi Set.univ fun _ : Fin 3 => Set.Icc ((1 : ℝ) / 2) ((3 : ℝ) / 2)
  have hKu_comp : IsCompact Ku := isCompact_univ_pi fun _ => isCompact_Icc
  have hJoint_supp : HasCompactSupport (fun p : (Fin 3 → ℝ) × (Fin 6 → ℝ) => innerReal4 p.1 p.2) :=
    HasCompactSupport.of_support_subset_isCompact (hKu_comp.prod hKn_comp) fun p hp =>
      ⟨fun i _ => (innerReal4_supp_bounds p.1 p.2 hp).1 i,
       fun r _ => (innerReal4_supp_bounds p.1 p.2 hp).2 r⟩
  have hJoint_int : Integrable (fun p : (Fin 3 → ℝ) × (Fin 6 → ℝ) => innerReal4 p.1 p.2)
      (volume.prod volume) :=
    innerReal4_continuous.integrable_of_hasCompactSupport hJoint_supp
  have hIntN_int : Integrable (fun u : Fin 3 → ℝ => ∫ n : Fin 6 → ℝ, innerReal4 u n) volume :=
    hJoint_int.integral_prod_left
  let safeProd (u : Fin 3 → ℝ) : ℝ :=
    max (u 0) ((1 : ℝ) / 16) * max (u 1) ((1 : ℝ) / 16) * max (u 2) ((1 : ℝ) / 16)
  let safeWeight (u : Fin 3 → ℝ) : ℝ :=
    (∏ i : Fin 3, cutoffU4 (u i)) *
      (borelModulusSqrt4 (max (u 0) ((1 : ℝ) / 16)) (max (u 1) ((1 : ℝ) / 16))
        (max (u 2) ((1 : ℝ) / 16)) ((safeProd u)⁻¹) / |safeProd u|)
  have hsafeWeight_cont : Continuous safeWeight := by
    have hsp_pos (u : Fin 3 → ℝ) : 0 < safeProd u := by
      dsimp [safeProd]
      have h0 : (1 : ℝ) / 16 ≤ max (u 0) ((1 : ℝ) / 16) := le_max_right _ _
      have h1 : (1 : ℝ) / 16 ≤ max (u 1) ((1 : ℝ) / 16) := le_max_right _ _
      have h2 : (1 : ℝ) / 16 ≤ max (u 2) ((1 : ℝ) / 16) := le_max_right _ _
      positivity
    have hsp_c : Continuous safeProd :=
      ((((continuous_apply 0).max continuous_const).mul
        ((continuous_apply 1).max continuous_const)).mul
        ((continuous_apply 2).max continuous_const))
    have hbm_c : Continuous (fun u : Fin 3 → ℝ =>
        borelModulusSqrt4 (max (u 0) ((1 : ℝ) / 16)) (max (u 1) ((1 : ℝ) / 16))
          (max (u 2) ((1 : ℝ) / 16)) ((safeProd u)⁻¹)) := by
      change Continuous (fun u : Fin 3 → ℝ =>
        (|max (u 0) ((1 : ℝ) / 16)| ^ ((3 : ℝ) / 2)) *
          (|max (u 1) ((1 : ℝ) / 16)| ^ ((1 : ℝ) / 2)) *
          (|max (u 2) ((1 : ℝ) / 16)| ^ (-(1 : ℝ) / 2)) *
          (|(safeProd u)⁻¹| ^ (-(3 : ℝ) / 2)))
      refine (((Continuous.rpow_const (((continuous_apply 0).max continuous_const).abs)
        (fun u => Or.inl (abs_ne_zero.mpr (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne'))).mul
        (Continuous.rpow_const (((continuous_apply 1).max continuous_const).abs)
          (fun u => Or.inl (abs_ne_zero.mpr (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne')))).mul
        (Continuous.rpow_const (((continuous_apply 2).max continuous_const).abs)
          (fun u => Or.inl (abs_ne_zero.mpr (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne')))).mul
        (Continuous.rpow_const ((hsp_c.inv₀ fun u => (hsp_pos u).ne').abs)
          (fun u => Or.inl (abs_ne_zero.mpr (inv_ne_zero (hsp_pos u).ne'))))
    have hcut_c : Continuous cutoffU4 := (cutoffU4.contDiff : ContDiff ℝ (⊤ : ℕ∞) cutoffU4).continuous
    exact (continuous_finsetProd _ fun i _ => hcut_c.comp (continuous_apply i)).mul
      (hbm_c.div hsp_c.abs fun u => abs_ne_zero.mpr (hsp_pos u).ne')
  have hsafeWeight_supp : HasCompactSupport safeWeight := by
    let Kbig : Set (Fin 3 → ℝ) := Set.pi Set.univ fun _ : Fin 3 => Set.Icc (0 : ℝ) 2
    have hKb : IsCompact Kbig := isCompact_univ_pi fun _ => isCompact_Icc
    refine HasCompactSupport.of_support_subset_isCompact hKb fun u hu i _ => ?_
    have hci : cutoffU4 (u i) ≠ 0 := fun hz => hu (by
      dsimp [safeWeight]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, zero_mul])
    have hdist : |u i - 1| < (7 : ℝ) / 8 := by
      by_contra hge; push Not at hge
      exact hci (cutoffU4.zero_of_le_dist (by rwa [Real.dist_eq]))
    rw [abs_lt] at hdist
    constructor <;> linarith
  have houter_eq (u : Fin 3 → ℝ) :
      outerReal4 u = safeWeight u * ∫ n : Fin 6 → ℝ, innerReal4 u n := by
    by_cases hInt0 : (∫ n : Fin 6 → ℝ, innerReal4 u n) = 0
    · dsimp only [outerReal4]
      split_ifs with hu
      · rw [hInt0, mul_zero, mul_zero]
      · rw [hInt0, mul_zero]
    · have hex : ∃ n : Fin 6 → ℝ, innerReal4 u n ≠ 0 := by
        by_contra hall; push Not at hall
        exact hInt0 (by simp [hall])
      rcases hex with ⟨n₀, hn₀⟩
      obtain ⟨hui, -⟩ := innerReal4_supp_bounds u n₀ hn₀
      have hu : u 0 ≠ 0 ∧ u 1 ≠ 0 ∧ u 2 ≠ 0 :=
        ⟨by linarith [(hui 0).1], by linarith [(hui 1).1], by linarith [(hui 2).1]⟩
      have hcut : (∏ i : Fin 3, cutoffU4 (u i)) = 1 :=
        Finset.prod_eq_one fun i _ => cutoffU4.one_of_mem_closedBall (by
          have hrin : cutoffU4.rIn = (3 : ℝ) / 4 := rfl
          rw [Metric.mem_closedBall, Real.dist_eq, hrin, abs_le]
          have := hui i; constructor <;> linarith [this.1, this.2])
      have hm0 : max (u 0) ((1 : ℝ) / 16) = u 0 := max_eq_left (by linarith [(hui 0).1])
      have hm1 : max (u 1) ((1 : ℝ) / 16) = u 1 := max_eq_left (by linarith [(hui 1).1])
      have hm2 : max (u 2) ((1 : ℝ) / 16) = u 2 := max_eq_left (by linarith [(hui 2).1])
      have hsp : safeProd u = u 0 * u 1 * u 2 := by dsimp [safeProd]; rw [hm0, hm1, hm2]
      dsimp only [outerReal4, safeWeight]
      rw [dite_eq_left hu, hcut, one_mul, hm0, hm1, hm2, hsp, one_mul]
  obtain ⟨M, hM⟩ := hsafeWeight_supp.exists_bound_of_continuous hsafeWeight_cont
  rw [funext houter_eq]
  exact hIntN_int.bdd_mul hsafeWeight_cont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => hM u)

private def Bu4 : Set (Fin 3 → ℝ) :=
  Set.pi Set.univ fun _ : Fin 3 => Set.Icc ((63 : ℝ) / 64) ((65 : ℝ) / 64)

private def Bn4 : Set (Fin 6 → ℝ) :=
  Set.pi Set.univ fun _ : Fin 6 => Set.Icc (-(1 : ℝ) / 64) ((1 : ℝ) / 64)

private lemma innerReal4_one_on_box {u : Fin 3 → ℝ} (huB : u ∈ Bu4) {n : Fin 6 → ℝ} (hnB : n ∈ Bn4) :
    innerReal4 u n = 1 := by
  have hu0 : (63 : ℝ) / 64 ≤ u 0 ∧ u 0 ≤ (65 : ℝ) / 64 := huB 0 trivial
  have hu1 : (63 : ℝ) / 64 ≤ u 1 ∧ u 1 ≤ (65 : ℝ) / 64 := huB 1 trivial
  have hu2 : (63 : ℝ) / 64 ≤ u 2 ∧ u 2 ≤ (65 : ℝ) / 64 := huB 2 trivial
  have hu : u 0 ≠ 0 ∧ u 1 ≠ 0 ∧ u 2 ≠ 0 :=
    ⟨by linarith [hu0.1], by linarith [hu1.1], by linarith [hu2.1]⟩
  dsimp only [innerReal4]
  rw [dite_eq_left hu, matPos4_eq u hu n]
  unfold witnessRealExt4
  rw [matPos4_norm u hu n]
  apply witnessBump4.one_of_mem_closedBall
  have hrin : witnessBump4.rIn = (1 : ℝ) / 16 := rfl
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (frobDistSq4_nonneg _), hrin]
  have h01_lo : ((63 : ℝ) / 64) ^ 2 ≤ u 0 * u 1 := by nlinarith [hu0.1, hu1.1]
  have hprod_lo : ((63 : ℝ) / 64) ^ 3 ≤ u 0 * u 1 * u 2 := by
    calc ((63 : ℝ) / 64) ^ 3 = ((63 : ℝ) / 64) ^ 2 * ((63 : ℝ) / 64) := by ring
      _ ≤ (u 0 * u 1) * u 2 := mul_le_mul h01_lo hu2.1 (by norm_num) (by linarith)
  have h01_hi : u 0 * u 1 ≤ ((65 : ℝ) / 64) ^ 2 := by
    nlinarith [hu0.1, hu0.2, hu1.1, hu1.2]
  have hprod_hi : u 0 * u 1 * u 2 ≤ ((65 : ℝ) / 64) ^ 3 := by
    calc (u 0 * u 1) * u 2 ≤ ((65 : ℝ) / 64) ^ 2 * ((65 : ℝ) / 64) :=
          mul_le_mul h01_hi hu2.2 (by linarith [hu2.1]) (by norm_num)
      _ = ((65 : ℝ) / 64) ^ 3 := by ring
  have hprod_pos : 0 < u 0 * u 1 * u 2 := by linarith
  have hinv_lo : (15 : ℝ) / 16 ≤ (u 0 * u 1 * u 2)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hprod_pos]; linarith
  have hinv_hi : (u 0 * u 1 * u 2)⁻¹ ≤ (17 : ℝ) / 16 := by
    rw [inv_le_comm₀ hprod_pos (by norm_num)]; linarith
  have hsup {v w : ℝ} (hv : (0 : ℝ) ≤ v ∧ v ≤ 2)
      (hw : -(1 : ℝ) / 64 ≤ w ∧ w ≤ (1 : ℝ) / 64) : (v * w - 0) ^ 2 ≤ (1 : ℝ) / 256 := by
    have hv2 : v ^ 2 ≤ 4 := by nlinarith [hv.1, hv.2]
    have hw2 : w ^ 2 ≤ (1 : ℝ) / 4096 := by nlinarith [hw.1, hw.2]
    calc (v * w - 0) ^ 2 = v ^ 2 * w ^ 2 := by ring
      _ ≤ 4 * ((1 : ℝ) / 4096) := mul_le_mul hv2 hw2 (sq_nonneg w) (by norm_num)
      _ ≤ (1 : ℝ) / 256 := by norm_num
  have hv0 : (0 : ℝ) ≤ u 0 ∧ u 0 ≤ 2 := ⟨by linarith [hu0.1], by linarith [hu0.2]⟩
  have hv1 : (0 : ℝ) ≤ u 1 ∧ u 1 ≤ 2 := ⟨by linarith [hu1.1], by linarith [hu1.2]⟩
  have hv2 : (0 : ℝ) ≤ u 2 ∧ u 2 ≤ 2 := ⟨by linarith [hu2.1], by linarith [hu2.2]⟩
  have hentry (i j : Fin 4) :
      (matPos4 u n i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j) ^ 2 ≤ (1 : ℝ) / 256 := by
    fin_cases i
    · fin_cases j <;> dsimp [matPos4, Matrix.one_apply]
      · nlinarith [hu0.1, hu0.2]
      · exact hsup hv0 (hnB 0 trivial)
      · exact hsup hv0 (hnB 1 trivial)
      · exact hsup hv0 (hnB 2 trivial)
    · fin_cases j <;> dsimp [matPos4, Matrix.one_apply]
      · norm_num
      · nlinarith [hu1.1, hu1.2]
      · exact hsup hv1 (hnB 3 trivial)
      · exact hsup hv1 (hnB 4 trivial)
    · fin_cases j
      · change ((0 : ℝ) - 0) ^ 2 ≤ 1 / 256; norm_num
      · change ((0 : ℝ) - 0) ^ 2 ≤ 1 / 256; norm_num
      · change (u 2 - 1) ^ 2 ≤ 1 / 256; nlinarith [hu2.1, hu2.2]
      · change (u 2 * n 5 - 0) ^ 2 ≤ 1 / 256; exact hsup hv2 (hnB 5 trivial)
    · fin_cases j
      · change ((0 : ℝ) - 0) ^ 2 ≤ 1 / 256; norm_num
      · change ((0 : ℝ) - 0) ^ 2 ≤ 1 / 256; norm_num
      · change ((0 : ℝ) - 0) ^ 2 ≤ 1 / 256; norm_num
      · change ((u 0 * u 1 * u 2)⁻¹ - 1) ^ 2 ≤ 1 / 256; nlinarith [hinv_lo, hinv_hi]
  unfold frobDistSq4
  calc (∑ i : Fin 4, ∑ j : Fin 4,
          (matPos4 u n i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j) ^ 2)
      ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, ((1 : ℝ) / 256) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
    _ = (1 : ℝ) / 16 := by norm_num

private lemma outerReal4_lb_on_Bu {u : Fin 3 → ℝ} (huB : u ∈ Bu4) :
    ((1 : ℝ) / 16) * volume.real Bn4 ≤ outerReal4 u := by
  have hBn_meas : MeasurableSet Bn4 := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hv : volume Bn4 = ∏ _ : Fin 6, volume (Set.Icc (-(1 : ℝ) / 64) ((1 : ℝ) / 64)) :=
    volume_pi_pi _
  rw [Real.volume_Icc] at hv
  have hBn_fin : volume Bn4 < ⊤ := by
    rw [hv]; exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top
  have hBn_nonneg : 0 ≤ volume.real Bn4 := ENNReal.toReal_nonneg
  have hu0 : (63 : ℝ) / 64 ≤ u 0 ∧ u 0 ≤ (65 : ℝ) / 64 := huB 0 trivial
  have hu1 : (63 : ℝ) / 64 ≤ u 1 ∧ u 1 ≤ (65 : ℝ) / 64 := huB 1 trivial
  have hu2 : (63 : ℝ) / 64 ≤ u 2 ∧ u 2 ≤ (65 : ℝ) / 64 := huB 2 trivial
  have hu : u 0 ≠ 0 ∧ u 1 ≠ 0 ∧ u 2 ≠ 0 :=
    ⟨by linarith [hu0.1], by linarith [hu1.1], by linarith [hu2.1]⟩
  dsimp only [outerReal4]
  rw [dite_eq_left hu]
  have hIntN_lb : volume.real Bn4 ≤ ∫ n : Fin 6 → ℝ, innerReal4 u n := by
    have h1 : (∫ _ in Bn4, (1 : ℝ) ∂volume) ≤ ∫ n in Bn4, innerReal4 u n :=
      setIntegral_mono_on (integrableOn_const hBn_fin.ne) (innerReal4_integrable u).integrableOn
        hBn_meas (fun n hn => (innerReal4_one_on_box huB hn).symm.le)
    have h2 : (∫ n in Bn4, innerReal4 u n) ≤ ∫ n : Fin 6 → ℝ, innerReal4 u n :=
      setIntegral_le_integral (innerReal4_integrable u) (Filter.Eventually.of_forall fun n => by
        change (0 : ℝ) ≤ innerReal4 u n
        dsimp only [innerReal4]
        rw [dite_eq_left hu]
        exact witnessRealExt4_nonneg _)
    rw [setIntegral_const, smul_eq_mul, mul_one] at h1
    exact h1.trans h2
  have hw_lb : (1 : ℝ) / 16 ≤
      borelModulusSqrt4 (u 0) (u 1) (u 2) ((1 : ℝ) * (u 0 * u 1 * u 2)⁻¹) /
        |u 0 * u 1 * u 2| := by
    change (1 : ℝ) / 16 ≤
      (|u 0| ^ ((3 : ℝ) / 2) * |u 1| ^ ((1 : ℝ) / 2) *
        |u 2| ^ (-(1 : ℝ) / 2) * |(1 : ℝ) * (u 0 * u 1 * u 2)⁻¹| ^ (-(3 : ℝ) / 2)) /
        |u 0 * u 1 * u 2|
    have hp2_pos : 0 < |u 2| := abs_pos.mpr hu.2.2
    have h01_lo : ((63 : ℝ) / 64) ^ 2 ≤ u 0 * u 1 := by nlinarith [hu0.1, hu1.1]
    have hprod_lo : ((63 : ℝ) / 64) ^ 3 ≤ u 0 * u 1 * u 2 := by
      calc ((63 : ℝ) / 64) ^ 3 = ((63 : ℝ) / 64) ^ 2 * ((63 : ℝ) / 64) := by ring
        _ ≤ (u 0 * u 1) * u 2 := mul_le_mul h01_lo hu2.1 (by norm_num) (by linarith)
    have h01_hi : u 0 * u 1 ≤ ((65 : ℝ) / 64) ^ 2 := by
      nlinarith [hu0.1, hu0.2, hu1.1, hu1.2]
    have hprod_hi : u 0 * u 1 * u 2 ≤ ((65 : ℝ) / 64) ^ 3 := by
      calc (u 0 * u 1) * u 2 ≤ ((65 : ℝ) / 64) ^ 2 * ((65 : ℝ) / 64) :=
            mul_le_mul h01_hi hu2.2 (by linarith [hu2.1]) (by norm_num)
        _ = ((65 : ℝ) / 64) ^ 3 := by ring
    have hprod_pos : 0 < u 0 * u 1 * u 2 := by linarith
    have hprod_le : |u 0 * u 1 * u 2| ≤ 2 := by
      rw [abs_of_pos hprod_pos]; linarith
    have hprod_abs_pos : 0 < |u 0 * u 1 * u 2| := abs_pos.mpr hprod_pos.ne'
    have ha3_pos : 0 < |(1 : ℝ) * (u 0 * u 1 * u 2)⁻¹| := by
      rw [one_mul, abs_inv]; exact inv_pos.mpr hprod_abs_pos
    have hp0' : (3 : ℝ) / 4 ≤ |u 0| := by rw [abs_of_pos (by linarith [hu0.1])]; linarith [hu0.1]
    have hp1' : (3 : ℝ) / 4 ≤ |u 1| := by rw [abs_of_pos (by linarith [hu1.1])]; linarith [hu1.1]
    have hp2' : |u 2| ≤ (4 : ℝ) / 3 := by rw [abs_of_pos (by linarith [hu2.1])]; linarith [hu2.2]
    have ha3_le' : |(1 : ℝ) * (u 0 * u 1 * u 2)⁻¹| ≤ (4 : ℝ) / 3 := by
      rw [one_mul, abs_inv, inv_le_comm₀ hprod_abs_pos (by norm_num), abs_of_pos hprod_pos]
      linarith
    have hr0' : ((3 : ℝ) / 4) ^ ((3 : ℝ) / 2) ≤ |u 0| ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow (by norm_num) hp0' (by norm_num)
    have hr1' : ((3 : ℝ) / 4) ^ ((1 : ℝ) / 2) ≤ |u 1| ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow (by norm_num) hp1' (by norm_num)
    have hr2' : ((4 : ℝ) / 3) ^ (-(1 : ℝ) / 2) ≤ |u 2| ^ (-(1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos hp2_pos hp2' (by norm_num)
    have hr3' : ((4 : ℝ) / 3) ^ (-(3 : ℝ) / 2) ≤
        |(1 : ℝ) * (u 0 * u 1 * u 2)⁻¹| ^ (-(3 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos ha3_pos ha3_le' (by norm_num)
    have h81 :
        ((3 : ℝ) / 4) ^ ((3 : ℝ) / 2) * ((3 : ℝ) / 4) ^ ((1 : ℝ) / 2) *
          ((4 : ℝ) / 3) ^ (-(1 : ℝ) / 2) * ((4 : ℝ) / 3) ^ (-(3 : ℝ) / 2) =
        (81 : ℝ) / 256 := by
      have ha : ((3 : ℝ) / 4) ^ ((3 : ℝ) / 2) * ((3 : ℝ) / 4) ^ ((1 : ℝ) / 2) =
          (9 : ℝ) / 16 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3 / 4),
            show ((3 : ℝ) / 2 + (1 : ℝ) / 2) = ((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast]
        norm_num
      have hb : ((4 : ℝ) / 3) ^ (-(1 : ℝ) / 2) * ((4 : ℝ) / 3) ^ (-(3 : ℝ) / 2) =
          (9 : ℝ) / 16 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4 / 3),
            show (-(1 : ℝ) / 2 + -(3 : ℝ) / 2) = -((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_neg (by norm_num), Real.rpow_natCast]
        norm_num
      rw [ha, mul_assoc ((9 : ℝ) / 16), hb]; norm_num
    have hnum' : (81 : ℝ) / 256 ≤
        |u 0| ^ ((3 : ℝ) / 2) * |u 1| ^ ((1 : ℝ) / 2) *
          |u 2| ^ (-(1 : ℝ) / 2) *
          |(1 : ℝ) * (u 0 * u 1 * u 2)⁻¹| ^ (-(3 : ℝ) / 2) := by
      rw [← h81]
      exact mul_le_mul (mul_le_mul (mul_le_mul hr0' hr1' (by positivity) (by positivity))
        hr2' (by positivity) (by positivity)) hr3' (by positivity) (by positivity)
    rw [le_div_iff₀ hprod_abs_pos]
    linarith
  exact mul_le_mul hw_lb hIntN_lb hBn_nonneg (by positivity)

lemma archPrincipalSeriesTrace4_witness_ne_zero :
    archPrincipalSeriesTrace4 witnessArchTest4 ≠ 0 := by
  let _ : IsProbabilityMeasure (realCompactHaar 4) := realCompactHaar_isProbability 4
  unfold archPrincipalSeriesTrace4
  have horth (k : orthInGL 4) (M : RealGL4) :
      witnessArchTest4 (k.val⁻¹ * M * k.val) = (witnessRealExt4 M.val : ℂ) := by
    unfold witnessArchTest4 witnessExt4 witnessRealExt4
    congr 2
    have hdet : (k.val⁻¹ * M * k.val).val.det ^ 2 = M.val.det ^ 2 := by
      have hkinv_det : k.val⁻¹.val.det * k.val.val.det = 1 := by
        rw [← Matrix.det_mul, show k.val⁻¹.val * k.val.val = 1 from
          show (k.val⁻¹ * k.val).val = 1 by simp, Matrix.det_one]
      change (k.val⁻¹.val * M.val * k.val.val).det ^ 2 = M.val.det ^ 2
      rw [Matrix.det_mul, Matrix.det_mul]
      calc (k.val⁻¹.val.det * M.val.det * k.val.val.det) ^ 2
          = (k.val⁻¹.val.det * k.val.val.det) ^ 2 * M.val.det ^ 2 := by ring
        _ = M.val.det ^ 2 := by rw [hkinv_det]; ring
    have hnorm : normedMat4 (k.val⁻¹ * M * k.val).val =
        k.val⁻¹.val * normedMat4 M.val * k.val.val := by
      unfold normedMat4
      rw [hdet]
      change ((M.val.det ^ 2 : ℝ) ^ (-(1 : ℝ) / 8)) • (k.val⁻¹.val * M.val * k.val.val) =
        k.val⁻¹.val * (((M.val.det ^ 2 : ℝ) ^ (-(1 : ℝ) / 8)) • M.val) * k.val.val
      ext i j
      simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hnorm, frobDistSq4_orth_conj]
  have hsum_eq :
      (∑ ε ∈ ({(1 : ℝ), (-1 : ℝ)} : Finset ℝ).attach,
        ∫ k : orthInGL 4,
          (∫ u : Fin 3 → ℝ,
            if hu : u 0 ≠ 0 ∧ u 1 ≠ 0 ∧ u 2 ≠ 0 then
              let hε : |ε.1| = 1 := by
                rcases Finset.mem_insert.mp ε.2 with h1 | h2
                · simp [h1]
                · simp [Finset.mem_singleton.mp h2]
              let a := splitSliceDiag4 ε.1 hε u hu
              let a₃ := ε.1 * (u 0 * u 1 * u 2)⁻¹
              (((borelModulusSqrt4 (u 0) (u 1) (u 2) a₃ / |u 0 * u 1 * u 2| : ℝ) : ℂ)) *
                ∫ n : Fin 6 → ℝ,
                  witnessArchTest4 (k.val⁻¹ * a * upperUnitriangularGL4 n * k.val)
            else 0) ∂realCompactHaar 4) =
      ((∫ u : Fin 3 → ℝ, outerReal4 u : ℝ) : ℂ) := by
    have hpair : ({(1 : ℝ), (-1 : ℝ)} : Finset ℝ).attach =
        {⟨(1 : ℝ), by simp⟩, ⟨(-1 : ℝ), by simp⟩} := by
      ext ⟨x, hx⟩
      simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
        true_iff]
      simpa using hx
    rw [hpair, Finset.sum_pair (by intro h; have := congrArg Subtype.val h; norm_num at this)]
    have hneg_zero :
        (∫ k : orthInGL 4,
          (∫ u : Fin 3 → ℝ,
            if hu : u 0 ≠ 0 ∧ u 1 ≠ 0 ∧ u 2 ≠ 0 then
              let a := splitSliceDiag4 (-1 : ℝ) (by norm_num) u hu
              let a₃ := (-1 : ℝ) * (u 0 * u 1 * u 2)⁻¹
              (((borelModulusSqrt4 (u 0) (u 1) (u 2) a₃ / |u 0 * u 1 * u 2| : ℝ) : ℂ)) *
                ∫ n : Fin 6 → ℝ,
                  witnessArchTest4 (k.val⁻¹ * a * upperUnitriangularGL4 n * k.val)
            else 0) ∂realCompactHaar 4) = 0 := by
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun k => ?_)
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun u => ?_)
      change (if hu : u 0 ≠ 0 ∧ u 1 ≠ 0 ∧ u 2 ≠ 0 then
          let a := splitSliceDiag4 (-1 : ℝ) (by norm_num) u hu
          let a₃ := (-1 : ℝ) * (u 0 * u 1 * u 2)⁻¹
          (((borelModulusSqrt4 (u 0) (u 1) (u 2) a₃ / |u 0 * u 1 * u 2| : ℝ) : ℂ)) *
            ∫ n : Fin 6 → ℝ,
              witnessArchTest4 (k.val⁻¹ * a * upperUnitriangularGL4 n * k.val)
        else (0 : ℂ)) = (0 : ℂ)
      by_cases hu : u 0 ≠ 0 ∧ u 1 ≠ 0 ∧ u 2 ≠ 0
      · rw [dite_eq_left hu]
        have hn0 : (∫ n : Fin 6 → ℝ,
            witnessArchTest4 (k.val⁻¹ * splitSliceDiag4 (-1 : ℝ) (by norm_num) u hu *
              upperUnitriangularGL4 n * k.val)) = 0 := by
          refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun n => ?_)
          change witnessArchTest4
            (k.val⁻¹ * splitSliceDiag4 (-1 : ℝ) (by norm_num) u hu *
              upperUnitriangularGL4 n * k.val) = (0 : ℂ)
          rw [mul_assoc k.val⁻¹, horth k _, witnessReal_neg_det_slice_zero u hu n,
              Complex.ofReal_zero]
        dsimp only []
        rw [hn0, mul_zero]
      · rw [dite_eq_right hu]
    rw [hneg_zero, add_zero]
    have hk_indep (k : orthInGL 4) :
        (∫ u : Fin 3 → ℝ,
          if hu : u 0 ≠ 0 ∧ u 1 ≠ 0 ∧ u 2 ≠ 0 then
            let a := splitSliceDiag4 (1 : ℝ) (by norm_num) u hu
            let a₃ := (1 : ℝ) * (u 0 * u 1 * u 2)⁻¹
            (((borelModulusSqrt4 (u 0) (u 1) (u 2) a₃ / |u 0 * u 1 * u 2| : ℝ) : ℂ)) *
              ∫ n : Fin 6 → ℝ,
                witnessArchTest4 (k.val⁻¹ * a * upperUnitriangularGL4 n * k.val)
          else 0) = ((∫ u : Fin 3 → ℝ, outerReal4 u : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only [outerReal4]
      by_cases hu : u 0 ≠ 0 ∧ u 1 ≠ 0 ∧ u 2 ≠ 0
      · rw [dite_eq_left hu, dite_eq_left hu, Complex.ofReal_mul, ← integral_complex_ofReal]
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun n => ?_)
        dsimp only [innerReal4]
        rw [dite_eq_left hu, mul_assoc k.val⁻¹, horth k _]
      · rw [dite_eq_right hu, dite_eq_right hu, Complex.ofReal_zero]
    simp_rw [hk_indep, integral_const]
    simp [Measure.real, measure_univ]
  rw [hsum_eq]
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
    (Complex.ofReal_ne_zero.mpr ?_)
  have hBu_meas : MeasurableSet Bu4 := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hBu_vol : 0 < volume.real Bu4 ∧ volume Bu4 < ⊤ := by
    have hv : volume Bu4 = ∏ _ : Fin 3, volume (Set.Icc ((63 : ℝ) / 64) ((65 : ℝ) / 64)) :=
      volume_pi_pi _
    rw [Real.volume_Icc] at hv
    have hfin : volume Bu4 < ⊤ := by
      rw [hv]; exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top
    have hpos : 0 < volume Bu4 := by
      rw [hv, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
      exact fun _ _ => (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    exact ⟨ENNReal.toReal_pos hpos.ne' hfin.ne, hfin⟩
  have hBn_pos : 0 < volume.real Bn4 := by
    have hv : volume Bn4 = ∏ _ : Fin 6, volume (Set.Icc (-(1 : ℝ) / 64) ((1 : ℝ) / 64)) :=
      volume_pi_pi _
    rw [Real.volume_Icc] at hv
    have hfin : volume Bn4 < ⊤ := by
      rw [hv]; exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top
    have hpos : 0 < volume Bn4 := by
      rw [hv, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
      exact fun _ _ => (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    exact ENNReal.toReal_pos hpos.ne' hfin.ne
  have houter_nonneg (u : Fin 3 → ℝ) : 0 ≤ outerReal4 u := by
    dsimp only [outerReal4]
    split_ifs with hu
    · refine mul_nonneg ?_ (integral_nonneg fun n => ?_)
      · change 0 ≤ (|u 0| ^ ((3 : ℝ) / 2) * |u 1| ^ ((1 : ℝ) / 2) *
            |u 2| ^ (-(1 : ℝ) / 2) * |(1 : ℝ) * (u 0 * u 1 * u 2)⁻¹| ^ (-(3 : ℝ) / 2)) /
            |u 0 * u 1 * u 2|
        positivity
      · dsimp only [innerReal4]; rw [dite_eq_left hu]; exact witnessRealExt4_nonneg _
    · exact le_refl (0 : ℝ)
  have h1 : (∫ _ in Bu4, (((1 : ℝ) / 16) * volume.real Bn4) ∂volume) ≤
      ∫ u in Bu4, outerReal4 u :=
    setIntegral_mono_on (integrableOn_const hBu_vol.2.ne) outerReal4_integrable.integrableOn
      hBu_meas (fun _ hu => outerReal4_lb_on_Bu hu)
  have h2 : (∫ u in Bu4, outerReal4 u) ≤ ∫ u : Fin 3 → ℝ, outerReal4 u :=
    setIntegral_le_integral outerReal4_integrable (Filter.Eventually.of_forall houter_nonneg)
  rw [setIntegral_const, smul_eq_mul] at h1
  have hpos : 0 < volume.real Bu4 * (((1 : ℝ) / 16) * volume.real Bn4) :=
    mul_pos hBu_vol.1 (mul_pos (by norm_num) hBn_pos)
  exact (lt_of_lt_of_le hpos (h1.trans h2)).ne'

/-- **Clause (1) of `Claim.gl4_beyond_endoscopy_isolation`**:
There exists an admissible smooth compactly-supported-mod-`Z_+` archimedean test function
`f_∞ ∈ C_c^∞(Z_+ \ GL_4(ℝ))` with non-zero trivial and principal-series traces. -/
theorem exists_admissibleArchTest4_nonzero_traces :
    ∃ f_inf : RealGL4 → ℂ,
      IsAdmissibleArchTest4 f_inf ∧
      archTrivialTrace4 f_inf ≠ 0 ∧
      archPrincipalSeriesTrace4 f_inf ≠ 0 :=
  ⟨witnessArchTest4,
   witnessArchTest4_isAdmissible,
   archTrivialTrace4_witness_ne_zero,
   archPrincipalSeriesTrace4_witness_ne_zero⟩

end
end TruthMines.Results.GL4BeyondEndoscopy
