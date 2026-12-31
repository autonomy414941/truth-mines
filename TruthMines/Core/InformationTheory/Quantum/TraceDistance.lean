module

public import TruthMines.Core.InformationTheory.Quantum.Stinespring

/-!
# Trace Norm, Holevo–Helstrom Variational Duality, and Quantum Data-Processing Inequality

Shared formalization of the trace norm, trace distance, Holevo–Helstrom measurement duality, and
positive trace-preserving contractivity under the `quantum-many-body-info` Core track:
- Spectral characterization (`cfc_posPart_eq_spectral`, `cfc_negPart_eq_spectral`) of Mathlib's
  continuous-functional-calculus Jordan–Hahn parts `H⁺` and `H⁻`, positive spectral projector
  `hermitianPosProj`, and `hermitianSignUnitary`;
- Hermitian trace norm `hermitianTraceNorm hH = ∑ i, |λ_i(H)|`, unitary trace duality
  `max_{W ∈ U(ι)} Re ⟨W, H⟩_{HS} = ‖H‖_1`, triangle inequality, and unitary invariance;
- Trace distance `traceDistance ρ σ = ½ ‖ρ - σ‖_1` as a `[0, 1]`-bounded metric on
  `DensityMatrix ι`;
- **Holevo–Helstrom Variational Theorem (Helstrom 1969; Holevo 1973)**: for every quantum effect
  `0 ≤ P ≤ 1`, `Re ⟨P, ρ - σ⟩_{HS} ≤ traceDistance ρ σ`, with exact attainment at the spectral
  projector `hermitianPosProj` of `ρ - σ`;
- **Quantum Data-Processing Inequality (Ruskai 1994)**: every positive map preserves Hermiticity
  (`IsPositiveMap.isHermitian`), and every positive trace-preserving map (hence every CPTP
  `QuantumChannel`) contracts both `hermitianTraceNorm` and `traceDistance`
  (`hermitianTraceNorm_apply_le_of_positive_tracePreserving`,
  `traceDistance_mapPositiveTracePreserving_le`, `QuantumChannel.traceDistance_le`), yielding
  marginal contractivity under `partialTraceRight` and `partialTraceLeft`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder

namespace TruthMines.Core.InformationTheory.Quantum

open TruthMines.Core.LinearAlgebra

/-! ## Jordan–Hahn spectral decomposition and Hermitian trace norm -/

section JordanHahnAndTraceNorm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Spectral diagonalization of Mathlib's positive part `H⁺` for a Hermitian matrix `H`. -/
theorem cfc_posPart_eq_spectral {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    H⁺ = (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => ((max (hH.eigenvalues i) 0 : ℝ) : ℂ)) *
      (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  rw [CFC.posPart_def, cfcₙ_eq_cfc, hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

/-- Spectral diagonalization of Mathlib's negative part `H⁻` for a Hermitian matrix `H`. -/
theorem cfc_negPart_eq_spectral {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    H⁻ = (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => ((max (-hH.eigenvalues i) 0 : ℝ) : ℂ)) *
      (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  rw [CFC.negPart_def, cfcₙ_eq_cfc, hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

/-- Positive spectral projector `P_+ = U diag(1_{λ ≥ 0}) Uᴴ` of a Hermitian matrix `H`. -/
noncomputable def hermitianPosProj {H : Matrix ι ι ℂ} (hH : H.IsHermitian) : Matrix ι ι ℂ :=
  (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
    Matrix.diagonal (fun i => if 0 ≤ hH.eigenvalues i then (1 : ℂ) else 0) *
    (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ

/-- Spectral sign unitary `U diag(±1) Uᴴ ∈ U(ι)` attaining `⟨U_sgn, H⟩_{HS} = ‖H‖_1`. -/
noncomputable def hermitianSignUnitary {H : Matrix ι ι ℂ} (hH : H.IsHermitian) : Matrix ι ι ℂ :=
  (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
    Matrix.diagonal (fun i => if 0 ≤ hH.eigenvalues i then (1 : ℂ) else -1) *
    (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ

/-- Trace norm `‖H‖_1 = ∑_i |λ_i(H)|` of a Hermitian matrix `H`. -/
noncomputable def hermitianTraceNorm {H : Matrix ι ι ℂ} (hH : H.IsHermitian) : ℝ :=
  ∑ i : ι, |hH.eigenvalues i|

theorem trace_cfc_posPart {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (H⁺).trace = ∑ i : ι, ((max (hH.eigenvalues i) 0 : ℝ) : ℂ) := by
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hH.eigenvectorUnitary.2
  rw [cfc_posPart_eq_spectral hH, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, one_mul,
    Matrix.trace_diagonal]

theorem trace_cfc_negPart {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (H⁻).trace = ∑ i : ι, ((max (-hH.eigenvalues i) 0 : ℝ) : ℂ) := by
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hH.eigenvectorUnitary.2
  rw [cfc_negPart_eq_spectral hH, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, one_mul,
    Matrix.trace_diagonal]

theorem trace_posPart_add_trace_negPart {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (H⁺).trace + (H⁻).trace = (hermitianTraceNorm hH : ℂ) := by
  rw [trace_cfc_posPart hH, trace_cfc_negPart hH, ← Finset.sum_add_distrib]
  unfold hermitianTraceNorm
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_add]
  congr 1
  rcases le_or_gt 0 (hH.eigenvalues i) with hle | hgt
  · rw [max_eq_left hle, max_eq_right (by linarith), abs_of_nonneg hle, add_zero]
  · rw [max_eq_right hgt.le, max_eq_left (by linarith), abs_of_neg hgt, zero_add]

theorem hermitianSignUnitary_mem_unitaryGroup {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    hermitianSignUnitary hH ∈ Matrix.unitaryGroup ι ℂ := by
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUU_left : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hH.eigenvectorUnitary.2
  have hUU_right : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hH.eigenvectorUnitary.2
  let S : Matrix ι ι ℂ :=
    Matrix.diagonal (fun i => if 0 ≤ hH.eigenvalues i then (1 : ℂ) else -1)
  have hSH : Sᴴ = S := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases h0 : 0 ≤ hH.eigenvalues i <;> simp [S, h0]
    · simp [S, Matrix.diagonal, hij, Ne.symm hij]
  have hSS : S * S = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases h0 : 0 ≤ hH.eigenvalues i <;> simp [h0]
    · simp [Matrix.diagonal, hij]
  rw [Matrix.mem_unitaryGroup_iff']
  change (U * S * Uᴴ)ᴴ * (U * S * Uᴴ) = 1
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hSH]
  calc U * (S * Uᴴ) * (U * S * Uᴴ)
      = U * (S * (Uᴴ * U) * S) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (S * S) * Uᴴ := by rw [hUU_left, mul_one]
    _ = U * Uᴴ := by rw [hSS, mul_one]
    _ = 1 := hUU_right

/-- Unitary trace bound: `|Re ⟨W, H⟩_{HS}| ≤ ‖H‖_1` for every `W ∈ Matrix.unitaryGroup ι ℂ`. -/
theorem abs_re_hsInner_unitary_le_hermitianTraceNorm {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ) :
    |(hsInner W H).re| ≤ hermitianTraceNorm hH := by
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU : U ∈ Matrix.unitaryGroup ι ℂ := hH.eigenvectorUnitary.2
  have hU_inv : Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
    have hUU_r : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hU
    rw [Matrix.mem_unitaryGroup_iff']
    change (Uᴴ)ᴴ * Uᴴ = 1
    rwa [Matrix.conjTranspose_conjTranspose]
  let V : Matrix ι ι ℂ := Uᴴ * W * U
  have hV : V ∈ Matrix.unitaryGroup ι ℂ := by
    have h1 : Uᴴ * W ∈ Matrix.unitaryGroup ι ℂ := Submonoid.mul_mem _ hU_inv hW
    exact Submonoid.mul_mem _ h1 hU
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hstarU : (star hH.eigenvectorUnitary : Matrix ι ι ℂ) = Uᴴ := rfl
  rw [hstarU] at hspec
  let D : Matrix ι ι ℂ := Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hH.eigenvalues)
  have htr : hsInner W H = ∑ i : ι, star (V i i) * ((hH.eigenvalues i : ℝ) : ℂ) := by
    unfold hsInner
    calc (Wᴴ * H).trace
        = (Wᴴ * (U * D * Uᴴ)).trace := by rw [← hspec]
      _ = (Uᴴ * (Wᴴ * (U * D))).trace := by
          rw [← Matrix.mul_assoc (Wᴴ) (U * D) Uᴴ, Matrix.trace_mul_comm]
      _ = (Vᴴ * D).trace := by
          have hVH : Vᴴ = Uᴴ * Wᴴ * U := by
            simp [V, Matrix.conjTranspose_mul, Matrix.mul_assoc]
          rw [hVH]; simp only [Matrix.mul_assoc]
      _ = ∑ i : ι, star (V i i) * ((hH.eigenvalues i : ℝ) : ℂ) := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            D]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hj; simp [Matrix.diagonal, hj]
          · intro h; exact (h (Finset.mem_univ i)).elim
  have hre : (hsInner W H).re = ∑ i : ι, (star (V i i)).re * hH.eigenvalues i := by
    rw [htr, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  rw [hre]
  calc |∑ i : ι, (star (V i i)).re * hH.eigenvalues i|
      ≤ ∑ i : ι, |(star (V i i)).re * hH.eigenvalues i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ι, |(star (V i i)).re| * |hH.eigenvalues i| := by
        refine Finset.sum_congr rfl fun i _ => abs_mul _ _
    _ ≤ ∑ i : ι, 1 * |hH.eigenvalues i| := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have hcol : ∑ j : ι, ‖V j i‖ ^ 2 = 1 := unitary_col_normSq_sum hV i
        have hsq : ‖V i i‖ ^ 2 ≤ 1 := by
          rw [← hcol]
          exact Finset.single_le_sum (f := fun j => ‖V j i‖ ^ 2)
            (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        have hnorm : ‖V i i‖ ≤ 1 := by
          nlinarith [norm_nonneg (V i i)]
        calc |(star (V i i)).re| ≤ ‖star (V i i)‖ := Complex.abs_re_le_norm _
          _ = ‖V i i‖ := norm_star _
          _ ≤ 1 := hnorm
    _ = hermitianTraceNorm hH := by simp [hermitianTraceNorm]

/-- Exact attainment of unitary trace duality at `hermitianSignUnitary hH`. -/
theorem re_hsInner_signUnitary_eq_hermitianTraceNorm {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (hsInner (hermitianSignUnitary hH) H).re = hermitianTraceNorm hH := by
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hH.eigenvectorUnitary.2
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hstarU : (star hH.eigenvectorUnitary : Matrix ι ι ℂ) = Uᴴ := rfl
  rw [hstarU] at hspec
  let S : Matrix ι ι ℂ :=
    Matrix.diagonal (fun i => if 0 ≤ hH.eigenvalues i then (1 : ℂ) else -1)
  have hSH : Sᴴ = S := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases h0 : 0 ≤ hH.eigenvalues i <;> simp [S, h0]
    · simp [S, Matrix.diagonal, hij, Ne.symm hij]
  let D : Matrix ι ι ℂ := Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hH.eigenvalues)
  have hSD : S * D = Matrix.diagonal (fun i => ((|hH.eigenvalues i| : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Function.comp_apply]
      by_cases h0 : 0 ≤ hH.eigenvalues i
      · simp [h0, abs_of_nonneg h0]
      · have hneg : hH.eigenvalues i < 0 := lt_of_not_ge h0
        simp only [h0, ↓reduceIte, abs_of_neg hneg, Complex.ofReal_neg]
        change (-1 : ℂ) * ((hH.eigenvalues i : ℝ) : ℂ) = -((hH.eigenvalues i : ℝ) : ℂ)
        ring
    · simp [Matrix.diagonal, hij]
  have hEq : hsInner (hermitianSignUnitary hH) H = (hermitianTraceNorm hH : ℂ) := by
    unfold hsInner hermitianSignUnitary
    change ((U * S * Uᴴ)ᴴ * H).trace = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hSH]
    calc (U * (S * Uᴴ) * H).trace
        = (U * (S * Uᴴ) * (U * D * Uᴴ)).trace := by rw [← hspec]
      _ = (U * (S * (Uᴴ * U) * D) * Uᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (U * (S * D) * Uᴴ).trace := by rw [hUU, mul_one]
      _ = (S * D).trace := by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, one_mul]
      _ = (hermitianTraceNorm hH : ℂ) := by
          rw [hSD, Matrix.trace_diagonal, hermitianTraceNorm, Complex.ofReal_sum]
  rw [hEq, Complex.ofReal_re]

theorem hermitianTraceNorm_nonneg {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    0 ≤ hermitianTraceNorm hH :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem hermitianTraceNorm_eq_zero_iff {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    hermitianTraceNorm hH = 0 ↔ H = 0 := by
  unfold hermitianTraceNorm
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _), ← hH.eigenvalues_eq_zero_iff,
    funext_iff]
  simp

/-- Triangle inequality for the Hermitian trace norm: `‖A + B‖_1 ≤ ‖A‖_1 + ‖B‖_1`. -/
theorem hermitianTraceNorm_add_le {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hermitianTraceNorm (hA.add hB) ≤ hermitianTraceNorm hA + hermitianTraceNorm hB := by
  let W := hermitianSignUnitary (hA.add hB)
  have hW : W ∈ Matrix.unitaryGroup ι ℂ := hermitianSignUnitary_mem_unitaryGroup (hA.add hB)
  calc hermitianTraceNorm (hA.add hB)
      = (hsInner W (A + B)).re := (re_hsInner_signUnitary_eq_hermitianTraceNorm (hA.add hB)).symm
    _ = (hsInner W A).re + (hsInner W B).re := by rw [hsInner_add_right, Complex.add_re]
    _ ≤ |(hsInner W A).re| + |(hsInner W B).re| := add_le_add (le_abs_self _) (le_abs_self _)
    _ ≤ hermitianTraceNorm hA + hermitianTraceNorm hB :=
        add_le_add (abs_re_hsInner_unitary_le_hermitianTraceNorm hA hW)
          (abs_re_hsInner_unitary_le_hermitianTraceNorm hB hW)

theorem hermitianTraceNorm_neg {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    hermitianTraceNorm hH.neg = hermitianTraceNorm hH := by
  let W₁ := hermitianSignUnitary hH.neg
  have hW₁ : W₁ ∈ Matrix.unitaryGroup ι ℂ := hermitianSignUnitary_mem_unitaryGroup hH.neg
  have hle1 : hermitianTraceNorm hH.neg ≤ hermitianTraceNorm hH := by
    calc hermitianTraceNorm hH.neg
        = (hsInner W₁ (-H)).re := (re_hsInner_signUnitary_eq_hermitianTraceNorm hH.neg).symm
      _ = -(hsInner W₁ H).re := by
          have : hsInner W₁ (-H) = -hsInner W₁ H := by
            simpa using hsInner_smul_right (-1 : ℂ) W₁ H
          rw [this, Complex.neg_re]
      _ ≤ |(hsInner W₁ H).re| := neg_le_abs _
      _ ≤ hermitianTraceNorm hH := abs_re_hsInner_unitary_le_hermitianTraceNorm hH hW₁
  let W₂ := hermitianSignUnitary hH
  have hW₂ : W₂ ∈ Matrix.unitaryGroup ι ℂ := hermitianSignUnitary_mem_unitaryGroup hH
  have hle2 : hermitianTraceNorm hH ≤ hermitianTraceNorm hH.neg := by
    calc hermitianTraceNorm hH
        = (hsInner W₂ H).re := (re_hsInner_signUnitary_eq_hermitianTraceNorm hH).symm
      _ = -(hsInner W₂ (-H)).re := by
          have : hsInner W₂ (-H) = -hsInner W₂ H := by
            simpa using hsInner_smul_right (-1 : ℂ) W₂ H
          rw [this, Complex.neg_re, neg_neg]
      _ ≤ |(hsInner W₂ (-H)).re| := neg_le_abs _
      _ ≤ hermitianTraceNorm hH.neg := abs_re_hsInner_unitary_le_hermitianTraceNorm hH.neg hW₂
  exact le_antisymm hle1 hle2

theorem hermitianTraceNorm_of_posSemidef {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    hermitianTraceNorm hA.isHermitian = (A.trace).re := by
  unfold hermitianTraceNorm
  rw [hA.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [abs_of_nonneg (hA.eigenvalues_nonneg i)]

theorem hermitianTraceNorm_conjUnitary {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    hermitianTraceNorm (by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, hH.eq, Matrix.mul_assoc] :
        (U * H * Uᴴ).IsHermitian) = hermitianTraceNorm hH := by
  set hUH : (U * H * Uᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hH.eq, Matrix.mul_assoc]
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  have hchar : (U * H * Uᴴ).charpoly = H.charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUU, one_mul]
  have heig : hUH.eigenvalues = hH.eigenvalues :=
    (hUH.eigenvalues_eq_eigenvalues_iff hH).mpr hchar
  unfold hermitianTraceNorm
  rw [heig]

end JordanHahnAndTraceNorm

/-! ## Trace distance, Holevo–Helstrom duality, and CPTP data-processing inequality -/

section TraceDistanceAndDataProcessing

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A quantum measurement effect `0 ≤ P ≤ 1` (`P` and `1 - P` are positive semidefinite). -/
def IsQuantumEffect (P : Matrix ι ι ℂ) : Prop :=
  P.PosSemidef ∧ (1 - P).PosSemidef

theorem hermitianPosProj_posSemidef {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (hermitianPosProj hH).PosSemidef := by
  unfold hermitianPosProj
  refine (Matrix.posSemidef_diagonal_iff.mpr fun i => ?_).mul_mul_conjTranspose_same _
  by_cases h0 : 0 ≤ hH.eigenvalues i <;> simp [h0]

theorem one_sub_hermitianPosProj_posSemidef {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (1 - hermitianPosProj hH).PosSemidef := by
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUU_right : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hH.eigenvectorUnitary.2
  have hEq :
      (1 : Matrix ι ι ℂ) - hermitianPosProj hH =
        U * Matrix.diagonal (fun i => if 0 ≤ hH.eigenvalues i then (0 : ℂ) else 1) * Uᴴ := by
    unfold hermitianPosProj
    calc (1 : Matrix ι ι ℂ) -
            U * Matrix.diagonal (fun i => if 0 ≤ hH.eigenvalues i then (1 : ℂ) else 0) * Uᴴ
        = U * 1 * Uᴴ -
            U * Matrix.diagonal (fun i => if 0 ≤ hH.eigenvalues i then (1 : ℂ) else 0) * Uᴴ := by
            rw [mul_one, hUU_right]
      _ = U * (1 - Matrix.diagonal (fun i => if 0 ≤ hH.eigenvalues i then (1 : ℂ) else 0)) * Uᴴ := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = U * Matrix.diagonal (fun i => if 0 ≤ hH.eigenvalues i then (0 : ℂ) else 1) * Uᴴ := by
            congr 2
            ext i j
            by_cases hij : i = j
            · subst hij
              by_cases h0 : 0 ≤ hH.eigenvalues i <;> simp [h0]
            · simp [Matrix.diagonal, hij]
  rw [hEq]
  refine (Matrix.posSemidef_diagonal_iff.mpr fun i => ?_).mul_mul_conjTranspose_same _
  by_cases h0 : 0 ≤ hH.eigenvalues i <;> simp [h0]

theorem isQuantumEffect_hermitianPosProj {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    IsQuantumEffect (hermitianPosProj hH) :=
  ⟨hermitianPosProj_posSemidef hH, one_sub_hermitianPosProj_posSemidef hH⟩

theorem hermitianPosProj_mul_self {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    hermitianPosProj hH * hermitianPosProj hH = hermitianPosProj hH := by
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hH.eigenvectorUnitary.2
  let P₀ : Matrix ι ι ℂ := Matrix.diagonal (fun i => if 0 ≤ hH.eigenvalues i then (1 : ℂ) else 0)
  have hP₀ : P₀ * P₀ = P₀ := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases h0 : 0 ≤ hH.eigenvalues i <;> simp [P₀, h0]
    · simp [P₀, Matrix.diagonal, hij]
  unfold hermitianPosProj
  calc U * P₀ * Uᴴ * (U * P₀ * Uᴴ)
      = U * (P₀ * (Uᴴ * U) * P₀) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * P₀ * Uᴴ := by rw [hUU, mul_one, hP₀]

theorem hsInner_hermitianPosProj_eq_trace_posPart {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    hsInner (hermitianPosProj hH) H = (H⁺).trace := by
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hH.eigenvectorUnitary.2
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hstarU : (star hH.eigenvectorUnitary : Matrix ι ι ℂ) = Uᴴ := rfl
  rw [hstarU] at hspec
  let P₀ : Matrix ι ι ℂ := Matrix.diagonal (fun i => if 0 ≤ hH.eigenvalues i then (1 : ℂ) else 0)
  let D : Matrix ι ι ℂ := Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hH.eigenvalues)
  have hP₀H : P₀ᴴ = P₀ := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases h0 : 0 ≤ hH.eigenvalues i <;> simp [P₀, h0]
    · simp [P₀, Matrix.diagonal, hij, Ne.symm hij]
  have hPD : P₀ * D = Matrix.diagonal (fun i => ((max (hH.eigenvalues i) 0 : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Function.comp_apply]
      by_cases h0 : 0 ≤ hH.eigenvalues i
      · simp [h0]
      · have hle : hH.eigenvalues i ≤ 0 := (lt_of_not_ge h0).le
        simp [h0, max_eq_right hle]
    · simp [Matrix.diagonal, hij]
  unfold hsInner hermitianPosProj
  change ((U * P₀ * Uᴴ)ᴴ * H).trace = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hP₀H]
  calc (U * (P₀ * Uᴴ) * H).trace
      = (U * (P₀ * Uᴴ) * (U * D * Uᴴ)).trace := by rw [← hspec]
    _ = (U * (P₀ * (Uᴴ * U) * D) * Uᴴ).trace := by simp only [Matrix.mul_assoc]
    _ = (U * (P₀ * D) * Uᴴ).trace := by rw [hUU, mul_one]
    _ = (H⁺).trace := by rw [hPD, cfc_posPart_eq_spectral hH]

/-- Trace distance `D_tr(ρ, σ) = ½ ‖ρ - σ‖_1` between two finite-dimensional quantum states. -/
noncomputable def traceDistance (ρ σ : DensityMatrix ι) : ℝ :=
  (2 : ℝ)⁻¹ * hermitianTraceNorm (ρ.isHermitian.sub σ.isHermitian)

theorem traceDistance_nonneg (ρ σ : DensityMatrix ι) : 0 ≤ traceDistance ρ σ :=
  mul_nonneg (by norm_num) (hermitianTraceNorm_nonneg _)

@[simp]
theorem traceDistance_self (ρ : DensityMatrix ι) : traceDistance ρ ρ = 0 := by
  unfold traceDistance
  have h0 : hermitianTraceNorm (ρ.isHermitian.sub ρ.isHermitian) = 0 :=
    (hermitianTraceNorm_eq_zero_iff _).mpr (sub_self _)
  rw [h0, mul_zero]

theorem hermitianTraceNorm_congr {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) :
    hermitianTraceNorm hA = hermitianTraceNorm hB := by
  subst h; rfl

theorem traceDistance_eq_zero_iff (ρ σ : DensityMatrix ι) :
    traceDistance ρ σ = 0 ↔ ρ = σ := by
  unfold traceDistance
  rw [mul_eq_zero]
  simp only [inv_eq_zero, OfNat.ofNat_ne_zero, false_or, hermitianTraceNorm_eq_zero_iff,
    sub_eq_zero]
  exact ⟨DensityMatrix.ext, fun h => by rw [h]⟩

theorem traceDistance_symm (ρ σ : DensityMatrix ι) :
    traceDistance ρ σ = traceDistance σ ρ := by
  unfold traceDistance
  congr 1
  rw [← hermitianTraceNorm_neg (ρ.isHermitian.sub σ.isHermitian)]
  exact hermitianTraceNorm_congr _ _ (neg_sub _ _)

theorem traceDistance_triangle (ρ σ τ : DensityMatrix ι) :
    traceDistance ρ τ ≤ traceDistance ρ σ + traceDistance σ τ := by
  unfold traceDistance
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [hermitianTraceNorm_congr (ρ.isHermitian.sub τ.isHermitian)
      ((ρ.isHermitian.sub σ.isHermitian).add (σ.isHermitian.sub τ.isHermitian))
      (sub_add_sub_cancel _ _ _).symm]
  exact hermitianTraceNorm_add_le _ _

theorem traceDistance_le_one (ρ σ : DensityMatrix ι) :
    traceDistance ρ σ ≤ 1 := by
  unfold traceDistance
  have hle : hermitianTraceNorm (ρ.isHermitian.sub σ.isHermitian) ≤ 2 := by
    rw [hermitianTraceNorm_congr (ρ.isHermitian.sub σ.isHermitian)
        (ρ.isHermitian.add σ.isHermitian.neg) (sub_eq_add_neg _ _)]
    calc hermitianTraceNorm (ρ.isHermitian.add σ.isHermitian.neg)
        ≤ hermitianTraceNorm ρ.isHermitian + hermitianTraceNorm σ.isHermitian.neg :=
          hermitianTraceNorm_add_le _ _
      _ = hermitianTraceNorm ρ.isHermitian + hermitianTraceNorm σ.isHermitian := by
          rw [hermitianTraceNorm_neg]
      _ = (ρ.mat.trace).re + (σ.mat.trace).re := by
          rw [hermitianTraceNorm_of_posSemidef ρ.posSemidef,
            hermitianTraceNorm_of_posSemidef σ.posSemidef]
      _ = 2 := by rw [ρ.trace_one, σ.trace_one]; norm_num
  linarith

@[simp]
theorem traceDistance_conjUnitary (ρ σ : DensityMatrix ι)
    (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    traceDistance (ρ.conjUnitary U hU) (σ.conjUnitary U hU) = traceDistance ρ σ := by
  unfold traceDistance
  congr 1
  have hsub : (ρ.conjUnitary U hU).mat - (σ.conjUnitary U hU).mat =
      U * (ρ.mat - σ.mat) * Uᴴ := by
    change U * ρ.mat * Uᴴ - U * σ.mat * Uᴴ = U * (ρ.mat - σ.mat) * Uᴴ
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hermitianTraceNorm_congr _ _ hsub]
  exact hermitianTraceNorm_conjUnitary (ρ.isHermitian.sub σ.isHermitian) hU

theorem re_trace_posPart_sub_eq_traceDistance (ρ σ : DensityMatrix ι) :
    (((ρ.mat - σ.mat)⁺).trace).re = traceDistance ρ σ := by
  set Δ : Matrix ι ι ℂ := ρ.mat - σ.mat
  set hΔ : Δ.IsHermitian := ρ.isHermitian.sub σ.isHermitian
  have hdiff : (Δ⁺).trace - (Δ⁻).trace = 0 := by
    rw [← Matrix.trace_sub, CFC.posPart_sub_negPart Δ hΔ, Matrix.trace_sub, ρ.trace_one,
      σ.trace_one, sub_self]
  have hsum := trace_posPart_add_trace_negPart hΔ
  have hre_diff : ((Δ⁺).trace).re - ((Δ⁻).trace).re = 0 := by
    have := congrArg Complex.re hdiff
    simpa using this
  have hre_sum : ((Δ⁺).trace).re + ((Δ⁻).trace).re = hermitianTraceNorm hΔ := by
    have := congrArg Complex.re hsum
    simpa using this
  unfold traceDistance
  linarith

/-- **Holevo–Helstrom Variational Upper Bound (Helstrom 1969; Holevo 1973)**:
For every quantum measurement effect `0 ≤ P ≤ 1`, the bias `Re ⟨P, ρ - σ⟩_{HS}` is at most
`traceDistance ρ σ`. -/
theorem re_hsInner_effect_sub_le_traceDistance (ρ σ : DensityMatrix ι)
    {P : Matrix ι ι ℂ} (hP : IsQuantumEffect P) :
    (hsInner P (ρ.mat - σ.mat)).re ≤ traceDistance ρ σ := by
  set Δ : Matrix ι ι ℂ := ρ.mat - σ.mat
  set hΔ : Δ.IsHermitian := ρ.isHermitian.sub σ.isHermitian
  have hPos : (Δ⁺).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg Δ)
  have hNeg : (Δ⁻).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.negPart_nonneg Δ)
  have hdecomp : Δ = Δ⁺ - Δ⁻ := (CFC.posPart_sub_negPart Δ hΔ).symm
  have hneg_part : 0 ≤ (hsInner P (Δ⁻)).re :=
    (hsInner_posSemidef_nonneg hP.1 hNeg).1
  have hcomp_part : 0 ≤ (hsInner (1 - P) (Δ⁺)).re :=
    (hsInner_posSemidef_nonneg hP.2 hPos).1
  have h1_pos : (hsInner (1 : Matrix ι ι ℂ) (Δ⁺)).re = traceDistance ρ σ := by
    have htr : hsInner (1 : Matrix ι ι ℂ) (Δ⁺) = (Δ⁺).trace := by
      simp [hsInner]
    rw [htr, re_trace_posPart_sub_eq_traceDistance]
  have hsubL :
      (hsInner (1 - P) (Δ⁺)).re =
        (hsInner (1 : Matrix ι ι ℂ) (Δ⁺)).re - (hsInner P (Δ⁺)).re := by
    have hEq : (1 : Matrix ι ι ℂ) - P = 1 + (-1 : ℂ) • P := by
      ext i j; simp [sub_eq_add_neg]
    rw [hEq, hsInner_add_left, hsInner_smul_left]
    simp
    ring
  have hsubR :
      (hsInner P (Δ⁺ - Δ⁻)).re = (hsInner P (Δ⁺)).re - (hsInner P (Δ⁻)).re := by
    have hEq : Δ⁺ - Δ⁻ = Δ⁺ + (-1 : ℂ) • Δ⁻ := by
      ext i j; simp [sub_eq_add_neg]
    rw [hEq, hsInner_add_right, hsInner_smul_right]
    simp
    ring
  change (hsInner P Δ).re ≤ traceDistance ρ σ
  rw [hdecomp, hsubR]
  linarith

/-- **Holevo–Helstrom Variational Attainment (Helstrom 1969; Holevo 1973)**:
The positive spectral projector `P_+ = hermitianPosProj (ρ - σ)` is a valid quantum effect
attaining `Re ⟨P_+, ρ - σ⟩_{HS} = traceDistance ρ σ`. -/
theorem re_hsInner_posProj_sub_eq_traceDistance (ρ σ : DensityMatrix ι) :
    (hsInner (hermitianPosProj (ρ.isHermitian.sub σ.isHermitian)) (ρ.mat - σ.mat)).re =
      traceDistance ρ σ := by
  rw [hsInner_hermitianPosProj_eq_trace_posPart, re_trace_posPart_sub_eq_traceDistance]

omit [DecidableEq κ] in
/-- Every positive linear map between complex matrix algebras preserves Hermiticity. -/
theorem IsPositiveMap.isHermitian
    {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hPos : IsPositiveMap Φ)
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (Φ H).IsHermitian := by
  rw [← CFC.posPart_sub_negPart H hH, map_sub]
  exact (hPos (Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg H))).isHermitian.sub
    (hPos (Matrix.nonneg_iff_posSemidef.mp (CFC.negPart_nonneg H))).isHermitian

omit [DecidableEq ι] [DecidableEq κ] in
/-- Action of an arbitrary positive trace-preserving linear map on a `DensityMatrix`. -/
def DensityMatrix.mapPositiveTracePreserving
    (ρ : DensityMatrix ι) {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ}
    (hPos : IsPositiveMap Φ) (hTP : IsTracePreserving Φ) : DensityMatrix κ where
  mat := Φ ρ.mat
  posSemidef := hPos ρ.posSemidef
  trace_one := by rw [hTP ρ.mat, ρ.trace_one]

/-- **Trace-Norm Contractivity of Positive Trace-Preserving Maps (Ruskai 1994)**:
Every positive trace-preserving linear map `Φ : M_ι(ℂ) → M_κ(ℂ)` satisfies `‖Φ(H)‖_1 ≤ ‖H‖_1`
on Hermitian matrices. -/
theorem hermitianTraceNorm_apply_le_of_positive_tracePreserving
    {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ}
    (hPos : IsPositiveMap Φ) (hTP : IsTracePreserving Φ)
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    hermitianTraceNorm (hPos.isHermitian hH) ≤ hermitianTraceNorm hH := by
  have hP : (Φ (H⁺)).PosSemidef := hPos (Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg H))
  have hN : (Φ (H⁻)).PosSemidef := hPos (Matrix.nonneg_iff_posSemidef.mp (CFC.negPart_nonneg H))
  have hdecomp : Φ H = Φ (H⁺) + (-Φ (H⁻)) := by
    calc Φ H = Φ (H⁺ - H⁻) := by rw [CFC.posPart_sub_negPart H hH]
      _ = Φ (H⁺) - Φ (H⁻) := map_sub Φ _ _
      _ = Φ (H⁺) + (-Φ (H⁻)) := sub_eq_add_neg _ _
  have hsum_norm :
      ((H⁺).trace).re + ((H⁻).trace).re = hermitianTraceNorm hH := by
    have := congrArg Complex.re (trace_posPart_add_trace_negPart hH)
    simpa using this
  rw [hermitianTraceNorm_congr (hPos.isHermitian hH) (hP.isHermitian.add hN.isHermitian.neg)
      hdecomp]
  calc hermitianTraceNorm (hP.isHermitian.add hN.isHermitian.neg)
      ≤ hermitianTraceNorm hP.isHermitian + hermitianTraceNorm hN.isHermitian.neg :=
        hermitianTraceNorm_add_le _ _
    _ = hermitianTraceNorm hP.isHermitian + hermitianTraceNorm hN.isHermitian := by
        rw [hermitianTraceNorm_neg]
    _ = ((Φ (H⁺)).trace).re + ((Φ (H⁻)).trace).re := by
        rw [hermitianTraceNorm_of_posSemidef hP, hermitianTraceNorm_of_posSemidef hN]
    _ = ((H⁺).trace).re + ((H⁻).trace).re := by
        rw [hTP (H⁺), hTP (H⁻)]
    _ = hermitianTraceNorm hH := hsum_norm

/-- **Trace-Distance Contractivity of Positive Trace-Preserving Maps (Ruskai 1994)**:
Every positive trace-preserving linear map contracts trace distance between quantum states. -/
theorem traceDistance_mapPositiveTracePreserving_le
    {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ}
    (hPos : IsPositiveMap Φ) (hTP : IsTracePreserving Φ)
    (ρ σ : DensityMatrix ι) :
    traceDistance (ρ.mapPositiveTracePreserving hPos hTP)
      (σ.mapPositiveTracePreserving hPos hTP) ≤ traceDistance ρ σ := by
  unfold traceDistance
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [hermitianTraceNorm_congr
      ((ρ.mapPositiveTracePreserving hPos hTP).isHermitian.sub
        (σ.mapPositiveTracePreserving hPos hTP).isHermitian)
      (hPos.isHermitian (ρ.isHermitian.sub σ.isHermitian))
      (map_sub Φ ρ.mat σ.mat).symm]
  exact hermitianTraceNorm_apply_le_of_positive_tracePreserving hPos hTP
    (ρ.isHermitian.sub σ.isHermitian)

/-- Every CPTP `QuantumChannel` contracts the Hermitian trace norm: `‖Φ(H)‖_1 ≤ ‖H‖_1`. -/
theorem QuantumChannel.hermitianTraceNorm_le (Φ : QuantumChannel ι κ)
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    hermitianTraceNorm (Φ.isHermitian hH) ≤ hermitianTraceNorm hH :=
  hermitianTraceNorm_apply_le_of_positive_tracePreserving Φ.isPositiveMap Φ.tp hH

/-- **Quantum Data-Processing Inequality for Trace Distance (Ruskai 1994)**:
Every CPTP quantum channel contracts trace distance between quantum states:
`D_tr(Φ(ρ), Φ(σ)) ≤ D_tr(ρ, σ)`. -/
theorem QuantumChannel.traceDistance_le (Φ : QuantumChannel ι κ)
    (ρ σ : DensityMatrix ι) :
    traceDistance (Φ.applyDensity ρ) (Φ.applyDensity σ) ≤ traceDistance ρ σ :=
  traceDistance_mapPositiveTracePreserving_le Φ.isPositiveMap Φ.tp ρ σ

/-- Partial trace over the right subsystem contracts trace distance:
`D_tr(Tr_B(ρ_{AB}), Tr_B(σ_{AB})) ≤ D_tr(ρ_{AB}, σ_{AB})`. -/
theorem traceDistance_marginalLeft_le (ρ σ : DensityMatrix (ι × κ)) :
    traceDistance ρ.marginalLeft σ.marginalLeft ≤ traceDistance ρ σ :=
  (QuantumChannel.ofPartialTraceRight ι κ).traceDistance_le ρ σ

/-- Partial trace over the left subsystem contracts trace distance:
`D_tr(Tr_A(ρ_{AB}), Tr_A(σ_{AB})) ≤ D_tr(ρ_{AB}, σ_{AB})`. -/
theorem traceDistance_marginalRight_le (ρ σ : DensityMatrix (ι × κ)) :
    traceDistance ρ.marginalRight σ.marginalRight ≤ traceDistance ρ σ :=
  (QuantumChannel.ofPartialTraceLeft ι κ).traceDistance_le ρ σ

end TraceDistanceAndDataProcessing

end TruthMines.Core.InformationTheory.Quantum
