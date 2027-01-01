module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten

/-! # The projected Hermitian frame in the special unitary Lie algebra

The completeness contractions used in the finite-N Makeenko–Migdal equation;
see Shen–Smith–Zhu, EJP (2024), DOI 10.1214/24-EJP1090, (4.2)–(4.3).
Projection of the existing Hilbert–Schmidt orthonormal Hermitian basis is a
tight frame for the traceless part, so the scalar trace correction is exact. -/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped BigOperators Matrix
open Matrix Complex Finset
namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonLoopEquation

open TruthMines.Core.LinearAlgebra

variable {N : ℕ}

abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℂ

/-- Project the canonical Hermitian frame onto the traceless Hermitian subspace. -/
def tracelessFrame (a : Fin N × Fin N) : Mat N :=
  hermitianBasis N a - ((hermitianBasis N a).trace / (N : ℂ)) • 1

/-- The corresponding skew-Hermitian frame in the Lie algebra of SU(N). -/
def generator (a : Fin N × Fin N) : Mat N := Complex.I • tracelessFrame a

theorem tracelessFrame_hermitian (a : Fin N × Fin N) :
    (tracelessFrame a).IsHermitian := by
  unfold tracelessFrame
  have hstar : star ((hermitianBasis N a).trace / (N : ℂ)) =
      (hermitianBasis N a).trace / (N : ℂ) := by
    rw [trace_hermitianBasis]
    split_ifs <;> simp
  rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, hstar,
    conjTranspose_one, (hermitianBasis_isHermitian N a).eq]

theorem tracelessFrame_trace (hN : 0 < N) (a : Fin N × Fin N) :
    (tracelessFrame a).trace = 0 := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  simp [tracelessFrame, trace_sub, trace_smul, trace_one, div_mul_cancel₀ _ hn]

theorem generator_skew (a : Fin N × Fin N) :
    (generator a)ᴴ = -generator a := by
  rw [generator, conjTranspose_smul, (tracelessFrame_hermitian a).eq]
  simp [neg_smul]

private theorem trace_expand (A : Mat N) :
    (∑ a : Fin N × Fin N, (hermitianBasis N a * A).trace • hermitianBasis N a) = A := by
  have h := hermitianBasis_expand N A
  simp_rw [hsInner, (hermitianBasis_isHermitian N _).eq] at h
  exact h.symm

private theorem trace_frame_sum :
    (∑ a : Fin N × Fin N, (hermitianBasis N a).trace • hermitianBasis N a) = (1 : Mat N) := by
  simpa using trace_expand (1 : Mat N)

private theorem trace_square_sum :
    (∑ a : Fin N × Fin N, (hermitianBasis N a).trace ^ 2) = (N : ℂ) := by
  have h := congrArg Matrix.trace (trace_frame_sum (N := N))
  simpa [Matrix.trace_sum, Matrix.trace_smul, pow_two, Matrix.trace_one] using h

private theorem hermitian_entry_complete (i j k l : Fin N) :
    (∑ a : Fin N × Fin N, hermitianBasis N a i j * hermitianBasis N a k l) =
      (1 : Mat N) i l * (1 : Mat N) k j := by
  have h := congrArg (fun A : Mat N => A i j) (trace_expand (Matrix.single l k (1 : ℂ)))
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace_mul_single, MulOpposite.op_one, one_smul] at h
  rw [show (∑ a : Fin N × Fin N, hermitianBasis N a i j * hermitianBasis N a k l) =
    ∑ a : Fin N × Fin N, hermitianBasis N a k l * hermitianBasis N a i j from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  rw [h]
  by_cases hil : i = l <;> by_cases hkj : k = j <;>
    simp [Matrix.one_apply, hil, hkj, eq_comm]

/-- Entrywise completeness with the trace removal, in the skew convention. -/
theorem generator_entry_complete (hN : 0 < N) (i j k l : Fin N) :
    (∑ a : Fin N × Fin N, generator a i j * generator a k l) =
      -(1 : Mat N) i l * (1 : Mat N) k j +
      (1 : Mat N) i j * (1 : Mat N) k l / (N : ℂ) := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have htrace (r s : Fin N) :
      (∑ a : Fin N × Fin N, (hermitianBasis N a).trace * hermitianBasis N a r s) =
        (1 : Mat N) r s := by
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
      congrArg (fun A : Mat N => A r s) (trace_frame_sum (N := N))
  calc
    _ = ∑ a : Fin N × Fin N,
        (-(hermitianBasis N a i j * hermitianBasis N a k l) +
          (hermitianBasis N a).trace * hermitianBasis N a i j * ((1 : Mat N) k l / (N : ℂ)) +
          (hermitianBasis N a).trace * hermitianBasis N a k l * ((1 : Mat N) i j / (N : ℂ)) -
          (hermitianBasis N a).trace ^ 2 *
            ((1 : Mat N) i j * (1 : Mat N) k l / (N : ℂ)^2)) := by
          apply Finset.sum_congr rfl
          intro a _
          simp only [generator, tracelessFrame, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
          rw [show Complex.I * (hermitianBasis N a i j -
              (hermitianBasis N a).trace / (N : ℂ) * (1 : Mat N) i j) *
              (Complex.I * (hermitianBasis N a k l -
              (hermitianBasis N a).trace / (N : ℂ) * (1 : Mat N) k l)) =
              (Complex.I*Complex.I) *
                ((hermitianBasis N a i j - (hermitianBasis N a).trace / (N : ℂ) *
                  (1 : Mat N) i j) *
                (hermitianBasis N a k l - (hermitianBasis N a).trace / (N : ℂ) *
                  (1 : Mat N) k l)) by ring, Complex.I_mul_I]
          ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.sum_mul, hermitian_entry_complete, htrace, trace_square_sum]
      field_simp
      ring

/-- The noncommutative special-unitary frame contraction. -/
theorem generator_sandwich (hN : 0 < N) (A : Mat N) :
    (∑ a : Fin N × Fin N, generator a * A * generator a) =
      -A.trace • (1 : Mat N) + (N : ℂ)⁻¹ • A := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  calc
    _ = ∑ k : Fin N, ∑ l : Fin N,
        (∑ a : Fin N × Fin N, generator a i l * generator a k j) * A l k := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _ := by
      simp only [generator_entry_complete hN, add_mul, Finset.sum_add_distrib,
        neg_mul]
      simp only [Matrix.one_apply, Matrix.trace, Matrix.diag_apply]
      simp [ite_mul, div_eq_mul_inv]

private theorem generator_expand (hN : 0 < N) (A : Mat N) :
    (∑ a : Fin N × Fin N, (generator a * A).trace • generator a) =
      -A + (A.trace / (N : ℂ)) • (1 : Mat N) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
    Matrix.neg_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  calc
    _ = ∑ k : Fin N, ∑ l : Fin N,
        (∑ a : Fin N × Fin N, generator a i j * generator a k l) * A l k := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    _ = _ := by
      simp only [generator_entry_complete hN, add_mul, Finset.sum_add_distrib,
        neg_mul]
      simp only [Matrix.one_apply]
      by_cases h : i = j
      · simp [h, div_eq_mul_inv, ← Finset.sum_mul, mul_comm]
      · simp [h]

/-- The double-trace special-unitary frame contraction. -/
theorem generator_trace_pair (hN : 0 < N) (A B : Mat N) :
    (∑ a : Fin N × Fin N, (generator a * A).trace * (generator a * B).trace) =
      -(A * B).trace + A.trace * B.trace / (N : ℂ) := by
  have h := congrArg (fun C : Mat N => (C * B).trace) (generator_expand hN A)
  simpa only [Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
    smul_eq_mul, add_mul, neg_mul, Matrix.trace_add, Matrix.trace_neg, one_mul,
    div_mul_eq_mul_div] using h

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonLoopEquation
