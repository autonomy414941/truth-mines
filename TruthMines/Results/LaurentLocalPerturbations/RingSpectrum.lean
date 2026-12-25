module

public import TruthMines.Results.LaurentLocalPerturbations.ToeplitzSpectrum
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Spectra of the Perturbed Periodic Sections

For `a(z) = z + z⁻¹ / 4` and the defect `isolatingDefect`, which cuts the four bonds of site `1` and
puts `9 / 8` on its diagonal, the perturbed periodic section `A_N = C_N(a) + P_N K P_N` with
`N = n + 4 ≥ 4` is permutation similar to the block diagonal matrix `T_{N-1}(a) ⊕ [9 / 8]`:
removing site `1` from the ring leaves the path `2, 3, …, N - 1, 0`. Hence

  `σ(A_N) = σ(T_{N-1}(a)) ∪ {9 / 8}`.
-/

@[expose] public section

set_option autoImplicit false

open Set

namespace TruthMines.Results.LaurentLocalPerturbations

/-! ## Block diagonal spectra -/

section BlockSpectrum

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

theorem spectrum_fromBlocks_zero (A : Matrix n n ℂ) (D : Matrix m m ℂ) :
    spectrum ℂ (Matrix.fromBlocks A 0 0 D) = spectrum ℂ A ∪ spectrum ℂ D := by
  ext μ
  have hblk : algebraMap ℂ (Matrix (n ⊕ m) (n ⊕ m) ℂ) μ - Matrix.fromBlocks A 0 0 D =
      Matrix.fromBlocks (algebraMap ℂ (Matrix n n ℂ) μ - A) 0 0
        (algebraMap ℂ (Matrix m m ℂ) μ - D) := by
    ext (i | i) (j | j) <;> simp [Matrix.algebraMap_matrix_apply]
  rw [Set.mem_union, mem_spectrum_matrix_iff_det, mem_spectrum_matrix_iff_det,
    mem_spectrum_matrix_iff_det, hblk, Matrix.det_fromBlocks_zero₂₁, mul_eq_zero]

end BlockSpectrum

/-- The `1 × 1` block `[9 / 8]` of the isolated site. -/
noncomputable def isolatedBlock : Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.of fun _ _ => 9 / 8

theorem spectrum_isolatedBlock : spectrum ℂ isolatedBlock = {9 / 8} := by
  ext μ
  rw [mem_spectrum_matrix_iff_det, Matrix.det_unique, Set.mem_singleton_iff]
  simp [isolatedBlock, Matrix.algebraMap_matrix_apply, sub_eq_zero]

/-! ## Entries of the perturbed periodic section -/

theorem int_dvd_iff_of_lt {N x : ℤ} (hN : 0 < N) (h1 : -2 * N < x) (h2 : x < 2 * N) :
    N ∣ x ↔ x = 0 ∨ x = N ∨ x = -N := by
  constructor
  · rintro ⟨c, rfl⟩
    have hc1 : -2 < c := by nlinarith
    have hc2 : c < 2 := by nlinarith
    interval_cases c <;> omega
  · rintro (h | h | h) <;> subst h <;> simp

theorem ringSection_apply (n : ℕ) (p q : Fin (n + 4)) :
    ringSection ellipseSymbol isolatingDefect (n + 4) p q =
      (if ((p : ℕ) : ℤ) - (q : ℕ) = 1 ∨ ((p : ℕ) : ℤ) - (q : ℕ) = 1 - ((n : ℤ) + 4)
        then 1 else 0) +
      (if ((p : ℕ) : ℤ) - (q : ℕ) = -1 ∨ ((p : ℕ) : ℤ) - (q : ℕ) = (n : ℤ) + 3
        then 1 / 4 else 0) +
      (if (p : ℕ) < 3 ∧ (q : ℕ) < 3 then isolatingEntry p q else 0) := by
  have hp := p.isLt
  have hq := q.isLt
  have hd1 : ((n + 4 : ℕ) : ℤ) ∣ ((p : ℕ) : ℤ) - (q : ℕ) - 1 ↔
      (((p : ℕ) : ℤ) - (q : ℕ) = 1 ∨ ((p : ℕ) : ℤ) - (q : ℕ) = 1 - ((n : ℤ) + 4)) := by
    rw [int_dvd_iff_of_lt (by positivity) (by push_cast; omega) (by push_cast; omega)]
    push_cast
    omega
  have hd2 : ((n + 4 : ℕ) : ℤ) ∣ ((p : ℕ) : ℤ) - (q : ℕ) - -1 ↔
      (((p : ℕ) : ℤ) - (q : ℕ) = -1 ∨ ((p : ℕ) : ℤ) - (q : ℕ) = (n : ℤ) + 3) := by
    rw [int_dvd_iff_of_lt (by positivity) (by push_cast; omega) (by push_cast; omega)]
    push_cast
    omega
  unfold ringSection circulantSection compressDefect isolatingDefect ellipseSymbol
  simp only [Matrix.add_apply, Matrix.of_apply, dite_eq_ite]
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp only [ite_add_ite, add_zero]),
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  simp only [hd1, hd2]

/-! ## Removing the isolated site from the ring -/

/-- The ring site of the `t`-th path vertex: the path runs `2, 3, …, n + 3, 0`. -/
def ringPathSite (n : ℕ) (t : Fin (n + 3)) : Fin (n + 4) :=
  ⟨if (t : ℕ) + 2 < n + 4 then (t : ℕ) + 2 else (t : ℕ) + 2 - (n + 4), by
    have := t.isLt
    split_ifs <;> omega⟩

theorem ringPathSite_val (n : ℕ) (t : Fin (n + 3)) :
    ((ringPathSite n t : Fin (n + 4)) : ℕ) = if (t : ℕ) < n + 2 then (t : ℕ) + 2 else 0 := by
  have := t.isLt
  unfold ringPathSite
  simp only
  split_ifs <;> omega

/-- The relabelling of the ring sites: path vertices first, then the isolated site `1`. -/
def ringSite (n : ℕ) : Fin (n + 3) ⊕ Fin 1 → Fin (n + 4)
  | Sum.inl t => ringPathSite n t
  | Sum.inr _ => ⟨1, by omega⟩

theorem ringSite_bijective (n : ℕ) : Function.Bijective (ringSite n) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]⟩
  rintro (a | a) (b | b) h
  · have ha := a.isLt
    have hb := b.isLt
    simp only [ringSite, ringPathSite, Fin.ext_iff] at h
    congr 1
    ext
    split_ifs at h <;> omega
  · have ha := a.isLt
    simp only [ringSite, ringPathSite, Fin.ext_iff] at h
    exfalso
    split_ifs at h <;> omega
  · have hb := b.isLt
    simp only [ringSite, ringPathSite, Fin.ext_iff] at h
    exfalso
    split_ifs at h <;> omega
  · congr 1
    exact Subsingleton.elim _ _

/-- In the path labelling, `A_{n+4}` is the block diagonal matrix `T_{n+3}(a) ⊕ [9 / 8]`. -/
theorem ringSection_submatrix (n : ℕ) :
    (ringSection ellipseSymbol isolatingDefect (n + 4)).submatrix (ringSite n) (ringSite n) =
      Matrix.fromBlocks (toeplitzSection ellipseSymbol (n + 3)) 0 0 isolatedBlock := by
  ext (a | a) (b | b)
  · have ha := a.isLt
    have hb := b.isLt
    simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, ringSite, ringSection_apply,
      ringPathSite, toeplitzSection, Matrix.of_apply, ellipseSymbol_apply, isolatingEntry]
    split_ifs <;> first | (exfalso; omega) | norm_num
  · have ha := a.isLt
    simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, ringSite, ringSection_apply,
      ringPathSite_val, isolatingEntry, Matrix.zero_apply, Nat.cast_ite, Nat.cast_add,
      Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
    split_ifs <;> (try simp only [and_false, or_false, and_true, true_or,
      not_true_eq_false, not_false_eq_true] at *) <;> first | (exfalso; omega) | norm_num
  · have hb := b.isLt
    simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, ringSite, ringSection_apply,
      ringPathSite_val, isolatingEntry, Matrix.zero_apply, Nat.cast_ite, Nat.cast_add,
      Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
    split_ifs <;> (try simp only [and_false, true_and, and_true, true_or,
      not_true_eq_false, not_false_eq_true] at *) <;> first | (exfalso; omega) | norm_num
  · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, ringSite, ringSection_apply,
      isolatingEntry, isolatedBlock, Matrix.of_apply, Nat.cast_one, sub_self]
    split_ifs <;> (try simp only [false_or, and_true, not_true_eq_false] at *) <;> first | (exfalso; omega) | norm_num

/-- The spectrum of the perturbed periodic section: `σ(A_{n+4}) = σ(T_{n+3}(a)) ∪ {9 / 8}`. -/
theorem spectrum_ringSection (n : ℕ) :
    spectrum ℂ (ringSection ellipseSymbol isolatingDefect (n + 4)) =
      spectrum ℂ (toeplitzSection ellipseSymbol (n + 3)) ∪ {9 / 8} := by
  let e : Fin (n + 4) ≃ Fin (n + 3) ⊕ Fin 1 :=
    (Equiv.ofBijective _ (ringSite_bijective n)).symm
  have hre : Matrix.reindexAlgEquiv ℂ ℂ e (ringSection ellipseSymbol isolatingDefect (n + 4)) =
      Matrix.fromBlocks (toeplitzSection ellipseSymbol (n + 3)) 0 0 isolatedBlock := by
    rw [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply]
    exact ringSection_submatrix n
  rw [← AlgEquiv.spectrum_eq (Matrix.reindexAlgEquiv ℂ ℂ e), hre, spectrum_fromBlocks_zero,
    spectrum_isolatedBlock]

end TruthMines.Results.LaurentLocalPerturbations
