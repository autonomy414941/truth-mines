module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TruthMines.Core.LinearAlgebra.Unitary
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.PlaquetteLinearization
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNHaar
import TruthMines.Core.Analysis.MatrixSmoothness.Basic

/-!
# Flat-Vector-Space `𝔰𝔲(N)` Exponential Chart and Quadratic `SU(N)` Haar Jacobian

Constructs an explicit `(N² - 1)`-dimensional Hilbert–Schmidt orthonormal basis of the traceless
Hermitian Lie algebra `𝔰𝔲(N)`, proves local homeomorphism bijectivity (`Continuous Φ_inv`) of the
matrix exponential chart `sunExpCoord` onto an open neighborhood `V_chart` of `1 ∈ SU(N)` via the
flat Inverse Function Theorem and strict differentiability of `Matrix.det` at `1`, and establishes
(`exists_sunHaar_localChart`) the local `SU(N)` Haar Lebesgue density representation
`c_haar * j_haar(x)` on `{x | ∑ a, x_a² < r_chart²}` with a continuous factor `j_haar` satisfying
local bounds `1 / 2 ≤ j_haar(x) ≤ 3 / 2`, evenness `j_haar(-x) = j_haar(x)`, and quadratic bound
`|j_haar(x) - 1| ≤ C_jac * ∑ a, x_a²`, together with the Frobenius small-ball Haar lower bound
`sunHaar_hsNormSq_ball_ge`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

open TruthMines.Core.MeasureTheory.GaugeTheory

open MeasureTheory Filter Topology Set Finset Matrix
open scoped BigOperators Matrix ENNReal

/-! ## Section 1: Explicit `(N² - 1)`-Element Orthonormal `𝔰𝔲(N)` Basis and Coordinate Map -/

/-- Index type for the `(N² - 1)`-element Hilbert–Schmidt orthonormal basis of traceless Hermitian
`N × N` matrices: `N (N - 1)` off-diagonal elements of `TruthMines.Core.LinearAlgebra.hermitianBasis N` together
with `N - 1` generalized Gell-Mann Cartan diagonal matrices. -/
abbrev SUBasisIdx (N : ℕ) :=
  {α : Fin N × Fin N // α.1 ≠ α.2} ⊕ Fin (N - 1)

theorem card_suBasisIdx {N : ℕ} (hN : 1 ≤ N) :
    Fintype.card (SUBasisIdx N) = N ^ 2 - 1 := by
  rw [Fintype.card_sum, Fintype.card_fin]
  have hdiag : (Finset.univ.filter (fun α : Fin N × Fin N => α.1 = α.2)).card = N := by
    trans (Finset.univ : Finset (Fin N)).card
    · refine Finset.card_bij (fun α _ => α.1)
        (fun _ _ => Finset.mem_univ _)
        (fun α₁ h₁ α₂ h₂ h => ?_)
        (fun i _ => ⟨(i, i), by simp, rfl⟩)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact Prod.ext h (h₁.symm.trans (h.trans h₂))
    · simp
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin N × Fin N))) (p := fun α : Fin N × Fin N => α.1 = α.2)
  rw [hdiag, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hpart
  have hoff : Fintype.card {α : Fin N × Fin N // α.1 ≠ α.2} = N * N - N := by
    rw [Fintype.card_subtype]
    simp only [ne_eq] at hpart ⊢
    omega
  rw [hoff, sq]
  have hN_le : N ≤ N * N := Nat.le_mul_self N
  omega

/-- Real diagonal entries of the `k`-th generalized Gell-Mann Cartan generator (`0 ≤ k < N - 1`):
`((m + 1)(m + 2))^{-1/2} * (1, …, 1, -(m + 1), 0, …, 0)` with `m = k.1`. -/
noncomputable def suCartanDiag (N : ℕ) (k : Fin (N - 1)) (r : Fin N) : ℝ :=
  let m := k.1
  let s := (Real.sqrt (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)))⁻¹
  if r.1 ≤ m then s
  else if r.1 = m + 1 then -(((m + 1 : ℕ) : ℝ) * s)
  else 0

/-- The `k`-th generalized Gell-Mann Cartan diagonal Hermitian matrix in `M_N(ℂ)`. -/
noncomputable def suCartan (N : ℕ) (k : Fin (N - 1)) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun r => (suCartanDiag N k r : ℂ))

private theorem suCartan_isHermitian (N : ℕ) (k : Fin (N - 1)) :
    (suCartan N k).IsHermitian := by
  ext r s
  by_cases hrs : r = s
  · subst hrs; simp [suCartan]
  · simp [suCartan, Matrix.diagonal_apply_ne _ hrs, Matrix.diagonal_apply_ne _ (Ne.symm hrs)]

private theorem sum_suCartanDiag_eq_zero (N : ℕ) (k : Fin (N - 1)) :
    (∑ r : Fin N, suCartanDiag N k r) = 0 := by
  have hkN : k.1 + 1 < N := by omega
  let s : ℝ := (Real.sqrt (((k.1 + 1 : ℕ) : ℝ) * ((k.1 + 2 : ℕ) : ℝ)))⁻¹
  let S_le : Finset (Fin N) := Finset.univ.filter (fun r : Fin N => r.1 ≤ k.1)
  let r_next : Fin N := ⟨k.1 + 1, hkN⟩
  have hr_not_le : r_next ∉ S_le := by simp [S_le, r_next]
  have hcard_le : S_le.card = k.1 + 1 := by
    trans (Finset.range (k.1 + 1)).card
    · refine Finset.card_bij (fun r _ => r.1)
        (fun r hr => by
          simp only [S_le, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
        (fun r₁ _ r₂ _ h => Fin.ext h)
        (fun j hj => ⟨⟨j, Nat.lt_trans (Finset.mem_range.mp hj) hkN⟩,
          by simp [S_le, Nat.le_of_lt_succ (Finset.mem_range.mp hj)], rfl⟩)
    · exact Finset.card_range _
  have hsplit : (∑ r : Fin N, suCartanDiag N k r) =
      (∑ r ∈ insert r_next S_le, suCartanDiag N k r) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
    simp only [Finset.mem_insert, S_le, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or] at hr
    have h1 : ¬ r.1 ≤ k.1 := hr.2
    have h2 : r.1 ≠ k.1 + 1 := fun h => hr.1 (Fin.ext h)
    simp [suCartanDiag, h1, h2]
  rw [hsplit, Finset.sum_insert hr_not_le]
  have h1 : suCartanDiag N k r_next = -(((k.1 + 1 : ℕ) : ℝ) * s) := by
    have hnot : ¬ (k.1 + 1 ≤ k.1) := by omega
    simp [suCartanDiag, r_next, s, hnot]
  have h2 : (∑ r ∈ S_le, suCartanDiag N k r) = ((k.1 + 1 : ℕ) : ℝ) * s := by
    have hcongr : ∀ r ∈ S_le, suCartanDiag N k r = s := fun r hr => by
      simp only [S_le, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      simp [suCartanDiag, s, hr]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcard_le, nsmul_eq_mul]
  rw [h1, h2]
  ring

private theorem suCartan_trace_eq_zero (N : ℕ) (k : Fin (N - 1)) :
    (suCartan N k).trace = 0 := by
  unfold suCartan
  rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, sum_suCartanDiag_eq_zero, Complex.ofReal_zero]

private theorem hsInner_suCartan (N : ℕ) (k₁ k₂ : Fin (N - 1)) :
    TruthMines.Core.LinearAlgebra.hsInner (suCartan N k₁) (suCartan N k₂) = if k₁ = k₂ then 1 else 0 := by
  have hdiag_inner : TruthMines.Core.LinearAlgebra.hsInner (suCartan N k₁) (suCartan N k₂) =
      ((∑ r : Fin N, suCartanDiag N k₁ r * suCartanDiag N k₂ r : ℝ) : ℂ) := by
    rw [TruthMines.Core.LinearAlgebra.hsInner_eq_sum]
    push_cast
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single r]
    · simp [suCartan]
    · intro j _ hj
      simp [suCartan, Matrix.diagonal_apply_ne _ (Ne.symm hj)]
    · intro h; exact (h (Finset.mem_univ r)).elim
  rw [hdiag_inner]
  rcases lt_trichotomy k₁.1 k₂.1 with hlt | heq | hgt
  · have hne : k₁ ≠ k₂ := fun h => ne_of_lt hlt (congrArg Fin.val h)
    simp only [hne, ↓reduceIte]
    let s₂ : ℝ := (Real.sqrt (((k₂.1 + 1 : ℕ) : ℝ) * ((k₂.1 + 2 : ℕ) : ℝ)))⁻¹
    have hterm : ∀ r : Fin N, suCartanDiag N k₁ r * suCartanDiag N k₂ r =
        suCartanDiag N k₁ r * s₂ := by
      intro r
      by_cases hr1 : r.1 ≤ k₁.1 + 1
      · have hr2 : r.1 ≤ k₂.1 := by omega
        have hd2 : suCartanDiag N k₂ r = s₂ := by simp [suCartanDiag, s₂, hr2]
        rw [hd2]
      · have hnot1 : ¬ r.1 ≤ k₁.1 := by omega
        have hnot2 : r.1 ≠ k₁.1 + 1 := by omega
        have hd1 : suCartanDiag N k₁ r = 0 := by simp [suCartanDiag, hnot1, hnot2]
        rw [hd1, zero_mul, zero_mul]
    simp_rw [hterm, ← Finset.sum_mul, sum_suCartanDiag_eq_zero, zero_mul, Complex.ofReal_zero]
  · have hkeq : k₁ = k₂ := Fin.ext heq
    subst hkeq
    simp only [↓reduceIte]
    have hkN : k₁.1 + 1 < N := by omega
    let m := k₁.1
    let P : ℝ := ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)
    have hP_pos : 0 < P := by dsimp [P]; positivity
    let s : ℝ := (Real.sqrt P)⁻¹
    let S_le : Finset (Fin N) := Finset.univ.filter (fun r : Fin N => r.1 ≤ m)
    let r_next : Fin N := ⟨m + 1, hkN⟩
    have hr_not_le : r_next ∉ S_le := by simp [S_le, r_next]
    have hcard_le : S_le.card = m + 1 := by
      trans (Finset.range (m + 1)).card
      · refine Finset.card_bij (fun r _ => r.1)
          (fun r hr => by
            simp only [S_le, Finset.mem_filter, Finset.mem_univ, true_and] at hr
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
          (fun r₁ _ r₂ _ h => Fin.ext h)
          (fun j hj => ⟨⟨j, Nat.lt_trans (Finset.mem_range.mp hj) hkN⟩,
            by simp [S_le, Nat.le_of_lt_succ (Finset.mem_range.mp hj)], rfl⟩)
      · exact Finset.card_range _
    have hsplit : (∑ r : Fin N, suCartanDiag N k₁ r * suCartanDiag N k₁ r) =
        ∑ r ∈ insert r_next S_le, suCartanDiag N k₁ r * suCartanDiag N k₁ r := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
      simp only [Finset.mem_insert, S_le, Finset.mem_filter, Finset.mem_univ, true_and,
        not_or] at hr
      have h1 : ¬ r.1 ≤ m := hr.2
      have h2 : r.1 ≠ m + 1 := fun h => hr.1 (Fin.ext h)
      simp [suCartanDiag, m, h1, h2]
    have h1 : suCartanDiag N k₁ r_next = -(((m + 1 : ℕ) : ℝ) * s) := by
      have hnot : ¬ (m + 1 ≤ m) := by omega
      simp [suCartanDiag, r_next, m, P, s, hnot]
    have h2 : (∑ r ∈ S_le, suCartanDiag N k₁ r * suCartanDiag N k₁ r) =
        ((m + 1 : ℕ) : ℝ) * s ^ 2 := by
      have hcongr : ∀ r ∈ S_le, suCartanDiag N k₁ r * suCartanDiag N k₁ r = s ^ 2 := fun r hr => by
        simp only [S_le, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        simp [suCartanDiag, m, P, s, hr, sq]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcard_le, nsmul_eq_mul]
    have hval : (∑ r : Fin N, suCartanDiag N k₁ r * suCartanDiag N k₁ r) = 1 := by
      rw [hsplit, Finset.sum_insert hr_not_le, h1, h2]
      have hs2 : s ^ 2 = P⁻¹ := by
        dsimp [s]
        rw [inv_pow, Real.sq_sqrt (le_of_lt hP_pos)]
      calc
        (-(((m + 1 : ℕ) : ℝ) * s)) * (-(((m + 1 : ℕ) : ℝ) * s)) + ((m + 1 : ℕ) : ℝ) * s ^ 2
            = (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1)) * s ^ 2 := by ring
        _ = P * P⁻¹ := by
              rw [hs2]
              congr 1
              dsimp [P]
              push_cast
              ring
        _ = 1 := mul_inv_cancel₀ (ne_of_gt hP_pos)
    rw [hval, Complex.ofReal_one]
  · have hne : k₁ ≠ k₂ := fun h => ne_of_gt hgt (congrArg Fin.val h)
    simp only [hne, ↓reduceIte]
    let s₁ : ℝ := (Real.sqrt (((k₁.1 + 1 : ℕ) : ℝ) * ((k₁.1 + 2 : ℕ) : ℝ)))⁻¹
    have hterm : ∀ r : Fin N, suCartanDiag N k₁ r * suCartanDiag N k₂ r =
        s₁ * suCartanDiag N k₂ r := by
      intro r
      by_cases hr2 : r.1 ≤ k₂.1 + 1
      · have hr1 : r.1 ≤ k₁.1 := by omega
        have hd1 : suCartanDiag N k₁ r = s₁ := by simp [suCartanDiag, s₁, hr1]
        rw [hd1]
      · have hnot1 : ¬ r.1 ≤ k₂.1 := by omega
        have hnot2 : r.1 ≠ k₂.1 + 1 := by omega
        have hd2 : suCartanDiag N k₂ r = 0 := by simp [suCartanDiag, hnot1, hnot2]
        rw [hd2, mul_zero, mul_zero]
    simp_rw [hterm, ← Finset.mul_sum, sum_suCartanDiag_eq_zero, mul_zero, Complex.ofReal_zero]

/-- Explicit orthonormal basis of `𝔰𝔲(N)` indexed by `SUBasisIdx N`. -/
noncomputable def suBasis (N : ℕ) : SUBasisIdx N → Matrix (Fin N) (Fin N) ℂ
  | Sum.inl α => TruthMines.Core.LinearAlgebra.hermitianBasis N α.1
  | Sum.inr k => suCartan N k

private theorem suBasis_isHermitian (N : ℕ) (idx : SUBasisIdx N) :
    (suBasis N idx).IsHermitian := by
  cases idx with
  | inl α => exact TruthMines.Core.LinearAlgebra.hermitianBasis_isHermitian N α.1
  | inr k => exact suCartan_isHermitian N k

private theorem suBasis_trace_eq_zero (N : ℕ) (idx : SUBasisIdx N) :
    (suBasis N idx).trace = 0 := by
  cases idx with
  | inl α =>
      dsimp only [suBasis]
      simp [trace_hermitianBasis, α.2]
  | inr k => exact suCartan_trace_eq_zero N k

private theorem hsInner_suBasis (N : ℕ) (i j : SUBasisIdx N) :
    TruthMines.Core.LinearAlgebra.hsInner (suBasis N i) (suBasis N j) = if i = j then 1 else 0 := by
  cases i with
  | inl α =>
      cases j with
      | inl β =>
          dsimp only [suBasis]
          rw [TruthMines.Core.LinearAlgebra.hsInner_hermitianBasis]
          by_cases h : α.1 = β.1
          · have heq : (Sum.inl α : SUBasisIdx N) = Sum.inl β := congrArg Sum.inl (Subtype.ext h)
            simp [h, heq]
          · have hne : (Sum.inl α : SUBasisIdx N) ≠ Sum.inl β :=
              fun h' => h (congrArg Subtype.val (Sum.inl.inj h'))
            simp [h, hne]
      | inr k =>
          dsimp only [suBasis]
          rw [TruthMines.Core.LinearAlgebra.hsInner_hermitianBasis_eq]
          have hne : α.1.1 ≠ α.1.2 := α.2
          have hd1 : suCartan N k α.1.1 α.1.2 = 0 := Matrix.diagonal_apply_ne _ hne
          have hd2 : suCartan N k α.1.2 α.1.1 = 0 := Matrix.diagonal_apply_ne _ (Ne.symm hne)
          simp [hne, hd1, hd2]
  | inr k₁ =>
      cases j with
      | inl β =>
          have h0 : TruthMines.Core.LinearAlgebra.hsInner (suBasis N (Sum.inl β)) (suBasis N (Sum.inr k₁)) = 0 := by
            dsimp only [suBasis]
            rw [TruthMines.Core.LinearAlgebra.hsInner_hermitianBasis_eq]
            have hne : β.1.1 ≠ β.1.2 := β.2
            have hd1 : suCartan N k₁ β.1.1 β.1.2 = 0 := Matrix.diagonal_apply_ne _ hne
            have hd2 : suCartan N k₁ β.1.2 β.1.1 = 0 := Matrix.diagonal_apply_ne _ (Ne.symm hne)
            simp [hne, hd1, hd2]
          have hsym := (TruthMines.Core.LinearAlgebra.hsInner_conj_symm (suBasis N (Sum.inl β))
            (suBasis N (Sum.inr k₁))).symm
          rw [h0, star_zero] at hsym
          simpa using hsym
      | inr k₂ =>
          dsimp only [suBasis]
          rw [hsInner_suCartan]
          by_cases hk : k₁ = k₂ <;> simp [hk]

/-- Canonical equivalence `Fin (N² - 1) ≃ SUBasisIdx N` for `1 ≤ N`. -/
noncomputable def suFinEquiv {N : ℕ} (hN : 1 ≤ N) : Fin (N ^ 2 - 1) ≃ SUBasisIdx N :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, card_suBasisIdx hN])

/-- Orthonormal basis of `𝔰𝔲(N)` indexed by `Fin (N² - 1)`. -/
noncomputable def suFinBasis (N : ℕ) (a : Fin (N ^ 2 - 1)) : Matrix (Fin N) (Fin N) ℂ :=
  if hN : 1 ≤ N then suBasis N (suFinEquiv hN a) else 0

theorem suFinBasis_isHermitian (N : ℕ) (a : Fin (N ^ 2 - 1)) :
    (suFinBasis N a).IsHermitian := by
  unfold suFinBasis
  split_ifs with hN
  · exact suBasis_isHermitian N _
  · exact Matrix.isHermitian_zero

theorem suFinBasis_trace_eq_zero (N : ℕ) (a : Fin (N ^ 2 - 1)) :
    (suFinBasis N a).trace = 0 := by
  unfold suFinBasis
  split_ifs with hN
  · exact suBasis_trace_eq_zero N _
  · simp

theorem hsInner_suFinBasis {N : ℕ} (hN : 1 ≤ N) (a b : Fin (N ^ 2 - 1)) :
    TruthMines.Core.LinearAlgebra.hsInner (suFinBasis N a) (suFinBasis N b) = if a = b then 1 else 0 := by
  simp only [suFinBasis, hN, ↓reduceDIte, hsInner_suBasis, (suFinEquiv hN).injective.eq_iff]

/-- **Orthonormal Completeness of `suFinBasis N` on Traceless Hermitian Matrices**:
Every Hermitian `M ∈ M_N(ℂ)` with `M.trace = 0` expands as
`M = ∑ a : Fin (N² - 1), ((hsInner (suFinBasis N a) M).re : ℂ) • suFinBasis N a`. -/
theorem suFinBasis_expand_of_isHermitian_of_trace_eq_zero {N : ℕ} (hN : 1 ≤ N)
    {M : Matrix (Fin N) (Fin N) ℂ} (hMH : M.IsHermitian) (hMtr : M.trace = 0) :
    M = ∑ a : Fin (N ^ 2 - 1),
      ((TruthMines.Core.LinearAlgebra.hsInner (suFinBasis N a) M).re : ℂ) • suFinBasis N a := by
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let T_id : Matrix (Fin N) (Fin N) ℂ :=
    (((Real.sqrt (N : ℝ) : ℝ) : ℂ)⁻¹) • (1 : Matrix (Fin N) (Fin N) ℂ)
  have hTid_herm : T_id.IsHermitian := by
    dsimp only [T_id]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      ← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  let extB : (Fin (N ^ 2 - 1) ⊕ Unit) → Matrix (Fin N) (Fin N) ℂ
    | Sum.inl a => suFinBasis N a
    | Sum.inr () => T_id
  have hext_herm : ∀ u, (extB u).IsHermitian := by
    rintro (a | ⟨⟩)
    · exact suFinBasis_isHermitian N a
    · exact hTid_herm
  have hext_orth : ∀ u v : Fin (N ^ 2 - 1) ⊕ Unit,
      (TruthMines.Core.LinearAlgebra.hsInner (extB u) (extB v)).re = if u = v then 1 else 0 := by
    intro u v
    cases u with
    | inl a =>
        cases v with
        | inl b =>
            dsimp only [extB]
            rw [hsInner_suFinBasis hN a b]
            by_cases hab : a = b <;> simp [hab]
        | inr _ =>
            dsimp only [extB, T_id]
            rw [TruthMines.Core.LinearAlgebra.hsInner_smul_right]
            have htr : TruthMines.Core.LinearAlgebra.hsInner (suFinBasis N a) 1 = (suFinBasis N a).trace := by
              unfold TruthMines.Core.LinearAlgebra.hsInner
              rw [(suFinBasis_isHermitian N a).eq, Matrix.mul_one]
            rw [htr, suFinBasis_trace_eq_zero, mul_zero]; simp
    | inr _ =>
        cases v with
        | inl b =>
            dsimp only [extB, T_id]
            rw [TruthMines.Core.LinearAlgebra.hsInner_smul_left]
            have htr : TruthMines.Core.LinearAlgebra.hsInner 1 (suFinBasis N b) = (suFinBasis N b).trace := by
              unfold TruthMines.Core.LinearAlgebra.hsInner
              rw [Matrix.conjTranspose_one, Matrix.one_mul]
            rw [htr, suFinBasis_trace_eq_zero, mul_zero]; simp
        | inr _ =>
            dsimp only [extB, T_id]
            have h1 := congrArg Complex.re (TruthMines.Core.LinearAlgebra.hsInner_self_eq_hsNormSq T_id)
            rw [Complex.ofReal_re] at h1
            rw [h1]
            dsimp only [T_id]
            rw [TruthMines.Core.LinearAlgebra.hsNormSq_smul,
              TruthMines.Core.LinearAlgebra.hsNormSq_unitary (Submonoid.one_mem _), Fintype.card_fin,
              ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
              Real.sq_sqrt (le_of_lt hNr_pos), inv_mul_cancel₀ (ne_of_gt hNr_pos)]
            simp
  have hcard_eq : Fintype.card (Fin N × Fin N) = Fintype.card (Fin (N ^ 2 - 1) ⊕ Unit) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_unique, ← sq]
    have : 1 ≤ N ^ 2 := by nlinarith
    omega
  let e : (Fin N × Fin N) ≃ (Fin (N ^ 2 - 1) ⊕ Unit) := Fintype.equivOfCardEq hcard_eq
  -- Transition matrix Q_{α, β} = Re ⟨E_β, extB(e α)⟩ satisfies Q * Qᵀ = 1, hence Qᵀ * Q = 1!
  let Q : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ :=
    fun α β => (TruthMines.Core.LinearAlgebra.hsInner (TruthMines.Core.LinearAlgebra.hermitianBasis N β) (extB (e α))).re
  have hQQT : Q * Qᵀ = 1 := by
    ext α₁ α₂
    have hmul : (Q * Qᵀ) α₁ α₂ = ∑ β : Fin N × Fin N, Q α₁ β * Q α₂ β := by
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [hmul, Matrix.one_apply]
    dsimp only [Q]
    -- Parseval in hermitianBasis: Re ⟨extB(e α₁), extB(e α₂)⟩ = ∑ β, Q α₁ β * Q α₂ β
    have hexp1 := TruthMines.Core.LinearAlgebra.hermitianBasis_expand_real (hext_herm (e α₁))
    have hinner : TruthMines.Core.LinearAlgebra.hsInner (extB (e α₁)) (extB (e α₂)) =
        ∑ β : Fin N × Fin N,
          (((TruthMines.Core.LinearAlgebra.hsInner (TruthMines.Core.LinearAlgebra.hermitianBasis N β)
              (extB (e α₁))).re : ℂ) *
            TruthMines.Core.LinearAlgebra.hsInner (TruthMines.Core.LinearAlgebra.hermitianBasis N β) (extB (e α₂))) := by
      conv_lhs => rw [hexp1]
      rw [TruthMines.Core.LinearAlgebra.hsInner_sum_left]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [TruthMines.Core.LinearAlgebra.hsInner_smul_left, Complex.star_def, Complex.conj_ofReal]
    have hre := congrArg Complex.re hinner
    rw [hext_orth (e α₁) (e α₂), Complex.re_sum] at hre
    have hcongr : (∑ β : Fin N × Fin N,
        (((TruthMines.Core.LinearAlgebra.hsInner (TruthMines.Core.LinearAlgebra.hermitianBasis N β) (extB (e α₁))).re : ℂ) *
          TruthMines.Core.LinearAlgebra.hsInner (TruthMines.Core.LinearAlgebra.hermitianBasis N β) (extB (e α₂))).re) =
        ∑ β : Fin N × Fin N,
          (TruthMines.Core.LinearAlgebra.hsInner (TruthMines.Core.LinearAlgebra.hermitianBasis N β) (extB (e α₁))).re *
            (TruthMines.Core.LinearAlgebra.hsInner (TruthMines.Core.LinearAlgebra.hermitianBasis N β) (extB (e α₂))).re :=
      Finset.sum_congr rfl fun β _ => Complex.re_ofReal_mul _ _
    rw [hcongr] at hre
    rw [← hre]
    by_cases hα : α₁ = α₂
    · simp [hα]
    · simp [hα, e.injective.ne hα]
  have hQTQ : Qᵀ * Q = 1 := mul_eq_one_comm.mp hQQT
  -- Expand M in hermitianBasis and insert Qᵀ * Q = 1
  have hM_exp := TruthMines.Core.LinearAlgebra.hermitianBasis_expand_real hMH
  have hcoeff_u : ∀ u : Fin (N ^ 2 - 1) ⊕ Unit,
      (TruthMines.Core.LinearAlgebra.hsInner (extB u) M).re =
        ∑ γ : Fin N × Fin N,
          (TruthMines.Core.LinearAlgebra.hsInner (TruthMines.Core.LinearAlgebra.hermitianBasis N γ) (extB u)).re *
            (TruthMines.Core.LinearAlgebra.hsInner (TruthMines.Core.LinearAlgebra.hermitianBasis N γ) M).re := by
    intro u
    have hu_exp := TruthMines.Core.LinearAlgebra.hermitianBasis_expand_real (hext_herm u)
    have h1 : TruthMines.Core.LinearAlgebra.hsInner (extB u) M =
        ∑ γ : Fin N × Fin N,
          (((TruthMines.Core.LinearAlgebra.hsInner (TruthMines.Core.LinearAlgebra.hermitianBasis N γ) (extB u)).re : ℂ) *
            TruthMines.Core.LinearAlgebra.hsInner (TruthMines.Core.LinearAlgebra.hermitianBasis N γ) M) := by
      conv_lhs => rw [hu_exp]
      rw [TruthMines.Core.LinearAlgebra.hsInner_sum_left]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [TruthMines.Core.LinearAlgebra.hsInner_smul_left, Complex.star_def, Complex.conj_ofReal]
    have hre := congrArg Complex.re h1
    rw [Complex.re_sum] at hre
    rw [hre]
    exact Finset.sum_congr rfl fun γ _ => Complex.re_ofReal_mul _ _
  have hTid_M : (TruthMines.Core.LinearAlgebra.hsInner (extB (Sum.inr ())) M).re = 0 := by
    dsimp only [extB, T_id]
    rw [TruthMines.Core.LinearAlgebra.hsInner_smul_left]
    have htr : TruthMines.Core.LinearAlgebra.hsInner 1 M = M.trace := by
      unfold TruthMines.Core.LinearAlgebra.hsInner; rw [Matrix.conjTranspose_one, Matrix.one_mul]
    rw [htr, hMtr, mul_zero, Complex.zero_re]
  -- Sum over u : Fin (N^2 - 1) ⊕ Unit equals ∑ a, ... • suFinBasis N a
  have hsum_ext : (∑ a : Fin (N ^ 2 - 1),
      ((TruthMines.Core.LinearAlgebra.hsInner (suFinBasis N a) M).re : ℂ) • suFinBasis N a) =
      ∑ u : Fin (N ^ 2 - 1) ⊕ Unit,
        ((TruthMines.Core.LinearAlgebra.hsInner (extB u) M).re : ℂ) • extB u := by
    rw [Fintype.sum_sum_type, Fintype.univ_punit, Finset.sum_singleton]
    change _ = _ + ((TruthMines.Core.LinearAlgebra.hsInner (extB (Sum.inr ())) M).re : ℂ) • extB (Sum.inr ())
    rw [hTid_M, Complex.ofReal_zero, zero_smul, add_zero]
  rw [hsum_ext, ← Equiv.sum_comp e]
  -- Expand each extB (e α) in hermitianBasis N β and exchange sums
  have hswap : (∑ α : Fin N × Fin N,
      ((TruthMines.Core.LinearAlgebra.hsInner (extB (e α)) M).re : ℂ) • extB (e α)) =
      ∑ β : Fin N × Fin N,
        ((∑ α : Fin N × Fin N, Q α β * (TruthMines.Core.LinearAlgebra.hsInner (extB (e α)) M).re : ℝ) : ℂ) •
          TruthMines.Core.LinearAlgebra.hermitianBasis N β := by
    have hterm : ∀ α : Fin N × Fin N,
        ((TruthMines.Core.LinearAlgebra.hsInner (extB (e α)) M).re : ℂ) • extB (e α) =
          ∑ β : Fin N × Fin N,
            (((TruthMines.Core.LinearAlgebra.hsInner (extB (e α)) M).re * Q α β : ℝ) : ℂ) •
              TruthMines.Core.LinearAlgebra.hermitianBasis N β := by
      intro α
      have hexp_α := TruthMines.Core.LinearAlgebra.hermitianBasis_expand_real (hext_herm (e α))
      conv_lhs => rhs; rw [hexp_α]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [smul_smul, ← Complex.ofReal_mul]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    push_cast
    exact Finset.sum_congr rfl fun α _ => mul_comm _ _
  rw [hswap]
  conv_lhs => rw [hM_exp]
  refine Finset.sum_congr rfl fun β _ => ?_
  congr 2
  -- Show ∑ α, Q α β * ⟨extB(e α), M⟩.re = ⟨E_β, M⟩.re using Qᵀ * Q = 1
  simp_rw [hcoeff_u]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hid_entry : ∀ γ : Fin N × Fin N,
      (∑ α : Fin N × Fin N, Q α β * Q α γ) = if β = γ then 1 else 0 := fun γ => by
    have h := congrFun (congrFun hQTQ β) γ
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
  have hsum_γ : (∑ γ : Fin N × Fin N,
      ∑ α : Fin N × Fin N, Q α β * (Q α γ *
        (TruthMines.Core.LinearAlgebra.hsInner (TruthMines.Core.LinearAlgebra.hermitianBasis N γ) M).re)) =
      ∑ γ : Fin N × Fin N, (if β = γ then (1 : ℝ) else 0) *
        (TruthMines.Core.LinearAlgebra.hsInner (TruthMines.Core.LinearAlgebra.hermitianBasis N γ) M).re := by
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [← hid_entry γ, Finset.sum_mul]
    exact Finset.sum_congr rfl fun α _ => by ring
  change (TruthMines.Core.LinearAlgebra.hsInner (TruthMines.Core.LinearAlgebra.hermitianBasis N β) M).re =
    ∑ γ : Fin N × Fin N,
      ∑ α : Fin N × Fin N, Q α β * (Q α γ *
        (TruthMines.Core.LinearAlgebra.hsInner (TruthMines.Core.LinearAlgebra.hermitianBasis N γ) M).re)
  rw [hsum_γ]
  simp

/-- Coordinate map `ℝ^{N² - 1} → 𝔰𝔲(N)` sending `x` to the traceless Hermitian matrix
`∑ a, x_a T_a`. -/
noncomputable def suAlgOfCoord (N : ℕ) (x : Fin (N ^ 2 - 1) → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  ∑ a : Fin (N ^ 2 - 1), (x a : ℂ) • suFinBasis N a

theorem suAlgOfCoord_zero (N : ℕ) : suAlgOfCoord N 0 = 0 := by
  simp [suAlgOfCoord]

theorem suAlgOfCoord_add (N : ℕ) (x y : Fin (N ^ 2 - 1) → ℝ) :
    suAlgOfCoord N (x + y) = suAlgOfCoord N x + suAlgOfCoord N y := by
  unfold suAlgOfCoord
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [add_smul]

theorem suAlgOfCoord_neg (N : ℕ) (x : Fin (N ^ 2 - 1) → ℝ) :
    suAlgOfCoord N (-x) = -suAlgOfCoord N x := by
  unfold suAlgOfCoord
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [neg_smul]

theorem suAlgOfCoord_sub (N : ℕ) (x y : Fin (N ^ 2 - 1) → ℝ) :
    suAlgOfCoord N (x - y) = suAlgOfCoord N x - suAlgOfCoord N y := by
  rw [sub_eq_add_neg, suAlgOfCoord_add, suAlgOfCoord_neg, ← sub_eq_add_neg]

theorem suAlgOfCoord_smul (N : ℕ) (c : ℝ) (x : Fin (N ^ 2 - 1) → ℝ) :
    suAlgOfCoord N (c • x) = (c : ℂ) • suAlgOfCoord N x := by
  unfold suAlgOfCoord
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only [Pi.smul_apply, smul_eq_mul]
  rw [smul_smul, ← Complex.ofReal_mul]

theorem suAlgOfCoord_isHermitian (N : ℕ) (x : Fin (N ^ 2 - 1) → ℝ) :
    (suAlgOfCoord N x).IsHermitian := by
  unfold suAlgOfCoord
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_smul, (suFinBasis_isHermitian N a).eq,
    Complex.star_def, Complex.conj_ofReal]

theorem suAlgOfCoord_trace_eq_zero (N : ℕ) (x : Fin (N ^ 2 - 1) → ℝ) :
    (suAlgOfCoord N x).trace = 0 := by
  unfold suAlgOfCoord
  rw [Matrix.trace_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Matrix.trace_smul, suFinBasis_trace_eq_zero, smul_zero]

theorem hsNormSq_suAlgOfCoord {N : ℕ} (hN : 1 ≤ N) (x : Fin (N ^ 2 - 1) → ℝ) :
    TruthMines.Core.LinearAlgebra.hsNormSq (suAlgOfCoord N x) = ∑ a : Fin (N ^ 2 - 1), (x a) ^ 2 := by
  have h1 := (TruthMines.Core.LinearAlgebra.hsInner_self_eq_hsNormSq (suAlgOfCoord N x)).symm
  have h2 : TruthMines.Core.LinearAlgebra.hsInner (suAlgOfCoord N x) (suAlgOfCoord N x) =
      ((∑ a : Fin (N ^ 2 - 1), (x a) ^ 2 : ℝ) : ℂ) := by
    unfold suAlgOfCoord
    rw [TruthMines.Core.LinearAlgebra.hsInner_sum_left]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [TruthMines.Core.LinearAlgebra.hsInner_smul_left, TruthMines.Core.LinearAlgebra.hsInner_sum_right,
      Complex.star_def, Complex.conj_ofReal, Finset.sum_eq_single a]
    · rw [TruthMines.Core.LinearAlgebra.hsInner_smul_right, hsInner_suFinBasis hN a a]
      simp; ring
    · intro b _ hba
      rw [TruthMines.Core.LinearAlgebra.hsInner_smul_right, hsInner_suFinBasis hN a b]
      simp [Ne.symm hba]
    · intro h; exact (h (Finset.mem_univ a)).elim
  rw [h2] at h1
  exact Complex.ofReal_injective h1

/-- Linearized `√N`-scaled skew-Hermitian plaquette map `Φ_N(g) = i √N suAlgOfCoord N g`
satisfying `hsNormSq (Φ_N g) = N * ∑ a, g_a²`. -/
noncomputable def suLinearPlaquetteMap (N : ℕ) (g : Fin (N ^ 2 - 1) → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Complex.I • (((Real.sqrt (N : ℝ) : ℝ) : ℂ) • suAlgOfCoord N g)

theorem continuous_suLinearPlaquetteMap (N : ℕ) :
    Continuous (suLinearPlaquetteMap N) := by
  unfold suLinearPlaquetteMap suAlgOfCoord
  have hsum : Continuous (fun g : Fin (N ^ 2 - 1) → ℝ =>
      ∑ a : Fin (N ^ 2 - 1), (g a : ℂ) • suFinBasis N a) :=
    continuous_finsetSum Finset.univ fun a _ =>
      (Complex.continuous_ofReal.comp (continuous_apply a)).smul continuous_const
  exact hsum.const_smul (((Real.sqrt (N : ℝ) : ℝ) : ℂ)) |>.const_smul Complex.I

theorem hsNormSq_suLinearPlaquetteMap {N : ℕ} (hN : 1 ≤ N) (g : Fin (N ^ 2 - 1) → ℝ) :
    TruthMines.Core.LinearAlgebra.hsNormSq (suLinearPlaquetteMap N g) =
      (N : ℝ) * ∑ a : Fin (N ^ 2 - 1), (g a) ^ 2 := by
  have hNr_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  unfold suLinearPlaquetteMap
  rw [TruthMines.Core.LinearAlgebra.hsNormSq_smul, TruthMines.Core.LinearAlgebra.hsNormSq_smul,
    Complex.norm_I, one_pow, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hNr_nn, hsNormSq_suAlgOfCoord hN]

/-- Real-linear orthogonal projection `Π_N : M_N(ℂ) → ℝ^{N² - 1}`,
`Π_N(M)_a = Im ⟨suFinBasis N a, M⟩_HS`. -/
noncomputable def suProj (N : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) : Fin (N ^ 2 - 1) → ℝ :=
  fun a => (TruthMines.Core.LinearAlgebra.hsInner (suFinBasis N a) M).im

theorem suProj_one (N : ℕ) : suProj N (1 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
  funext a
  unfold suProj
  have htr : TruthMines.Core.LinearAlgebra.hsInner (suFinBasis N a) 1 = (suFinBasis N a).trace := by
    unfold TruthMines.Core.LinearAlgebra.hsInner
    rw [(suFinBasis_isHermitian N a).eq, Matrix.mul_one]
  rw [htr, suFinBasis_trace_eq_zero, Complex.zero_im, Pi.zero_apply]

theorem suProj_sub (N : ℕ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    suProj N (A - B) = suProj N A - suProj N B := by
  funext a
  unfold suProj
  have h : A - B = A + (-1 : ℂ) • B := by simp [sub_eq_add_neg]
  rw [h, TruthMines.Core.LinearAlgebra.hsInner_add_right, TruthMines.Core.LinearAlgebra.hsInner_smul_right]
  simp [Pi.sub_apply, sub_eq_add_neg]

theorem suProj_I_smul_suAlgOfCoord {N : ℕ} (hN : 1 ≤ N) (x : Fin (N ^ 2 - 1) → ℝ) :
    suProj N (Complex.I • suAlgOfCoord N x) = x := by
  funext a
  unfold suProj suAlgOfCoord
  rw [TruthMines.Core.LinearAlgebra.hsInner_smul_right, TruthMines.Core.LinearAlgebra.hsInner_sum_right,
    Finset.sum_eq_single a]
  · rw [TruthMines.Core.LinearAlgebra.hsInner_smul_right, hsInner_suFinBasis hN a a]
    simp
  · intro b _ hba
    rw [TruthMines.Core.LinearAlgebra.hsInner_smul_right, hsInner_suFinBasis hN a b]
    simp [Ne.symm hba]
  · intro h; exact (h (Finset.mem_univ a)).elim

/-- Exponential coordinate map `Ψ_N(x) = exp(i suAlgOfCoord N x) ∈ SU(N)`. -/
noncomputable def sunExpCoord {N : ℕ} (_hN : 1 ≤ N) (x : Fin (N ^ 2 - 1) → ℝ) : SUN N :=
  sunExp (suAlgOfCoord N x) (suAlgOfCoord_isHermitian N x) (suAlgOfCoord_trace_eq_zero N x) 1

theorem sunExpCoord_zero {N : ℕ} (hN : 1 ≤ N) : sunExpCoord hN 0 = 1 := by
  apply Subtype.ext
  change TruthMines.Core.LinearAlgebra.unitaryExp (suAlgOfCoord N 0) 1 = 1
  rw [suAlgOfCoord_zero]
  simp [TruthMines.Core.LinearAlgebra.unitaryExp, NormedSpace.exp_zero]

theorem sunExpCoord_neg {N : ℕ} (hN : 1 ≤ N) (x : Fin (N ^ 2 - 1) → ℝ) :
    sunExpCoord hN (-x) = (sunExpCoord hN x)⁻¹ := by
  apply Subtype.ext
  change TruthMines.Core.LinearAlgebra.unitaryExp (suAlgOfCoord N (-x)) 1 =
    star (TruthMines.Core.LinearAlgebra.unitaryExp (suAlgOfCoord N x) 1)
  rw [Matrix.star_eq_conjTranspose,
    TruthMines.Core.LinearAlgebra.unitaryExp_conjTranspose (suAlgOfCoord_isHermitian N x) 1,
    suAlgOfCoord_neg]
  unfold TruthMines.Core.LinearAlgebra.unitaryExp
  congr 1
  simp [smul_neg]

theorem hsNormSq_sunExpCoord_sub_one_le {N : ℕ} (hN : 1 ≤ N) (x : Fin (N ^ 2 - 1) → ℝ) :
    TruthMines.Core.LinearAlgebra.hsNormSq (((sunExpCoord hN x : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
      ∑ a : Fin (N ^ 2 - 1), (x a) ^ 2 := by
  have h := hsNormSq_unitaryExp_sub_one_le (suAlgOfCoord_isHermitian N x) 1
  rw [one_pow, one_mul, hsNormSq_suAlgOfCoord hN] at h
  exact h

/-- Weak-coupling rescaled exponential coordinate map
`Ψ_{N, β}(ξ) = Ψ_N(√(N / β) • ξ) = exp((1 / √β) i (√N suAlgOfCoord N ξ)) ∈ SU(N)`. -/
noncomputable def sunExpScaled {N : ℕ} (hN : 1 ≤ N) (β : ℝ) (ξ : Fin (N ^ 2 - 1) → ℝ) : SUN N :=
  sunExpCoord hN (Real.sqrt ((N : ℝ) / β) • ξ)

theorem sunExpScaled_val_eq_unitaryExp {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (_hβ : 0 < β)
    (ξ : Fin (N ^ 2 - 1) → ℝ) :
    ((sunExpScaled hN β ξ : SUN N) : Matrix (Fin N) (Fin N) ℂ) =
      TruthMines.Core.LinearAlgebra.unitaryExp
        (((Real.sqrt (N : ℝ) : ℝ) : ℂ) • suAlgOfCoord N ξ) (1 / Real.sqrt β) := by
  change TruthMines.Core.LinearAlgebra.unitaryExp (suAlgOfCoord N (Real.sqrt ((N : ℝ) / β) • ξ)) 1 = _
  rw [suAlgOfCoord_smul]
  unfold TruthMines.Core.LinearAlgebra.unitaryExp
  congr 1
  have hNr_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  rw [Real.sqrt_div hNr_nn, one_smul]
  ext i j
  simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  push_cast
  ring

/-! ## Section 2: Strict Derivative of `Matrix.det` at `1` and Local Injectivity of `suProj` -/

private theorem entry_norm_sq_le_hsNormSq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    ‖A i j‖ ^ 2 ≤ TruthMines.Core.LinearAlgebra.hsNormSq A := by
  unfold TruthMines.Core.LinearAlgebra.hsNormSq
  have h1 : ‖A i j‖ ^ 2 ≤ ∑ c : Fin N, ‖A i c‖ ^ 2 :=
    Finset.single_le_sum (f := fun c : Fin N => ‖A i c‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have h2 : (∑ c : Fin N, ‖A i c‖ ^ 2) ≤ ∑ r : Fin N, ∑ c : Fin N, ‖A r c‖ ^ 2 :=
    Finset.single_le_sum (f := fun r : Fin N => ∑ c : Fin N, ‖A r c‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact le_trans h1 h2

private theorem entry_norm_le_sqrt_hsNormSq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    ‖A i j‖ ≤ Real.sqrt (TruthMines.Core.LinearAlgebra.hsNormSq A) := by
  rw [← Real.sqrt_sq (norm_nonneg (A i j))]
  exact Real.sqrt_le_sqrt (entry_norm_sq_le_hsNormSq A i j)

section LocalInjectivity

private abbrev MFlat (N : ℕ) := Fin N → Fin N → ℂ

private def toMFlat {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : MFlat N :=
  fun i j => A i j

private theorem mflat_norm_le_sqrt_card_mul_hsNormSq {N : ℕ} (hN : 1 ≤ N)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    ‖toMFlat A‖ ≤ Real.sqrt ((N : ℝ) * TruthMines.Core.LinearAlgebra.hsNormSq A) := by
  have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hmax : ‖toMFlat A‖ ≤ Real.sqrt (TruthMines.Core.LinearAlgebra.hsNormSq A) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro j
    exact entry_norm_le_sqrt_hsNormSq A i j
  refine le_trans hmax (Real.sqrt_le_sqrt ?_)
  nlinarith [TruthMines.Core.LinearAlgebra.hsNormSq_nonneg A]

private theorem mflat_norm_sq_le_card_mul_hsNormSq {N : ℕ} (hN : 1 ≤ N)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    ‖toMFlat A‖ ^ 2 ≤ (N : ℝ) * TruthMines.Core.LinearAlgebra.hsNormSq A := by
  calc
    ‖toMFlat A‖ ^ 2 ≤ (Real.sqrt ((N : ℝ) * TruthMines.Core.LinearAlgebra.hsNormSq A)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (mflat_norm_le_sqrt_card_mul_hsNormSq hN A) 2
    _ = (N : ℝ) * TruthMines.Core.LinearAlgebra.hsNormSq A :=
      Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg N) (TruthMines.Core.LinearAlgebra.hsNormSq_nonneg A))

private noncomputable def flatEntryCLM (N : ℕ) (i j : Fin N) : MFlat N →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private noncomputable def flatTraceCLM (N : ℕ) : MFlat N →L[ℝ] ℂ :=
  ∑ i : Fin N, flatEntryCLM N i i

private theorem flatTraceCLM_apply (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) :
    flatTraceCLM N (toMFlat A) = A.trace := by
  unfold flatTraceCLM
  rw [_root_.sum_apply]
  rfl

private def flatDet (N : ℕ) (M : MFlat N) : ℂ :=
  (Matrix.of M).det

private theorem flatDet_eq_real_smul_sum (N : ℕ) (M : MFlat N) :
    flatDet N M = ∑ σ : Equiv.Perm (Fin N),
      (((Equiv.Perm.sign σ : ℤ) : ℝ)) • ∏ i : Fin N, M (σ i) i := by
  unfold flatDet
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, Complex.real_smul]
  push_cast
  rfl

private theorem contDiff_flatDet (N : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (flatDet N) := by
  exact TruthMines.Core.Analysis.MatrixSmoothness.contDiff_det
    (M := fun A : MFlat N => Matrix.of A) (fun i j => (flatEntryCLM N i j).contDiff)

private theorem hasFDerivAt_flatDet_one (N : ℕ) :
    HasFDerivAt (flatDet N) (flatTraceCLM N) (toMFlat (1 : Matrix (Fin N) (Fin N) ℂ)) := by
  have hfn : flatDet N =
      fun M : MFlat N => ∑ σ : Equiv.Perm (Fin N),
        (((Equiv.Perm.sign σ : ℤ) : ℝ)) • ∏ i : Fin N, M (σ i) i :=
    funext (flatDet_eq_real_smul_sum N)
  rw [hfn]
  let I_flat : MFlat N := toMFlat (1 : Matrix (Fin N) (Fin N) ℂ)
  have hsum : HasFDerivAt
      (fun M : MFlat N =>
        ∑ σ : Equiv.Perm (Fin N), (((Equiv.Perm.sign σ : ℤ) : ℝ)) • ∏ i : Fin N, M (σ i) i)
      (∑ σ : Equiv.Perm (Fin N),
        (((Equiv.Perm.sign σ : ℤ) : ℝ)) •
          (∑ i : Fin N,
            (∏ j ∈ (Finset.univ.erase i), I_flat (σ j) j) •
              flatEntryCLM N (σ i) i))
      I_flat := by
    refine HasFDerivAt.fun_sum fun σ _ => ?_
    have hprod := HasFDerivAt.finsetProd (u := (Finset.univ : Finset (Fin N)))
      (g := fun i (M : MFlat N) => M (σ i) i)
      (g' := fun i => flatEntryCLM N (σ i) i)
      (x := I_flat)
      (fun i _ => (flatEntryCLM N (σ i) i).hasFDerivAt)
    exact hprod.const_smul (((Equiv.Perm.sign σ : ℤ) : ℝ))
  have hclm_eq :
      (∑ σ : Equiv.Perm (Fin N),
        (((Equiv.Perm.sign σ : ℤ) : ℝ)) •
          (∑ i : Fin N,
            (∏ j ∈ (Finset.univ.erase i), I_flat (σ j) j) •
              flatEntryCLM N (σ i) i)) = flatTraceCLM N := by
    ext M
    rw [_root_.sum_apply]
    unfold flatTraceCLM
    rw [_root_.sum_apply]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin N))]
    · simp only [_root_.smul_apply, _root_.sum_apply,
        Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hp1 : (∏ j ∈ Finset.univ.erase i,
          I_flat ((1 : Equiv.Perm (Fin N)) j) j) = 1 :=
        Finset.prod_eq_one fun j _ => Matrix.one_apply_eq j
      rw [hp1, one_smul]
      rfl
    · intro σ _ hσ1
      have hinner0 : ∀ i : Fin N,
          (∏ j ∈ (Finset.univ.erase i), I_flat (σ j) j) = 0 := by
        intro i
        by_contra hne0
        have hall : ∀ j : Fin N, j ≠ i → σ j = j := by
          intro j hji
          have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
          have hfac : (1 : Matrix (Fin N) (Fin N) ℂ) (σ j) j ≠ 0 :=
            fun h0 => hne0 (Finset.prod_eq_zero hj_mem h0)
          by_contra hσj
          exact hfac (Matrix.one_apply_ne hσj)
        have hσi : σ i = i := by
          by_contra hne_i
          have hfix := hall (σ i) hne_i
          exact hne_i (σ.injective hfix)
        apply hσ1
        ext k
        by_cases hki : k = i
        · subst hki; simp [hσi]
        · simp [hall k hki]
      simp only [_root_.smul_apply, _root_.sum_apply, smul_eq_mul, Complex.real_smul]
      have hsum0 : (∑ i : Fin N,
          (∏ j ∈ (Finset.univ.erase i), I_flat (σ j) j) *
            (flatEntryCLM N (σ i) i M)) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hinner0 i, zero_mul]
      rw [hsum0, mul_zero]
    · intro h; exact (h (Finset.mem_univ 1)).elim
  rwa [hclm_eq] at hsum

private theorem hasStrictFDerivAt_flatDet_one (N : ℕ) :
    HasStrictFDerivAt (flatDet N) (flatTraceCLM N)
      (toMFlat (1 : Matrix (Fin N) (Fin N) ℂ)) :=
  ((contDiff_flatDet N).contDiffAt (x := toMFlat 1)).hasStrictFDerivAt'
    (hasFDerivAt_flatDet_one N) (by simp)

/-- **Local Injectivity of `suProj N` on `SUN N` near `1`**:
For every `N ≥ 1`, there exists `δ_inj > 0` such that `suProj N` is injective on
`{U : SUN N | hsNormSq ((U : M_N(ℂ)) - 1) < δ_inj ^ 2}`. -/
theorem exists_suProj_injOn_sunBall {N : ℕ} (hN : 1 ≤ N) :
    ∃ δ_inj : ℝ, 0 < δ_inj ∧
      ∀ {U V : SUN N},
        TruthMines.Core.LinearAlgebra.hsNormSq (((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) < δ_inj ^ 2 →
        TruthMines.Core.LinearAlgebra.hsNormSq (((V : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) < δ_inj ^ 2 →
        suProj N (U : Matrix (Fin N) (Fin N) ℂ) = suProj N (V : Matrix (Fin N) (Fin N) ℂ) →
        U = V := by
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let ε_det : ℝ := 1 / (4 * (N : ℝ))
  have hε_pos : 0 < ε_det := by dsimp [ε_det]; positivity
  have hstrict := (hasStrictFDerivAt_flatDet_one N).isLittleO.bound hε_pos
  rw [Metric.eventually_nhds_iff_ball] at hstrict
  rcases hstrict with ⟨r_det, hr_det_pos, hr_det⟩
  let δ_inj : ℝ := min (r_det / Real.sqrt (N : ℝ)) (1 / 4)
  have hδ_pos : 0 < δ_inj := lt_min (div_pos hr_det_pos (Real.sqrt_pos.mpr hNr_pos)) (by norm_num)
  refine ⟨δ_inj, hδ_pos, ?_⟩
  intro U V hU_ball hV_ball hproj
  have hto_sub : ∀ P Q : Matrix (Fin N) (Fin N) ℂ, toMFlat P - toMFlat Q = toMFlat (P - Q) :=
    fun _ _ => rfl
  have hU_op : ‖toMFlat ((U : Matrix (Fin N) (Fin N) ℂ) - 1)‖ < r_det := by
    have h1 := mflat_norm_le_sqrt_card_mul_hsNormSq hN ((U : Matrix (Fin N) (Fin N) ℂ) - 1)
    have h2 : (N : ℝ) * TruthMines.Core.LinearAlgebra.hsNormSq ((U : Matrix (Fin N) (Fin N) ℂ) - 1) < r_det ^ 2 := by
      calc
        (N : ℝ) * TruthMines.Core.LinearAlgebra.hsNormSq ((U : Matrix (Fin N) (Fin N) ℂ) - 1)
            < (N : ℝ) * δ_inj ^ 2 := mul_lt_mul_of_pos_left hU_ball hNr_pos
        _ ≤ (N : ℝ) * (r_det / Real.sqrt (N : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (le_of_lt hδ_pos) (min_le_left _ _) 2) (le_of_lt hNr_pos)
        _ = r_det ^ 2 := by
              rw [div_pow, Real.sq_sqrt (le_of_lt hNr_pos), mul_div_cancel₀ _ (ne_of_gt hNr_pos)]
    have h3 : Real.sqrt ((N : ℝ) * TruthMines.Core.LinearAlgebra.hsNormSq ((U : Matrix (Fin N) (Fin N) ℂ) - 1)) < r_det := by
      rw [← Real.sqrt_sq (le_of_lt hr_det_pos)]
      exact Real.sqrt_lt_sqrt
        (mul_nonneg (le_of_lt hNr_pos) (TruthMines.Core.LinearAlgebra.hsNormSq_nonneg _)) h2
    exact lt_of_le_of_lt h1 h3
  have hV_op : ‖toMFlat ((V : Matrix (Fin N) (Fin N) ℂ) - 1)‖ < r_det := by
    have h1 := mflat_norm_le_sqrt_card_mul_hsNormSq hN ((V : Matrix (Fin N) (Fin N) ℂ) - 1)
    have h2 : (N : ℝ) * TruthMines.Core.LinearAlgebra.hsNormSq ((V : Matrix (Fin N) (Fin N) ℂ) - 1) < r_det ^ 2 := by
      calc
        (N : ℝ) * TruthMines.Core.LinearAlgebra.hsNormSq ((V : Matrix (Fin N) (Fin N) ℂ) - 1)
            < (N : ℝ) * δ_inj ^ 2 := mul_lt_mul_of_pos_left hV_ball hNr_pos
        _ ≤ (N : ℝ) * (r_det / Real.sqrt (N : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (le_of_lt hδ_pos) (min_le_left _ _) 2) (le_of_lt hNr_pos)
        _ = r_det ^ 2 := by
              rw [div_pow, Real.sq_sqrt (le_of_lt hNr_pos), mul_div_cancel₀ _ (ne_of_gt hNr_pos)]
    have h3 : Real.sqrt ((N : ℝ) * TruthMines.Core.LinearAlgebra.hsNormSq ((V : Matrix (Fin N) (Fin N) ℂ) - 1)) < r_det := by
      rw [← Real.sqrt_sq (le_of_lt hr_det_pos)]
      exact Real.sqrt_lt_sqrt
        (mul_nonneg (le_of_lt hNr_pos) (TruthMines.Core.LinearAlgebra.hsNormSq_nonneg _)) h2
    exact lt_of_le_of_lt h1 h3
  have hUV_mem : (toMFlat (U : Matrix (Fin N) (Fin N) ℂ), toMFlat (V : Matrix (Fin N) (Fin N) ℂ)) ∈
      Metric.ball (toMFlat (1 : Matrix (Fin N) (Fin N) ℂ), toMFlat (1 : Matrix (Fin N) (Fin N) ℂ)) r_det := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by rwa [dist_eq_norm, hto_sub], by rwa [dist_eq_norm, hto_sub]⟩
  have hdetU : flatDet N (toMFlat (U : Matrix (Fin N) (Fin N) ℂ)) = 1 :=
    (Matrix.mem_specialUnitaryGroup_iff.mp U.2).2
  have hdetV : flatDet N (toMFlat (V : Matrix (Fin N) (Fin N) ℂ)) = 1 :=
    (Matrix.mem_specialUnitaryGroup_iff.mp V.2).2
  let A : Matrix (Fin N) (Fin N) ℂ := (U : Matrix (Fin N) (Fin N) ℂ) - 1
  let B : Matrix (Fin N) (Fin N) ℂ := (V : Matrix (Fin N) (Fin N) ℂ) - 1
  let Δ : Matrix (Fin N) (Fin N) ℂ := (U : Matrix (Fin N) (Fin N) ℂ) - (V : Matrix (Fin N) (Fin N) ℂ)
  have htr_sq_le : ‖Δ.trace‖ ^ 2 ≤ (1 / 16 : ℝ) * TruthMines.Core.LinearAlgebra.hsNormSq Δ := by
    have h1 := hr_det _ hUV_mem
    dsimp only at h1
    rw [hdetU, hdetV, sub_self, hto_sub, flatTraceCLM_apply, zero_sub, norm_neg] at h1
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hop := mflat_norm_sq_le_card_mul_hsNormSq hN Δ
    calc
      ‖Δ.trace‖ ^ 2 ≤ ε_det ^ 2 * ‖toMFlat Δ‖ ^ 2 := by rw [← mul_pow]; exact hsq
      _ ≤ ε_det ^ 2 * ((N : ℝ) * TruthMines.Core.LinearAlgebra.hsNormSq Δ) :=
            mul_le_mul_of_nonneg_left hop (sq_nonneg _)
      _ = ((1 / (16 * (N : ℝ))) * TruthMines.Core.LinearAlgebra.hsNormSq Δ) := by
            dsimp [ε_det]; field_simp [ne_of_gt hNr_pos]; ring
      _ ≤ (1 / 16 : ℝ) * TruthMines.Core.LinearAlgebra.hsNormSq Δ := by
            refine mul_le_mul_of_nonneg_right ?_ (TruthMines.Core.LinearAlgebra.hsNormSq_nonneg Δ)
            have h16N : (16 : ℝ) ≤ 16 * (N : ℝ) := by
              have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
              linarith
            exact one_div_le_one_div_of_le (by norm_num) h16N
  -- Decompose Δ = H + I • K with H = (Δ + Δᴴ) / 2, K = (-I / 2) • (Δ - Δᴴ) Hermitian
  let H : Matrix (Fin N) (Fin N) ℂ := ((2 : ℂ)⁻¹) • (Δ + Δᴴ)
  let K : Matrix (Fin N) (Fin N) ℂ := (-(Complex.I * (2 : ℂ)⁻¹)) • (Δ - Δᴴ)
  have hH_herm : H.IsHermitian := by
    dsimp only [H]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, add_comm]
    have hc : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by norm_num
    rw [hc]
  have hK_herm : K.IsHermitian := by
    dsimp only [K]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose]
    have hc : star (-(Complex.I * (2 : ℂ)⁻¹)) = Complex.I * (2 : ℂ)⁻¹ := by simp
    rw [hc]
    ext i j; simp; ring
  have hΔ_decomp : Δ = H + Complex.I • K := by
    dsimp only [H, K]
    rw [smul_smul]
    have hc : Complex.I * -(Complex.I * (2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      calc
        Complex.I * -(Complex.I * (2 : ℂ)⁻¹) = -((Complex.I * Complex.I) * (2 : ℂ)⁻¹) := by ring
        _ = (2 : ℂ)⁻¹ := by rw [Complex.I_mul_I]; ring
    rw [hc]
    ext i j; simp; ring
  have hnorm_HK : TruthMines.Core.LinearAlgebra.hsNormSq Δ =
      TruthMines.Core.LinearAlgebra.hsNormSq H + TruthMines.Core.LinearAlgebra.hsNormSq K := by
    have horth_gen : ∀ {M₁ M₂ : Matrix (Fin N) (Fin N) ℂ},
        M₁.IsHermitian → M₂.IsHermitian →
        TruthMines.Core.LinearAlgebra.hsNormSq (M₁ + Complex.I • M₂) =
          TruthMines.Core.LinearAlgebra.hsNormSq M₁ + TruthMines.Core.LinearAlgebra.hsNormSq M₂ := by
      intro M₁ M₂ h1 h2
      have hre := congrArg Complex.re
        (TruthMines.Core.LinearAlgebra.hsInner_self_eq_hsNormSq (M₁ + Complex.I • M₂))
      rw [Complex.ofReal_re] at hre
      rw [← hre, TruthMines.Core.LinearAlgebra.hsInner_add_left, TruthMines.Core.LinearAlgebra.hsInner_add_right,
        TruthMines.Core.LinearAlgebra.hsInner_add_right, TruthMines.Core.LinearAlgebra.hsInner_self_eq_hsNormSq,
        TruthMines.Core.LinearAlgebra.hsInner_smul_right, TruthMines.Core.LinearAlgebra.hsInner_smul_left,
        TruthMines.Core.LinearAlgebra.hsInner_smul_left, TruthMines.Core.LinearAlgebra.hsInner_smul_right,
        TruthMines.Core.LinearAlgebra.hsInner_self_eq_hsNormSq]
      have him1 : (TruthMines.Core.LinearAlgebra.hsInner M₁ M₂).im = 0 :=
        TruthMines.Core.LinearAlgebra.hsInner_hermitian_im_eq_zero h1 h2
      have him2 : (TruthMines.Core.LinearAlgebra.hsInner M₂ M₁).im = 0 :=
        TruthMines.Core.LinearAlgebra.hsInner_hermitian_im_eq_zero h2 h1
      simp [him1, him2]
    rw [hΔ_decomp, horth_gen hH_herm hK_herm]
  -- Bound 1: Unitarity Uᴴ U = Vᴴ V = 1 implies hsNormSq H ≤ (1 / 8) hsNormSq Δ
  have hUU : (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * (U : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp U.2).1
  have hVV : (V : Matrix (Fin N) (Fin N) ℂ)ᴴ * (V : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp V.2).1
  have hAA : A + Aᴴ = -(Aᴴ * A) := by
    have h1 : (1 + A)ᴴ * (1 + A) = 1 := by
      have : (1 : Matrix (Fin N) (Fin N) ℂ) + A = (U : Matrix (Fin N) (Fin N) ℂ) := by
        dsimp [A]; abel
      rwa [this]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.add_mul,
      Matrix.one_mul, Matrix.mul_add, Matrix.mul_one] at h1
    ext i j
    have hij := congrFun (congrFun h1 i) j
    simp only [Matrix.add_apply, Matrix.neg_apply] at hij ⊢
    linear_combination hij
  have hBB : B + Bᴴ = -(Bᴴ * B) := by
    have h1 : (1 + B)ᴴ * (1 + B) = 1 := by
      have : (1 : Matrix (Fin N) (Fin N) ℂ) + B = (V : Matrix (Fin N) (Fin N) ℂ) := by
        dsimp [B]; abel
      rwa [this]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.add_mul,
      Matrix.one_mul, Matrix.mul_add, Matrix.mul_one] at h1
    ext i j
    have hij := congrFun (congrFun h1 i) j
    simp only [Matrix.add_apply, Matrix.neg_apply] at hij ⊢
    linear_combination hij
  have hΔ_AB : Δ = A - B := by dsimp [Δ, A, B]; abel
  have hquad_alg : ∀ X Y : Matrix (Fin N) (Fin N) ℂ,
      -(Xᴴ * X) - -(Yᴴ * Y) = -((X - Y)ᴴ * X) - Yᴴ * (X - Y) := fun X Y => by
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  have hH_quad : H = ((2 : ℂ)⁻¹) • (-(Δᴴ * A) + -(Bᴴ * Δ)) := by
    dsimp only [H]
    congr 1
    have h1 : Δ + Δᴴ = (A + Aᴴ) - (B + Bᴴ) := by
      rw [hΔ_AB, Matrix.conjTranspose_sub]; abel
    rw [h1, hAA, hBB, hquad_alg A B, ← hΔ_AB, sub_eq_add_neg]
  have hH_hs : TruthMines.Core.LinearAlgebra.hsNormSq H ≤ (1 / 16 : ℝ) * TruthMines.Core.LinearAlgebra.hsNormSq Δ := by
    rw [hH_quad, TruthMines.Core.LinearAlgebra.hsNormSq_smul]
    have hhalf_sq : ‖((2 : ℂ)⁻¹)‖ ^ 2 = (1 / 4 : ℝ) := by norm_num
    rw [hhalf_sq]
    have hsum_le := hsNormSq_add_le_two_mul (-(Δᴴ * A)) (-(Bᴴ * Δ))
    rw [TruthMines.Core.LinearAlgebra.hsNormSq_neg, TruthMines.Core.LinearAlgebra.hsNormSq_neg] at hsum_le
    have hm1 : TruthMines.Core.LinearAlgebra.hsNormSq (Δᴴ * A) ≤ (1 / 16 : ℝ) * TruthMines.Core.LinearAlgebra.hsNormSq Δ := by
      calc
        TruthMines.Core.LinearAlgebra.hsNormSq (Δᴴ * A)
            ≤ TruthMines.Core.LinearAlgebra.hsNormSq Δᴴ * TruthMines.Core.LinearAlgebra.hsNormSq A := hsNormSq_mul_le _ _
        _ = TruthMines.Core.LinearAlgebra.hsNormSq A * TruthMines.Core.LinearAlgebra.hsNormSq Δ := by
              rw [TruthMines.Core.LinearAlgebra.hsNormSq_conjTranspose, mul_comm]
        _ ≤ (1 / 4) ^ 2 * TruthMines.Core.LinearAlgebra.hsNormSq Δ := by
              refine mul_le_mul_of_nonneg_right ?_ (TruthMines.Core.LinearAlgebra.hsNormSq_nonneg Δ)
              exact le_trans (le_of_lt hU_ball)
                (pow_le_pow_left₀ (le_of_lt hδ_pos) (min_le_right _ _) 2)
        _ = (1 / 16 : ℝ) * TruthMines.Core.LinearAlgebra.hsNormSq Δ := by ring
    have hm2 : TruthMines.Core.LinearAlgebra.hsNormSq (Bᴴ * Δ) ≤ (1 / 16 : ℝ) * TruthMines.Core.LinearAlgebra.hsNormSq Δ := by
      calc
        TruthMines.Core.LinearAlgebra.hsNormSq (Bᴴ * Δ)
            ≤ TruthMines.Core.LinearAlgebra.hsNormSq Bᴴ * TruthMines.Core.LinearAlgebra.hsNormSq Δ := hsNormSq_mul_le _ _
        _ = TruthMines.Core.LinearAlgebra.hsNormSq B * TruthMines.Core.LinearAlgebra.hsNormSq Δ := by
              rw [TruthMines.Core.LinearAlgebra.hsNormSq_conjTranspose]
        _ ≤ (1 / 4) ^ 2 * TruthMines.Core.LinearAlgebra.hsNormSq Δ := by
              refine mul_le_mul_of_nonneg_right ?_ (TruthMines.Core.LinearAlgebra.hsNormSq_nonneg Δ)
              exact le_trans (le_of_lt hV_ball)
                (pow_le_pow_left₀ (le_of_lt hδ_pos) (min_le_right _ _) 2)
        _ = (1 / 16 : ℝ) * TruthMines.Core.LinearAlgebra.hsNormSq Δ := by ring
    linarith
  -- Bound 2: suProj N U = suProj N V implies traceless part K₀ of K is 0!
  have hK_helper : ∀ (M : Matrix (Fin N) (Fin N) ℂ), M.IsHermitian →
      let M₀ := M - (M.trace / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ)
      M₀.IsHermitian ∧ M₀.trace = 0 ∧
        (∀ a : Fin (N ^ 2 - 1),
          TruthMines.Core.LinearAlgebra.hsInner (suFinBasis N a) M₀ =
            TruthMines.Core.LinearAlgebra.hsInner (suFinBasis N a) M) := by
    intro M hMH M₀
    have hMtr_im : M.trace.im = 0 := by
      have hst : star M.trace = M.trace := by
        have h1 : star M.trace = (Mᴴ).trace := by
          unfold Matrix.trace Matrix.diag; simp [Matrix.conjTranspose_apply]
        rw [h1, hMH.eq]
      exact Complex.conj_eq_iff_im.mp hst
    have hdiv_conj : star (M.trace / (N : ℂ)) = M.trace / (N : ℂ) := by
      rw [star_div₀, Complex.star_def, Complex.conj_eq_iff_im.mpr hMtr_im, Complex.conj_natCast]
    have h1 : M₀.IsHermitian := by
      dsimp only [M₀]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, hMH.eq,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hdiv_conj]
    have h2 : M₀.trace = 0 := by
      dsimp only [M₀]
      have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
        smul_eq_mul, div_mul_cancel₀ _ hNc, sub_self]
    refine ⟨h1, h2, fun a => ?_⟩
    have hsub : M₀ = M + (-(M.trace / (N : ℂ))) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
      dsimp only [M₀]; simp [sub_eq_add_neg]
    rw [hsub, TruthMines.Core.LinearAlgebra.hsInner_add_right, TruthMines.Core.LinearAlgebra.hsInner_smul_right]
    have htr1 : TruthMines.Core.LinearAlgebra.hsInner (suFinBasis N a) 1 = (suFinBasis N a).trace := by
      unfold TruthMines.Core.LinearAlgebra.hsInner
      rw [(suFinBasis_isHermitian N a).eq, Matrix.mul_one]
    rw [htr1, suFinBasis_trace_eq_zero, mul_zero, add_zero]
  rcases hK_helper K hK_herm with ⟨hK₀_herm, hK₀_tr, hK₀_inner⟩
  let K₀ : Matrix (Fin N) (Fin N) ℂ :=
    K - (K.trace / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ)
  have hK₀_zero : K₀ = 0 := by
    dsimp only [K₀]
    rw [suFinBasis_expand_of_isHermitian_of_trace_eq_zero hN hK₀_herm hK₀_tr]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hproj_zero : suProj N Δ a = 0 := by
      dsimp only [Δ]; rw [suProj_sub, hproj, sub_self, Pi.zero_apply]
    have hinner_K : (TruthMines.Core.LinearAlgebra.hsInner (suFinBasis N a) K).re = suProj N Δ a := by
      dsimp only [K, suProj]
      have hsub : Δ - Δᴴ = Δ + (-1 : ℂ) • Δᴴ := by simp [sub_eq_add_neg]
      rw [TruthMines.Core.LinearAlgebra.hsInner_smul_right, hsub, TruthMines.Core.LinearAlgebra.hsInner_add_right,
        TruthMines.Core.LinearAlgebra.hsInner_smul_right]
      have hconj_Δ : TruthMines.Core.LinearAlgebra.hsInner (suFinBasis N a) Δᴴ =
          star (TruthMines.Core.LinearAlgebra.hsInner (suFinBasis N a) Δ) := by
        rw [TruthMines.Core.LinearAlgebra.hsInner_conj_symm]
        unfold TruthMines.Core.LinearAlgebra.hsInner
        rw [(suFinBasis_isHermitian N a).eq, Matrix.trace_mul_comm]
      rw [hconj_Δ]
      set z := TruthMines.Core.LinearAlgebra.hsInner (suFinBasis N a) Δ
      simp only [Complex.star_def, Complex.mul_re, Complex.neg_re, Complex.neg_im,
        Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
        Complex.conj_re, Complex.conj_im]
      norm_num
      ring
    rw [congrArg Complex.re (hK₀_inner a), hinner_K, hproj_zero, Complex.ofReal_zero, zero_smul]
  have hK_eq_scalar : K = (K.trace / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) :=
    sub_eq_zero.mp hK₀_zero
  have hKtr_le : ‖K.trace‖ ≤ ‖Δ.trace‖ := by
    dsimp only [K]
    rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_conjTranspose, smul_eq_mul, norm_mul]
    have hn1 : ‖-(Complex.I * (2 : ℂ)⁻¹)‖ = (1 / 2 : ℝ) := by
      rw [norm_neg, norm_mul, Complex.norm_I, one_mul]; norm_num
    rw [hn1]
    have hn2 : ‖Δ.trace - star Δ.trace‖ ≤ 2 * ‖Δ.trace‖ := by
      calc
        ‖Δ.trace - star Δ.trace‖ ≤ ‖Δ.trace‖ + ‖star Δ.trace‖ := norm_sub_le _ _
        _ = 2 * ‖Δ.trace‖ := by rw [norm_star]; ring
    linarith
  have hK_hs : TruthMines.Core.LinearAlgebra.hsNormSq K ≤ (1 / 16 : ℝ) * TruthMines.Core.LinearAlgebra.hsNormSq Δ := by
    rw [hK_eq_scalar, TruthMines.Core.LinearAlgebra.hsNormSq_smul,
      TruthMines.Core.LinearAlgebra.hsNormSq_unitary (Submonoid.one_mem _), Fintype.card_fin, norm_div,
      Complex.norm_natCast, div_pow]
    have hcanc : ‖K.trace‖ ^ 2 / (N : ℝ) ^ 2 * (N : ℝ) = ‖K.trace‖ ^ 2 / (N : ℝ) := by
      field_simp [ne_of_gt hNr_pos]
    rw [hcanc]
    have h1 : ‖K.trace‖ ^ 2 / (N : ℝ) ≤ ‖K.trace‖ ^ 2 :=
      div_le_self (sq_nonneg _) (by exact_mod_cast hN)
    have h2 : ‖K.trace‖ ^ 2 ≤ ‖Δ.trace‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hKtr_le 2
    linarith
  have hΔ_hs_zero : TruthMines.Core.LinearAlgebra.hsNormSq Δ = 0 := by
    linarith [TruthMines.Core.LinearAlgebra.hsNormSq_nonneg Δ]
  have hΔ_zero : Δ = 0 := (TruthMines.Core.LinearAlgebra.hsNormSq_eq_zero_iff Δ).mp hΔ_hs_zero
  exact Subtype.ext (sub_eq_zero.mp hΔ_zero)

end LocalInjectivity

/-! ## Section 3: Smooth Exponential Chart and Quadratic `SU(N)` Haar Density -/

section SmoothExpHelpers

section SmoothExpOp
open scoped Matrix.Norms.Operator

private theorem contDiff_sunExpCoord_entry {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun x : Fin (N ^ 2 - 1) → ℝ =>
        ((sunExpCoord hN x : SUN N) : Matrix (Fin N) (Fin N) ℂ) i j) := by
  have hentry_le : ∀ (M : Matrix (Fin N) (Fin N) ℂ) (r c : Fin N), ‖M r c‖ ≤ ‖M‖ := by
    intro M r c
    rw [Matrix.linfty_opNorm_def]
    have h1 : ‖M r c‖₊ ≤ ∑ k : Fin N, ‖M r k‖₊ :=
      Finset.single_le_sum (f := fun k : Fin N => ‖M r k‖₊)
        (fun _ _ => bot_le) (Finset.mem_univ c)
    have h2 : (∑ k : Fin N, ‖M r k‖₊) ≤
        (Finset.univ : Finset (Fin N)).sup fun r' : Fin N => ∑ k : Fin N, ‖M r' k‖₊ :=
      Finset.le_sup (f := fun r' : Fin N => ∑ k : Fin N, ‖M r' k‖₊) (Finset.mem_univ r)
    exact NNReal.coe_le_coe.mpr (le_trans h1 h2)
  have hbdd_entry : IsBoundedLinearMap ℝ (fun M : Matrix (Fin N) (Fin N) ℂ => M i j) :=
    { map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
      bound := ⟨1, zero_lt_one, fun M => by rw [one_mul]; exact hentry_le M i j⟩ }
  have hcd_alg : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : Fin (N ^ 2 - 1) → ℝ => Complex.I • suAlgOfCoord N x) := by
    have hfn : (fun x : Fin (N ^ 2 - 1) → ℝ => Complex.I • suAlgOfCoord N x) =
        fun x => ∑ a : Fin (N ^ 2 - 1), x a • (Complex.I • suFinBasis N a) := by
      funext x
      unfold suAlgOfCoord
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      ext r c
      simp [Matrix.smul_apply, Complex.real_smul]
      ring
    rw [hfn]
    refine ContDiff.sum fun a _ => ?_
    have hcoord : IsBoundedLinearMap ℝ (fun x : Fin (N ^ 2 - 1) → ℝ => x a) :=
      { map_add := fun _ _ => rfl
        map_smul := fun _ _ => rfl
        bound := ⟨1, zero_lt_one, fun x => by rw [one_mul]; exact norm_le_pi_norm x a⟩ }
    exact hcoord.contDiff.smul contDiff_const
  have hcd_exp : ContDiff ℝ (⊤ : ℕ∞)
      (NormedSpace.exp : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ) :=
    contDiff_iff_contDiffAt.mpr fun M => (NormedSpace.exp_analytic (𝕂 := ℝ) M).contDiffAt
  have hfn : (fun x : Fin (N ^ 2 - 1) → ℝ =>
      ((sunExpCoord hN x : SUN N) : Matrix (Fin N) (Fin N) ℂ) i j) =
      (fun M : Matrix (Fin N) (Fin N) ℂ => M i j) ∘
        (NormedSpace.exp ∘ fun x : Fin (N ^ 2 - 1) → ℝ => Complex.I • suAlgOfCoord N x) := by
    funext x
    change (TruthMines.Core.LinearAlgebra.unitaryExp (suAlgOfCoord N x) 1) i j = _
    unfold TruthMines.Core.LinearAlgebra.unitaryExp
    rw [one_smul]
    rfl
  rw [hfn]
  exact hbdd_entry.contDiff.comp (hcd_exp.comp hcd_alg)

end SmoothExpOp

theorem continuous_sunExpCoord {N : ℕ} (hN : 1 ≤ N) :
    Continuous (sunExpCoord hN) :=
  Continuous.subtype_mk
    (continuous_pi fun i => continuous_pi fun j => (contDiff_sunExpCoord_entry hN i j).continuous) _

private theorem continuous_suProj_on_SUN (N : ℕ) :
    Continuous (fun U : SUN N => suProj N ((U : SUN N) : Matrix (Fin N) (Fin N) ℂ)) := by
  refine continuous_pi fun a => ?_
  unfold suProj
  refine Complex.continuous_im.comp ?_
  simp_rw [TruthMines.Core.LinearAlgebra.hsInner_eq_sum]
  refine continuous_finsetSum Finset.univ fun i _ =>
    continuous_finsetSum Finset.univ fun j _ => ?_
  exact continuous_const.mul
    (((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)))

private theorem contDiff_suProj_of_entries {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    {M : E → Matrix (Fin N) (Fin N) ℂ}
    (hM : ∀ i j : Fin N, ContDiff ℝ (⊤ : ℕ∞) (fun x => M x i j)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => suProj N (M x)) := by
  refine contDiff_pi.mpr fun a => ?_
  have hfn : (fun x => suProj N (M x) a) =
      fun x => Complex.imCLM (∑ i : Fin N, ∑ j : Fin N,
        star (suFinBasis N a i j) * M x i j) := by
    funext x
    unfold suProj
    rw [TruthMines.Core.LinearAlgebra.hsInner_eq_sum]
    rfl
  rw [hfn]
  refine Complex.imCLM.contDiff.comp ?_
  refine ContDiff.sum fun i _ => ?_
  refine ContDiff.sum fun j _ => ?_
  exact contDiff_const.mul (hM i j)

private theorem contDiff_suProj_comp_sunExpCoord {N : ℕ} (hN : 1 ≤ N) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun x : Fin (N ^ 2 - 1) → ℝ =>
        suProj N ((sunExpCoord hN x : SUN N) : Matrix (Fin N) (Fin N) ℂ)) :=
  contDiff_suProj_of_entries (fun i j => contDiff_sunExpCoord_entry hN i j)

private theorem contDiff_suProj_comp_mul_sunExpCoord {N : ℕ} (hN : 1 ≤ N) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun q : (Fin (N ^ 2 - 1) → ℝ) × (Fin (N ^ 2 - 1) → ℝ) =>
        suProj N (((sunExpCoord hN q.1 * sunExpCoord hN q.2 : SUN N) :
          Matrix (Fin N) (Fin N) ℂ))) := by
  refine contDiff_suProj_of_entries fun i k => ?_
  have hfn : (fun q : (Fin (N ^ 2 - 1) → ℝ) × (Fin (N ^ 2 - 1) → ℝ) =>
      (((sunExpCoord hN q.1 * sunExpCoord hN q.2 : SUN N) :
        Matrix (Fin N) (Fin N) ℂ)) i k) =
      fun q => ∑ j : Fin N,
        (((sunExpCoord hN q.1 : SUN N) : Matrix (Fin N) (Fin N) ℂ) i j) *
          (((sunExpCoord hN q.2 : SUN N) : Matrix (Fin N) (Fin N) ℂ) j k) := by
    funext q
    change ((((sunExpCoord hN q.1 : SUN N) : Matrix (Fin N) (Fin N) ℂ) *
      ((sunExpCoord hN q.2 : SUN N) : Matrix (Fin N) (Fin N) ℂ)) i k) = _
    rw [Matrix.mul_apply]
  rw [hfn]
  refine ContDiff.sum fun j _ => ?_
  exact ((contDiff_sunExpCoord_entry hN i j).comp contDiff_fst).mul
    ((contDiff_sunExpCoord_entry hN j k).comp contDiff_snd)

private theorem suProj_norm_le_card_mul_sqrt_hsNormSq {N : ℕ} (hN : 1 ≤ N)
    (M : Matrix (Fin N) (Fin N) ℂ) :
    ‖suProj N M‖ ≤ ((N : ℝ) ^ 2) * Real.sqrt (TruthMines.Core.LinearAlgebra.hsNormSq M) := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro a
  rw [Real.norm_eq_abs]
  unfold suProj
  have hbasis_hs1 : TruthMines.Core.LinearAlgebra.hsNormSq (suFinBasis N a) = 1 := by
    have hre := congrArg Complex.re (TruthMines.Core.LinearAlgebra.hsInner_self_eq_hsNormSq (suFinBasis N a))
    rw [hsInner_suFinBasis hN a a] at hre
    simp only [ ↓reduceIte, Complex.one_re, Complex.ofReal_re] at hre
    exact hre.symm
  have hbasis_le1 : ∀ i j : Fin N, ‖suFinBasis N a i j‖ ≤ 1 := by
    intro i j
    have h1 := entry_norm_le_sqrt_hsNormSq (suFinBasis N a) i j
    rw [hbasis_hs1, Real.sqrt_one] at h1
    exact h1
  calc
    |(TruthMines.Core.LinearAlgebra.hsInner (suFinBasis N a) M).im|
        ≤ ‖TruthMines.Core.LinearAlgebra.hsInner (suFinBasis N a) M‖ := Complex.abs_im_le_norm _
    _ ≤ ∑ i : Fin N, ∑ j : Fin N, ‖star (suFinBasis N a i j) * M i j‖ := by
          rw [TruthMines.Core.LinearAlgebra.hsInner_eq_sum]
          exact le_trans (norm_sum_le _ _)
            (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, Real.sqrt (TruthMines.Core.LinearAlgebra.hsNormSq M) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul, norm_star]
          calc
            ‖suFinBasis N a i j‖ * ‖M i j‖
                ≤ 1 * Real.sqrt (TruthMines.Core.LinearAlgebra.hsNormSq M) :=
                  mul_le_mul (hbasis_le1 i j) (entry_norm_le_sqrt_hsNormSq M i j)
                    (norm_nonneg _) zero_le_one
            _ = Real.sqrt (TruthMines.Core.LinearAlgebra.hsNormSq M) := one_mul _
    _ = ((N : ℝ) ^ 2) * Real.sqrt (TruthMines.Core.LinearAlgebra.hsNormSq M) := by
          simp [sq]
          ring

private theorem hasFDerivAt_suProj_comp_sunExpCoord_zero {N : ℕ} (hN : 1 ≤ N) :
    HasFDerivAt
      (fun x : Fin (N ^ 2 - 1) → ℝ =>
        suProj N ((sunExpCoord hN x : SUN N) : Matrix (Fin N) (Fin N) ℂ))
      (ContinuousLinearEquiv.refl ℝ (Fin (N ^ 2 - 1) → ℝ) :
        (Fin (N ^ 2 - 1) → ℝ) →L[ℝ] (Fin (N ^ 2 - 1) → ℝ))
      0 := by
  let E := Fin (N ^ 2 - 1) → ℝ
  let f_N : E → E := fun x => suProj N ((sunExpCoord hN x : SUN N) : Matrix (Fin N) (Fin N) ℂ)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add]
  have hf0 : f_N 0 = 0 := by
    dsimp only [f_N]
    rw [sunExpCoord_zero hN]
    exact suProj_one N
  let D := N ^ 2 - 1
  let C_quad : ℝ := ((N : ℝ) ^ 2) * ((D : ℝ) + 1)
  have hquad : ∀ x : E, ‖f_N x - f_N 0 - x‖ ≤ C_quad * ‖x‖ ^ 2 := by
    intro x
    rw [hf0, sub_zero]
    let R_rem : Matrix (Fin N) (Fin N) ℂ :=
      ((sunExpCoord hN x : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1 -
        (1 : ℂ) • (Complex.I • suAlgOfCoord N x)
    have hx_eq : f_N x - x = suProj N R_rem := by
      have hlin_sub : ∀ A B : Matrix (Fin N) (Fin N) ℂ,
          suProj N (A - B) = suProj N A - suProj N B := by
        intro A B
        ext a
        unfold suProj
        rw [sub_eq_add_neg, TruthMines.Core.LinearAlgebra.hsInner_add_right]
        have hneg : -B = (-1 : ℂ) • B := by ext i j; simp
        rw [hneg, TruthMines.Core.LinearAlgebra.hsInner_smul_right]
        simp
        ring
      dsimp only [R_rem]
      rw [hlin_sub, hlin_sub, suProj_one N, sub_zero, one_smul, suProj_I_smul_suAlgOfCoord hN x]
    rw [hx_eq]
    have hrem := hsNormSq_unitaryExp_sub_one_sub_linear_le (suAlgOfCoord_isHermitian N x) 1
    rw [one_pow, mul_one, hsNormSq_suAlgOfCoord hN] at hrem
    have hsum_le : (∑ a : Fin D, (x a) ^ 2) ≤ (D : ℝ) * ‖x‖ ^ 2 := by
      calc
        ∑ a : Fin D, (x a) ^ 2 ≤ ∑ _a : Fin D, ‖x‖ ^ 2 := by
          refine Finset.sum_le_sum fun a _ => ?_
          have h1 : |x a| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x a
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = (D : ℝ) * ‖x‖ ^ 2 := by simp
    have hsqrt_le : Real.sqrt (TruthMines.Core.LinearAlgebra.hsNormSq R_rem) ≤ ((D : ℝ) + 1) * ‖x‖ ^ 2 := by
      have h1 : TruthMines.Core.LinearAlgebra.hsNormSq R_rem ≤ (((D : ℝ) + 1) * ‖x‖ ^ 2) ^ 2 := by
        have hs_nn : 0 ≤ ∑ a : Fin D, (x a) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hD1 : (∑ a : Fin D, (x a) ^ 2) ≤ ((D : ℝ) + 1) * ‖x‖ ^ 2 := by
          nlinarith [sq_nonneg ‖x‖]
        have hsq := pow_le_pow_left₀ hs_nn hD1 2
        have hrem' : TruthMines.Core.LinearAlgebra.hsNormSq R_rem ≤
            (5 / 12 : ℝ) * (∑ a : Fin D, (x a) ^ 2) ^ 2 := hrem
        nlinarith [sq_nonneg (∑ a : Fin D, (x a) ^ 2)]
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ((D : ℝ) + 1) * ‖x‖ ^ 2)]
      exact Real.sqrt_le_sqrt h1
    calc
      ‖suProj N R_rem‖
          ≤ ((N : ℝ) ^ 2) * Real.sqrt (TruthMines.Core.LinearAlgebra.hsNormSq R_rem) :=
            suProj_norm_le_card_mul_sqrt_hsNormSq hN R_rem
      _ ≤ ((N : ℝ) ^ 2) * (((D : ℝ) + 1) * ‖x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsqrt_le (sq_nonneg _)
      _ = C_quad * ‖x‖ ^ 2 := by dsimp [C_quad]; ring
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hC_nn : 0 ≤ C_quad := by dsimp [C_quad]; positivity
  have hC_pos : 0 < C_quad + 1 := by linarith
  filter_upwards [Metric.ball_mem_nhds (0 : E) (div_pos hε hC_pos)] with x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  change ‖f_N x - f_N 0 - x‖ ≤ ε * ‖x‖
  calc
    ‖f_N x - f_N 0 - x‖ ≤ C_quad * ‖x‖ ^ 2 := hquad x
    _ ≤ (C_quad + 1) * ‖x‖ * ‖x‖ := by nlinarith [sq_nonneg ‖x‖]
    _ ≤ (C_quad + 1) * (ε / (C_quad + 1)) * ‖x‖ := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_of_lt hx) (le_of_lt hC_pos)) (norm_nonneg x)
    _ = ε * ‖x‖ := by field_simp [ne_of_gt hC_pos]

end SmoothExpHelpers

section SmoothChartAndHaar

/-- Two-step 1D Mean Value Theorem bound on `[0, 1]` for functions with `ϕ 0 = 0`, `ϕ' 0 = 0`,
and `|ϕ'' t| ≤ M` on `[0, 1]`. -/
private theorem even_quadratic_mvt_on_unit {ϕ ϕ' ϕ'' : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hd1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ϕ (ϕ' t) t)
    (hd2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ϕ' (ϕ'' t) t)
    (h0 : ϕ 0 = 0) (h0' : ϕ' 0 = 0)
    (hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |ϕ'' t| ≤ M) :
    |ϕ 1| ≤ M / 2 := by
  have h1_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |ϕ' t| ≤ M * t := by
    intro t ht
    have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc 0 1 := fun u hu => ⟨hu.1, le_trans hu.2 ht.2⟩
    have hcont' : ContinuousOn ϕ' (Set.Icc 0 t) :=
      fun u hu => (hd2 u (hsub hu)).continuousAt.continuousWithinAt
    have hdiff' : DifferentiableOn ℝ ϕ' (Set.Icc 0 t) :=
      fun u hu => (hd2 u (hsub hu)).differentiableAt.differentiableWithinAt
    have hmp : MonotoneOn (fun u => M * u - ϕ' u) (Set.Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (((continuous_const.mul continuous_id).continuousOn).sub hcont')
        (((differentiable_id.const_mul M).differentiableOn).sub (hdiff'.mono interior_subset)) ?_
      intro u hu
      rw [interior_Icc] at hu
      have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hu.1, le_trans (le_of_lt hu.2) ht.2⟩
      have hd_sub : deriv (fun x : ℝ => M * x - ϕ' x) u = M * 1 - ϕ'' u :=
        (((hasDerivAt_id' u).const_mul M).sub (hd2 u hu_mem)).deriv
      rw [hd_sub]
      linarith [(abs_le.mp (hbd u hu_mem)).2]
    have hmn : MonotoneOn (fun u => M * u + ϕ' u) (Set.Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (((continuous_const.mul continuous_id).continuousOn).add hcont')
        (((differentiable_id.const_mul M).differentiableOn).add (hdiff'.mono interior_subset)) ?_
      intro u hu
      rw [interior_Icc] at hu
      have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hu.1, le_trans (le_of_lt hu.2) ht.2⟩
      have hd_add : deriv (fun x : ℝ => M * x + ϕ' x) u = M * 1 + ϕ'' u :=
        (((hasDerivAt_id' u).const_mul M).add (hd2 u hu_mem)).deriv
      rw [hd_add]
      linarith [(abs_le.mp (hbd u hu_mem)).1]
    have h0_in : (0 : ℝ) ∈ Set.Icc 0 t := ⟨le_rfl, ht.1⟩
    have ht_in : t ∈ Set.Icc 0 t := ⟨ht.1, le_rfl⟩
    have ha := hmp h0_in ht_in ht.1
    have hb := hmn h0_in ht_in ht.1
    simp only [mul_zero, h0', sub_zero, add_zero] at ha hb
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hcont : ContinuousOn ϕ (Set.Icc 0 1) :=
    fun u hu => (hd1 u hu).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ ϕ (Set.Icc 0 1) :=
    fun u hu => (hd1 u hu).differentiableAt.differentiableWithinAt
  have hd_quad : ∀ u : ℝ, HasDerivAt (fun x : ℝ => (M / 2) * x ^ 2) (M * u) u := by
    intro u; convert (hasDerivAt_pow 2 u).const_mul (M / 2) using 1; ring
  have hmp : MonotoneOn (fun u => (M / 2) * u ^ 2 - ϕ u) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (((continuous_const.mul (continuous_pow 2)).continuousOn).sub hcont)
      ((((differentiable_pow 2).const_mul (M / 2)).differentiableOn).sub
        (hdiff.mono interior_subset)) ?_
    intro u hu
    rw [interior_Icc] at hu
    have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hu.1, le_of_lt hu.2⟩
    rw [((hd_quad u).fun_sub (hd1 u hu_mem)).deriv]
    linarith [(abs_le.mp (h1_bound u hu_mem)).2]
  have hmn : MonotoneOn (fun u => (M / 2) * u ^ 2 + ϕ u) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (((continuous_const.mul (continuous_pow 2)).continuousOn).add hcont)
      ((((differentiable_pow 2).const_mul (M / 2)).differentiableOn).add
        (hdiff.mono interior_subset)) ?_
    intro u hu
    rw [interior_Icc] at hu
    have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hu.1, le_of_lt hu.2⟩
    rw [((hd_quad u).fun_add (hd1 u hu_mem)).deriv]
    linarith [(abs_le.mp (h1_bound u hu_mem)).1]
  have h0_in : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_in : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have ha := hmp h0_in h1_in zero_le_one
  have hb := hmn h0_in h1_in zero_le_one
  simp only [zero_pow (by decide : 2 ≠ 0), one_pow, mul_zero, mul_one, h0, sub_zero,
    add_zero] at ha hb
  have _ := hM
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem measurable_indicator_of_continuousOn_isOpen {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {S : Set X} (hS : IsOpen S) {g : X → ℝ} (hg : ContinuousOn g S) :
    Measurable (S.indicator g) := by
  refine measurable_of_isOpen fun U hU => ?_
  have hopen_inter : IsOpen (S ∩ g ⁻¹' U) := hg.isOpen_inter_preimage hS hU
  by_cases h0 : (0 : ℝ) ∈ U
  · have hpre : S.indicator g ⁻¹' U = (S ∩ g ⁻¹' U) ∪ Sᶜ := by
      ext x
      by_cases hx : x ∈ S <;> simp [hx, h0]
    rw [hpre]
    exact hopen_inter.measurableSet.union hS.isClosed_compl.measurableSet
  · have hpre : S.indicator g ⁻¹' U = S ∩ g ⁻¹' U := by
      ext x
      by_cases hx : x ∈ S <;> simp [hx, h0]
    rw [hpre]
    exact hopen_inter.measurableSet

private theorem eq_on_isOpen_of_setLIntegral_ofReal_eq {D : ℕ}
    {U : Set (Fin D → ℝ)} (hU : IsOpen U)
    {f g : (Fin D → ℝ) → ℝ} (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_pos : ∀ x ∈ U, 0 < f x) (hg_pos : ∀ x ∈ U, 0 < g x)
    (heq : ∀ {S : Set (Fin D → ℝ)}, MeasurableSet S → S ⊆ U →
      (∫⁻ x in S, ENNReal.ofReal (f x) ∂volume) =
        ∫⁻ x in S, ENNReal.ofReal (g x) ∂volume) :
    ∀ x ∈ U, f x = g x := by
  intro x₀ hx₀
  by_contra hne
  have hno_lt : ∀ (a b : (Fin D → ℝ) → ℝ),
      Continuous a → Continuous b → (∀ x ∈ U, 0 < a x) → (∀ x ∈ U, 0 < b x) →
      (∀ {S : Set (Fin D → ℝ)}, MeasurableSet S → S ⊆ U →
        (∫⁻ x in S, ENNReal.ofReal (a x) ∂volume) =
          ∫⁻ x in S, ENNReal.ofReal (b x) ∂volume) →
      ¬ (a x₀ < b x₀) := by
    intro a b ha_c hb_c ha_p hb_p hint_eq hlt
    have ha0 : 0 < a x₀ := ha_p x₀ hx₀
    have hb0 : 0 < b x₀ := hb_p x₀ hx₀
    let mid₁ : ℝ := (2 * a x₀ + b x₀) / 3
    let mid₂ : ℝ := (a x₀ + 2 * b x₀) / 3
    have hmid_pos : 0 < mid₂ := by dsimp [mid₂]; linarith
    have hmid_lt : mid₁ < mid₂ := by dsimp [mid₁, mid₂]; linarith
    let U_gap : Set (Fin D → ℝ) := U ∩ {x | a x < mid₁ ∧ mid₂ < b x}
    have hU_open : IsOpen U_gap :=
      hU.inter ((isOpen_Iio.preimage ha_c).inter (isOpen_Ioi.preimage hb_c))
    have hx₀_in : x₀ ∈ U_gap := ⟨hx₀, by dsimp [mid₁]; linarith, by dsimp [mid₂]; linarith⟩
    rcases Metric.isOpen_iff.mp hU_open x₀ hx₀_in with ⟨r_g, hr_g_pos, hr_g_sub⟩
    let S_g : Set (Fin D → ℝ) := Metric.ball x₀ r_g
    have hS_vol_ne0 : volume S_g ≠ 0 := by
      rw [Real.volume_pi_ball x₀ hr_g_pos]
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos (by positivity) _))
    have hS_vol_ne_top : volume S_g ≠ ⊤ := by
      rw [Real.volume_pi_ball x₀ hr_g_pos]; exact ENNReal.ofReal_ne_top
    have hle1 : (∫⁻ x in S_g, ENNReal.ofReal (a x) ∂volume) ≤
        volume S_g * ENNReal.ofReal mid₁ := by
      calc
        (∫⁻ x in S_g, ENNReal.ofReal (a x) ∂volume)
            ≤ ∫⁻ _x in S_g, ENNReal.ofReal mid₁ ∂volume :=
              setLIntegral_mono measurable_const fun x hx =>
                ENNReal.ofReal_le_ofReal (le_of_lt (hr_g_sub hx).2.1)
        _ = volume S_g * ENNReal.ofReal mid₁ := by
              rw [setLIntegral_const, mul_comm]
    have hge2 : volume S_g * ENNReal.ofReal mid₂ ≤
        ∫⁻ x in S_g, ENNReal.ofReal (b x) ∂volume := by
      calc
        volume S_g * ENNReal.ofReal mid₂
            = ∫⁻ _x in S_g, ENNReal.ofReal mid₂ ∂volume := by
              rw [setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ x in S_g, ENNReal.ofReal (b x) ∂volume :=
            setLIntegral_mono (ENNReal.continuous_ofReal.comp hb_c).measurable fun x hx =>
              ENNReal.ofReal_le_ofReal (le_of_lt (hr_g_sub hx).2.2)
    have hstrict_mid : volume S_g * ENNReal.ofReal mid₁ < volume S_g * ENNReal.ofReal mid₂ :=
      ENNReal.mul_lt_mul_right hS_vol_ne0 hS_vol_ne_top
        ((ENNReal.ofReal_lt_ofReal_iff hmid_pos).mpr hmid_lt)
    have heq_Sg : (∫⁻ x in S_g, ENNReal.ofReal (a x) ∂volume) =
        ∫⁻ x in S_g, ENNReal.ofReal (b x) ∂volume :=
      hint_eq Metric.isOpen_ball.measurableSet (fun x hx => (hr_g_sub hx).1)
    exact lt_irrefl _ (heq_Sg ▸ lt_of_le_of_lt hle1 (lt_of_lt_of_le hstrict_mid hge2))
  rcases lt_or_gt_of_ne hne with hfg | hgf
  · exact hno_lt f g hf_cont hg_cont hf_pos hg_pos heq hfg
  · exact hno_lt g f hg_cont hf_cont hg_pos hf_pos (fun h1 h2 => (heq h1 h2).symm) hgf

private theorem kernel_integral_even_quadratic_bound {D : ℕ}
    {r₃ r₅ r_y M₀_K M₂_K : ℝ}
    (hr₅_pos : 0 < r₅) (hr₅_lt_r₃ : r₅ < r₃) (hry_lt_r₃ : r_y < r₃)
    (hM₂_pos : 0 < M₂_K)
    (K_kern : (Fin D → ℝ) → (Fin D → ℝ) → ℝ)
    (hK_cd2 : ∀ z ∈ Metric.ball (0 : Fin D → ℝ) r₃, ∀ y ∈ Metric.ball (0 : Fin D → ℝ) r₃,
      ContDiffAt ℝ 2 (fun q : (Fin D → ℝ) × (Fin D → ℝ) => K_kern q.1 q.2) (z, y))
    (hM₀_K : ∀ q ∈ Metric.closedBall (0 : Fin D → ℝ) r₅ ×ˢ Metric.closedBall (0 : Fin D → ℝ) r_y,
      ‖K_kern q.1 q.2‖ ≤ M₀_K)
    (hM₂_B : ∀ q ∈ Metric.closedBall (0 : Fin D → ℝ) r₅ ×ˢ Metric.closedBall (0 : Fin D → ℝ) r_y,
      ‖fderiv ℝ (fun z' : Fin D → ℝ => fderiv ℝ (fun z'' : Fin D → ℝ => K_kern z'' q.2) z') q.1‖ ≤ M₂_K)
    (hBy_fin : volume (Metric.ball (0 : Fin D → ℝ) r_y) < ⊤)
    {x : Fin D → ℝ} (hx : ‖x‖ ≤ r₅)
    (heven_x : (∫ y in Metric.ball (0 : Fin D → ℝ) r_y, K_kern (-x) y ∂volume) =
      ∫ y in Metric.ball (0 : Fin D → ℝ) r_y, K_kern x y ∂volume) :
    |(∫ y in Metric.ball (0 : Fin D → ℝ) r_y, K_kern x y ∂volume) -
      ∫ y in Metric.ball (0 : Fin D → ℝ) r_y, K_kern 0 y ∂volume| ≤
      (M₂_K * (volume (Metric.ball (0 : Fin D → ℝ) r_y)).toReal / 2) * ‖x‖ ^ 2 := by
  let E := Fin D → ℝ
  let B_y : Set E := Metric.ball (0 : E) r_y
  have hBy_meas : MeasurableSet B_y := Metric.isOpen_ball.measurableSet
  have : IsFiniteMeasure (volume.restrict B_y) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hBy_fin⟩
  let D1_K : E → E → (E →L[ℝ] ℝ) := fun z y => fderiv ℝ (fun z' : E => K_kern z' y) z
  let D2_K : E → E → (E →L[ℝ] E →L[ℝ] ℝ) := fun z y => fderiv ℝ (fun z' : E => D1_K z' y) z
  have hD1_cd1 : ∀ z ∈ Metric.ball (0 : E) r₃, ∀ y ∈ Metric.ball (0 : E) r₃,
      ContDiffAt ℝ 1 (fun q : E × E => D1_K q.1 q.2) (z, y) := by
    intro z hz y hy
    have hD1_eq : ∀ z' ∈ Metric.ball (0 : E) r₃, ∀ y' ∈ Metric.ball (0 : E) r₃,
        D1_K z' y' = (fderiv ℝ (fun q : E × E => K_kern q.1 q.2) (z', y')).comp
          (ContinuousLinearMap.inl ℝ E E) := by
      intro z' hz' y' hy'
      have hdiff : DifferentiableAt ℝ (fun q : E × E => K_kern q.1 q.2) (z', y') :=
        (hK_cd2 z' hz' y' hy').differentiableAt (by decide)
      have hemb : HasFDerivAt (fun w : E => (w, y')) (ContinuousLinearMap.inl ℝ E E) z' :=
        (hasFDerivAt_id z').prodMk (hasFDerivAt_const y' z')
      exact (hdiff.hasFDerivAt.comp z' hemb).fderiv
    have hcongr : (fun q : E × E => D1_K q.1 q.2) =ᶠ[𝓝 (z, y)]
        fun q : E × E =>
          (fderiv ℝ (fun q' : E × E => K_kern q'.1 q'.2) q).comp
            (ContinuousLinearMap.inl ℝ E E) := by
      filter_upwards [(Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds ⟨hz, hy⟩] with q hq
      exact hD1_eq q.1 hq.1 q.2 hq.2
    let compInl : ((E × E) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun L => L.comp (ContinuousLinearMap.inl ℝ E E)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    have hfd := (hK_cd2 z hz y hy).fderiv_right (m := 1) (by decide)
    exact (compInl.contDiff.contDiffAt.comp (z, y) hfd).congr_of_eventuallyEq hcongr
  have hpt_K : ∀ y ∈ B_y,
      |(K_kern x y + K_kern (-x) y) / 2 - K_kern 0 y| ≤ (M₂_K / 2) * ‖x‖ ^ 2 := by
    intro y hy
    let ϕ : ℝ → ℝ := fun t => (K_kern (t • x) y + K_kern ((-t) • x) y) / 2 - K_kern 0 y
    let ϕ' : ℝ → ℝ := fun t =>
      ((D1_K (t • x) y) x - (D1_K ((-t) • x) y) x) / 2
    let ϕ'' : ℝ → ℝ := fun t =>
      (((D2_K (t • x) y) x) x + ((D2_K ((-t) • x) y) x) x) / 2
    have htx_in : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        t • x ∈ Metric.closedBall (0 : E) r₅ ∧ (-t) • x ∈ Metric.closedBall (0 : E) r₅ := by
      intro t ht
      have h1 : ‖t • x‖ ≤ r₅ := by
        rw [norm_smul, Real.norm_of_nonneg ht.1]
        calc
          t * ‖x‖ ≤ 1 * r₅ := mul_le_mul ht.2 hx (norm_nonneg x) zero_le_one
          _ = r₅ := one_mul r₅
      have h2 : ‖(-t) • x‖ ≤ r₅ := by rw [neg_smul, norm_neg]; exact h1
      exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using h1,
        by simpa [Metric.mem_closedBall, dist_zero_right] using h2⟩
    have hd1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ϕ (ϕ' t) t := by
      intro t ht
      rcases htx_in t ht with ⟨ht1, ht2⟩
      have hb1 : t • x ∈ Metric.ball (0 : E) r₃ := Metric.closedBall_subset_ball hr₅_lt_r₃ ht1
      have hb2 : (-t) • x ∈ Metric.ball (0 : E) r₃ := Metric.closedBall_subset_ball hr₅_lt_r₃ ht2
      have hy3 : y ∈ Metric.ball (0 : E) r₃ := Metric.ball_subset_ball (le_of_lt hry_lt_r₃) hy
      have hdf1 : DifferentiableAt ℝ (fun z' : E => K_kern z' y) (t • x) := by
        change DifferentiableAt ℝ ((fun q : E × E => K_kern q.1 q.2) ∘ (fun z' : E => (z', y))) (t • x)
        exact ((hK_cd2 (t • x) hb1 y hy3).differentiableAt (by decide)).comp (t • x)
          (differentiableAt_id.prodMk (differentiableAt_const y))
      have hdf2 : DifferentiableAt ℝ (fun z' : E => K_kern z' y) ((-t) • x) := by
        change DifferentiableAt ℝ ((fun q : E × E => K_kern q.1 q.2) ∘ (fun z' : E => (z', y))) ((-t) • x)
        exact ((hK_cd2 ((-t) • x) hb2 y hy3).differentiableAt (by decide)).comp ((-t) • x)
          (differentiableAt_id.prodMk (differentiableAt_const y))
      have hc1 : HasDerivAt (fun s : ℝ => K_kern (s • x) y) ((D1_K (t • x) y) x) t := by
        have h := HasFDerivAt.comp_hasDerivAt t hdf1.hasFDerivAt ((hasDerivAt_id t).smul_const x)
        rw [one_smul] at h
        exact h
      have hc2 : HasDerivAt (fun s : ℝ => K_kern ((-s) • x) y) (-((D1_K ((-t) • x) y) x)) t := by
        have h := HasFDerivAt.comp_hasDerivAt t hdf2.hasFDerivAt ((hasDerivAt_id t).neg.smul_const x)
        rw [neg_one_smul, map_neg] at h
        exact h
      convert ((hc1.add hc2).div_const 2).sub_const (K_kern 0 y) using 1
    have hd2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ϕ' (ϕ'' t) t := by
      intro t ht
      rcases htx_in t ht with ⟨ht1, ht2⟩
      have hb1 : t • x ∈ Metric.ball (0 : E) r₃ := Metric.closedBall_subset_ball hr₅_lt_r₃ ht1
      have hb2 : (-t) • x ∈ Metric.ball (0 : E) r₃ := Metric.closedBall_subset_ball hr₅_lt_r₃ ht2
      have hy3 : y ∈ Metric.ball (0 : E) r₃ := Metric.ball_subset_ball (le_of_lt hry_lt_r₃) hy
      have hdf1 : DifferentiableAt ℝ (fun z' : E => D1_K z' y) (t • x) := by
        change DifferentiableAt ℝ ((fun q : E × E => D1_K q.1 q.2) ∘ (fun z' : E => (z', y))) (t • x)
        exact ((hD1_cd1 (t • x) hb1 y hy3).differentiableAt (by decide)).comp (t • x)
          (differentiableAt_id.prodMk (differentiableAt_const y))
      have hdf2 : DifferentiableAt ℝ (fun z' : E => D1_K z' y) ((-t) • x) := by
        change DifferentiableAt ℝ ((fun q : E × E => D1_K q.1 q.2) ∘ (fun z' : E => (z', y))) ((-t) • x)
        exact ((hD1_cd1 ((-t) • x) hb2 y hy3).differentiableAt (by decide)).comp ((-t) • x)
          (differentiableAt_id.prodMk (differentiableAt_const y))
      let applyX : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ x
      have hc1 : HasDerivAt (fun s : ℝ => (D1_K (s • x) y) x) (((D2_K (t • x) y) x) x) t := by
        have h := HasFDerivAt.comp_hasDerivAt t
          (applyX.hasFDerivAt.comp (t • x) hdf1.hasFDerivAt) ((hasDerivAt_id t).smul_const x)
        rw [one_smul] at h
        exact h
      have hc2 : HasDerivAt (fun s : ℝ => (D1_K ((-s) • x) y) x)
          (-(((D2_K ((-t) • x) y) x) x)) t := by
        have h := HasFDerivAt.comp_hasDerivAt t
          (applyX.hasFDerivAt.comp ((-t) • x) hdf2.hasFDerivAt)
          ((hasDerivAt_id t).neg.smul_const x)
        rw [neg_one_smul, ContinuousLinearMap.comp_apply, map_neg, map_neg] at h
        exact h
      convert (hc1.sub hc2).div_const 2 using 1
      dsimp only [ϕ'']; ring
    have hbd2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |ϕ'' t| ≤ M₂_K * ‖x‖ ^ 2 := by
      intro t ht
      rcases htx_in t ht with ⟨ht1, ht2⟩
      have hy_cl : y ∈ Metric.closedBall (0 : E) r_y := Metric.ball_subset_closedBall hy
      have hb1 : ‖((D2_K (t • x) y) x) x‖ ≤ M₂_K * ‖x‖ ^ 2 := by
        calc
          ‖((D2_K (t • x) y) x) x‖ ≤ ‖(D2_K (t • x) y) x‖ * ‖x‖ :=
            ((D2_K (t • x) y) x).le_opNorm x
          _ ≤ (‖D2_K (t • x) y‖ * ‖x‖) * ‖x‖ :=
            mul_le_mul_of_nonneg_right ((D2_K (t • x) y).le_opNorm x) (norm_nonneg x)
          _ ≤ (M₂_K * ‖x‖) * ‖x‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hM₂_B (t • x, y) ⟨ht1, hy_cl⟩) (norm_nonneg x))
              (norm_nonneg x)
          _ = M₂_K * ‖x‖ ^ 2 := by ring
      have hb2 : ‖((D2_K ((-t) • x) y) x) x‖ ≤ M₂_K * ‖x‖ ^ 2 := by
        calc
          ‖((D2_K ((-t) • x) y) x) x‖ ≤ ‖(D2_K ((-t) • x) y) x‖ * ‖x‖ :=
            ((D2_K ((-t) • x) y) x).le_opNorm x
          _ ≤ (‖D2_K ((-t) • x) y‖ * ‖x‖) * ‖x‖ :=
            mul_le_mul_of_nonneg_right ((D2_K ((-t) • x) y).le_opNorm x) (norm_nonneg x)
          _ ≤ (M₂_K * ‖x‖) * ‖x‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hM₂_B ((-t) • x, y) ⟨ht2, hy_cl⟩) (norm_nonneg x))
              (norm_nonneg x)
          _ = M₂_K * ‖x‖ ^ 2 := by ring
      rw [Real.norm_eq_abs] at hb1 hb2
      dsimp only [ϕ'']
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have htri := abs_add_le (((D2_K (t • x) y) x) x) (((D2_K ((-t) • x) y) x) x)
      linarith
    have hmvt := even_quadratic_mvt_on_unit
      (M := M₂_K * ‖x‖ ^ 2) (by positivity) hd1 hd2
      (by dsimp [ϕ]; simp)
      (by dsimp [ϕ']; simp)
      hbd2
    have hϕ1 : ϕ 1 = (K_kern x y + K_kern (-x) y) / 2 - K_kern 0 y := by
      dsimp [ϕ]; rw [one_smul, neg_one_smul]
    rw [hϕ1] at hmvt
    linarith
  have hint_K : ∀ z ∈ Metric.closedBall (0 : E) r₅,
      Integrable (fun y : E => K_kern z y) (volume.restrict B_y) := by
    intro z hz
    refine (integrable_const (max 1 M₀_K)).mono ?_ ?_
    · have hc : ContinuousOn (fun y : E => K_kern z y) B_y :=
        fun y hy => (ContinuousAt.comp (f := fun y' : E => (z, y'))
          (hK_cd2 z (Metric.closedBall_subset_ball hr₅_lt_r₃ hz)
            y (Metric.ball_subset_ball (le_of_lt hry_lt_r₃) hy)).continuousAt
          (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
      exact hc.aestronglyMeasurable hBy_meas
    · filter_upwards [ae_restrict_mem hBy_meas] with y hy
      rw [Real.norm_of_nonneg (le_trans zero_le_one (le_max_left 1 M₀_K))]
      exact le_trans (hM₀_K (z, y) ⟨hz, Metric.ball_subset_closedBall hy⟩) (le_max_right _ _)
  have hx_cl5 : x ∈ Metric.closedBall (0 : E) r₅ := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hnx_cl5 : -x ∈ Metric.closedBall (0 : E) r₅ := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have h0_cl5 : (0 : E) ∈ Metric.closedBall (0 : E) r₅ :=
    Metric.mem_closedBall_self (le_of_lt hr₅_pos)
  have hint_x := hint_K x hx_cl5
  have hint_nx := hint_K (-x) hnx_cl5
  have hint_0 := hint_K 0 h0_cl5
  have hint_avg : Integrable (fun y : E => (K_kern x y + K_kern (-x) y) / 2) (volume.restrict B_y) :=
    (hint_x.add hint_nx).div_const 2
  have hw_diff_eq : (∫ y in B_y, K_kern x y ∂volume) - (∫ y in B_y, K_kern 0 y ∂volume) =
      ∫ y in B_y, ((K_kern x y + K_kern (-x) y) / 2 - K_kern 0 y) ∂volume := by
    have h1 : (∫ y in B_y, K_kern x y ∂volume) - (∫ y in B_y, K_kern 0 y ∂volume) =
        ((∫ y in B_y, K_kern x y ∂volume) + (∫ y in B_y, K_kern (-x) y ∂volume)) / 2 -
          (∫ y in B_y, K_kern 0 y ∂volume) := by
      rw [heven_x]; ring
    rw [h1, ← integral_add hint_x hint_nx]
    have h2 : ((∫ y in B_y, (K_kern x y + K_kern (-x) y) ∂volume) / 2) =
        ∫ y in B_y, ((K_kern x y + K_kern (-x) y) / 2) ∂volume :=
      (integral_div 2 (fun y : E => K_kern x y + K_kern (-x) y)).symm
    rw [h2, ← integral_sub hint_avg hint_0]
  rw [hw_diff_eq, ← Real.norm_eq_abs]
  calc
    ‖∫ y in B_y, ((K_kern x y + K_kern (-x) y) / 2 - K_kern 0 y) ∂volume‖
        ≤ ∫ y in B_y, ‖(K_kern x y + K_kern (-x) y) / 2 - K_kern 0 y‖ ∂volume :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ _y in B_y, (M₂_K / 2) * ‖x‖ ^ 2 ∂volume := by
          refine integral_mono_ae (hint_avg.sub hint_0).norm (integrable_const _) ?_
          filter_upwards [ae_restrict_mem hBy_meas] with y hy
          rw [Real.norm_eq_abs]
          exact hpt_K y hy
    _ = (M₂_K * (volume B_y).toReal / 2) * ‖x‖ ^ 2 := by
          rw [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul]
          ring

/-- **Master Local `𝔰𝔲(N)` Exponential Chart and Quadratic `SU(N)` Haar Density Theorem**:
For every `N ≥ 2` (`hN1 : 1 ≤ N`), there exist a chart radius `0 < r_chart ≤ 1`, an open
neighborhood `V_chart ⊆ SUN N` of `1`, a Frobenius radius `δ_chart > 0`, a continuous inverse
`Φ_inv : SUN N → (Fin (N² - 1) → ℝ)`, a positive constant `c_haar > 0`, a continuous even Jacobian
density `j_haar : (Fin (N² - 1) → ℝ) → ℝ`, and `C_jac > 0` such that:
1. `{U : SUN N | hsNormSq ((U : M_N(ℂ)) - 1) < δ_chart²} ⊆ V_chart`;
2. `sunExpCoord hN1` maps `B_euc := {x | ∑ a, x_a² < r_chart²}` homeomorphically onto `V_chart`
   with inverse `Φ_inv`;
3. `1 / 2 ≤ j_haar x ≤ 3 / 2`, `j_haar (-x) = j_haar x`, and
   `|j_haar x - 1| ≤ C_jac * ∑ a, x_a²` for all `x ∈ B_euc`;
4. For every measurable `F : SUN N → ℝ≥0∞`,
   `∫⁻ U in V_chart, F U ∂(sunHaar N) =
     ENNReal.ofReal c_haar *
       ∫⁻ x in B_euc, ENNReal.ofReal (j_haar x) * F (sunExpCoord hN1 x) ∂volume`. -/
theorem exists_sunHaar_localChart {N : ℕ} (hN : 2 ≤ N) :
    have hN1 : 1 ≤ N := le_trans (by decide) hN
    ∃ (r_chart δ_chart c_haar C_jac : ℝ) (V_chart : Set (SUN N))
      (Φ_inv : SUN N → (Fin (N ^ 2 - 1) → ℝ))
      (j_haar : (Fin (N ^ 2 - 1) → ℝ) → ℝ),
      0 < r_chart ∧ r_chart ≤ 1 ∧
      0 < δ_chart ∧ 0 < c_haar ∧ 0 < C_jac ∧
      IsOpen V_chart ∧ (1 : SUN N) ∈ V_chart ∧
      Continuous Φ_inv ∧ Continuous j_haar ∧
      (∀ U : SUN N,
        TruthMines.Core.LinearAlgebra.hsNormSq (((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) < δ_chart ^ 2 →
          U ∈ V_chart) ∧
      (∀ x : Fin (N ^ 2 - 1) → ℝ, (∑ a, (x a) ^ 2) < r_chart ^ 2 →
        sunExpCoord hN1 x ∈ V_chart ∧ Φ_inv (sunExpCoord hN1 x) = x) ∧
      (∀ U ∈ V_chart,
        (∑ a, (Φ_inv U a) ^ 2) < r_chart ^ 2 ∧ sunExpCoord hN1 (Φ_inv U) = U) ∧
      (∀ x : Fin (N ^ 2 - 1) → ℝ, (∑ a, (x a) ^ 2) < r_chart ^ 2 →
        1 / 2 ≤ j_haar x ∧ j_haar x ≤ 3 / 2 ∧
        j_haar (-x) = j_haar x ∧
        |j_haar x - 1| ≤ C_jac * (∑ a, (x a) ^ 2)) ∧
      (∀ {F : SUN N → ℝ≥0∞}, Measurable F →
        (∫⁻ U in V_chart, F U ∂(sunHaar N)) =
          ENNReal.ofReal c_haar *
            ∫⁻ x in {x : Fin (N ^ 2 - 1) → ℝ | (∑ a, (x a) ^ 2) < r_chart ^ 2},
              ENNReal.ofReal (j_haar x) * F (sunExpCoord hN1 x) ∂volume) := by
  classical
  have hN1 : 1 ≤ N := le_trans (by decide) hN
  let D : ℕ := N ^ 2 - 1
  have hD_pos : 0 < D := by
    dsimp [D]
    have h4 : 4 ≤ N ^ 2 := by nlinarith
    omega
  let E := Fin D → ℝ
  -- Step 1: Local injectivity of suProj N on SUN N and Inverse Function Theorem on f_N
  rcases exists_suProj_injOn_sunBall hN1 with ⟨δ_inj, hδ_inj_pos, hPi_inj⟩
  let f_N : E → E := fun x => suProj N ((sunExpCoord hN1 x : SUN N) : Matrix (Fin N) (Fin N) ℂ)
  have hf_cd_top : ContDiff ℝ (⊤ : ℕ∞) f_N := contDiff_suProj_comp_sunExpCoord hN1
  have hf_cd3 : ContDiffAt ℝ 3 f_N 0 := (hf_cd_top.contDiffAt (x := 0)).of_le (by simp)
  have hf_fderiv : HasFDerivAt f_N
      (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) 0 :=
    hasFDerivAt_suProj_comp_sunExpCoord_zero hN1
  have hf0 : f_N 0 = 0 := by dsimp [f_N]; rw [sunExpCoord_zero hN1]; exact suProj_one N
  obtain ⟨R, hR_coe, h0_src, h0_tgt, hsymm_cd3_zero⟩ :
      ∃ R : OpenPartialHomeomorph E E,
        (R : E → E) = f_N ∧ (0 : E) ∈ R.source ∧ (0 : E) ∈ R.target ∧
          ContDiffAt ℝ 3 R.symm 0 := by
    refine ⟨hf_cd3.toOpenPartialHomeomorph f_N hf_fderiv (by decide), rfl,
      hf_cd3.mem_toOpenPartialHomeomorph_source hf_fderiv (by decide), ?_, ?_⟩
    · have h := hf_cd3.image_mem_toOpenPartialHomeomorph_target hf_fderiv (by decide)
      rwa [hf0] at h
    · have h := hf_cd3.to_localInverse hf_fderiv (by decide)
      rwa [hf0] at h
  have hev_symm : ∀ᶠ y : E in 𝓝 0, y ∈ R.target ∧ ContDiffAt ℝ 3 R.symm y :=
    Filter.inter_mem (R.open_target.mem_nhds h0_tgt) (hsymm_cd3_zero.eventually (by simp))
  rcases Metric.eventually_nhds_iff_ball.mp hev_symm with ⟨r_symm, hr_symm_pos, hr_symm⟩
  -- Next choose r₀ > 0 inside R.source
  -- Choose r₀ > 0 so B₀ := ball 0 r₀ ⊆ R.source, f_N '' B₀ ⊆ {y | η_ext y = 1} ⊆ ball 0 r_symm?
  -- Even simpler: η_ext is continuous with η_ext 0 = 1, or define Φ_inv_global using ContDiffBump!
  -- Wait: Φ_inv only needs to be Continuous on SUN N and agree with R.symm ∘ suProj N near 1!
  have hev_r0 : ∀ᶠ x : E in 𝓝 0,
      x ∈ R.source ∧ f_N x ∈ Metric.ball (0 : E) (r_symm / 2) ∧
      TruthMines.Core.LinearAlgebra.hsNormSq (((sunExpCoord hN1 x : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) <
        (δ_inj / 2) ^ 2 := by
    have h1 : R.source ∈ 𝓝 (0 : E) := R.open_source.mem_nhds h0_src
    have h2 : f_N ⁻¹' Metric.ball (0 : E) (r_symm / 2) ∈ 𝓝 (0 : E) := by
      refine hf_cd_top.continuous.continuousAt.preimage_mem_nhds ?_
      rw [hf0]; exact Metric.ball_mem_nhds 0 (half_pos hr_symm_pos)
    have hcont_exp : Continuous (sunExpCoord hN1) := continuous_sunExpCoord hN1
    have hcont_hs : Continuous (fun U : SUN N =>
        TruthMines.Core.LinearAlgebra.hsNormSq (((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1)) := by
      unfold TruthMines.Core.LinearAlgebra.hsNormSq
      refine continuous_finsetSum Finset.univ fun i _ =>
        continuous_finsetSum Finset.univ fun j _ => ?_
      exact (((continuous_apply j).comp ((continuous_apply i).comp
        ((continuous_subtype_val : Continuous fun U : SUN N => (U : Matrix (Fin N) (Fin N) ℂ)).sub continuous_const))).norm).pow 2
    have h3 : (fun x : E =>
        TruthMines.Core.LinearAlgebra.hsNormSq (((sunExpCoord hN1 x : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1)) ⁻¹'
        Set.Iio ((δ_inj / 2) ^ 2) ∈ 𝓝 (0 : E) := by
      refine (hcont_hs.comp hcont_exp).continuousAt.preimage_mem_nhds ?_
      refine isOpen_Iio.mem_nhds ?_
      dsimp only [Function.comp_apply]
      rw [sunExpCoord_zero hN1]
      change TruthMines.Core.LinearAlgebra.hsNormSq ((1 : Matrix (Fin N) (Fin N) ℂ) - 1) < (δ_inj / 2) ^ 2
      rw [sub_self, (TruthMines.Core.LinearAlgebra.hsNormSq_eq_zero_iff 0).mpr rfl]
      positivity
    exact Filter.inter_mem h1 (Filter.inter_mem h2 h3)
  rcases Metric.eventually_nhds_iff_ball.mp hev_r0 with ⟨r₀, hr₀_pos, hr₀⟩
  -- Check that for any r ∈ (0, r₀], W_r := f_N '' ball 0 r is open in E and V_r := sunExpCoord '' ball 0 r is open in SUN N!
  have hcont_exp : Continuous (sunExpCoord hN1) := continuous_sunExpCoord hN1
  have hcont_hs : Continuous (fun U : SUN N =>
      TruthMines.Core.LinearAlgebra.hsNormSq (((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1)) := by
    unfold TruthMines.Core.LinearAlgebra.hsNormSq
    refine continuous_finsetSum Finset.univ fun i _ =>
      continuous_finsetSum Finset.univ fun j _ => ?_
    exact (((continuous_apply j).comp ((continuous_apply i).comp
      ((continuous_subtype_val : Continuous fun U : SUN N => (U : Matrix (Fin N) (Fin N) ℂ)).sub continuous_const))).norm).pow 2
  have hcont_proj_SUN : Continuous (fun U : SUN N =>
      suProj N ((U : SUN N) : Matrix (Fin N) (Fin N) ℂ)) := continuous_suProj_on_SUN N
  have hW_open : ∀ {r : ℝ}, 0 < r → r ≤ r₀ → IsOpen (f_N '' Metric.ball (0 : E) r) := by
    intro r _ hr_le
    have hset : f_N '' Metric.ball (0 : E) r =
        Metric.ball (0 : E) r_symm ∩ R.symm ⁻¹' Metric.ball (0 : E) r := by
      ext y
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hx0 := hr₀ x (Metric.ball_subset_ball hr_le hx)
        refine ⟨Metric.ball_subset_ball (half_le_self (le_of_lt hr_symm_pos)) hx0.2.1, ?_⟩
        have hleft := R.left_inv hx0.1
        rw [hR_coe] at hleft
        rwa [hleft]
      · rintro ⟨hy_ball, hsymm_in⟩
        refine ⟨R.symm y, hsymm_in, ?_⟩
        have hright := R.right_inv (hr_symm y hy_ball).1
        rwa [hR_coe] at hright
    rw [hset, isOpen_iff_mem_nhds]
    rintro y ⟨hy_ball, hy_pre⟩
    refine Filter.inter_mem (Metric.isOpen_ball.mem_nhds hy_ball) ?_
    exact (hr_symm y hy_ball).2.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hy_pre)
  let V_ball : ℝ → Set (SUN N) := fun r =>
    {U : SUN N |
      TruthMines.Core.LinearAlgebra.hsNormSq (((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) < (δ_inj / 2) ^ 2 ∧
      suProj N ((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) ∈ f_N '' Metric.ball (0 : E) r}
  have hV_open : ∀ {r : ℝ}, 0 < r → r ≤ r₀ → IsOpen (V_ball r) := by
    intro r hr hr_le
    exact (isOpen_Iio.preimage hcont_hs).inter ((hW_open hr hr_le).preimage hcont_proj_SUN)
  have h1_mem_V : ∀ {r : ℝ}, 0 < r → (1 : SUN N) ∈ V_ball r := by
    intro r hr
    refine ⟨?_, ⟨0, Metric.mem_ball_self hr, by rw [hf0]; exact (suProj_one N).symm⟩⟩
    have h0_hs : TruthMines.Core.LinearAlgebra.hsNormSq ((1 : Matrix (Fin N) (Fin N) ℂ) - 1) = 0 := by
      rw [sub_self, (TruthMines.Core.LinearAlgebra.hsNormSq_eq_zero_iff 0).mpr rfl]
    change TruthMines.Core.LinearAlgebra.hsNormSq ((1 : Matrix (Fin N) (Fin N) ℂ) - 1) < _
    rw [h0_hs]; positivity
  let Φ_raw : SUN N → E := fun U => R.symm (suProj N ((U : SUN N) : Matrix (Fin N) (Fin N) ℂ))
  have hbij_V : ∀ {r : ℝ}, r ≤ r₀ →
      (∀ x ∈ Metric.ball (0 : E) r, sunExpCoord hN1 x ∈ V_ball r ∧ Φ_raw (sunExpCoord hN1 x) = x) ∧
      (∀ U ∈ V_ball r, Φ_raw U ∈ Metric.ball (0 : E) r ∧ sunExpCoord hN1 (Φ_raw U) = U) ∧
      sunExpCoord hN1 '' Metric.ball (0 : E) r = V_ball r := by
    intro r hr_le
    have hleft_part : ∀ x ∈ Metric.ball (0 : E) r,
        sunExpCoord hN1 x ∈ V_ball r ∧ Φ_raw (sunExpCoord hN1 x) = x := by
      intro x hx
      have hx0 := hr₀ x (Metric.ball_subset_ball hr_le hx)
      have hleft := R.left_inv hx0.1
      rw [hR_coe] at hleft
      exact ⟨⟨hx0.2.2, ⟨x, hx, rfl⟩⟩, hleft⟩
    have hright_part : ∀ U ∈ V_ball r,
        Φ_raw U ∈ Metric.ball (0 : E) r ∧ sunExpCoord hN1 (Φ_raw U) = U := by
      rintro U ⟨hU_hs, x, hx_ball, hx_eq⟩
      have hx0 := hr₀ x (Metric.ball_subset_ball hr_le hx_ball)
      have hleft := R.left_inv hx0.1
      rw [hR_coe] at hleft
      have hΦ_eq : Φ_raw U = x := by
        dsimp only [Φ_raw]
        rw [← hx_eq, hleft]
      rw [hΦ_eq]
      refine ⟨hx_ball, ?_⟩
      exact hPi_inj
        (lt_trans hx0.2.2 (pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)))
        (lt_trans hU_hs (pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)))
        hx_eq
    refine ⟨hleft_part, hright_part, ?_⟩
    ext U
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (hleft_part x hx).1
    · intro hU; exact ⟨Φ_raw U, (hright_part U hU).1, (hright_part U hU).2⟩
  -- Step 2: Local group multiplication μ_chart(x, y) in coordinates
  let μ_chart : E → E → E := fun x y => Φ_raw (sunExpCoord hN1 x * sunExpCoord hN1 y)
  have hmul_cont : Continuous (fun p : E × E => sunExpCoord hN1 p.1 * sunExpCoord hN1 p.2) :=
    (hcont_exp.comp continuous_fst).mul (hcont_exp.comp continuous_snd)
  have hev_mul0 : ∀ᶠ p : E × E in 𝓝 (0, 0),
      sunExpCoord hN1 p.1 * sunExpCoord hN1 p.2 ∈ V_ball r₀ := by
    refine hmul_cont.continuousAt.preimage_mem_nhds ((hV_open hr₀_pos le_rfl).mem_nhds ?_)
    dsimp only
    rw [sunExpCoord_zero hN1, mul_one]
    exact h1_mem_V hr₀_pos
  rcases Metric.eventually_nhds_iff_ball.mp hev_mul0 with ⟨r₁, hr₁_pos, hr₁⟩
  let r₁' : ℝ := min r₀ r₁
  have hr₁'_pos : 0 < r₁' := lt_min hr₀_pos hr₁_pos
  -- μ_chart is ContDiffAt ℝ 3 at every point of ball 0 r₁' ×ˢ ball 0 r₁'
  have hμ_cd3 : ∀ p : E × E, p.1 ∈ Metric.ball (0 : E) r₁' → p.2 ∈ Metric.ball (0 : E) r₁' →
      ContDiffAt ℝ 3 (fun q : E × E => μ_chart q.1 q.2) p := by
    intro p hp1 hp2
    have hp_ball : p ∈ Metric.ball ((0 : E), (0 : E)) r₁ := by
      rw [Metric.mem_ball] at hp1 hp2
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (lt_of_lt_of_le hp1 (min_le_right _ _))
        (lt_of_lt_of_le hp2 (min_le_right _ _))
    have hV0 : sunExpCoord hN1 p.1 * sunExpCoord hN1 p.2 ∈ V_ball r₀ := hr₁ p hp_ball
    have hΦ_in : Φ_raw (sunExpCoord hN1 p.1 * sunExpCoord hN1 p.2) ∈ Metric.ball (0 : E) r₀ :=
      ((hbij_V le_rfl).2.1 _ hV0).1
    have hproj_eq : suProj N
        (((sunExpCoord hN1 p.1 * sunExpCoord hN1 p.2 : SUN N) : Matrix (Fin N) (Fin N) ℂ)) =
        f_N (Φ_raw (sunExpCoord hN1 p.1 * sunExpCoord hN1 p.2)) := by
      conv_lhs => rw [← ((hbij_V le_rfl).2.1 _ hV0).2]
    have hproj_in_symm : suProj N
        (((sunExpCoord hN1 p.1 * sunExpCoord hN1 p.2 : SUN N) : Matrix (Fin N) (Fin N) ℂ)) ∈
        Metric.ball (0 : E) r_symm := by
      rw [hproj_eq]
      exact Metric.ball_subset_ball (half_le_self (le_of_lt hr_symm_pos)) (hr₀ _ hΦ_in).2.1
    have hinner_cd : ContDiff ℝ (⊤ : ℕ∞) (fun q : E × E =>
        suProj N (((sunExpCoord hN1 q.1 * sunExpCoord hN1 q.2 : SUN N) :
          Matrix (Fin N) (Fin N) ℂ))) := contDiff_suProj_comp_mul_sunExpCoord hN1
    exact (hr_symm _ hproj_in_symm).2.comp p ((hinner_cd.contDiffAt (x := p)).of_le (by simp))
  -- Partial Jacobian determinant J_part(x, y) := (fderiv ℝ (fun y' => μ_chart x y') y).det
  let J_part : E → E → ℝ := fun x y => (fderiv ℝ (fun y' : E => μ_chart x y') y).det
  have hJ_eq_comp : ∀ x ∈ Metric.ball (0 : E) r₁', ∀ y ∈ Metric.ball (0 : E) r₁',
      fderiv ℝ (fun y' : E => μ_chart x y') y =
        (fderiv ℝ (fun q : E × E => μ_chart q.1 q.2) (x, y)).comp
          (ContinuousLinearMap.inr ℝ E E) := by
    intro x hx y hy
    have hcd := hμ_cd3 (x, y) hx hy
    have hdiff_p : DifferentiableAt ℝ (fun q : E × E => μ_chart q.1 q.2) (x, y) :=
      hcd.differentiableAt (by decide)
    have hemb : HasFDerivAt (fun y' : E => (x, y')) (ContinuousLinearMap.inr ℝ E E) y :=
      (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
    exact (hdiff_p.hasFDerivAt.comp y hemb).fderiv
  have hJ_zero : J_part 0 0 = 1 := by
    dsimp only [J_part]
    have hcongr : ∀ᶠ y' : E in 𝓝 0, μ_chart 0 y' = y' := by
      filter_upwards [Metric.ball_mem_nhds (0 : E) hr₁'_pos] with y' hy'
      dsimp only [μ_chart]
      rw [sunExpCoord_zero hN1, one_mul]
      exact ((hbij_V le_rfl).1 y' (Metric.ball_subset_ball (min_le_left _ _) hy')).2
    have hfd : HasFDerivAt (fun y' : E => μ_chart 0 y') (ContinuousLinearMap.id ℝ E) 0 :=
      (hasFDerivAt_id (0 : E)).congr_of_eventuallyEq hcongr
    rw [hfd.fderiv]
    exact LinearMap.det_id
  -- Continuity & ContDiffAt ℝ 2 of (x, y) ↦ J_part x y on ball 0 r₁' ×ˢ ball 0 r₁'
  -- Note: ContinuousLinearMap.det on E →L[ℝ] E is a polynomial in matrix entries, hence ContDiff ℝ ⊤!
  have hdet_clm_cd : ContDiff ℝ (⊤ : ℕ∞) (fun L : E →L[ℝ] E => L.det) := by
    let bE : Module.Basis (Fin D) ℝ E := Pi.basisFun ℝ (Fin D)
    have hfn : (fun L : E →L[ℝ] E => L.det) =
        fun L : E →L[ℝ] E => (LinearMap.toMatrix bE bE (L : E →ₗ[ℝ] E)).det := by
      funext L
      change LinearMap.det (L : E →ₗ[ℝ] E) = _
      rw [LinearMap.det_toMatrix]
    rw [hfn]
    refine TruthMines.Core.Analysis.MatrixSmoothness.contDiff_det ?_
    intro i j
    have he : (fun L : E →L[ℝ] E => LinearMap.toMatrix bE bE (L : E →ₗ[ℝ] E) i j) =
        fun L : E →L[ℝ] E => (L (bE j)) i := by
      funext L
      rw [LinearMap.toMatrix_apply]
      rfl
    rw [he]
    let evalCLM : (E →L[ℝ] E) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin D => ℝ) i).comp
        (ContinuousLinearMap.apply ℝ E (bE j))
    exact evalCLM.contDiff
  have hJ_cd2 : ∀ p : E × E, p.1 ∈ Metric.ball (0 : E) r₁' → p.2 ∈ Metric.ball (0 : E) r₁' →
      ContDiffAt ℝ 2 (fun q : E × E => J_part q.1 q.2) p := by
    intro p hp1 hp2
    have hcongr : (fun q : E × E => J_part q.1 q.2) =ᶠ[𝓝 p]
        fun q : E × E =>
          ((fderiv ℝ (fun q' : E × E => μ_chart q'.1 q'.2) q).comp
            (ContinuousLinearMap.inr ℝ E E)).det := by
      have hmem : Metric.ball (0 : E) r₁' ×ˢ Metric.ball (0 : E) r₁' ∈ 𝓝 p :=
        (Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds ⟨hp1, hp2⟩
      filter_upwards [hmem] with q hq
      exact congrArg ContinuousLinearMap.det (hJ_eq_comp q.1 hq.1 q.2 hq.2)
    have hfderiv_cd2 : ContDiffAt ℝ 2
        (fderiv ℝ (fun q' : E × E => μ_chart q'.1 q'.2)) p := by
      have h3 : ((2 : WithTop ℕ∞) + 1) = 3 := rfl
      exact (hμ_cd3 p hp1 hp2).fderiv_right (by simp [h3])
    let compInr : ((E × E) →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun L => L.comp (ContinuousLinearMap.inr ℝ E E)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    have hmain : ContDiffAt ℝ 2
        (fun q : E × E =>
          ((fderiv ℝ (fun q' : E × E => μ_chart q'.1 q'.2) q).comp
            (ContinuousLinearMap.inr ℝ E E)).det) p :=
      ((hdet_clm_cd.contDiffAt).of_le (by simp)).comp p (compInr.contDiff.contDiffAt.comp p hfderiv_cd2)
    exact hmain.congr_of_eventuallyEq hcongr
  -- Choose r₂ ∈ (0, r₁'] such that J_part x y ≥ 1 / 2 on ball 0 r₂ ×ˢ ball 0 r₂
  have hev_Jpos : ∀ᶠ p : E × E in 𝓝 (0, 0), (1 / 2 : ℝ) ≤ J_part p.1 p.2 := by
    have hc0 : ContinuousAt (fun q : E × E => J_part q.1 q.2) (0, 0) :=
      (hJ_cd2 (0, 0) (Metric.mem_ball_self hr₁'_pos) (Metric.mem_ball_self hr₁'_pos)).continuousAt
    refine hc0.preimage_mem_nhds ?_
    refine Filter.mem_of_superset (isOpen_Ioi.mem_nhds (by rw [hJ_zero]; norm_num : (1 / 2 : ℝ) < J_part 0 0)) ?_
    intro t ht; exact le_of_lt ht
  rcases Metric.eventually_nhds_iff_ball.mp hev_Jpos with ⟨r₂_raw, hr₂_raw_pos, hr₂_raw⟩
  let r₂ : ℝ := min r₁' r₂_raw
  have hr₂_pos : 0 < r₂ := lt_min hr₁'_pos hr₂_raw_pos
  have hJ_ge_half : ∀ x ∈ Metric.ball (0 : E) r₂, ∀ y ∈ Metric.ball (0 : E) r₂,
      (1 / 2 : ℝ) ≤ J_part x y := by
    intro x hx y hy
    have hp : (x, y) ∈ Metric.ball ((0 : E), (0 : E)) r₂_raw := by
      rw [Metric.mem_ball] at hx hy
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (lt_of_lt_of_le hx (min_le_right _ _))
        (lt_of_lt_of_le hy (min_le_right _ _))
    exact hr₂_raw (x, y) hp
  -- Step 3: Two nested balls r₃ and r₄ inside r₂ by continuity of μ_chart at (0, 0)
  have hμ00 : μ_chart 0 0 = 0 := by
    dsimp only [μ_chart]
    have hmul0 : sunExpCoord hN1 0 * sunExpCoord hN1 0 = sunExpCoord hN1 0 := by
      rw [sunExpCoord_zero hN1, one_mul, ← sunExpCoord_zero hN1]
    rw [hmul0]
    exact ((hbij_V le_rfl).1 0 (Metric.mem_ball_self hr₀_pos)).2
  have hμ_cont0 : ContinuousAt (fun q : E × E => μ_chart q.1 q.2) (0, 0) :=
    (hμ_cd3 (0, 0) (Metric.mem_ball_self hr₁'_pos) (Metric.mem_ball_self hr₁'_pos)).continuousAt
  have hev_r3 : ∀ᶠ q : E × E in 𝓝 (0, 0), μ_chart q.1 q.2 ∈ Metric.ball (0 : E) (r₂ / 2) := by
    refine hμ_cont0.preimage_mem_nhds ?_
    rw [hμ00]; exact Metric.ball_mem_nhds 0 (half_pos hr₂_pos)
  rcases Metric.eventually_nhds_iff_ball.mp hev_r3 with ⟨r₃_raw, hr₃_raw_pos, hr₃_raw⟩
  let r₃ : ℝ := min (r₂ / 2) r₃_raw
  have hr₃_pos : 0 < r₃ := lt_min (half_pos hr₂_pos) hr₃_raw_pos
  have hr₃_sub : ∀ a ∈ Metric.ball (0 : E) r₃, ∀ b ∈ Metric.ball (0 : E) r₃,
      μ_chart a b ∈ Metric.ball (0 : E) (r₂ / 2) := by
    intro a ha b hb
    rw [Metric.mem_ball] at ha hb
    refine hr₃_raw (a, b) ?_
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (lt_of_lt_of_le ha (min_le_right _ _))
      (lt_of_lt_of_le hb (min_le_right _ _))
  have hev_r4 : ∀ᶠ q : E × E in 𝓝 (0, 0), μ_chart q.1 q.2 ∈ Metric.ball (0 : E) r₃ := by
    refine hμ_cont0.preimage_mem_nhds ?_
    rw [hμ00]; exact Metric.ball_mem_nhds 0 hr₃_pos
  rcases Metric.eventually_nhds_iff_ball.mp hev_r4 with ⟨r₄_raw, hr₄_raw_pos, hr₄_raw⟩
  let r₄ : ℝ := min (r₃ / 2) r₄_raw
  have hr₄_pos : 0 < r₄ := lt_min (half_pos hr₃_pos) hr₄_raw_pos
  have hr₄_sub : ∀ a ∈ Metric.ball (0 : E) r₄, ∀ b ∈ Metric.ball (0 : E) r₄,
      μ_chart a b ∈ Metric.ball (0 : E) r₃ := by
    intro a ha b hb
    rw [Metric.mem_ball] at ha hb
    refine hr₄_raw (a, b) ?_
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (lt_of_lt_of_le ha (min_le_right _ _))
      (lt_of_lt_of_le hb (min_le_right _ _))
  have hr₃_le_r₂ : r₃ ≤ r₂ := le_trans (min_le_left _ _) (by linarith)
  have hr₂_le_r₀ : r₂ ≤ r₀ :=
    le_trans (min_le_left _ _) (min_le_left _ _)
  have hr₄_le_r₃ : r₄ ≤ r₃ := le_trans (min_le_left _ _) (by linarith)
  have hr₄_le_r₀ : r₄ ≤ r₀ := le_trans hr₄_le_r₃ (le_trans hr₃_le_r₂ hr₂_le_r₀)
  -- Key properties of μ_chart on ball 0 r₂:
  have hμ_exp : ∀ a ∈ Metric.ball (0 : E) r₂, ∀ b ∈ Metric.ball (0 : E) r₂,
      sunExpCoord hN1 (μ_chart a b) = sunExpCoord hN1 a * sunExpCoord hN1 b := by
    intro a ha b hb
    have hp : (a, b) ∈ Metric.ball ((0 : E), (0 : E)) r₁ := by
      rw [Metric.mem_ball] at ha hb
      rw [Metric.mem_ball, Prod.dist_eq]
      have hr2_r1 : r₂ ≤ r₁ := le_trans (min_le_left _ _) (min_le_right _ _)
      exact max_lt (lt_of_lt_of_le ha hr2_r1) (lt_of_lt_of_le hb hr2_r1)
    exact ((hbij_V le_rfl).2.1 _ (hr₁ (a, b) hp)).2
  have hμ_inj_y : ∀ x ∈ Metric.ball (0 : E) r₂,
      Set.InjOn (fun y : E => μ_chart x y) (Metric.ball (0 : E) r₂) := by
    intro x hx y₁ hy₁ y₂ hy₂ heq
    have h1 := congrArg (sunExpCoord hN1) heq
    rw [hμ_exp x hx y₁ hy₁, hμ_exp x hx y₂ hy₂] at h1
    have h2 : sunExpCoord hN1 y₁ = sunExpCoord hN1 y₂ := mul_left_cancel h1
    have hl1 := ((hbij_V le_rfl).1 y₁ (Metric.ball_subset_ball hr₂_le_r₀ hy₁)).2
    have hl2 := ((hbij_V le_rfl).1 y₂ (Metric.ball_subset_ball hr₂_le_r₀ hy₂)).2
    rw [← hl1, ← hl2, h2]
  have hμ_cover : ∀ x ∈ Metric.ball (0 : E) r₄,
      Metric.ball (0 : E) r₄ ⊆ (fun y : E => μ_chart x y) '' Metric.ball (0 : E) r₃ := by
    intro x hx z hz
    have hnx : -x ∈ Metric.ball (0 : E) r₄ := by simpa [Metric.mem_ball, dist_zero_right] using hx
    let y : E := μ_chart (-x) z
    have hy_in : y ∈ Metric.ball (0 : E) r₃ := hr₄_sub (-x) hnx z hz
    refine ⟨y, hy_in, ?_⟩
    have hx_r2 : x ∈ Metric.ball (0 : E) r₂ :=
      Metric.ball_subset_ball (le_trans hr₄_le_r₃ hr₃_le_r₂) hx
    have hnx_r2 : -x ∈ Metric.ball (0 : E) r₂ :=
      Metric.ball_subset_ball (le_trans hr₄_le_r₃ hr₃_le_r₂) hnx
    have hz_r2 : z ∈ Metric.ball (0 : E) r₂ :=
      Metric.ball_subset_ball (le_trans hr₄_le_r₃ hr₃_le_r₂) hz
    have hy_r2 : y ∈ Metric.ball (0 : E) r₂ := Metric.ball_subset_ball hr₃_le_r₂ hy_in
    have hexp_xy : sunExpCoord hN1 (μ_chart x y) = sunExpCoord hN1 z := by
      rw [hμ_exp x hx_r2 y hy_r2]
      dsimp only [y]
      rw [hμ_exp (-x) hnx_r2 z hz_r2, sunExpCoord_neg hN1 x, ← mul_assoc, mul_inv_cancel, one_mul]
    have hμxy_in : μ_chart x y ∈ Metric.ball (0 : E) r₀ :=
      Metric.ball_subset_ball (le_trans (by linarith : r₂ / 2 ≤ r₂) hr₂_le_r₀)
        (hr₃_sub x (Metric.ball_subset_ball hr₄_le_r₃ hx) y hy_in)
    have hl1 := ((hbij_V le_rfl).1 (μ_chart x y) hμxy_in).2
    have hl2 := ((hbij_V le_rfl).1 z (Metric.ball_subset_ball hr₄_le_r₀ hz)).2
    dsimp only
    rw [← hl1, ← hl2, hexp_xy]
  have hev_r5 : ∀ᶠ q : E × E in 𝓝 (0, 0), μ_chart q.1 q.2 ∈ Metric.ball (0 : E) (r₃ / 2) := by
    refine hμ_cont0.preimage_mem_nhds ?_
    rw [hμ00]; exact Metric.ball_mem_nhds 0 (half_pos hr₃_pos)
  rcases Metric.eventually_nhds_iff_ball.mp hev_r5 with ⟨r₅_raw, hr₅_raw_pos, hr₅_raw⟩
  let r₅ : ℝ := min (r₄ / 2) r₅_raw
  have hr₅_pos : 0 < r₅ := lt_min (half_pos hr₄_pos) hr₅_raw_pos
  have hr₅_lt_r₄ : r₅ < r₄ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₄_pos)
  have hr₅_le_r₄ : r₅ ≤ r₄ := le_of_lt hr₅_lt_r₄
  have hr₅_le_r₀ : r₅ ≤ r₀ := le_trans hr₅_le_r₄ hr₄_le_r₀
  let r_y : ℝ := r₃ / 2
  have hry_pos : 0 < r_y := half_pos hr₃_pos
  have hry_lt_r₃ : r_y < r₃ := half_lt_self hr₃_pos
  have hr₅_sub_ry : ∀ a ∈ Metric.ball (0 : E) r₅, ∀ b ∈ Metric.ball (0 : E) r₅,
      μ_chart a b ∈ Metric.ball (0 : E) r_y := by
    intro a ha b hb
    rw [Metric.mem_ball] at ha hb
    refine hr₅_raw (a, b) ?_
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (lt_of_lt_of_le ha (min_le_right _ _))
      (lt_of_lt_of_le hb (min_le_right _ _))
  have hμ_cover5 : ∀ x ∈ Metric.ball (0 : E) r₅,
      Metric.ball (0 : E) r₅ ⊆ (fun y : E => μ_chart x y) '' Metric.ball (0 : E) r_y := by
    intro x hx z hz
    have hnx : -x ∈ Metric.ball (0 : E) r₅ := by simpa [Metric.mem_ball, dist_zero_right] using hx
    let y : E := μ_chart (-x) z
    have hy_in : y ∈ Metric.ball (0 : E) r_y := hr₅_sub_ry (-x) hnx z hz
    refine ⟨y, hy_in, ?_⟩
    have hx_r2 : x ∈ Metric.ball (0 : E) r₂ :=
      Metric.ball_subset_ball (le_trans hr₅_le_r₄ (le_trans hr₄_le_r₃ hr₃_le_r₂)) hx
    have hnx_r2 : -x ∈ Metric.ball (0 : E) r₂ :=
      Metric.ball_subset_ball (le_trans hr₅_le_r₄ (le_trans hr₄_le_r₃ hr₃_le_r₂)) hnx
    have hz_r2 : z ∈ Metric.ball (0 : E) r₂ :=
      Metric.ball_subset_ball (le_trans hr₅_le_r₄ (le_trans hr₄_le_r₃ hr₃_le_r₂)) hz
    have hy_r2 : y ∈ Metric.ball (0 : E) r₂ :=
      Metric.ball_subset_ball (le_trans (le_of_lt hry_lt_r₃) hr₃_le_r₂) hy_in
    have hexp_xy : sunExpCoord hN1 (μ_chart x y) = sunExpCoord hN1 z := by
      rw [hμ_exp x hx_r2 y hy_r2]
      dsimp only [y]
      rw [hμ_exp (-x) hnx_r2 z hz_r2, sunExpCoord_neg hN1 x, ← mul_assoc, mul_inv_cancel, one_mul]
    have hμxy_in : μ_chart x y ∈ Metric.ball (0 : E) r₀ :=
      Metric.ball_subset_ball (le_trans (by linarith : r₂ / 2 ≤ r₂) hr₂_le_r₀)
        (hr₃_sub x (Metric.ball_subset_ball (le_trans hr₅_le_r₄ hr₄_le_r₃) hx) y
          (Metric.ball_subset_ball (le_of_lt hry_lt_r₃) hy_in))
    have hl1 := ((hbij_V le_rfl).1 (μ_chart x y) hμxy_in).2
    have hl2 := ((hbij_V le_rfl).1 z (Metric.ball_subset_ball hr₅_le_r₀ hz)).2
    dsimp only
    rw [← hl1, ← hl2, hexp_xy]
  rcases exists_contDiff_tsupport_subset (E := E) (n := ⊤)
      (Metric.ball_mem_nhds (0 : E) hr₅_pos) with
    ⟨χ, hχ_supp, _, hχ_cd, hχ_range, hχ_zero⟩
  have hχ_nn : ∀ x : E, 0 ≤ χ x := fun x => (hχ_range (Set.mem_range_self x)).1
  have hχ_out : ∀ x : E, x ∉ Metric.ball (0 : E) r₅ → χ x = 0 := by
    intro x hx; by_contra hne; exact hx (hχ_supp (subset_tsupport χ hne))
  let χ_SUN : SUN N → ℝ := fun V => if V ∈ V_ball r₀ then χ (Φ_raw V) else 0
  have hχ_SUN_out : ∀ V : SUN N, V ∉ V_ball r₅ → χ_SUN V = 0 := by
    intro V hV; dsimp only [χ_SUN]; split_ifs with hV0
    · refine hχ_out (Φ_raw V) fun hball => hV ?_
      rw [← (hbij_V hr₅_le_r₀).2.2]
      exact ⟨Φ_raw V, hball, ((hbij_V le_rfl).2.1 V hV0).2⟩
    · rfl
  have hχ_SUN_cont : Continuous χ_SUN := by
    rw [continuous_iff_continuousAt]; intro V
    by_cases hV0 : V ∈ V_ball r₀
    · have hcongr : χ_SUN =ᶠ[𝓝 V] fun W : SUN N => χ (Φ_raw W) := by
        filter_upwards [(hV_open hr₀_pos le_rfl).mem_nhds hV0] with W hW
        simp [χ_SUN, hW]
      refine ContinuousAt.congr ?_ hcongr.symm
      have hΦ_in : Φ_raw V ∈ Metric.ball (0 : E) r₀ := ((hbij_V le_rfl).2.1 V hV0).1
      have hproj_eq : suProj N ((V : SUN N) : Matrix (Fin N) (Fin N) ℂ) = f_N (Φ_raw V) := by
        conv_lhs => rw [← ((hbij_V le_rfl).2.1 V hV0).2]
      have hproj_in : suProj N ((V : SUN N) : Matrix (Fin N) (Fin N) ℂ) ∈
          Metric.ball (0 : E) r_symm := by
        rw [hproj_eq]
        exact Metric.ball_subset_ball (half_le_self (le_of_lt hr_symm_pos)) (hr₀ _ hΦ_in).2.1
      have hc_proj_V : ContinuousAt (fun W : SUN N => suProj N ((W : SUN N) : Matrix (Fin N) (Fin N) ℂ)) V :=
        hcont_proj_SUN.continuousAt
      have hc_symm_V : ContinuousAt (fun W : SUN N => Φ_raw W) V :=
        ContinuousAt.comp (f := fun W : SUN N => suProj N ((W : SUN N) : Matrix (Fin N) (Fin N) ℂ))
          (hr_symm _ hproj_in).2.continuousAt hc_proj_V
      exact ContinuousAt.comp (f := Φ_raw) hχ_cd.continuous.continuousAt hc_symm_V
    · let K_SUN : Set (SUN N) := sunExpCoord hN1 '' (tsupport χ)
      have hK_closed : IsClosed K_SUN :=
        (IsCompact.image
          ((isCompact_closedBall (0 : E) r₅).of_isClosed_subset (isClosed_tsupport χ)
            (le_trans hχ_supp Metric.ball_subset_closedBall))
          hcont_exp).isClosed
      have hV_not_K : V ∉ K_SUN := by
        rintro ⟨x, hx_tsupp, rfl⟩
        exact hV0 (((hbij_V le_rfl).1 x (Metric.ball_subset_ball hr₅_le_r₀ (hχ_supp hx_tsupp))).1)
      have hcongr0 : χ_SUN =ᶠ[𝓝 V] fun _ => (0 : ℝ) := by
        filter_upwards [hK_closed.isOpen_compl.mem_nhds hV_not_K] with W hW
        dsimp only [χ_SUN]; split_ifs with hW0
        · by_contra hne
          exact hW ⟨Φ_raw W, subset_tsupport χ hne, ((hbij_V le_rfl).2.1 W hW0).2⟩
        · rfl
      exact continuousAt_const.congr hcongr0.symm
  have hχ_SUN_nn : ∀ V : SUN N, 0 ≤ χ_SUN V := by
    intro V; dsimp only [χ_SUN]; split_ifs <;> [exact hχ_nn _; exact le_rfl]
  have hχ_SUN_one : χ_SUN 1 = 1 := by
    have h1_in : (1 : SUN N) ∈ V_ball r₀ := h1_mem_V hr₀_pos
    have hΦ1 : Φ_raw 1 = 0 := by
      have h := ((hbij_V le_rfl).1 0 (Metric.mem_ball_self hr₀_pos)).2
      rwa [sunExpCoord_zero hN1] at h
    simp [χ_SUN, h1_in, hΦ1, hχ_zero]
  let C_χ : ℝ := ∫ V : SUN N, χ_SUN V ∂(sunHaar N)
  have hC_χ_pos : 0 < C_χ := by
    have hint : Integrable χ_SUN (sunHaar N) :=
      Continuous.integrable_of_hasCompactSupport hχ_SUN_cont (HasCompactSupport.of_compactSpace _)
    rw [integral_pos_iff_support_of_nonneg hχ_SUN_nn hint]
    let U_pos : Set (SUN N) := {V : SUN N | 1 / 2 < χ_SUN V}
    have hU_open : IsOpen U_pos := isOpen_Ioi.preimage hχ_SUN_cont
    have hU_nonempty : U_pos.Nonempty := ⟨1, by simp [U_pos, hχ_SUN_one]; norm_num⟩
    have hU_sub : U_pos ⊆ Function.support χ_SUN := fun V hV =>
      ne_of_gt (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hV)
    exact lt_of_lt_of_le (hU_open.measure_pos (sunHaar N) hU_nonempty) (measure_mono hU_sub)
  -- Kernel K_kern(z, y) on ball 0 r₃ ×ˢ ball 0 r₃ (contains compact closedBall 0 r₅ ×ˢ closedBall 0 r_y!)
  let K_kern : E → E → ℝ := fun z y =>
    χ (μ_chart z (-y)) * J_part (μ_chart z (-y)) y
  have hK_cd2 : ∀ z ∈ Metric.ball (0 : E) r₃, ∀ y ∈ Metric.ball (0 : E) r₃,
      ContDiffAt ℝ 2 (fun q : E × E => K_kern q.1 q.2) (z, y) := by
    intro z hz y hy
    have hny : -y ∈ Metric.ball (0 : E) r₃ := by simpa [Metric.mem_ball, dist_zero_right] using hy
    have hμ_in : μ_chart z (-y) ∈ Metric.ball (0 : E) r₂ :=
      Metric.ball_subset_ball (by linarith) (hr₃_sub z hz (-y) hny)
    have hy_r2 : y ∈ Metric.ball (0 : E) r₂ := Metric.ball_subset_ball hr₃_le_r₂ hy
    have hz_r1 : z ∈ Metric.ball (0 : E) r₁' :=
      Metric.ball_subset_ball (le_trans hr₃_le_r₂ (min_le_left _ _)) hz
    have hny_r1 : -y ∈ Metric.ball (0 : E) r₁' :=
      Metric.ball_subset_ball (le_trans hr₃_le_r₂ (min_le_left _ _)) hny
    have hμ_in_r1 : μ_chart z (-y) ∈ Metric.ball (0 : E) r₁' :=
      Metric.ball_subset_ball (min_le_left _ _) hμ_in
    have hy_r1 : y ∈ Metric.ball (0 : E) r₁' :=
      Metric.ball_subset_ball (min_le_left _ _) hy_r2
    have hneg_snd : ContDiff ℝ 2 (fun q : E × E => (q.1, -q.2)) :=
      contDiff_fst.prodMk contDiff_snd.neg
    have hμ_neg : ContDiffAt ℝ 2 (fun q : E × E => μ_chart q.1 (-q.2)) (z, y) := by
      change ContDiffAt ℝ 2 ((fun q : E × E => μ_chart q.1 q.2) ∘ (fun q : E × E => (q.1, -q.2))) (z, y)
      exact ((hμ_cd3 (z, -y) hz_r1 hny_r1).of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)).comp (z, y)
        (hneg_snd.contDiffAt (x := (z, y)))
    have h1 : ContDiffAt ℝ 2 (fun q : E × E => χ (μ_chart q.1 (-q.2))) (z, y) :=
      ((hχ_cd.contDiffAt).of_le (by simp)).comp (z, y) hμ_neg
    have h2 : ContDiffAt ℝ 2 (fun q : E × E => J_part (μ_chart q.1 (-q.2)) q.2) (z, y) := by
      change ContDiffAt ℝ 2
        ((fun q : E × E => J_part q.1 q.2) ∘ (fun q : E × E => (μ_chart q.1 (-q.2), q.2))) (z, y)
      exact (hJ_cd2 (μ_chart z (-y), y) hμ_in_r1 hy_r1).comp (z, y)
        (hμ_neg.prodMk (contDiff_snd.contDiffAt (x := (z, y))))
    exact h1.mul h2
  have hK_nn : ∀ z ∈ Metric.ball (0 : E) r₃, ∀ y ∈ Metric.ball (0 : E) r₃,
      0 ≤ K_kern z y := by
    intro z hz y hy
    have hny : -y ∈ Metric.ball (0 : E) r₃ := by simpa [Metric.mem_ball, dist_zero_right] using hy
    have hμ_in : μ_chart z (-y) ∈ Metric.ball (0 : E) r₂ :=
      Metric.ball_subset_ball (by linarith) (hr₃_sub z hz (-y) hny)
    have hy_r2 : y ∈ Metric.ball (0 : E) r₂ := Metric.ball_subset_ball hr₃_le_r₂ hy
    exact mul_nonneg (hχ_nn _) (le_trans (by norm_num) (hJ_ge_half _ hμ_in _ hy_r2))
  let B_y : Set E := Metric.ball (0 : E) r_y
  have hBy_meas : MeasurableSet B_y := Metric.isOpen_ball.measurableSet
  have hBy_fin : volume B_y < ⊤ := by
    rw [Real.volume_pi_ball 0 hry_pos]; exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (volume.restrict B_y) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hBy_fin⟩
  let K_box : Set (E × E) := Metric.closedBall (0 : E) r₅ ×ˢ Metric.closedBall (0 : E) r_y
  have hKbox_compact : IsCompact K_box :=
    (isCompact_closedBall (0 : E) r₅).prod (isCompact_closedBall (0 : E) r_y)
  have hKbox_sub : K_box ⊆ Metric.ball (0 : E) r₃ ×ˢ Metric.ball (0 : E) r₃ := by
    rintro ⟨z, y⟩ ⟨hz, hy⟩
    exact ⟨Metric.closedBall_subset_ball (lt_of_lt_of_le hr₅_lt_r₄ hr₄_le_r₃) hz,
      Metric.closedBall_subset_ball hry_lt_r₃ hy⟩
  have hK_contOn_box : ContinuousOn (fun q : E × E => K_kern q.1 q.2) K_box :=
    fun q hq => (hK_cd2 q.1 (hKbox_sub hq).1 q.2 (hKbox_sub hq).2).continuousAt.continuousWithinAt
  -- Uniform bound on K_kern and its second z-derivative on K_box!
  rcases hKbox_compact.exists_bound_of_continuousOn hK_contOn_box with ⟨M₀_K, hM₀_K⟩
  let D1_K : E → E → (E →L[ℝ] ℝ) := fun z y => fderiv ℝ (fun z' : E => K_kern z' y) z
  let D2_K : E → E → (E →L[ℝ] E →L[ℝ] ℝ) := fun z y => fderiv ℝ (fun z' : E => D1_K z' y) z
  have hD1_eq : ∀ z ∈ Metric.ball (0 : E) r₃, ∀ y ∈ Metric.ball (0 : E) r₃,
      D1_K z y = (fderiv ℝ (fun q : E × E => K_kern q.1 q.2) (z, y)).comp
        (ContinuousLinearMap.inl ℝ E E) := by
    intro z hz y hy
    have hdiff : DifferentiableAt ℝ (fun q : E × E => K_kern q.1 q.2) (z, y) :=
      (hK_cd2 z hz y hy).differentiableAt (by decide)
    have hemb : HasFDerivAt (fun z' : E => (z', y)) (ContinuousLinearMap.inl ℝ E E) z :=
      (hasFDerivAt_id z).prodMk (hasFDerivAt_const y z)
    exact (hdiff.hasFDerivAt.comp z hemb).fderiv
  have hD1_cd1 : ∀ z ∈ Metric.ball (0 : E) r₃, ∀ y ∈ Metric.ball (0 : E) r₃,
      ContDiffAt ℝ 1 (fun q : E × E => D1_K q.1 q.2) (z, y) := by
    intro z hz y hy
    have hcongr : (fun q : E × E => D1_K q.1 q.2) =ᶠ[𝓝 (z, y)]
        fun q : E × E =>
          (fderiv ℝ (fun q' : E × E => K_kern q'.1 q'.2) q).comp
            (ContinuousLinearMap.inl ℝ E E) := by
      filter_upwards [(Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds ⟨hz, hy⟩] with q hq
      exact hD1_eq q.1 hq.1 q.2 hq.2
    let compInl : ((E × E) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun L => L.comp (ContinuousLinearMap.inl ℝ E E)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    have hfd := (hK_cd2 z hz y hy).fderiv_right (m := 1) (by decide)
    exact (compInl.contDiff.contDiffAt.comp (z, y) hfd).congr_of_eventuallyEq hcongr
  have hD2_contOn : ContinuousOn (fun q : E × E => D2_K q.1 q.2) K_box := by
    intro q hq
    have hD2_eq : ∀ z ∈ Metric.ball (0 : E) r₃, ∀ y ∈ Metric.ball (0 : E) r₃,
        D2_K z y = (fderiv ℝ (fun q' : E × E => D1_K q'.1 q'.2) (z, y)).comp
          (ContinuousLinearMap.inl ℝ E E) := by
      intro z hz y hy
      have hdiff : DifferentiableAt ℝ (fun q' : E × E => D1_K q'.1 q'.2) (z, y) :=
        (hD1_cd1 z hz y hy).differentiableAt (by decide)
      have hemb : HasFDerivAt (fun z' : E => (z', y)) (ContinuousLinearMap.inl ℝ E E) z :=
        (hasFDerivAt_id z).prodMk (hasFDerivAt_const y z)
      exact (hdiff.hasFDerivAt.comp z hemb).fderiv
    have hcongr : (fun q' : E × E => D2_K q'.1 q'.2) =ᶠ[𝓝 q]
        fun q' : E × E =>
          (fderiv ℝ (fun p : E × E => D1_K p.1 p.2) q').comp
            (ContinuousLinearMap.inl ℝ E E) := by
      filter_upwards [(Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds (hKbox_sub hq)]
        with q' hq'
      exact hD2_eq q'.1 hq'.1 q'.2 hq'.2
    let compInl2 : ((E × E) →L[ℝ] (E →L[ℝ] ℝ)) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun L : (E × E) →L[ℝ] (E →L[ℝ] ℝ) => L.comp (ContinuousLinearMap.inl ℝ E E)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    have hfd : ContDiffAt ℝ 0 (fderiv ℝ (fun p : E × E => D1_K p.1 p.2)) q :=
      (hD1_cd1 q.1 (hKbox_sub hq).1 q.2 (hKbox_sub hq).2).fderiv_right (m := 0) (by decide)
    exact ((compInl2.continuous.continuousAt.comp hfd.continuousAt).congr
      hcongr.symm).continuousWithinAt
  rcases hKbox_compact.exists_bound_of_continuousOn (E := E →L[ℝ] E →L[ℝ] ℝ) hD2_contOn with ⟨M₂_raw, hM₂_raw⟩
  let M₂_K : ℝ := max 1 M₂_raw
  have hM₂_pos : 0 < M₂_K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  -- Define w_chart(z) := ∫ y in B_y, K_kern z y ∂volume, continuous on closedBall 0 r₅ and > 0 at 0!
  let w_chart : E → ℝ := fun z => ∫ y in B_y, K_kern z y ∂volume
  have hw_contOn : ContinuousOn w_chart (Metric.closedBall (0 : E) r₅) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let M_b : ℝ := max 1 M₀_K
    exact MeasureTheory.continuous_of_dominated
      (μ := volume.restrict B_y)
      (F := fun (z : Metric.closedBall (0 : E) r₅) (y : E) => K_kern z.1 y)
      (bound := fun _ : E => M_b)
      (fun z => by
        have hc : ContinuousOn (fun y : E => K_kern z.1 y) (Metric.closedBall (0 : E) r_y) :=
          fun y hy => (hK_contOn_box (z.1, y) ⟨z.2, hy⟩).comp
            (continuousWithinAt_const.prodMk continuousWithinAt_id)
            (fun y' hy' => ⟨z.2, hy'⟩)
        exact (hc.mono Metric.ball_subset_closedBall).aestronglyMeasurable hBy_meas)
      (fun z => by
        filter_upwards [ae_restrict_mem hBy_meas] with y hy
        exact le_trans (hM₀_K (z.1, y) ⟨z.2, Metric.ball_subset_closedBall hy⟩) (le_max_right _ _))
      (integrable_const M_b)
      (by
        filter_upwards [ae_restrict_mem hBy_meas] with y hy
        refine continuous_iff_continuousAt.mpr fun z => ?_
        have h1 : ContinuousAt (fun z' : E => K_kern z' y) z.1 :=
          ContinuousAt.comp (f := fun z' : E => (z', y))
            (hK_cd2 z.1 (Metric.closedBall_subset_ball (lt_of_lt_of_le hr₅_lt_r₄ hr₄_le_r₃) z.2)
              y (Metric.ball_subset_ball (le_of_lt hry_lt_r₃) hy)).continuousAt
            (continuousAt_id.prodMk continuousAt_const)
        exact h1.comp continuousAt_subtype_val)
  have hw0_pos : 0 < w_chart 0 := by
    have hint0 : Integrable (fun y : E => K_kern 0 y) (volume.restrict B_y) := by
      refine (integrable_const (max 1 M₀_K)).mono ?_ ?_
      · have hc : ContinuousOn (fun y : E => K_kern 0 y) B_y :=
          fun y hy => (ContinuousAt.comp (f := fun y' : E => ((0 : E), y'))
            (hK_cd2 0 (Metric.mem_ball_self hr₃_pos)
              y (Metric.ball_subset_ball (le_of_lt hry_lt_r₃) hy)).continuousAt
            (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
        exact hc.aestronglyMeasurable hBy_meas
      · filter_upwards [ae_restrict_mem hBy_meas] with y hy
        rw [Real.norm_of_nonneg (le_trans zero_le_one (le_max_left 1 M₀_K))]
        exact le_trans (hM₀_K (0, y) ⟨Metric.mem_closedBall_self (le_of_lt hr₅_pos),
          Metric.ball_subset_closedBall hy⟩) (le_max_right _ _)
    have hnn0 : ∀ᵐ y ∂(volume.restrict B_y), 0 ≤ K_kern 0 y := by
      filter_upwards [ae_restrict_mem hBy_meas] with y hy
      exact hK_nn 0 (Metric.mem_ball_self hr₃_pos) y (Metric.ball_subset_ball (le_of_lt hry_lt_r₃) hy)
    dsimp only [w_chart]
    rw [integral_pos_iff_support_of_nonneg_ae hnn0 hint0]
    have hK00 : K_kern 0 0 = 1 := by
      dsimp only [K_kern]
      rw [neg_zero, hμ00, hχ_zero, hJ_zero, one_mul]
    have hc0 : ContinuousAt (fun y : E => K_kern 0 y) 0 :=
      ContinuousAt.comp (f := fun y' : E => ((0 : E), y'))
        (hK_cd2 0 (Metric.mem_ball_self hr₃_pos) 0 (Metric.mem_ball_self hr₃_pos)).continuousAt
        (continuousAt_const.prodMk continuousAt_id)
    have hev_pos : ∀ᶠ y : E in 𝓝 0, y ∈ B_y ∧ (1 / 2 : ℝ) < K_kern 0 y :=
      Filter.inter_mem (Metric.ball_mem_nhds 0 hry_pos)
        (hc0.preimage_mem_nhds (isOpen_Ioi.mem_nhds
          (show (1 / 2 : ℝ) < K_kern 0 0 by rw [hK00]; norm_num)))
    rcases Metric.eventually_nhds_iff_ball.mp hev_pos with ⟨r_p, hr_p_pos, hr_p⟩
    have hball_sub : Metric.ball (0 : E) r_p ⊆ Function.support (fun y => K_kern 0 y) ∩ B_y :=
      fun y hy => ⟨ne_of_gt (by linarith [(hr_p y hy).2]), (hr_p y hy).1⟩
    rw [Measure.restrict_apply' hBy_meas]
    refine lt_of_lt_of_le ?_ (measure_mono hball_sub)
    rw [Real.volume_pi_ball 0 hr_p_pos, ENNReal.ofReal_pos]
    exact pow_pos (by positivity) _
  -- Step 6: Fubini Right-Invariance Haar Identity on V_ball r₅!
  -- For EVERY measurable H : SUN N → ℝ≥0∞ supported in V_ball r₅ (or restricted to V_ball r₅):
  -- ENNReal.ofReal C_χ * ∫⁻ z in ball 0 r₅, H (sunExpCoord hN1 z) ∂volume =
  --   ∫⁻ W in V_ball r₅, ENNReal.ofReal (w_chart (Φ_raw W)) * H W ∂(sunHaar N)
  have hFubini_haar : ∀ {H : SUN N → ℝ≥0∞}, Measurable H →
      ENNReal.ofReal C_χ *
        (∫⁻ z in Metric.ball (0 : E) r₅, H (sunExpCoord hN1 z) ∂volume) =
        ∫⁻ W in V_ball r₅, ENNReal.ofReal (w_chart (Φ_raw W)) * H W ∂(sunHaar N) := by
    intro H hH_meas
    let H₅ : SUN N → ℝ≥0∞ := (V_ball r₅).indicator H
    have hV5_meas : MeasurableSet (V_ball r₅) := (hV_open hr₅_pos hr₅_le_r₀).measurableSet
    have hH₅_meas : Measurable H₅ := hH_meas.indicator hV5_meas
    let S_dom : Set (SUN N × E) := V_ball r₅ ×ˢ B_y
    have hS_open : IsOpen S_dom := (hV_open hr₅_pos hr₅_le_r₀).prod Metric.isOpen_ball
    have hJ_contOn_S : ContinuousOn (fun p : SUN N × E => J_part (Φ_raw p.1) p.2) S_dom := by
      rintro ⟨V, y⟩ ⟨hV5, hy⟩
      have hV0 : V ∈ V_ball r₀ := by
        refine ⟨hV5.1, ?_⟩
        rcases hV5.2 with ⟨x, hx, hxeq⟩
        exact ⟨x, Metric.ball_subset_ball hr₅_le_r₀ hx, hxeq⟩
      have hΦ_r5 : Φ_raw V ∈ Metric.ball (0 : E) r₅ := ((hbij_V hr₅_le_r₀).2.1 V hV5).1
      have hΦ_r1 : Φ_raw V ∈ Metric.ball (0 : E) r₁' :=
        Metric.ball_subset_ball
          (le_trans hr₅_le_r₄ (le_trans hr₄_le_r₃ (le_trans hr₃_le_r₂ (min_le_left _ _)))) hΦ_r5
      have hy_r1 : y ∈ Metric.ball (0 : E) r₁' :=
        Metric.ball_subset_ball
          (le_trans (le_of_lt hry_lt_r₃) (le_trans hr₃_le_r₂ (min_le_left _ _))) hy
      have hproj_in : suProj N ((V : SUN N) : Matrix (Fin N) (Fin N) ℂ) ∈
          Metric.ball (0 : E) r_symm := by
        have hproj_eq : suProj N ((V : SUN N) : Matrix (Fin N) (Fin N) ℂ) = f_N (Φ_raw V) := by
          conv_lhs => rw [← ((hbij_V le_rfl).2.1 V hV0).2]
        rw [hproj_eq]
        exact Metric.ball_subset_ball (half_le_self (le_of_lt hr_symm_pos))
          (hr₀ _ (Metric.ball_subset_ball hr₅_le_r₀ hΦ_r5)).2.1
      have hΦ_contAt : ContinuousAt Φ_raw V :=
        ContinuousAt.comp (f := fun W : SUN N => suProj N ((W : SUN N) : Matrix (Fin N) (Fin N) ℂ))
          (hr_symm _ hproj_in).2.continuousAt hcont_proj_SUN.continuousAt
      have hfst_contAt : ContinuousAt (fun q : SUN N × E => Φ_raw q.1) (V, y) := by
        change ContinuousAt (Φ_raw ∘ Prod.fst) (V, y)
        exact ContinuousAt.comp hΦ_contAt continuousAt_fst
      have hpair_contAt : ContinuousAt (fun q : SUN N × E => (Φ_raw q.1, q.2)) (V, y) :=
        hfst_contAt.prodMk continuousAt_snd
      change ContinuousWithinAt
        ((fun q : E × E => J_part q.1 q.2) ∘ (fun q : SUN N × E => (Φ_raw q.1, q.2))) S_dom (V, y)
      exact (ContinuousAt.comp (x := (V, y)) (hJ_cd2 (Φ_raw V, y) hΦ_r1 hy_r1).continuousAt
        hpair_contAt).continuousWithinAt
    let J_ind : SUN N × E → ℝ := S_dom.indicator (fun p => |J_part (Φ_raw p.1) p.2|)
    have hJ_ind_meas : Measurable J_ind :=
      measurable_indicator_of_continuousOn_isOpen hS_open (continuous_abs.comp_continuousOn hJ_contOn_S)
    let G_dbl : SUN N × E → ℝ≥0∞ := fun p =>
      ENNReal.ofReal (χ_SUN p.1) * ENNReal.ofReal (J_ind p) *
        H₅ (p.1 * sunExpCoord hN1 p.2)
    have hG_meas : Measurable G_dbl := by
      have hm1 : Measurable (fun p : SUN N × E => ENNReal.ofReal (χ_SUN p.1)) :=
        (ENNReal.continuous_ofReal.comp (hχ_SUN_cont.comp continuous_fst)).measurable
      have hm2 : Measurable (fun p : SUN N × E => ENNReal.ofReal (J_ind p)) :=
        ENNReal.measurable_ofReal.comp hJ_ind_meas
      have hm3 : Measurable (fun p : SUN N × E => H₅ (p.1 * sunExpCoord hN1 p.2)) :=
        hH₅_meas.comp (continuous_fst.mul (hcont_exp.comp continuous_snd)).measurable
      exact (hm1.mul hm2).mul hm3
    -- Way 1: ∫⁻ V, (∫⁻ y in B_y, G_dbl (V, y) ∂volume) ∂(sunHaar N)
    have hWay1 : (∫⁻ V : SUN N, (∫⁻ y in B_y, G_dbl (V, y) ∂volume) ∂(sunHaar N)) =
        ENNReal.ofReal C_χ * ∫⁻ z in Metric.ball (0 : E) r₅, H (sunExpCoord hN1 z) ∂volume := by
      have hinner_V : ∀ V : SUN N,
          (∫⁻ y in B_y, G_dbl (V, y) ∂volume) =
            ENNReal.ofReal (χ_SUN V) *
              ∫⁻ z in Metric.ball (0 : E) r₅, H (sunExpCoord hN1 z) ∂volume := by
        intro V
        by_cases hV5 : V ∈ V_ball r₅
        · let x : E := Φ_raw V
          have hx_r5 : x ∈ Metric.ball (0 : E) r₅ := ((hbij_V hr₅_le_r₀).2.1 V hV5).1
          have hVx : sunExpCoord hN1 x = V := ((hbij_V hr₅_le_r₀).2.1 V hV5).2
          have hx_r2 : x ∈ Metric.ball (0 : E) r₂ :=
            Metric.ball_subset_ball (le_trans hr₅_le_r₄ (le_trans hr₄_le_r₃ hr₃_le_r₂)) hx_r5
          -- Pull out constant ENNReal.ofReal (χ_SUN V)
          have hcongr_y : ∀ y ∈ B_y,
              G_dbl (V, y) = ENNReal.ofReal (χ_SUN V) *
                (ENNReal.ofReal (|(fderiv ℝ (fun y' : E => μ_chart x y') y).det|) *
                  H₅ (sunExpCoord hN1 (μ_chart x y))) := by
            intro y hy
            have hS_mem : (V, y) ∈ S_dom := ⟨hV5, hy⟩
            have hy_r2 : y ∈ Metric.ball (0 : E) r₂ :=
              Metric.ball_subset_ball (le_trans (le_of_lt hry_lt_r₃) hr₃_le_r₂) hy
            dsimp only [G_dbl, J_ind]
            rw [Set.indicator_of_mem hS_mem, mul_assoc]
            have h1 : V * sunExpCoord hN1 y = sunExpCoord hN1 (μ_chart x y) := by
              rw [← hVx, hμ_exp x hx_r2 y hy_r2]
            rw [h1]
          rw [setLIntegral_congr_fun hBy_meas hcongr_y,
            lintegral_const_mul'' _ (by
              have hμx_cont : ContinuousOn (fun y : E => μ_chart x y) B_y := by
                intro y hy
                have hx_r1 : x ∈ Metric.ball (0 : E) r₁' :=
                  Metric.ball_subset_ball (min_le_left _ _) hx_r2
                have hy_r1 : y ∈ Metric.ball (0 : E) r₁' :=
                  Metric.ball_subset_ball
                    (le_trans (le_of_lt hry_lt_r₃) (le_trans hr₃_le_r₂ (min_le_left _ _))) hy
                exact ((hμ_cd3 (x, y) hx_r1 hy_r1).continuousAt.comp
                  (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
              have hJ_y_cont : ContinuousOn (fun y : E =>
                  |(fderiv ℝ (fun y' : E => μ_chart x y') y).det|) B_y := by
                intro y hy
                have hx_r1 : x ∈ Metric.ball (0 : E) r₁' :=
                  Metric.ball_subset_ball (min_le_left _ _) hx_r2
                have hy_r1 : y ∈ Metric.ball (0 : E) r₁' :=
                  Metric.ball_subset_ball
                    (le_trans (le_of_lt hry_lt_r₃) (le_trans hr₃_le_r₂ (min_le_left _ _))) hy
                exact continuous_abs.continuousAt.comp_continuousWithinAt
                  (((hJ_cd2 (x, y) hx_r1 hy_r1).continuousAt.comp
                    (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt)
              exact ((ENNReal.continuous_ofReal.comp_continuousOn hJ_y_cont).aemeasurable hBy_meas).mul
                ((hH₅_meas.comp hcont_exp.measurable).comp_aemeasurable
                  (hμx_cont.aemeasurable hBy_meas)))]
          congr 1
          -- Apply Euclidean Jacobian formula lintegral_image_eq_lintegral_abs_det_fderiv_mul!
          have hfderiv_y : ∀ y ∈ B_y,
              HasFDerivWithinAt (fun y' : E => μ_chart x y')
                (fderiv ℝ (fun y' : E => μ_chart x y') y) B_y y := by
            intro y hy
            have hx_r1 : x ∈ Metric.ball (0 : E) r₁' :=
              Metric.ball_subset_ball (min_le_left _ _) hx_r2
            have hy_r1 : y ∈ Metric.ball (0 : E) r₁' :=
              Metric.ball_subset_ball
                (le_trans (le_of_lt hry_lt_r₃) (le_trans hr₃_le_r₂ (min_le_left _ _))) hy
            have hdiff_xy : DifferentiableAt ℝ (fun q : E × E => μ_chart q.1 q.2) (x, y) :=
              (hμ_cd3 (x, y) hx_r1 hy_r1).differentiableAt (by decide)
            have hdiff_y : DifferentiableAt ℝ (fun y' : E => μ_chart x y') y :=
              hdiff_xy.comp y ((differentiableAt_const x).prodMk differentiableAt_id)
            exact hdiff_y.hasFDerivAt.hasFDerivWithinAt
          have hinj_y : Set.InjOn (fun y' : E => μ_chart x y') B_y :=
            (hμ_inj_y x hx_r2).mono
              (Metric.ball_subset_ball (le_trans (le_of_lt hry_lt_r₃) hr₃_le_r₂))
          rw [← MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
            hBy_meas hfderiv_y hinj_y (fun z : E => H₅ (sunExpCoord hN1 z))]
          -- Since H₅ (sunExpCoord z) = 0 outside ball 0 r₅ and ball 0 r₅ ⊆ (μ_chart x ·) '' B_y!
          have himg_meas : MeasurableSet ((fun y' : E => μ_chart x y') '' B_y) :=
            measurable_image_of_fderivWithin hBy_meas hfderiv_y hinj_y
          rw [← lintegral_indicator himg_meas, ← lintegral_indicator Metric.isOpen_ball.measurableSet]
          refine lintegral_congr fun z => ?_
          by_cases hz_img : z ∈ (fun y' : E => μ_chart x y') '' B_y
          · by_cases hz5 : z ∈ Metric.ball (0 : E) r₅
            · have hz_V5 : sunExpCoord hN1 z ∈ V_ball r₅ := ((hbij_V hr₅_le_r₀).1 z hz5).1
              simp [hz5, hz_img, H₅, hz_V5]
            · rcases hz_img with ⟨y, hy, rfl⟩
              have hin0 : μ_chart x y ∈ Metric.ball (0 : E) r₀ :=
                Metric.ball_subset_ball (le_trans (by linarith : r₂ / 2 ≤ r₂) hr₂_le_r₀)
                  (hr₃_sub x (Metric.ball_subset_ball (le_trans hr₅_le_r₄ hr₄_le_r₃) hx_r5)
                    y (Metric.ball_subset_ball (le_of_lt hry_lt_r₃) hy))
              have hnot_V5 : sunExpCoord hN1 (μ_chart x y) ∉ V_ball r₅ := by
                intro hV5_z
                have hl := ((hbij_V le_rfl).1 (μ_chart x y) hin0).2
                have hin5 := ((hbij_V hr₅_le_r₀).2.1 (sunExpCoord hN1 (μ_chart x y)) hV5_z).1
                rw [hl] at hin5; exact hz5 hin5
              simp [hz5, H₅, hnot_V5]
          · have hz5 : z ∉ Metric.ball (0 : E) r₅ := fun h5 => hz_img (hμ_cover5 x hx_r5 h5)
            simp [hz_img, hz5]
        · have h0 : χ_SUN V = 0 := hχ_SUN_out V hV5
          have hG0 : ∀ y ∈ B_y, G_dbl (V, y) = 0 := fun y _ => by simp [G_dbl, h0]
          rw [setLIntegral_congr_fun hBy_meas hG0, lintegral_zero, h0, ENNReal.ofReal_zero,
            zero_mul]
      simp_rw [hinner_V]
      rw [lintegral_mul_const (∫⁻ z in Metric.ball (0 : E) r₅, H (sunExpCoord hN1 z) ∂volume) (f := fun V : SUN N => ENNReal.ofReal (χ_SUN V)) (ENNReal.continuous_ofReal.comp hχ_SUN_cont).measurable]
      congr 1
      have hint_χ : Integrable χ_SUN (sunHaar N) :=
        Continuous.integrable_of_hasCompactSupport hχ_SUN_cont (HasCompactSupport.of_compactSpace _)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_χ (Eventually.of_forall hχ_SUN_nn)]
    -- Way 2: Swap V and y via Fubini, right-translate V ↦ V * sunExpCoord y on sunHaar N, and swap back!
    have hWay2 : (∫⁻ V : SUN N, (∫⁻ y in B_y, G_dbl (V, y) ∂volume) ∂(sunHaar N)) =
        ∫⁻ W in V_ball r₅, ENNReal.ofReal (w_chart (Φ_raw W)) * H W ∂(sunHaar N) := by
      rw [lintegral_lintegral_swap hG_meas.aemeasurable]
      have hinner_y : ∀ y ∈ B_y,
          (∫⁻ V : SUN N, G_dbl (V, y) ∂(sunHaar N)) =
            ∫⁻ W : SUN N,
              ENNReal.ofReal (χ_SUN (W * (sunExpCoord hN1 y)⁻¹)) *
                ENNReal.ofReal (J_ind (W * (sunExpCoord hN1 y)⁻¹, y)) *
                H₅ W ∂(sunHaar N) := by
        intro y _
        let g_y : SUN N := sunExpCoord hN1 y
        have hright := (instIsMulRightInvariantSUNHaar N).map_mul_right_eq_self g_y
        let Ψ_y : SUN N → ℝ≥0∞ := fun W =>
          ENNReal.ofReal (χ_SUN (W * g_y⁻¹)) *
            ENNReal.ofReal (J_ind (W * g_y⁻¹, y)) * H₅ W
        have hΨ_meas : Measurable Ψ_y :=
          ((((ENNReal.continuous_ofReal.comp hχ_SUN_cont).measurable.comp
            (continuous_id.mul continuous_const).measurable).mul
            (ENNReal.measurable_ofReal.comp
              (hJ_ind_meas.comp ((continuous_id.mul continuous_const).prodMk
                continuous_const).measurable))).mul hH₅_meas)
        calc
          (∫⁻ V : SUN N, G_dbl (V, y) ∂(sunHaar N))
              = ∫⁻ V : SUN N, Ψ_y (V * g_y) ∂(sunHaar N) := by
                refine lintegral_congr fun V => ?_
                dsimp only [Ψ_y, G_dbl, g_y]
                rw [mul_inv_cancel_right]
          _ = ∫⁻ W : SUN N, Ψ_y W ∂((sunHaar N).map (fun V => V * g_y)) :=
                (lintegral_map hΨ_meas (measurable_mul_const g_y)).symm
          _ = ∫⁻ W : SUN N, Ψ_y W ∂(sunHaar N) := by rw [hright]
      rw [setLIntegral_congr_fun hBy_meas hinner_y]
      let G_rot : SUN N × E → ℝ≥0∞ := fun p =>
        ENNReal.ofReal (χ_SUN (p.1 * (sunExpCoord hN1 p.2)⁻¹)) *
          ENNReal.ofReal (J_ind (p.1 * (sunExpCoord hN1 p.2)⁻¹, p.2)) * H₅ p.1
      have hGrot_meas : Measurable G_rot :=
        ((((ENNReal.continuous_ofReal.comp hχ_SUN_cont).measurable.comp
          (continuous_fst.mul (hcont_exp.comp continuous_snd).inv).measurable).mul
          (ENNReal.measurable_ofReal.comp
            (hJ_ind_meas.comp
              ((continuous_fst.mul (hcont_exp.comp continuous_snd).inv).prodMk
                continuous_snd).measurable))).mul
          (hH₅_meas.comp measurable_fst))
      change (∫⁻ y : E, (∫⁻ W : SUN N, G_rot (W, y) ∂(sunHaar N)) ∂(volume.restrict B_y)) = _
      rw [← lintegral_lintegral_swap hGrot_meas.aemeasurable, ← lintegral_indicator hV5_meas]
      refine lintegral_congr fun W => ?_
      by_cases hW5 : W ∈ V_ball r₅
      · rw [Set.indicator_of_mem hW5]
        let z : E := Φ_raw W
        have hz5 : z ∈ Metric.ball (0 : E) r₅ := ((hbij_V hr₅_le_r₀).2.1 W hW5).1
        have hWz : sunExpCoord hN1 z = W := ((hbij_V hr₅_le_r₀).2.1 W hW5).2
        have hH₅_W : H₅ W = H W := Set.indicator_of_mem hW5 H
        -- Match integrand for y ∈ B_y with K_kern z y!
        have hK_match : ∀ y ∈ B_y,
            G_rot (W, y) = ENNReal.ofReal (K_kern z y) * H W := by
          intro y hy
          dsimp only [G_rot]
          rw [hH₅_W, ← sunExpCoord_neg hN1 y, ← hWz]
          have hmu_eq : sunExpCoord hN1 z * sunExpCoord hN1 (-y) =
              sunExpCoord hN1 (μ_chart z (-y)) := by
            symm
            refine hμ_exp z
              (Metric.ball_subset_ball (le_trans hr₅_le_r₄ (le_trans hr₄_le_r₃ hr₃_le_r₂)) hz5)
              (-y) ?_
            have hny : -y ∈ Metric.ball (0 : E) r_y := by
              simpa [B_y, Metric.mem_ball, dist_zero_right] using hy
            exact Metric.ball_subset_ball (le_trans (le_of_lt hry_lt_r₃) hr₃_le_r₂) hny
          rw [hmu_eq]
          have hny_r3 : -y ∈ Metric.ball (0 : E) r₃ := by
            have hny : -y ∈ Metric.ball (0 : E) r_y := by
              simpa [B_y, Metric.mem_ball, dist_zero_right] using hy
            exact Metric.ball_subset_ball (le_of_lt hry_lt_r₃) hny
          have hμ_r2 : μ_chart z (-y) ∈ Metric.ball (0 : E) r₂ :=
            Metric.ball_subset_ball (by linarith)
              (hr₃_sub z (Metric.ball_subset_ball (le_trans hr₅_le_r₄ hr₄_le_r₃) hz5) (-y) hny_r3)
          have hμ_r0 : μ_chart z (-y) ∈ Metric.ball (0 : E) r₀ :=
            Metric.ball_subset_ball hr₂_le_r₀ hμ_r2
          have hexp_V0 : sunExpCoord hN1 (μ_chart z (-y)) ∈ V_ball r₀ :=
            ((hbij_V le_rfl).1 _ hμ_r0).1
          have hΦ_mu : Φ_raw (sunExpCoord hN1 (μ_chart z (-y))) = μ_chart z (-y) :=
            ((hbij_V le_rfl).1 _ hμ_r0).2
          have hχ_eq : χ_SUN (sunExpCoord hN1 (μ_chart z (-y))) = χ (μ_chart z (-y)) := by
            simp [χ_SUN, hexp_V0, hΦ_mu]
          rw [hχ_eq]
          have hy_r2 : y ∈ Metric.ball (0 : E) r₂ :=
            Metric.ball_subset_ball (le_trans (le_of_lt hry_lt_r₃) hr₃_le_r₂) hy
          have hJ_pos_val : 0 ≤ J_part (μ_chart z (-y)) y :=
            le_trans (by norm_num) (hJ_ge_half _ hμ_r2 _ hy_r2)
          by_cases hμ_r5 : μ_chart z (-y) ∈ Metric.ball (0 : E) r₅
          · have hS_in : (sunExpCoord hN1 (μ_chart z (-y)), y) ∈ S_dom :=
              ⟨((hbij_V hr₅_le_r₀).1 _ hμ_r5).1, hy⟩
            have hJ_eq : J_ind (sunExpCoord hN1 (μ_chart z (-y)), y) = J_part (μ_chart z (-y)) y := by
              dsimp only [J_ind]
              rw [Set.indicator_of_mem hS_in, hΦ_mu, abs_of_nonneg hJ_pos_val]
            rw [hJ_eq, ← ENNReal.ofReal_mul (hχ_nn _)]
          · have hχ0 : χ (μ_chart z (-y)) = 0 := hχ_out _ hμ_r5
            have hK0 : K_kern z y = 0 := by simp [K_kern, hχ0]
            rw [hχ0, hK0, ENNReal.ofReal_zero, zero_mul, zero_mul]
        have hc_Kz : ContinuousOn (fun y : E => K_kern z y) B_y :=
          fun y hy => (ContinuousAt.comp (f := fun y' : E => (z, y'))
            (hK_cd2 z (Metric.ball_subset_ball (le_trans hr₅_le_r₄ hr₄_le_r₃) hz5)
              y (Metric.ball_subset_ball (le_of_lt hry_lt_r₃) hy)).continuousAt
            (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
        rw [setLIntegral_congr_fun hBy_meas hK_match,
          lintegral_mul_const'' (H W) (f := fun x : E => ENNReal.ofReal (K_kern z x))
            ((ENNReal.continuous_ofReal.comp_continuousOn hc_Kz).aemeasurable hBy_meas)]
        congr 1
        have hint_Kz : Integrable (fun y : E => K_kern z y) (volume.restrict B_y) := by
          refine (integrable_const (max 1 M₀_K)).mono (hc_Kz.aestronglyMeasurable hBy_meas) ?_
          filter_upwards [ae_restrict_mem hBy_meas] with y hy
          rw [Real.norm_of_nonneg (le_trans zero_le_one (le_max_left 1 M₀_K))]
          exact le_trans (hM₀_K (z, y) ⟨Metric.ball_subset_closedBall hz5,
            Metric.ball_subset_closedBall hy⟩) (le_max_right _ _)
        have hnn_Kz : ∀ᵐ y ∂(volume.restrict B_y), 0 ≤ K_kern z y := by
          filter_upwards [ae_restrict_mem hBy_meas] with y hy
          exact hK_nn z (Metric.ball_subset_ball (le_trans hr₅_le_r₄ hr₄_le_r₃) hz5)
            y (Metric.ball_subset_ball (le_of_lt hry_lt_r₃) hy)
        rw [← ofReal_integral_eq_lintegral_ofReal hint_Kz hnn_Kz]
      · rw [Set.indicator_of_notMem hW5]
        have hH0 : H₅ W = 0 := Set.indicator_of_notMem hW5 H
        have hG0 : ∀ y ∈ B_y, G_rot (W, y) = 0 := fun y _ => by simp [G_rot, hH0]
        rw [setLIntegral_congr_fun hBy_meas hG0, lintegral_zero]
    rw [← hWay1, hWay2]
  -- Step 7: Choose final radius r_chart ∈ (0, min r₅ 1] so w_chart > 0 and 1/2 ≤ w(0)/w(x) ≤ 3/2 on B_euc(r_chart)
  have hev_w : ∀ᶠ x : E in 𝓝 0,
      (2 / 3 : ℝ) * w_chart 0 ≤ w_chart x ∧ w_chart x ≤ 2 * w_chart 0 := by
    have hc_w0 : ContinuousAt w_chart 0 :=
      hw_contOn.continuousAt (Metric.closedBall_mem_nhds 0 hr₅_pos)
    have h1 : w_chart ⁻¹' Set.Ioi ((2 / 3 : ℝ) * w_chart 0) ∈ 𝓝 0 :=
      hc_w0.preimage_mem_nhds (isOpen_Ioi.mem_nhds
        (show (2 / 3 : ℝ) * w_chart 0 < w_chart 0 by linarith))
    have h2 : w_chart ⁻¹' Set.Iio (2 * w_chart 0) ∈ 𝓝 0 :=
      hc_w0.preimage_mem_nhds (isOpen_Iio.mem_nhds
        (show w_chart 0 < 2 * w_chart 0 by linarith))
    filter_upwards [h1, h2] with x hx1 hx2
    exact ⟨le_of_lt hx1, le_of_lt hx2⟩
  rcases Metric.eventually_nhds_iff_ball.mp hev_w with ⟨r_w, hr_w_pos, hr_w⟩
  let r_chart : ℝ := min (min (r₅ / 2) 1) (r_w / 2)
  have hr_chart_pos : 0 < r_chart := lt_min (lt_min (half_pos hr₅_pos) zero_lt_one) (half_pos hr_w_pos)
  have hr_chart_le1 : r_chart ≤ 1 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hr_chart_lt_r5 : r_chart < r₅ :=
    lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (half_lt_self hr₅_pos)
  have hr_chart_lt_rw : r_chart < r_w :=
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_w_pos)
  let B_euc : Set E := {x : E | (∑ a : Fin D, (x a) ^ 2) < r_chart ^ 2}
  have hBeuc_open : IsOpen B_euc :=
    isOpen_Iio.preimage (continuous_finsetSum Finset.univ fun a _ => (continuous_apply a).pow 2)
  have hBeuc_sub_ball : B_euc ⊆ Metric.ball (0 : E) r_chart := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr_chart_pos]
    intro a
    have ha_sq : (x a) ^ 2 < r_chart ^ 2 :=
      lt_of_le_of_lt (Finset.single_le_sum (fun b _ => sq_nonneg (x b)) (Finset.mem_univ a)) hx
    have hsqrt := Real.sqrt_lt_sqrt (sq_nonneg _) ha_sq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (le_of_lt hr_chart_pos), ← Real.norm_eq_abs] at hsqrt
  have hBeuc_sub_r5 : B_euc ⊆ Metric.ball (0 : E) r₅ :=
    fun x hx => Metric.ball_subset_ball (le_of_lt hr_chart_lt_r5) (hBeuc_sub_ball hx)
  -- Define V_chart := {U ∈ V_ball r₅ | Φ_raw U ∈ B_euc} = sunExpCoord hN1 '' B_euc!
  let V_chart : Set (SUN N) := {U : SUN N | U ∈ V_ball r₅ ∧ Φ_raw U ∈ B_euc}
  have hVchart_open : IsOpen V_chart := by
    rw [isOpen_iff_mem_nhds]
    rintro U ⟨hU5, hU_euc⟩
    have hU0 : U ∈ V_ball r₀ := by
      refine ⟨hU5.1, ?_⟩
      rcases hU5.2 with ⟨x, hx, hxeq⟩
      exact ⟨x, Metric.ball_subset_ball hr₅_le_r₀ hx, hxeq⟩
    have hproj_in : suProj N ((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) ∈
        Metric.ball (0 : E) r_symm := by
      have hproj_eq : suProj N ((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) = f_N (Φ_raw U) := by
        conv_lhs => rw [← ((hbij_V le_rfl).2.1 U hU0).2]
      rw [hproj_eq]
      exact Metric.ball_subset_ball (half_le_self (le_of_lt hr_symm_pos))
        (hr₀ _ ((hbij_V le_rfl).2.1 U hU0).1).2.1
    have hΦ_contAt : ContinuousAt Φ_raw U :=
      ContinuousAt.comp (f := fun W : SUN N => suProj N ((W : SUN N) : Matrix (Fin N) (Fin N) ℂ))
        (hr_symm _ hproj_in).2.continuousAt hcont_proj_SUN.continuousAt
    exact Filter.inter_mem ((hV_open hr₅_pos hr₅_le_r₀).mem_nhds hU5)
      (hΦ_contAt.preimage_mem_nhds (hBeuc_open.mem_nhds hU_euc))
  have h1_Vchart : (1 : SUN N) ∈ V_chart := by
    have hΦ1 : Φ_raw 1 = 0 := by
      have h := ((hbij_V le_rfl).1 0 (Metric.mem_ball_self hr₀_pos)).2
      rwa [sunExpCoord_zero hN1] at h
    refine ⟨h1_mem_V hr₅_pos, ?_⟩
    show (∑ a : Fin D, ((Φ_raw 1) a) ^ 2) < r_chart ^ 2
    rw [hΦ1]
    have hz0 : (∑ a : Fin D, ((0 : Fin D → ℝ) a) ^ 2) = 0 := by simp
    rw [hz0]
    exact sq_pos_of_pos hr_chart_pos
  -- Compactness of V_chartᶜ in compact SUN N gives δ_chart > 0 with {hsNormSq(U - 1) < δ_chart²} ⊆ V_chart!
  have hδ_chart_exists : ∃ δ_chart : ℝ, 0 < δ_chart ∧
      ∀ U : SUN N,
        TruthMines.Core.LinearAlgebra.hsNormSq (((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) < δ_chart ^ 2 →
          U ∈ V_chart := by
    by_cases hcompl : (V_chartᶜ : Set (SUN N)).Nonempty
    · rcases hVchart_open.isClosed_compl.isCompact.exists_isMinOn hcompl hcont_hs.continuousOn
        with ⟨U_min, hU_min_mem, hU_min⟩
      have hpos : 0 < TruthMines.Core.LinearAlgebra.hsNormSq
          (((U_min : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) := by
        rw [TruthMines.Core.LinearAlgebra.hsNormSq_pos_iff, sub_ne_zero]
        intro h1
        have hU1 : U_min = 1 := Subtype.ext h1
        exact hU_min_mem (hU1 ▸ h1_Vchart)
      refine ⟨Real.sqrt (TruthMines.Core.LinearAlgebra.hsNormSq
        (((U_min : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1)), Real.sqrt_pos.mpr hpos, ?_⟩
      intro U hU_lt
      rw [Real.sq_sqrt (le_of_lt hpos)] at hU_lt
      by_contra hnot
      exact not_le_of_gt hU_lt (hU_min hnot)
    · rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hcompl
      exact ⟨1, zero_lt_one, fun U _ => hcompl ▸ Set.mem_univ U⟩
  rcases hδ_chart_exists with ⟨δ_chart, hδ_chart_pos, hδ_chart_sub⟩
  -- Globally continuous Φ_inv : SUN N → E agreeing with Φ_raw on V_chart!
  -- Wait: we want Φ_inv U = Φ_raw U for ALL U ∈ V_chart (where Φ_raw U ∈ B_euc ⊆ ball 0 r_chart)!
  -- Choose bump η_inv equal to 1 on closedBall 0 r_chart and supported in ball 0 r₅!
  -- Even simpler: Urysohn / continuous radial cutoff on ℝ:
  let cut1D : ℝ → ℝ := fun s =>
    max 0 (min 1 ((r₅ - s) / (r₅ - r_chart)))
  have hcut_cont : Continuous cut1D :=
    continuous_const.max (continuous_const.min ((continuous_const.sub continuous_id).div_const _))
  let Φ_inv : SUN N → E := fun U =>
    if hU0 : U ∈ V_ball r₀ then cut1D ‖Φ_raw U‖ • Φ_raw U else 0
  have hΦ_inv_eq_on_Vchart : ∀ U ∈ V_chart, Φ_inv U = Φ_raw U := by
    rintro U ⟨hU5, hU_euc⟩
    have hU0 : U ∈ V_ball r₀ := by
      refine ⟨hU5.1, ?_⟩
      rcases hU5.2 with ⟨x, hx, hxeq⟩
      exact ⟨x, Metric.ball_subset_ball hr₅_le_r₀ hx, hxeq⟩
    have hnorm_lt : ‖Φ_raw U‖ < r_chart := by
      simpa [Metric.mem_ball, dist_zero_right] using hBeuc_sub_ball hU_euc
    have hcut1 : cut1D ‖Φ_raw U‖ = 1 := by
      dsimp only [cut1D]
      have hge1 : 1 ≤ (r₅ - ‖Φ_raw U‖) / (r₅ - r_chart) := by
        rw [one_le_div (by linarith)]
        linarith
      rw [min_eq_left hge1, max_eq_right zero_le_one]
    simp [Φ_inv, hU0, hcut1]
  have hΦ_inv_cont : Continuous Φ_inv := by
    rw [continuous_iff_continuousAt]; intro U
    by_cases hU0 : U ∈ V_ball r₀
    · have hcongr : Φ_inv =ᶠ[𝓝 U] fun W : SUN N => cut1D ‖Φ_raw W‖ • Φ_raw W := by
        filter_upwards [(hV_open hr₀_pos le_rfl).mem_nhds hU0] with W hW
        simp [Φ_inv, hW]
      refine ContinuousAt.congr ?_ hcongr.symm
      have hproj_in : suProj N ((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) ∈
          Metric.ball (0 : E) r_symm := by
        have hproj_eq : suProj N ((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) = f_N (Φ_raw U) := by
          conv_lhs => rw [← ((hbij_V le_rfl).2.1 U hU0).2]
        rw [hproj_eq]
        exact Metric.ball_subset_ball (half_le_self (le_of_lt hr_symm_pos))
          (hr₀ _ ((hbij_V le_rfl).2.1 U hU0).1).2.1
      have hΦ_contAt : ContinuousAt Φ_raw U :=
        ContinuousAt.comp (f := fun W : SUN N => suProj N ((W : SUN N) : Matrix (Fin N) (Fin N) ℂ))
          (hr_symm _ hproj_in).2.continuousAt hcont_proj_SUN.continuousAt
      exact (hcut_cont.continuousAt.comp hΦ_contAt.norm).smul hΦ_contAt
    · let K_supp : Set (SUN N) := sunExpCoord hN1 '' Metric.closedBall (0 : E) r₅
      have hK_closed : IsClosed K_supp :=
        ((isCompact_closedBall (0 : E) r₅).image hcont_exp).isClosed
      have hU_not : U ∉ K_supp := by
        rintro ⟨x, hx, rfl⟩
        exact hU0 (((hbij_V le_rfl).1 x
          (Metric.closedBall_subset_ball (lt_of_lt_of_le hr₅_lt_r₄ hr₄_le_r₀) hx)).1)
      have hcongr0 : Φ_inv =ᶠ[𝓝 U] fun _ => (0 : E) := by
        filter_upwards [hK_closed.isOpen_compl.mem_nhds hU_not] with W hW
        dsimp only [Φ_inv]
        split_ifs with hW0
        · have hnorm_gt : r₅ < ‖Φ_raw W‖ := by
            by_contra hle
            exact hW ⟨Φ_raw W, by simpa [Metric.mem_closedBall, dist_zero_right] using not_lt.mp hle,
              ((hbij_V le_rfl).2.1 W hW0).2⟩
          have hcut0 : cut1D ‖Φ_raw W‖ = 0 := by
            dsimp only [cut1D]
            have hneg : (r₅ - ‖Φ_raw W‖) / (r₅ - r_chart) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
            rw [min_eq_right (le_trans hneg zero_le_one), max_eq_left hneg]
          rw [hcut0, zero_smul]
        · rfl
      exact continuousAt_const.congr hcongr0.symm
  -- Globally continuous positive j_haar : E → ℝ agreeing with w_chart 0 / w_chart x on B_euc!
  let w_clamped : E → ℝ := fun x =>
    max ((2 / 3 : ℝ) * w_chart 0) (w_chart (cut1D ‖x‖ • x))
  have hw_clamp_cont : Continuous w_clamped := by
    refine continuous_const.max ?_
    have hmap : ∀ x : E, cut1D ‖x‖ • x ∈ Metric.closedBall (0 : E) r₅ := by
      intro x
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul]
      by_cases hx : ‖x‖ ≤ r₅
      · have hc0 : 0 ≤ cut1D ‖x‖ := le_max_left _ _
        have hc1 : cut1D ‖x‖ ≤ 1 := max_le zero_le_one (min_le_left _ _)
        rw [Real.norm_of_nonneg hc0]
        calc
          cut1D ‖x‖ * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hc1 (norm_nonneg x)
          _ ≤ r₅ := by simpa
      · have hcut0 : cut1D ‖x‖ = 0 := by
          dsimp only [cut1D]
          have hneg : (r₅ - ‖x‖) / (r₅ - r_chart) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
          rw [min_eq_right (le_trans hneg zero_le_one), max_eq_left hneg]
        rw [hcut0, norm_zero, zero_mul]
        exact le_of_lt hr₅_pos
    exact hw_contOn.comp_continuous ((hcut_cont.comp continuous_norm).smul continuous_id) hmap
  let j_haar : E → ℝ := fun x => w_chart 0 / w_clamped x
  have hj_cont : Continuous j_haar :=
    continuous_const.div hw_clamp_cont fun x =>
      ne_of_gt (lt_of_lt_of_le (by positivity) (le_max_left _ _))
  have hj_on_ball : ∀ x ∈ Metric.ball (0 : E) r_chart, j_haar x = w_chart 0 / w_chart x := by
    intro x hx
    have hnorm_lt : ‖x‖ < r_chart := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hcut1 : cut1D ‖x‖ = 1 := by
      dsimp only [cut1D]
      have hge1 : 1 ≤ (r₅ - ‖x‖) / (r₅ - r_chart) := by
        rw [one_le_div (by linarith)]; linarith
      rw [min_eq_left hge1, max_eq_right zero_le_one]
    have hwx_ge : (2 / 3 : ℝ) * w_chart 0 ≤ w_chart x :=
      (hr_w x (Metric.ball_subset_ball (le_of_lt hr_chart_lt_rw) hx)).1
    dsimp only [j_haar, w_clamped]
    rw [hcut1, one_smul, max_eq_right hwx_ge]
  let c_haar : ℝ := C_χ / w_chart 0
  have hc_haar_pos : 0 < c_haar := div_pos hC_χ_pos hw0_pos
  -- Step 8: Deduce the exact Haar integral formula on V_chart from hFubini_haar!
  have hHaar_formula : ∀ {F : SUN N → ℝ≥0∞}, Measurable F →
      (∫⁻ U in V_chart, F U ∂(sunHaar N)) =
        ENNReal.ofReal c_haar *
          ∫⁻ x in B_euc, ENNReal.ofReal (j_haar x) * F (sunExpCoord hN1 x) ∂volume := by
    intro F hF_meas
    -- Apply hFubini_haar to H(W) := V_chart.indicator (fun W => ENNReal.ofReal ((w_clamped (Φ_inv W))⁻¹) * F W) W
    let H : SUN N → ℝ≥0∞ := V_chart.indicator fun W =>
      ENNReal.ofReal ((w_clamped (Φ_inv W))⁻¹) * F W
    have hH_meas : Measurable H :=
      ((ENNReal.continuous_ofReal.comp ((hw_clamp_cont.comp hΦ_inv_cont).inv₀ fun U =>
        ne_of_gt (lt_of_lt_of_le (by positivity) (le_max_left _ _)))).measurable.mul
        hF_meas).indicator hVchart_open.measurableSet
    have hFub := hFubini_haar hH_meas
    -- Evaluate RHS of hFub: equals ∫⁻ W in V_chart, F W ∂(sunHaar N)
    have hrhs_eq : (∫⁻ W in V_ball r₅, ENNReal.ofReal (w_chart (Φ_raw W)) * H W ∂(sunHaar N)) =
        ∫⁻ W in V_chart, F W ∂(sunHaar N) := by
      rw [← lintegral_indicator (hV_open hr₅_pos hr₅_le_r₀).measurableSet,
        ← lintegral_indicator hVchart_open.measurableSet]
      refine lintegral_congr fun W => ?_
      by_cases hWc : W ∈ V_chart
      · rw [Set.indicator_of_mem hWc.1, Set.indicator_of_mem hWc]
        dsimp only [H]
        rw [Set.indicator_of_mem hWc, hΦ_inv_eq_on_Vchart W hWc]
        have hx_ball : Φ_raw W ∈ Metric.ball (0 : E) r_chart := hBeuc_sub_ball hWc.2
        have hnorm_lt : ‖Φ_raw W‖ < r_chart := by simpa [Metric.mem_ball, dist_zero_right] using hx_ball
        have hcut1 : cut1D ‖Φ_raw W‖ = 1 := by
          dsimp only [cut1D]
          have hge1 : 1 ≤ (r₅ - ‖Φ_raw W‖) / (r₅ - r_chart) := by
            rw [one_le_div (by linarith)]; linarith
          rw [min_eq_left hge1, max_eq_right zero_le_one]
        have hwx_ge : (2 / 3 : ℝ) * w_chart 0 ≤ w_chart (Φ_raw W) :=
          (hr_w (Φ_raw W) (Metric.ball_subset_ball (le_of_lt hr_chart_lt_rw) hx_ball)).1
        have hw_eq : w_clamped (Φ_raw W) = w_chart (Φ_raw W) := by
          dsimp only [w_clamped]; rw [hcut1, one_smul, max_eq_right hwx_ge]
        have hw_pos : 0 < w_chart (Φ_raw W) := lt_of_lt_of_le (by positivity) hwx_ge
        rw [hw_eq, ← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt hw_pos),
          mul_inv_cancel₀ (ne_of_gt hw_pos), ENNReal.ofReal_one, one_mul]
      · rw [Set.indicator_of_notMem hWc]
        by_cases hW5 : W ∈ V_ball r₅
        · rw [Set.indicator_of_mem hW5]
          dsimp only [H]; rw [Set.indicator_of_notMem hWc, mul_zero]
        · rw [Set.indicator_of_notMem hW5]
    -- Evaluate LHS of hFub: equals ENNReal.ofReal c_haar * ∫⁻ x in B_euc, ENNReal.ofReal (j_haar x) * F (sunExpCoord x) ∂volume
    have hlhs_eq : ENNReal.ofReal C_χ *
        (∫⁻ z in Metric.ball (0 : E) r₅, H (sunExpCoord hN1 z) ∂volume) =
        ENNReal.ofReal c_haar *
          ∫⁻ x in B_euc, ENNReal.ofReal (j_haar x) * F (sunExpCoord hN1 x) ∂volume := by
      have hc_split : ENNReal.ofReal C_χ =
          ENNReal.ofReal c_haar * ENNReal.ofReal (w_chart 0) := by
        rw [← ENNReal.ofReal_mul (le_of_lt hc_haar_pos)]
        dsimp only [c_haar]
        rw [div_mul_cancel₀ _ (ne_of_gt hw0_pos)]
      rw [hc_split, mul_assoc]
      congr 1
      rw [← lintegral_indicator Metric.isOpen_ball.measurableSet,
        ← lintegral_indicator hBeuc_open.measurableSet]
      have hmul_in : ENNReal.ofReal (w_chart 0) *
          (∫⁻ a : E, (Metric.ball (0 : E) r₅).indicator (fun z => H (sunExpCoord hN1 z)) a ∂volume) =
          ∫⁻ a : E, ENNReal.ofReal (w_chart 0) *
            (Metric.ball (0 : E) r₅).indicator (fun z => H (sunExpCoord hN1 z)) a ∂volume :=
        (lintegral_const_mul (ENNReal.ofReal (w_chart 0))
          ((hH_meas.comp hcont_exp.measurable).indicator Metric.isOpen_ball.measurableSet)).symm
      rw [hmul_in]
      -- Wait: lintegral_const_mul on restricted measure!
      refine lintegral_congr fun x => ?_
      by_cases hx_euc : x ∈ B_euc
      · have hx_r5 : x ∈ Metric.ball (0 : E) r₅ := hBeuc_sub_r5 hx_euc
        rw [Set.indicator_of_mem hx_r5, Set.indicator_of_mem hx_euc]
        have hexp_c : sunExpCoord hN1 x ∈ V_chart := by
          refine ⟨((hbij_V hr₅_le_r₀).1 x hx_r5).1, ?_⟩
          rw [((hbij_V hr₅_le_r₀).1 x hx_r5).2]; exact hx_euc
        dsimp only [H]
        rw [Set.indicator_of_mem hexp_c, hΦ_inv_eq_on_Vchart _ hexp_c,
          ((hbij_V hr₅_le_r₀).1 x hx_r5).2, ← mul_assoc,
          ← ENNReal.ofReal_mul (le_of_lt hw0_pos)]
        rfl
      · rw [Set.indicator_of_notMem hx_euc]
        by_cases hx_r5 : x ∈ Metric.ball (0 : E) r₅
        · rw [Set.indicator_of_mem hx_r5]
          have hnot_Vc : sunExpCoord hN1 x ∉ V_chart := by
            rintro ⟨_, hΦ_euc⟩
            rw [((hbij_V hr₅_le_r₀).1 x hx_r5).2] at hΦ_euc
            exact hx_euc hΦ_euc
          dsimp only [H]
          rw [Set.indicator_of_notMem hnot_Vc, mul_zero]
        · rw [Set.indicator_of_notMem hx_r5, mul_zero]
    rw [← hrhs_eq, ← hFub, hlhs_eq]
  -- Step 9: Inversion invariance of sunHaar N and volume implies j_haar (-x) = j_haar x on B_euc!
  have hneg_Beuc : ∀ v : E, v ∈ B_euc → -v ∈ B_euc := by
    intro v hv
    show (∑ a : Fin D, ((-v) a) ^ 2) < r_chart ^ 2
    have h1 : ∀ a : Fin D, ((-v) a) ^ 2 = (v a) ^ 2 := fun a => neg_sq (v a)
    simp_rw [h1]
    exact hv
  have hj_even : ∀ x ∈ B_euc, j_haar (-x) = j_haar x := by
    have hset_eq : ∀ {S : Set E}, MeasurableSet S → S ⊆ B_euc →
        (∫⁻ x in S, ENNReal.ofReal (j_haar (-x)) ∂volume) =
          ∫⁻ x in S, ENNReal.ofReal (j_haar x) ∂volume := by
      intro S hS_meas hS_sub
      let F : SUN N → ℝ≥0∞ := fun U => S.indicator (fun _ => (1 : ℝ≥0∞)) (Φ_inv U)
      have hF_meas : Measurable F := (measurable_const.indicator hS_meas).comp hΦ_inv_cont.measurable
      have hVchart_inv : ∀ U : SUN N, U⁻¹ ∈ V_chart ↔ U ∈ V_chart := by
        have hhalf : ∀ U : SUN N, U ∈ V_chart → U⁻¹ ∈ V_chart := by
          rintro U ⟨hU5, hU_euc⟩
          let x := Φ_raw U
          have hx5 : x ∈ Metric.ball (0 : E) r₅ := ((hbij_V hr₅_le_r₀).2.1 U hU5).1
          have hUx : sunExpCoord hN1 x = U := ((hbij_V hr₅_le_r₀).2.1 U hU5).2
          have hnx5 : -x ∈ Metric.ball (0 : E) r₅ := by
            simpa [Metric.mem_ball, dist_zero_right] using hx5
          have hnx_euc : -x ∈ B_euc := hneg_Beuc x hU_euc
          rw [← hUx, ← sunExpCoord_neg hN1 x]
          refine ⟨((hbij_V hr₅_le_r₀).1 (-x) hnx5).1, ?_⟩
          rw [((hbij_V hr₅_le_r₀).1 (-x) hnx5).2]; exact hnx_euc
        exact fun U => ⟨fun h => inv_inv U ▸ hhalf U⁻¹ h, hhalf U⟩
      have hinv_haar : (∫⁻ U in V_chart, F U⁻¹ ∂(sunHaar N)) =
          ∫⁻ U in V_chart, F U ∂(sunHaar N) := by
        rw [← lintegral_indicator hVchart_open.measurableSet,
          ← lintegral_indicator hVchart_open.measurableSet]
        have hfn : (fun U : SUN N => V_chart.indicator (fun W => F W⁻¹) U) =
            fun U : SUN N => (V_chart.indicator F) U⁻¹ := by
          funext U
          by_cases hU : U ∈ V_chart
          · have hUi : U⁻¹ ∈ V_chart := (hVchart_inv U).mpr hU
            simp [hU, hUi]
          · have hUi : U⁻¹ ∉ V_chart := fun h => hU ((hVchart_inv U).mp h)
            simp [hU, hUi]
        rw [hfn]
        calc
          (∫⁻ U : SUN N, (V_chart.indicator F) U⁻¹ ∂(sunHaar N))
              = ∫⁻ W : SUN N, (V_chart.indicator F) W ∂((sunHaar N).map Inv.inv) :=
                (lintegral_map (hF_meas.indicator hVchart_open.measurableSet) measurable_inv).symm
          _ = ∫⁻ W : SUN N, (V_chart.indicator F) W ∂(sunHaar N) := by
                have hmap_inv : (sunHaar N).map (Inv.inv : SUN N → SUN N) = sunHaar N :=
                  (instIsInvInvariantSUNHaar N).inv_eq_self
                rw [hmap_inv]
      have hF_inv_meas : Measurable (fun U : SUN N => F U⁻¹) := hF_meas.comp measurable_inv
      rw [hHaar_formula hF_inv_meas, hHaar_formula hF_meas] at hinv_haar
      have hr : (∫⁻ x in B_euc, ENNReal.ofReal (j_haar x) * F (sunExpCoord hN1 x) ∂volume) =
          ∫⁻ x in S, ENNReal.ofReal (j_haar x) ∂volume := by
        rw [← lintegral_indicator hBeuc_open.measurableSet, ← lintegral_indicator hS_meas]
        refine lintegral_congr fun x => ?_
        by_cases hxS : x ∈ S
        · have hxB : x ∈ B_euc := hS_sub hxS
          have hx5 : x ∈ Metric.ball (0 : E) r₅ := hBeuc_sub_r5 hxB
          have hexp_c : sunExpCoord hN1 x ∈ V_chart :=
            ⟨((hbij_V hr₅_le_r₀).1 x hx5).1, by rw [((hbij_V hr₅_le_r₀).1 x hx5).2]; exact hxB⟩
          have hΦx : Φ_inv (sunExpCoord hN1 x) = x := by
            rw [hΦ_inv_eq_on_Vchart _ hexp_c, ((hbij_V hr₅_le_r₀).1 x hx5).2]
          simp [hxS, hxB, F, hΦx]
        · by_cases hxB : x ∈ B_euc
          · have hx5 : x ∈ Metric.ball (0 : E) r₅ := hBeuc_sub_r5 hxB
            have hexp_c : sunExpCoord hN1 x ∈ V_chart :=
              ⟨((hbij_V hr₅_le_r₀).1 x hx5).1, by rw [((hbij_V hr₅_le_r₀).1 x hx5).2]; exact hxB⟩
            have hΦx : Φ_inv (sunExpCoord hN1 x) = x := by
              rw [hΦ_inv_eq_on_Vchart _ hexp_c, ((hbij_V hr₅_le_r₀).1 x hx5).2]
            simp [hxS, hxB, F, hΦx]
          · simp [hxS, hxB]
      have hl : (∫⁻ x in B_euc, ENNReal.ofReal (j_haar x) * F (sunExpCoord hN1 x)⁻¹ ∂volume) =
          ∫⁻ x in S, ENNReal.ofReal (j_haar (-x)) ∂volume := by
        have hneg_mp : MeasurePreserving (Neg.neg : E → E) volume volume :=
          Measure.measurePreserving_neg volume
        have h1 : (∫⁻ x in B_euc, ENNReal.ofReal (j_haar x) * F (sunExpCoord hN1 x)⁻¹ ∂volume) =
            ∫⁻ x : E, (Neg.neg ⁻¹' S).indicator (fun z => ENNReal.ofReal (j_haar z)) x ∂volume := by
          rw [← lintegral_indicator hBeuc_open.measurableSet]
          refine lintegral_congr fun x => ?_
          by_cases hnxS : -x ∈ S
          · have hnxB : -x ∈ B_euc := hS_sub hnxS
            have hxB : x ∈ B_euc := by
              have h := hneg_Beuc (-x) hnxB
              rwa [neg_neg] at h
            have hnx5 : -x ∈ Metric.ball (0 : E) r₅ := hBeuc_sub_r5 hnxB
            have hexp_c : sunExpCoord hN1 (-x) ∈ V_chart :=
              ⟨((hbij_V hr₅_le_r₀).1 (-x) hnx5).1,
                by rw [((hbij_V hr₅_le_r₀).1 (-x) hnx5).2]; exact hnxB⟩
            have hΦnx : Φ_inv (sunExpCoord hN1 (-x)) = -x := by
              rw [hΦ_inv_eq_on_Vchart _ hexp_c, ((hbij_V hr₅_le_r₀).1 (-x) hnx5).2]
            rw [Set.indicator_of_mem hxB, ← sunExpCoord_neg hN1 x]
            simp [hnxS, F, hΦnx]
          · by_cases hxB : x ∈ B_euc
            · have hnxB : -x ∈ B_euc := hneg_Beuc x hxB
              have hnx5 : -x ∈ Metric.ball (0 : E) r₅ := hBeuc_sub_r5 hnxB
              have hexp_c : sunExpCoord hN1 (-x) ∈ V_chart :=
                ⟨((hbij_V hr₅_le_r₀).1 (-x) hnx5).1,
                  by rw [((hbij_V hr₅_le_r₀).1 (-x) hnx5).2]; exact hnxB⟩
              have hΦnx : Φ_inv (sunExpCoord hN1 (-x)) = -x := by
                rw [hΦ_inv_eq_on_Vchart _ hexp_c, ((hbij_V hr₅_le_r₀).1 (-x) hnx5).2]
              rw [Set.indicator_of_mem hxB, ← sunExpCoord_neg hN1 x]
              simp [hnxS, F, hΦnx]
            · have hnot_pre : x ∉ Neg.neg ⁻¹' S := hnxS
              rw [Set.indicator_of_notMem hxB, Set.indicator_of_notMem hnot_pre]
        rw [h1, ← lintegral_indicator hS_meas]
        calc
          (∫⁻ z : E, (Neg.neg ⁻¹' S).indicator (fun z => ENNReal.ofReal (j_haar z)) z ∂volume)
              = ∫⁻ z : E, (Neg.neg ⁻¹' S).indicator (fun z => ENNReal.ofReal (j_haar z)) z
                  ∂(volume.map (Neg.neg : E → E)) := by rw [hneg_mp.map_eq]
          _ = ∫⁻ x : E, S.indicator (fun x => ENNReal.ofReal (j_haar (-x))) x ∂volume := by
                rw [lintegral_map
                  (f := (Neg.neg ⁻¹' S).indicator (fun z : E => ENNReal.ofReal (j_haar z)))
                  ((ENNReal.continuous_ofReal.comp hj_cont).measurable.indicator
                    (measurable_neg hS_meas))
                  measurable_neg]
                refine lintegral_congr fun x => ?_
                by_cases hxS : x ∈ S
                · have hpre : -x ∈ Neg.neg ⁻¹' S := by show -(-x) ∈ S; rwa [neg_neg]
                  rw [Set.indicator_of_mem hpre, Set.indicator_of_mem hxS]
                · have hpre : -x ∉ Neg.neg ⁻¹' S := by show -(-x) ∉ S; rwa [neg_neg]
                  rw [Set.indicator_of_notMem hpre, Set.indicator_of_notMem hxS]
      rw [hl, hr] at hinv_haar
      have hc0 : ENNReal.ofReal c_haar ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hc_haar_pos)
      exact (ENNReal.mul_right_inj hc0 ENNReal.ofReal_ne_top).mp hinv_haar
    have hj_pos_all : ∀ y : E, 0 < j_haar y := fun y =>
      div_pos hw0_pos (lt_of_lt_of_le (by positivity) (le_max_left _ _))
    exact eq_on_isOpen_of_setLIntegral_ofReal_eq hBeuc_open
      (hj_cont.comp continuous_neg) hj_cont
      (fun x _ => hj_pos_all (-x)) (fun x _ => hj_pos_all x) hset_eq
  -- Step 10: Bounds 1/2 ≤ j_haar x ≤ 3/2 and |j_haar x - 1| ≤ C_jac * ∑ a, x_a² on B_euc!
  let vol_By : ℝ := (volume B_y).toReal
  let C_jac : ℝ := (3 / (2 * w_chart 0)) * (M₂_K * vol_By / 2) + 1
  have hC_jac_pos : 0 < C_jac := by
    have hv_nn : 0 ≤ vol_By := ENNReal.toReal_nonneg
    dsimp [C_jac]; positivity
  have hM₂_B : ∀ q ∈ K_box, ‖D2_K q.1 q.2‖ ≤ M₂_K :=
    fun q hq => le_trans (hM₂_raw q hq) (le_max_right _ _)
  have hj_bounds : ∀ x ∈ B_euc,
      1 / 2 ≤ j_haar x ∧ j_haar x ≤ 3 / 2 ∧
      j_haar (-x) = j_haar x ∧
      |j_haar x - 1| ≤ C_jac * (∑ a : Fin D, (x a) ^ 2) := by
    intro x hx
    have hx_ball : x ∈ Metric.ball (0 : E) r_chart := hBeuc_sub_ball hx
    have hj_eq : j_haar x = w_chart 0 / w_chart x := hj_on_ball x hx_ball
    have hw_bds := hr_w x (Metric.ball_subset_ball (le_of_lt hr_chart_lt_rw) hx_ball)
    have hwx_pos : 0 < w_chart x := lt_of_lt_of_le (by positivity) hw_bds.1
    have hj_lo : (1 / 2 : ℝ) ≤ j_haar x := by
      rw [hj_eq, le_div_iff₀ hwx_pos]; linarith [hw_bds.2]
    have hj_hi : j_haar x ≤ 3 / 2 := by
      rw [hj_eq, div_le_iff₀ hwx_pos]; linarith [hw_bds.1]
    have hev_x : j_haar (-x) = j_haar x := hj_even x hx
    have hnx_ball : -x ∈ Metric.ball (0 : E) r_chart := by
      simpa [Metric.mem_ball, dist_zero_right] using hx_ball
    have hj_neg_eq : j_haar (-x) = w_chart 0 / w_chart (-x) := hj_on_ball (-x) hnx_ball
    have hwnx_eq : w_chart (-x) = w_chart x := by
      have h1 : w_chart 0 / w_chart (-x) = w_chart 0 / w_chart x := by
        rw [← hj_neg_eq, ← hj_eq, hev_x]
      have hwnx_pos : 0 < w_chart (-x) :=
        lt_of_lt_of_le (by positivity)
          (hr_w (-x) (Metric.ball_subset_ball (le_of_lt hr_chart_lt_rw) hnx_ball)).1
      have h2 : w_chart 0 * w_chart x = w_chart 0 * w_chart (-x) :=
        (div_eq_div_iff (ne_of_gt hwnx_pos) (ne_of_gt hwx_pos)).mp h1
      exact (mul_left_cancel₀ (ne_of_gt hw0_pos) h2).symm
    have hx_le_r5 : ‖x‖ ≤ r₅ :=
      le_of_lt (lt_trans (by simpa [Metric.mem_ball, dist_zero_right] using hx_ball) hr_chart_lt_r5)
    have hw_diff_bd : |w_chart x - w_chart 0| ≤ (M₂_K * vol_By / 2) * ‖x‖ ^ 2 :=
      kernel_integral_even_quadratic_bound hr₅_pos
        (lt_of_lt_of_le hr₅_lt_r₄ hr₄_le_r₃) hry_lt_r₃ hM₂_pos
        K_kern hK_cd2 hM₀_K hM₂_B hBy_fin hx_le_r5 hwnx_eq
    have hnorm_le_l2 : ‖x‖ ^ 2 ≤ ∑ a : Fin D, (x a) ^ 2 := by
      have _ : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp hD_pos
      rcases Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a : Fin D => ‖x a‖) with
        ⟨a_max, _, ha_max⟩
      have hpi : ‖x‖ = ‖x a_max‖ := by
        rw [Pi.norm_def]
        have h1 : (Finset.univ.sup fun b : Fin D => ‖x b‖₊) = ‖x a_max‖₊ := by
          apply le_antisymm
          · refine Finset.sup_le fun b _ => ?_
            exact_mod_cast (ha_max ▸ Finset.le_sup' (fun c : Fin D => ‖x c‖) (Finset.mem_univ b))
          · exact Finset.le_sup (f := fun b : Fin D => ‖x b‖₊) (Finset.mem_univ a_max)
        exact congrArg NNReal.toReal h1
      rw [hpi, Real.norm_eq_abs, sq_abs]
      exact Finset.single_le_sum (fun b _ => sq_nonneg (x b)) (Finset.mem_univ a_max)
    have hj_diff : |j_haar x - 1| ≤ C_jac * (∑ a : Fin D, (x a) ^ 2) := by
      rw [hj_eq]
      have halg : w_chart 0 / w_chart x - 1 = -(w_chart x - w_chart 0) / w_chart x := by
        field_simp [ne_of_gt hwx_pos]; ring
      rw [halg, abs_div, abs_neg, abs_of_pos hwx_pos]
      have hinv_wx : (w_chart x)⁻¹ ≤ 3 / (2 * w_chart 0) := by
        rw [inv_eq_one_div, div_le_div_iff₀ hwx_pos (by positivity)]
        linarith [hw_bds.1]
      calc
        |w_chart x - w_chart 0| / w_chart x
            = (w_chart x)⁻¹ * |w_chart x - w_chart 0| := by ring
        _ ≤ (3 / (2 * w_chart 0)) * ((M₂_K * vol_By / 2) * ‖x‖ ^ 2) :=
              mul_le_mul hinv_wx hw_diff_bd (abs_nonneg _) (by positivity)
        _ ≤ ((3 / (2 * w_chart 0)) * (M₂_K * vol_By / 2) + 1) * (∑ a : Fin D, (x a) ^ 2) := by
              have hcoeff_nn : 0 ≤ (3 / (2 * w_chart 0)) * (M₂_K * vol_By / 2) := by
                have hv_nn : 0 ≤ vol_By := ENNReal.toReal_nonneg
                positivity
              have hsum_nn : 0 ≤ ∑ a : Fin D, (x a) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
              calc
                (3 / (2 * w_chart 0)) * ((M₂_K * vol_By / 2) * ‖x‖ ^ 2)
                    = ((3 / (2 * w_chart 0)) * (M₂_K * vol_By / 2)) * ‖x‖ ^ 2 := by ring
                _ ≤ ((3 / (2 * w_chart 0)) * (M₂_K * vol_By / 2)) * (∑ a : Fin D, (x a) ^ 2) :=
                      mul_le_mul_of_nonneg_left hnorm_le_l2 hcoeff_nn
                _ ≤ ((3 / (2 * w_chart 0)) * (M₂_K * vol_By / 2) + 1) *
                      (∑ a : Fin D, (x a) ^ 2) :=
                      mul_le_mul_of_nonneg_right (by linarith) hsum_nn
    exact ⟨hj_lo, hj_hi, hev_x, hj_diff⟩
  refine ⟨r_chart, δ_chart, c_haar, C_jac, V_chart, Φ_inv, j_haar,
    hr_chart_pos, hr_chart_le1, hδ_chart_pos, hc_haar_pos, hC_jac_pos,
    hVchart_open, h1_Vchart, hΦ_inv_cont, hj_cont, hδ_chart_sub, ?_, ?_, hj_bounds, hHaar_formula⟩
  · intro x hx
    have hx5 : x ∈ Metric.ball (0 : E) r₅ := hBeuc_sub_r5 hx
    have hexp_c : sunExpCoord hN1 x ∈ V_chart :=
      ⟨((hbij_V hr₅_le_r₀).1 x hx5).1, by rw [((hbij_V hr₅_le_r₀).1 x hx5).2]; exact hx⟩
    refine ⟨hexp_c, ?_⟩
    rw [hΦ_inv_eq_on_Vchart _ hexp_c, ((hbij_V hr₅_le_r₀).1 x hx5).2]
  · intro U hU
    rw [hΦ_inv_eq_on_Vchart U hU]
    exact ⟨hU.2, ((hbij_V hr₅_le_r₀).2.1 U hU.1).2⟩

/-- **Frobenius Small-Ball `SU(N)` Haar Lower Bound**:
For every `N ≥ 2`, there exist `ρ₀ > 0` and `c_ball > 0` such that for every `0 < ρ ≤ ρ₀`,
`c_ball * ρ ^ (N² - 1) ≤ (sunHaar N).real {U : SUN N | hsNormSq ((U : M_N(ℂ)) - 1) ≤ ρ²}`. -/
theorem sunHaar_hsNormSq_ball_ge {N : ℕ} (hN : 2 ≤ N) :
    ∃ (ρ₀ c_ball : ℝ), 0 < ρ₀ ∧ 0 < c_ball ∧
      ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ ρ₀ →
        c_ball * ρ ^ (N ^ 2 - 1) ≤
          (sunHaar N).real
            {U : SUN N |
              TruthMines.Core.LinearAlgebra.hsNormSq (((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ ρ ^ 2} := by
  have hN1 : 1 ≤ N := le_trans (by decide) hN
  let D : ℕ := N ^ 2 - 1
  have hD_pos : 0 < D := by
    dsimp [D]
    have h4 : 4 ≤ N ^ 2 := by nlinarith
    omega
  rcases exists_sunHaar_localChart hN with
    ⟨r_chart, _, c_haar, _, V_chart, _, j_haar,
      hr_chart_pos, _, _, hc_haar_pos, _, _, _, _, _, _, hbij_fwd, _, hj_bounds, hHaar_formula⟩
  let ρ₀ : ℝ := r_chart / 2
  have hρ₀_pos : 0 < ρ₀ := half_pos hr_chart_pos
  let scale : ℝ := 1 / Real.sqrt ((D : ℝ) + 1)
  have hscale_pos : 0 < scale := by dsimp [scale]; positivity
  let c_ball : ℝ := (c_haar / 2) * (2 * scale) ^ D
  have hc_ball_pos : 0 < c_ball := by dsimp [c_ball]; positivity
  refine ⟨ρ₀, c_ball, hρ₀_pos, hc_ball_pos, ?_⟩
  intro ρ hρ_pos hρ_le
  let S_ball : Set (SUN N) :=
    {U : SUN N |
      TruthMines.Core.LinearAlgebra.hsNormSq (((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ ρ ^ 2}
  have hcont_hs : Continuous (fun U : SUN N =>
      TruthMines.Core.LinearAlgebra.hsNormSq (((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1)) := by
    unfold TruthMines.Core.LinearAlgebra.hsNormSq
    refine continuous_finsetSum Finset.univ fun i _ =>
      continuous_finsetSum Finset.univ fun j _ => ?_
    exact (((continuous_apply j).comp ((continuous_apply i).comp
      ((continuous_subtype_val : Continuous fun U : SUN N => (U : Matrix (Fin N) (Fin N) ℂ)).sub continuous_const))).norm).pow 2
  have hS_meas : MeasurableSet S_ball := (isClosed_Iic.preimage hcont_hs).measurableSet
  -- Apply hHaar_formula to S_ball.indicator 1
  have hlin := hHaar_formula (F := S_ball.indicator (fun _ => (1 : ℝ≥0∞)))
    (measurable_const.indicator hS_meas)
  rw [lintegral_indicator hS_meas, setLIntegral_one, Measure.restrict_apply hS_meas] at hlin
  -- Every x ∈ Metric.ball 0 (scale * ρ) satisfies ∑ a, x_a² ≤ D * (scale * ρ)² < ρ² < r_chart²!
  let B_cube : Set (Fin D → ℝ) := Metric.ball 0 (scale * ρ)
  have hcube_sub : B_cube ⊆ {x : Fin D → ℝ | (∑ a, (x a) ^ 2) < r_chart ^ 2} := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hsum_le : (∑ a : Fin D, (x a) ^ 2) ≤ (D : ℝ) * (scale * ρ) ^ 2 := by
      calc
        ∑ a : Fin D, (x a) ^ 2 ≤ ∑ _a : Fin D, (scale * ρ) ^ 2 := by
          refine Finset.sum_le_sum fun a _ => ?_
          have h1 : |x a| ≤ scale * ρ :=
            le_trans (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x a) (le_of_lt hx)
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = (D : ℝ) * (scale * ρ) ^ 2 := by simp
    have hsc_lt : (D : ℝ) * (scale * ρ) ^ 2 < ρ ^ 2 := by
      dsimp only [scale]
      rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (D : ℝ) + 1)]
      have h1 : (D : ℝ) * (1 / ((D : ℝ) + 1) * ρ ^ 2) = ((D : ℝ) / ((D : ℝ) + 1)) * ρ ^ 2 := by ring
      rw [h1]
      have hlt1 : (D : ℝ) / ((D : ℝ) + 1) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      nlinarith [sq_pos_of_pos hρ_pos]
    have hρ_lt_rc : ρ ^ 2 < r_chart ^ 2 := by
      have : ρ < r_chart := lt_of_le_of_lt hρ_le (half_lt_self hr_chart_pos)
      exact pow_lt_pow_left₀ this (le_of_lt hρ_pos) (by decide)
    exact lt_trans (lt_of_le_of_lt hsum_le hsc_lt) hρ_lt_rc
  have hcube_in_S : ∀ x ∈ B_cube, sunExpCoord hN1 x ∈ S_ball := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hsum_le : (∑ a : Fin D, (x a) ^ 2) ≤ ρ ^ 2 := by
      calc
        ∑ a : Fin D, (x a) ^ 2 ≤ ∑ _a : Fin D, (scale * ρ) ^ 2 := by
          refine Finset.sum_le_sum fun a _ => ?_
          have h1 : |x a| ≤ scale * ρ :=
            le_trans (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x a) (le_of_lt hx)
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = (D : ℝ) * (scale * ρ) ^ 2 := by simp
        _ ≤ ρ ^ 2 := by
          dsimp only [scale]
          rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (D : ℝ) + 1)]
          have hle1 : (D : ℝ) * (1 / ((D : ℝ) + 1)) ≤ 1 := by
            rw [mul_one_div, div_le_one (by positivity)]; linarith
          calc
            (D : ℝ) * (1 / ((D : ℝ) + 1) * ρ ^ 2)
                = ((D : ℝ) * (1 / ((D : ℝ) + 1))) * ρ ^ 2 := by ring
            _ ≤ 1 * ρ ^ 2 := mul_le_mul_of_nonneg_right hle1 (sq_nonneg ρ)
            _ = ρ ^ 2 := one_mul _
    exact le_trans (hsNormSq_sunExpCoord_sub_one_le hN1 x) hsum_le
  have henn_ge : ENNReal.ofReal (c_ball * ρ ^ D) ≤ sunHaar N S_ball := by
    calc
      ENNReal.ofReal (c_ball * ρ ^ D)
          = ENNReal.ofReal c_haar * (ENNReal.ofReal (1 / 2) * volume B_cube) := by
            rw [Real.volume_pi_ball 0 (mul_pos hscale_pos hρ_pos), Fintype.card_fin,
              ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (le_of_lt hc_haar_pos)]
            congr 1
            dsimp only [c_ball]
            have hp : (2 * (scale * ρ)) ^ D = (2 * scale) ^ D * ρ ^ D := by
              rw [← mul_assoc, mul_pow]
            rw [hp]; ring
      _ = ENNReal.ofReal c_haar * ∫⁻ _x in B_cube, ENNReal.ofReal (1 / 2) ∂volume := by
            rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal c_haar *
            ∫⁻ x in {x : Fin D → ℝ | (∑ a, (x a) ^ 2) < r_chart ^ 2},
              ENNReal.ofReal (j_haar x) *
                S_ball.indicator (fun _ => (1 : ℝ≥0∞)) (sunExpCoord hN1 x) ∂volume := by
            refine mul_le_mul_of_nonneg_left ?_ bot_le
            let B_chart : Set (Fin D → ℝ) := {x : Fin D → ℝ | (∑ a, (x a) ^ 2) < r_chart ^ 2}
            have hBchart_meas : MeasurableSet B_chart :=
              (isOpen_lt (continuous_finsetSum Finset.univ fun a _ => (continuous_apply a).pow 2)
                continuous_const).measurableSet
            change (∫⁻ _x in B_cube, ENNReal.ofReal (1 / 2) ∂volume) ≤
              ∫⁻ x in B_chart,
                ENNReal.ofReal (j_haar x) *
                  S_ball.indicator (fun _ => (1 : ℝ≥0∞)) (sunExpCoord hN1 x) ∂volume
            rw [← lintegral_indicator Metric.isOpen_ball.measurableSet,
              ← lintegral_indicator hBchart_meas]
            refine lintegral_mono fun x => ?_
            by_cases hx : x ∈ B_cube
            · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hcube_sub hx),
                Set.indicator_of_mem (hcube_in_S x hx), mul_one]
              exact ENNReal.ofReal_le_ofReal (hj_bounds x (hcube_sub hx)).1
            · rw [Set.indicator_of_notMem hx]; exact bot_le
      _ = sunHaar N (S_ball ∩ V_chart) := hlin.symm
      _ ≤ sunHaar N S_ball := measure_mono Set.inter_subset_left
  rw [Measure.real]
  have hcb_nn : 0 ≤ c_ball * ρ ^ D := mul_nonneg (le_of_lt hc_ball_pos) (pow_nonneg (le_of_lt hρ_pos) _)
  rw [← ENNReal.toReal_ofReal hcb_nn]
  exact ENNReal.toReal_mono (measure_ne_top (sunHaar N) S_ball) henn_ge

end SmoothChartAndHaar

end TruthMines.YangMills4DPlaquetteCorrelationLength
