module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TruthMines.Core.LinearAlgebra.Unitary
public import TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory.K1

/-!
# K-theory of `ℂ` and path-connectedness of `U(n, ℂ)`

This file proves the fundamental computations for the complex numbers `ℂ`:

* `unitary_complex_joined_one`: every unitary matrix `u ∈ unitary (Mat n ℂ)` is joined by a
  continuous path in `unitary (Mat n ℂ)` to `1` (via unitary diagonalization and
  `t ↦ W * diag(exp(i t arg λ_j)) * W⋆`).
* `vMonoidComplexEquiv : VMonoid ℂ ≃+ ℕ`: via `Matrix.rank` and `Matrix.trace` together with
  Mathlib's `Matrix.IsHermitian.spectral_theorem`.
* `k0UnitalComplexEquiv : K0Unital ℂ ≃+ ℤ` and `k0ComplexEquiv : K0 ℂ ≃+ ℤ`.
* `Subsingleton (K1Unital ℂ)`, `Subsingleton (K1 ℂ)`, and `k1ComplexEquiv : K1 ℂ ≃+ Unit`.
* `K1.equivK1Unital : K1 A ≃+ K1Unital A` for any unital C*-algebra `A` (using
  `unitizationSplitEquiv`, `K1Unital.prodEquiv`, and `Subsingleton (K1Unital ℂ)`).

Note: `TruthMines/Core/LinearAlgebra/Unitary.lean` proves Hilbert–Schmidt norm bounds, a
Hermitian matrix basis, and exponential curves on `Matrix ι ι ℂ`, whereas this module establishes
path-connectedness of `U(n, ℂ)` and the explicit K-group isomorphisms `K₀(ℂ) ≅ ℤ` and `K₁(ℂ) = 0`.

## References

* M. Rørdam, F. Larsen, N. J. Laustsen, *An Introduction to K-Theory for C*-Algebras*,
  Cambridge University Press, 2000, Ch. 3 (Section 3.3), Ch. 8 (Section 8.1).
* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., Cambridge University Press, 1998,
  Ch. V, VIII.
* N. E. Wegge-Olsen, *K-Theory and C*-Algebras*, Oxford University Press, 1993, Ch. 6–7.
-/

@[expose] public section

open scoped Matrix ComplexOrder CStarAlgebra

namespace TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory

section UnitaryConnected

private lemma unitary_complex_col_norm {n : ℕ} (u : unitary (Mat n ℂ)) (v : Fin n → ℂ) :
    ∑ i, ‖(u.1 *ᵥ v) i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  have h1 : star (u.1 *ᵥ v) ⬝ᵥ (u.1 *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      show u.1ᴴ * u.1 = 1 from (Unitary.mem_iff.mp u.2).1, Matrix.vecMul_one]
  have hsum : ∀ w : Fin n → ℂ, (star w ⬝ᵥ w).re = ∑ i, ‖w i‖ ^ 2 := by
    intro w
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : star (w i) * w i = ((‖w i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [this, Complex.ofReal_re]
  have := congrArg Complex.re h1
  rwa [hsum, hsum] at this

private lemma exists_unitary_diag_complex :
    ∀ {n : ℕ} (u : unitary (Mat n ℂ)),
      ∃ (W : unitary (Mat n ℂ)) (d : Fin n → ℂ),
        (∀ i, ‖d i‖ = 1) ∧ u.1 = W.1 * Matrix.diagonal d * star W.1
  | 0, _ => ⟨1, Fin.elim0, fun i => Fin.elim0 i, by ext i; exact Fin.elim0 i⟩
  | n + 1, u => by
    let E := EuclideanSpace ℂ (Fin (n + 1))
    let eE := EuclideanSpace.equiv (Fin (n + 1)) ℂ
    let T : Module.End ℂ E :=
      eE.symm.toLinearMap.comp ((Matrix.toLin' u.1).comp eE.toLinearMap)
    have hT_ne : Nontrivial E := by
      refine ⟨0, eE.symm (Pi.single 0 1), ?_⟩
      intro h
      have := congrFun (congrArg eE h) 0
      simp at this
    obtain ⟨μ, hμ_eig⟩ := Module.End.exists_eigenvalue T
    obtain ⟨v, hv_mem, hv_ne⟩ := hμ_eig.exists_hasEigenvector
    have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let e₀ : E := ((‖v‖⁻¹ : ℝ) : ℂ) • v
    have he₀_norm : ‖e₀‖ = 1 := by
      simp [e₀, norm_smul, abs_of_pos hv_norm_pos, inv_mul_cancel₀ hv_norm_pos.ne']
    have he₀_eig : u.1 *ᵥ (eE e₀) = μ • (eE e₀) := by
      have hv_eq : T v = μ • v := Module.End.mem_eigenspace_iff.mp hv_mem
      have hTv : u.1 *ᵥ (eE v) = μ • (eE v) := by
        have := congrArg eE hv_eq
        simpa [T, Matrix.toLin'_apply] using this
      change u.1 *ᵥ eE (((‖v‖⁻¹ : ℝ) : ℂ) • v) = μ • eE (((‖v‖⁻¹ : ℝ) : ℂ) • v)
      rw [map_smul, Matrix.mulVec_smul, hTv, smul_comm]
    have hμ_norm : ‖μ‖ = 1 := by
      have hnorm := unitary_complex_col_norm u (eE e₀)
      have hv_sq : ∑ i, ‖eE e₀ i‖ ^ 2 = 1 := by
        have : ‖e₀‖ ^ 2 = ∑ i, ‖eE e₀ i‖ ^ 2 := EuclideanSpace.norm_sq_eq e₀
        rw [← this, he₀_norm, one_pow]
      have hlhs : ∑ i, ‖(u.1 *ᵥ eE e₀) i‖ ^ 2 = ‖μ‖ ^ 2 * ∑ i, ‖eE e₀ i‖ ^ 2 := by
        rw [he₀_eig, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Pi.smul_apply, mul_pow]
      rw [hlhs, hv_sq, mul_one] at hnorm
      nlinarith [norm_nonneg μ]
    have hon : Orthonormal ℂ (({0} : Set (Fin (n + 1))).domRestrict (fun _ => e₀)) := by
      refine ⟨fun ⟨i, _⟩ => by simp [he₀_norm], ?_⟩
      rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      simp only [Set.mem_singleton_iff] at hi hj
      exact absurd (Subtype.ext (hi.trans hj.symm)) hij
    have hcard : Module.finrank ℂ E = Fintype.card (Fin (n + 1)) := by
      simp [E, finrank_euclideanSpace]
    obtain ⟨b, hb0⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard hon
    have hb_zero : b 0 = e₀ := hb0 0 rfl
    let stdB := EuclideanSpace.basisFun (Fin (n + 1)) ℂ
    let U₁ : unitary (Mat (n + 1) ℂ) :=
      ⟨stdB.toBasis.toMatrix b.toBasis, stdB.toMatrix_orthonormalBasis_mem_unitary b⟩
    let M : unitary (Mat (n + 1) ℂ) := star U₁ * u * U₁
    have hU₁_col0 : ∀ i : Fin (n + 1), U₁.1 i 0 = eE e₀ i := by
      intro i
      change (stdB.toBasis.toMatrix b.toBasis) i 0 = eE e₀ i
      rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis, hb_zero]
      simp [stdB, EuclideanSpace.basisFun_repr, eE]
    have hM_col0 : ∀ i : Fin (n + 1), M.1 i 0 = if i = 0 then μ else 0 := by
      intro i
      have hmul_col : ∀ k : Fin (n + 1), (u.1 * U₁.1) k 0 = μ * U₁.1 k 0 := by
        intro k
        have := congrFun he₀_eig k
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hU₁_col0] using this
      change ((star U₁.1 * u.1 * U₁.1) i 0) = if i = 0 then μ else 0
      rw [mul_assoc, Matrix.star_eq_conjTranspose]
      rw [Matrix.mul_apply]
      have hrewrite : ∑ k, U₁.1ᴴ i k * (u.1 * U₁.1) k 0 = μ * (U₁.1ᴴ * U₁.1) i 0 := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hmul_col k]; ring
      rw [hrewrite, show U₁.1ᴴ * U₁.1 = 1 from (Unitary.mem_iff.mp U₁.2).1, Matrix.one_apply]
      split_ifs <;> ring
    have hM_row0 : ∀ j : Fin (n + 1), M.1 0 j = if j = 0 then μ else 0 := by
      have hrow : ∑ j : Fin (n + 1), ‖M.1 0 j‖ ^ 2 = 1 :=
        TruthMines.Core.unitary_row_normSq_sum M.2 0
      have hsplit : ∑ j : Fin (n + 1), ‖M.1 0 j‖ ^ 2 =
          ‖M.1 0 0‖ ^ 2 + ∑ j ∈ Finset.univ.erase 0, ‖M.1 0 j‖ ^ 2 :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ 0)).symm
      rw [hsplit, hM_col0 0, ite_eq_left rfl, hμ_norm, one_pow] at hrow
      have hrest : ∑ j ∈ Finset.univ.erase 0, ‖M.1 0 j‖ ^ 2 = 0 := by linarith
      intro j
      by_cases hj : j = 0
      · subst hj; simpa using hM_col0 0
      · simp only [hj, ↓reduceIte]
        have hle := Finset.single_le_sum (f := fun k => ‖M.1 0 k‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
        have hsq : ‖M.1 0 j‖ ^ 2 = 0 := le_antisymm (hle.trans_eq hrest) (sq_nonneg _)
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg (M.1 0 j)])
    let M' : Mat n ℂ := fun i j => M.1 i.succ j.succ
    have hM'_unit : M' ∈ unitary (Mat n ℂ) := by
      rw [Unitary.mem_iff]
      constructor
      · ext i j
        have h := congrFun (congrFun (Unitary.mem_iff.mp M.2).1 i.succ) j.succ
        rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_succ] at h
        have h0 : M.1ᴴ i.succ 0 * M.1 0 j.succ = 0 := by
          simp [Matrix.conjTranspose_apply, hM_row0]
        rw [h0, zero_add] at h
        rw [Matrix.mul_apply, Matrix.star_eq_conjTranspose]
        rw [Matrix.one_apply] at h ⊢
        simp only [Fin.succ_inj, Matrix.conjTranspose_apply] at h ⊢
        exact h
      · ext i j
        have h := congrFun (congrFun (Unitary.mem_iff.mp M.2).2 i.succ) j.succ
        rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_succ] at h
        have h0 : M.1 i.succ 0 * M.1ᴴ 0 j.succ = 0 := by
          simp [Matrix.conjTranspose_apply, hM_col0]
        rw [h0, zero_add] at h
        rw [Matrix.mul_apply, Matrix.star_eq_conjTranspose]
        rw [Matrix.one_apply] at h ⊢
        simp only [Fin.succ_inj, Matrix.conjTranspose_apply] at h ⊢
        exact h
    obtain ⟨W', d', hd', hM'_eq⟩ := exists_unitary_diag_complex ⟨M', hM'_unit⟩
    let W₀ : unitary (Mat (n + 1) ℂ) :=
      unitaryCast (Nat.add_comm 1 n) (unitaryDiagSum (1 : unitary (Mat 1 ℂ)) W')
    let W : unitary (Mat (n + 1) ℂ) := U₁ * W₀
    let d : Fin (n + 1) → ℂ := Fin.cons μ d'
    have hd_norm : ∀ i, ‖d i‖ = 1 := Fin.cases hμ_norm hd'
    have hM_eq : M.1 = W₀.1 * Matrix.diagonal d * star W₀.1 := by
      let fc := finCongr (Nat.add_comm 1 n)
      have hfc0 : fc.symm (0 : Fin (n + 1)) = Fin.castAdd n (0 : Fin 1) := Fin.ext rfl
      have hfcS : ∀ k : Fin n, fc.symm k.succ = Fin.natAdd 1 k := fun k =>
        Fin.ext (by change k.val + 1 = 1 + k.val; omega)
      let blk : Mat 1 ℂ := fun _ _ => μ
      have hM_diag : M.1 =
          Matrix.reindex fc fc (diagSum blk M') := by
        ext i j
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases ?_ (fun j' => ?_) j
          · rw [Matrix.reindex_apply, Matrix.submatrix_apply, hfc0, diagSum_apply_castAdd]
            simpa [blk] using hM_row0 0
          · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hfc0, hfcS j',
              diagSum_apply_castAdd_natAdd]
            simpa [Fin.succ_ne_zero] using hM_row0 j'.succ
        · refine Fin.cases ?_ (fun j' => ?_) j
          · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hfcS i', hfc0,
              diagSum_apply_natAdd_castAdd]
            simpa [Fin.succ_ne_zero] using hM_col0 i'.succ
          · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hfcS i', hfcS j',
              diagSum_apply_natAdd]
            rfl
      have hdiag_eq : Matrix.diagonal d =
          Matrix.reindex fc fc (diagSum blk (Matrix.diagonal d')) := by
        ext r s
        refine Fin.cases ?_ (fun r' => ?_) r
        · refine Fin.cases ?_ (fun s' => ?_) s
          · rw [Matrix.reindex_apply, Matrix.submatrix_apply, hfc0, diagSum_apply_castAdd]
            simp [d, blk]
          · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hfc0, hfcS s',
              diagSum_apply_castAdd_natAdd]
            exact Matrix.diagonal_apply_ne d (Fin.succ_ne_zero s').symm
        · refine Fin.cases ?_ (fun s' => ?_) s
          · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hfcS r', hfc0,
              diagSum_apply_natAdd_castAdd]
            exact Matrix.diagonal_apply_ne d (Fin.succ_ne_zero r')
          · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hfcS r', hfcS s',
              diagSum_apply_natAdd]
            simp [d, Matrix.diagonal_apply, Fin.succ_inj]
      rw [hM_diag, hdiag_eq]
      change _ = Matrix.reindex fc fc (diagSum (1 : Mat 1 ℂ) W'.1) *
        Matrix.reindex fc fc (diagSum blk (Matrix.diagonal d')) *
        star (Matrix.reindex fc fc (diagSum (1 : Mat 1 ℂ) W'.1))
      simp only [Matrix.reindex_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
      congr 1
      rw [← Matrix.star_eq_conjTranspose, diagSum_star, ← diagSum_mul, ← diagSum_mul]
      simp only [one_mul, star_one, mul_one]
      rw [← hM'_eq]
    refine ⟨W, d, hd_norm, ?_⟩
    have hU₁_inv : U₁.1 * star U₁.1 = 1 := (Unitary.mem_iff.mp U₁.2).2
    calc u.1 = U₁.1 * (star U₁.1 * u.1 * U₁.1) * star U₁.1 := by
          simp only [mul_assoc, hU₁_inv, mul_one]
          rw [← mul_assoc U₁.1, hU₁_inv, one_mul]
      _ = U₁.1 * M.1 * star U₁.1 := rfl
      _ = U₁.1 * (W₀.1 * Matrix.diagonal d * star W₀.1) * star U₁.1 := by rw [hM_eq]
      _ = (U₁.1 * W₀.1) * Matrix.diagonal d * star (U₁.1 * W₀.1) := by
          simp only [star_mul, mul_assoc]
      _ = W.1 * Matrix.diagonal d * star W.1 := rfl

/-- The unitary group `U(n, ℂ)` is path-connected: every unitary matrix is joined to `1`
(Rørdam Section 8.1). -/
theorem unitary_complex_joined_one {n : ℕ} (u : unitary (Mat n ℂ)) : Joined u 1 := by
  obtain ⟨W, d, hd, hu⟩ := exists_unitary_diag_complex u
  let diagPath : unitInterval → unitary (Mat n ℂ) := fun t =>
    ⟨Matrix.diagonal (fun i => Complex.exp (Complex.I * (((1 - (t : ℝ)) * Complex.arg (d i) : ℝ) : ℂ))),
      by
        rw [Unitary.mem_iff]
        have hnorm : ∀ i,
            ‖Complex.exp (Complex.I * (((1 - (t : ℝ)) * Complex.arg (d i) : ℝ) : ℂ))‖ = 1 :=
          fun i => by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
        constructor
        · rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
            Matrix.diagonal_mul_diagonal]
          ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
          split_ifs with h
          · rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm i]
            norm_num
          · rfl
        · rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
            Matrix.diagonal_mul_diagonal]
          ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
          split_ifs with h
          · rw [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm i]
            norm_num
          · rfl⟩
  refine ⟨{
    toFun := fun t => W * diagPath t * star W
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      have hcd : Continuous (fun t : unitInterval => (diagPath t).1) :=
        continuous_pi fun i => continuous_pi fun j => by
          by_cases h : i = j
          · subst h
            simp only [diagPath, Matrix.diagonal_apply_eq]
            exact Complex.continuous_exp.comp
              (continuous_const.mul (Complex.continuous_ofReal.comp
                ((continuous_const.sub continuous_subtype_val).mul continuous_const)))
          · simp only [diagPath, Matrix.diagonal_apply_ne _ h]
            exact continuous_const
      exact (continuous_const.mul hcd).mul continuous_const
    source' := by
      apply Subtype.ext
      change W.1 * (diagPath 0).1 * star W.1 = u.1
      rw [hu]; congr 2; ext i j
      simp only [diagPath, Matrix.diagonal_apply]
      split_ifs with h
      · subst h
        have harg := Complex.norm_mul_exp_arg_mul_I (d i)
        rw [hd i, Complex.ofReal_one, one_mul] at harg
        simpa [mul_comm, sub_zero] using harg
      · rfl
    target' := by
      apply Subtype.ext
      change W.1 * (diagPath 1).1 * star W.1 = 1
      have h0 : (diagPath 1).1 = 1 := by
        ext i j; simp [diagPath, Matrix.diagonal_apply, Matrix.one_apply, sub_self]
      rw [h0, mul_one]; exact (Unitary.mem_iff.mp W.2).2 }⟩

end UnitaryConnected

section ComplexKGroups

lemma proj_complex_eigenvalues_zero_or_one {n : ℕ} {p : Mat n ℂ}
    (hp : IsStarProjection p) :
    let hH : p.IsHermitian := hp.isSelfAdjoint.star_eq
    ∀ i : Fin n, hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 1 := by
  intro hH i
  let U := hH.eigenvectorUnitary
  have hspec : p = U.1 * Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) * star U.1 :=
    hH.spectral_theorem
  have hsq : Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ) ^ 2) =
      Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) := by
    have h1 : p * p = U.1 * Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ) ^ 2) * star U.1 := by
      have hU : star U.1 * U.1 = 1 := (Unitary.mem_iff.mp U.2).1
      calc p * p
          = (U.1 * Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) * star U.1) *
            (U.1 * Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) * star U.1) := by
                exact congrArg₂ (· * ·) hspec hspec
        _ = U.1 * (Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) * (star U.1 * U.1) *
              Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ))) * star U.1 := by
                simp only [mul_assoc]
        _ = U.1 * Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ) ^ 2) * star U.1 := by
                rw [hU, mul_one, Matrix.diagonal_mul_diagonal]
                congr 2; ext j k; simp [sq]
    have h1' : U.1 * Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) * star U.1 =
        U.1 * Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ) ^ 2) * star U.1 := by
      calc U.1 * Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) * star U.1
          = p := hspec.symm
        _ = p * p := hp.isIdempotentElem.eq.symm
        _ = U.1 * Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ) ^ 2) * star U.1 := h1
    have h1 := h1'
    have hU1 : star U.1 * U.1 = 1 := (Unitary.mem_iff.mp U.2).1
    have h2 := congrArg (fun M => star U.1 * M * U.1) h1
    have hsimp : ∀ D : Mat n ℂ, star U.1 * (U.1 * D * star U.1) * U.1 = D := fun D => by
      calc star U.1 * (U.1 * D * star U.1) * U.1
          = (star U.1 * U.1) * D * (star U.1 * U.1) := by simp only [mul_assoc]
        _ = D := by rw [hU1, one_mul, mul_one]
    have h3 : star U.1 * (U.1 * Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ) ^ 2) * star U.1) * U.1 =
        star U.1 * (U.1 * Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) * star U.1) * U.1 := h2.symm
    rwa [hsimp, hsimp] at h3
  have hi := congrArg Complex.re (congrFun (congrFun hsq i) i)
  simp only [Matrix.diagonal_apply_eq, ← Complex.ofReal_pow, Complex.ofReal_re] at hi
  have hmul : hH.eigenvalues i * (hH.eigenvalues i - 1) = 0 := by
    rw [mul_sub, mul_one, ← sq, hi, sub_self]
  exact (mul_eq_zero.mp hmul).imp id sub_eq_zero.mp

lemma proj_complex_trace_eq_rank {n : ℕ} {p : Mat n ℂ} (hp : IsStarProjection p) :
    p.trace = (p.rank : ℂ) := by
  have hH : p.IsHermitian := hp.isSelfAdjoint.star_eq
  rw [hH.trace_eq_sum_eigenvalues, hH.rank_eq_card_non_zero_eigs]
  have heig := proj_complex_eigenvalues_zero_or_one hp
  have hsum : ∑ i : Fin n, (hH.eigenvalues i : ℂ) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => hH.eigenvalues i ≠ 0), (1 : ℂ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => hH.eigenvalues i ≠ 0)]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ hH.eigenvalues i ≠ 0),
        (hH.eigenvalues i : ℂ) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
        simp [hi]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases heig i with h | h
    · exact absurd h hi
    · simp [h]
  calc ∑ i : Fin n, (hH.eigenvalues i : ℂ)
      = ∑ i ∈ Finset.univ.filter (fun i : Fin n => hH.eigenvalues i ≠ 0), (1 : ℂ) := hsum
    _ = ((Fintype.card {i // hH.eigenvalues i ≠ 0} : ℕ) : ℂ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, Fintype.card_subtype]


lemma rank_diagSum_complex {m n : ℕ} {p : Mat m ℂ} {q : Mat n ℂ}
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    (diagSum p q).rank = p.rank + q.rank := by
  have htr : (diagSum p q).trace = p.trace + q.trace := by
    simp only [Matrix.trace, Matrix.diag]
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_
    · change diagSum p q (Fin.castAdd n i) (Fin.castAdd n i) = p i i
      exact diagSum_apply_castAdd p q i i
    · change diagSum p q (Fin.natAdd m i) (Fin.natAdd m i) = q i i
      exact diagSum_apply_natAdd p q i i
  rw [proj_complex_trace_eq_rank (isStarProjection_diagSum hp hq),
    proj_complex_trace_eq_rank hp, proj_complex_trace_eq_rank hq] at htr
  exact_mod_cast htr

/-- Permutation unitary matrix `P` with `P i j = 1` if `e j = i` else `0`,
backed by Mathlib's `Matrix.permMatrixHom`. -/
def permUnitary {k : ℕ} (e : Fin k ≃ Fin k) : unitary (Mat k ℂ) :=
  ⟨Matrix.permMatrixHom e, by
    rw [Unitary.mem_iff]
    have hstar : star (Matrix.permMatrixHom (n := Fin k) (R := ℂ) e) =
        Matrix.permMatrixHom e⁻¹ := by
      simp [Matrix.star_eq_conjTranspose, Matrix.permMatrixHom_apply]
    rw [hstar, ← map_mul, ← map_mul, inv_mul_cancel, mul_inv_cancel, map_one]
    exact ⟨rfl, rfl⟩⟩

lemma permUnitary_apply {k : ℕ} (e : Fin k ≃ Fin k) (i j : Fin k) :
    (permUnitary e).1 i j = if e j = i then 1 else 0 := by
  change (e⁻¹ : Equiv.Perm (Fin k)).toPEquiv.toMatrix i j = _
  rw [PEquiv.toMatrix_toPEquiv_apply, Pi.single_apply]
  have h : j = e.symm i ↔ e j = i :=
    ⟨fun h => by simp [h], fun h => by rw [← h, e.symm_apply_apply]⟩
  change (if j = e.symm i then (1 : ℂ) else 0) = _
  simp only [h]

/-- The rank-`r` diagonal projection `diag(1, …, 1, 0, …, 0)` in `Mat N ℂ`. -/
def stdProjℂ (N r : ℕ) : Mat N ℂ :=
  Matrix.diagonal fun i : Fin N => if i.val < r then (1 : ℂ) else 0

lemma isStarProjection_stdProjℂ (N r : ℕ) : IsStarProjection (stdProjℂ N r) := by
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem, stdProjℂ, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; by_cases h : i.val < r <;> simp [h]
  · rw [IsSelfAdjoint, stdProjℂ, Matrix.star_eq_conjTranspose]
    ext i j
    by_cases hij : i = j
    · subst hij; by_cases h : i.val < r <;> simp [Matrix.conjTranspose_apply, h]
    · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]

/-- Every self-adjoint projection in `Mat N ℂ` is unitarily equivalent to `stdProjℂ N r`
for some `r ≤ N` (via the spectral theorem and a permutation unitary). -/
lemma exists_unitary_conj_eq_stdProjℂ {N : ℕ} {q : Mat N ℂ} (hq : IsStarProjection q) :
    ∃ (r : ℕ) (u : unitary (Mat N ℂ)), r ≤ N ∧ u.1 * q * star u.1 = stdProjℂ N r := by
  have hH : q.IsHermitian := hq.isSelfAdjoint.star_eq
  let U := hH.eigenvectorUnitary
  have heig := proj_complex_eigenvalues_zero_or_one hq
  let S : Finset (Fin N) := Finset.univ.filter fun i => hH.eigenvalues i = 1
  let r := S.card
  let T : Finset (Fin N) := Finset.univ.filter fun i => i.val < r
  have hr : r ≤ N := by
    calc r = S.card := rfl
      _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ S
      _ = N := Fintype.card_fin N
  have hTcard : T.card = r := by
    have hbij : {i : Fin N // i ∈ T} ≃ Fin r :=
      { toFun := fun ⟨i, hi⟩ => ⟨i.val, (Finset.mem_filter.mp hi).2⟩
        invFun := fun k => ⟨⟨k.val, lt_of_lt_of_le k.isLt hr⟩, by
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; exact k.isLt⟩
        left_inv := fun ⟨i, _⟩ => Subtype.ext (Fin.ext rfl)
        right_inv := fun k => Fin.ext rfl }
    rw [← Fintype.card_coe T, Fintype.card_congr hbij, Fintype.card_fin]
  have hS_eq : S.card = T.card := by rw [hTcard]
  let fST : {i // i ∈ S} ≃ {i // i ∈ T} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hS_eq])
  let fc : {i : Fin N // i ∉ S} ≃ {i : Fin N // i ∉ T} :=
    Fintype.equivOfCardEq (by
      have hc : ∀ W : Finset (Fin N), Fintype.card {i : Fin N // i ∉ W} = N - W.card := fun W => by
        have hbij : {i : Fin N // i ∉ W} ≃ {i : Fin N // i ∈ Wᶜ} :=
          { toFun := fun ⟨i, hi⟩ => ⟨i, Finset.mem_compl.mpr hi⟩
            invFun := fun ⟨i, hi⟩ => ⟨i, Finset.mem_compl.mp hi⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [Fintype.card_congr hbij, Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
      rw [hc S, hc T, hS_eq])
  let e : Equiv.Perm (Fin N) :=
    (Equiv.sumCompl (· ∈ S)).symm.trans ((Equiv.sumCongr fST fc).trans (Equiv.sumCompl (· ∈ T)))
  let P : unitary (Mat N ℂ) := permUnitary e
  refine ⟨r, P * star U, hr, ?_⟩
  have hD : Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) =
      Matrix.diagonal (fun j => if j ∈ S then (1 : ℂ) else 0) := by
    congr 1; ext j
    rcases heig j with h0 | h1
    · simp [S, h0]
    · simp [S, h1]
  have hconjU : star U.1 * q * U.1 = Matrix.diagonal (fun j => if j ∈ S then (1 : ℂ) else 0) := by
    have hU : star U.1 * U.1 = 1 := (Unitary.mem_iff.mp U.2).1
    calc star U.1 * q * U.1
        = star U.1 * (U.1 * Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) * star U.1) * U.1 := by
          congr 1; congr 1
          simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hH.spectral_theorem
      _ = (star U.1 * U.1) * Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) *
          (star U.1 * U.1) := by simp only [mul_assoc]
      _ = Matrix.diagonal (fun j => if j ∈ S then (1 : ℂ) else 0) := by
          rw [hU, one_mul, mul_one, hD]
  have hstep : (P * star U).1 * q * star (P * star U).1 =
      P.1 * Matrix.diagonal (fun j => if j ∈ S then (1 : ℂ) else 0) * star P.1 := by
    change (P.1 * star U.1) * q * star (P.1 * star U.1) = _
    rw [star_mul, star_star, ← hconjU]
    simp only [mul_assoc]
  rw [hstep]
  ext i j
  rw [Matrix.mul_apply, Matrix.star_eq_conjTranspose]
  rw [Finset.sum_eq_single (e.symm j)]
  · rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (e.symm i)]
    · by_cases hij : i = j
      · subst hij
        have hmem_iff : e.symm i ∈ S ↔ i.val < r := by
          have hi_iff : i ∈ T ↔ e.symm i ∈ S := by
            constructor
            · intro hi
              have h := congrArg e.symm
                (show e (fST.symm ⟨i, hi⟩).1 = i by simp [e, (fST.symm ⟨i, hi⟩).2])
              rw [Equiv.symm_apply_apply] at h; rw [← h]; exact (fST.symm ⟨i, hi⟩).2
            · intro hi
              have h : e (e.symm i) ∈ T := by
                simp only [e, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hi,
                  Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
                exact (fST ⟨e.symm i, hi⟩).2
              rwa [Equiv.apply_symm_apply] at h
          simpa [T] using hi_iff.symm
        simp [P, permUnitary_apply, stdProjℂ, Matrix.conjTranspose_apply, hmem_iff]
      · have hne : e.symm i ≠ e.symm j := fun h => hij (e.symm.injective h)
        simp [P, permUnitary_apply, stdProjℂ, Matrix.conjTranspose_apply, hij, hne]
    · intro k _ hk
      have hne : e k ≠ i := fun h => hk (by rw [← h, Equiv.symm_apply_apply])
      simp [P, permUnitary_apply, hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro k _ hk
    have hne : e k ≠ j := fun h => hk (by rw [← h, Equiv.symm_apply_apply])
    simp [P, permUnitary_apply, Matrix.conjTranspose_apply, hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- The Murray–von Neumann monoid of `ℂ` is isomorphic to `ℕ` via matrix rank
(Rørdam Section 3.3). -/
noncomputable def vMonoidComplexEquiv : VMonoid ℂ ≃+ ℕ :=
  let toF : VMonoid ℂ →+ ℕ :=
    { toFun := Quotient.lift (fun p => p.2.1.rank)
        fun p q ⟨v, hv1, hv2⟩ => by
          have h1 : p.2.1.rank = v.rank := by
            rw [← hv1, Matrix.rank_conjTranspose_mul_self]
          have h2 : q.2.1.rank = vᴴ.rank := by
            have : v * vᴴ = (vᴴ)ᴴ * vᴴ := by simp
            rw [← hv2, this, Matrix.rank_conjTranspose_mul_self]
          rw [h1, h2, Matrix.rank_conjTranspose]
      map_zero' := by change (0 : Mat 0 ℂ).rank = 0; simp
      map_add' := Quotient.ind fun p => Quotient.ind fun q =>
        rank_diagSum_complex p.2.2 q.2.2 }
  let invF : ℕ →+ VMonoid ℂ :=
    { toFun := fun k => VMonoid.mk (1 : Mat k ℂ) (IsStarProjection.one _)
      map_zero' := by
        have h10 : (1 : Mat 0 ℂ) = 0 := by ext i; exact Fin.elim0 i
        simpa [h10] using VMonoid.mk_zero_eq_zero (A := ℂ) 0
      map_add' := fun m n => by
        change VMonoid.mk (1 : Mat (m + n) ℂ) _ =
          VMonoid.mk (diagSum (1 : Mat m ℂ) (1 : Mat n ℂ)) _
        simp only [diagSum_one] }
  have hrank_one : ∀ k : ℕ, (1 : Mat k ℂ).rank = k := fun k => by
    have htr := proj_complex_trace_eq_rank (IsStarProjection.one (Mat k ℂ))
    exact Nat.cast_injective (R := ℂ) (htr.symm.trans (by simp [Matrix.trace]))
  AddMonoidHom.toAddEquiv toF invF
    (by
      ext x
      refine Quotient.inductionOn x fun ⟨n, p, hp⟩ => ?_
      change VMonoid.mk (1 : Mat p.rank ℂ) (IsStarProjection.one _) = VMonoid.mk p hp
      obtain ⟨r, u, hr, hu⟩ := exists_unitary_conj_eq_stdProjℂ hp
      let e : Fin n ≃ Fin (r + (n - r)) := finCongr (Nat.add_sub_cancel' hr).symm
      have he_eq : (stdProjℂ n r).reindex e e =
          diagSum (1 : Mat r ℂ) (0 : Mat (n - r) ℂ) := by
        ext i j
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, stdProjℂ, Matrix.diagonal_apply]
        by_cases hi : i.val < r <;> by_cases hj : j.val < r
        · have hi' : i = Fin.castAdd (n - r) ⟨i.val, hi⟩ := Fin.ext rfl
          have hj' : j = Fin.castAdd (n - r) ⟨j.val, hj⟩ := Fin.ext rfl
          conv_rhs => rw [hi', hj', diagSum_apply_castAdd]
          simp [e, hi, Matrix.one_apply, Fin.ext_iff]
        · have hi' : i = Fin.castAdd (n - r) ⟨i.val, hi⟩ := Fin.ext rfl
          have hj' : j = Fin.natAdd r ⟨j.val - r, by omega⟩ := Fin.ext (by simp; omega)
          conv_rhs => rw [hi', hj', diagSum_apply_castAdd_natAdd]
          have hne : (e.symm i : Fin n) ≠ e.symm j := fun h => by
            have := congrArg Fin.val h; dsimp [e] at this; omega
          simp [hne]
        · have hi' : i = Fin.natAdd r ⟨i.val - r, by omega⟩ := Fin.ext (by simp; omega)
          have hj' : j = Fin.castAdd (n - r) ⟨j.val, hj⟩ := Fin.ext rfl
          conv_rhs => rw [hi', hj', diagSum_apply_natAdd_castAdd]
          have hne : (e.symm i : Fin n) ≠ e.symm j := fun h => by
            have := congrArg Fin.val h; dsimp [e] at this; omega
          simp [hne]
        · have hi' : i = Fin.natAdd r ⟨i.val - r, by omega⟩ := Fin.ext (by simp; omega)
          have hj' : j = Fin.natAdd r ⟨j.val - r, by omega⟩ := Fin.ext (by simp; omega)
          conv_rhs => rw [hi', hj', diagSum_apply_natAdd]
          simp [e, hi]
      have h1 : VMonoid.mk (diagSum (1 : Mat r ℂ) (0 : Mat (n - r) ℂ))
          (isStarProjection_diagSum (IsStarProjection.one _) (IsStarProjection.zero _)) =
          VMonoid.mk (1 : Mat r ℂ) (IsStarProjection.one _) :=
        VMonoid.mk_diagSum_zero_right (n - r) (IsStarProjection.one _)
      have h2 : VMonoid.mk (stdProjℂ n r) (isStarProjection_stdProjℂ n r) =
          VMonoid.mk (diagSum (1 : Mat r ℂ) (0 : Mat (n - r) ℂ))
            (isStarProjection_diagSum (IsStarProjection.one _) (IsStarProjection.zero _)) := by
        have h2a : VMonoid.mk (stdProjℂ n r) (isStarProjection_stdProjℂ n r) =
            VMonoid.mk ((stdProjℂ n r).reindex e e)
              (isStarProjection_reindex e (isStarProjection_stdProjℂ n r)) :=
          Quotient.sound (projZeroEq_reindex e (isStarProjection_stdProjℂ n r))
        have h2b : VMonoid.mk ((stdProjℂ n r).reindex e e)
              (isStarProjection_reindex e (isStarProjection_stdProjℂ n r)) =
            VMonoid.mk (diagSum (1 : Mat r ℂ) (0 : Mat (n - r) ℂ))
              (isStarProjection_diagSum (IsStarProjection.one _) (IsStarProjection.zero _)) :=
          congrArg (Quotient.mk (projZeroSetoid ℂ))
            (Sigma.ext rfl (heq_of_eq (Subtype.ext he_eq)))
        exact h2a.trans h2b
      have h3 : VMonoid.mk p hp = VMonoid.mk (stdProjℂ n r) (isStarProjection_stdProjℂ n r) :=
        Quotient.sound (ProjZeroEq.of_mvNEq hp (isStarProjection_stdProjℂ n r)
          (UnitaryEq.mvNEq hp ⟨u, hu⟩))
      have hp_eq : VMonoid.mk p hp = VMonoid.mk (1 : Mat r ℂ) (IsStarProjection.one _) :=
        h3.trans (h2.trans h1)
      have hr_eq : p.rank = r := by
        have := congrArg toF hp_eq
        change p.rank = (1 : Mat r ℂ).rank at this
        exact this.trans (hrank_one r)
      rw [hr_eq]
      exact hp_eq.symm)
    (by
      apply AddMonoidHom.ext; intro k
      exact hrank_one k)

/-- **`K₀(ℂ) ≅ ℤ`** for the unital definition (Rørdam Section 3.3). -/
noncomputable def k0UnitalComplexEquiv : K0Unital ℂ ≃+ ℤ :=
  let toF : K0Unital ℂ →+ ℤ :=
    K0Unital.lift ((Nat.castAddMonoidHom ℤ).comp vMonoidComplexEquiv.toAddMonoidHom)
  let invF : ℤ →+ K0Unital ℂ :=
    zmultiplesHom (K0Unital ℂ) (K0Unital.of (vMonoidComplexEquiv.symm 1))
  AddMonoidHom.toAddEquiv toF invF
    (by
      apply K0Unital.lift.symm.injective
      ext x
      change invF (toF (K0Unital.of x)) = K0Unital.of x
      rw [K0Unital.lift_of]
      change (vMonoidComplexEquiv x : ℤ) • K0Unital.of (vMonoidComplexEquiv.symm 1) = K0Unital.of x
      rw [natCast_zsmul, ← map_nsmul]
      have hns : vMonoidComplexEquiv x • vMonoidComplexEquiv.symm 1 = x := by
        apply vMonoidComplexEquiv.injective
        simp [map_nsmul, vMonoidComplexEquiv.apply_symm_apply]
      rw [hns])
    (by
      apply AddMonoidHom.ext_int
      change toF (invF 1) = 1
      change toF ((1 : ℤ) • K0Unital.of (vMonoidComplexEquiv.symm 1)) = 1
      rw [one_zsmul, K0Unital.lift_of]
      simp)

/-- **`K₀(ℂ) ≅ ℤ`** for the general definition. -/
noncomputable def k0ComplexEquiv : K0 ℂ ≃+ ℤ :=
  (K0.equivK0Unital ℂ).trans k0UnitalComplexEquiv

/-- **`K₁(ℂ) = 0`** for the unital definition (Rørdam Section 8.1). -/
instance : Subsingleton (K1Unital ℂ) where
  allEq x y := by
    refine Quotient.inductionOn₂ x y fun ⟨m, u⟩ ⟨n, v⟩ => ?_
    have hu : K1Unital.classOf u = 0 :=
      (Quotient.sound (UOneEq.of_joined (unitary_complex_joined_one u))).trans
        (K1Unital.classOf_one m)
    have hv : K1Unital.classOf v = 0 :=
      (Quotient.sound (UOneEq.of_joined (unitary_complex_joined_one v))).trans
        (K1Unital.classOf_one n)
    exact hu.trans hv.symm

/-- **`K₁(ℂ) = 0`** as a subsingleton for the general definition. -/
instance : Subsingleton (K1 ℂ) := by
  have he : K1Unital (Unitization ℂ ℂ) ≃+ K1Unital ℂ × K1Unital ℂ :=
    (K1Unital.ofStarAlgEquiv (K0.unitizationSplitEquiv ℂ)
      (map_continuous (K0.unitizationSplitEquiv ℂ).toStarAlgHom)
      (map_continuous (K0.unitizationSplitEquiv ℂ).symm.toStarAlgHom)).trans
      (K1Unital.prodEquiv ℂ ℂ)
  exact he.toEquiv.subsingleton

/-- **`K₁(ℂ) ≅ Unit`** (Rørdam Section 8.1). -/
noncomputable def k1ComplexEquiv : K1 ℂ ≃+ Unit :=
  { toFun := fun _ => ()
    invFun := fun _ => 0
    left_inv := fun x => Subsingleton.elim 0 x
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl }

/-- For a unital C*-algebra `A`, the general definition `K1 A = K1Unital (Unitization ℂ A)` is
canonically isomorphic to `K1Unital A` (using `unitizationSplitEquiv`, `K1Unital.prodEquiv`,
and `K₁(ℂ) = 0`). -/
noncomputable def K1.equivK1Unital (A : Type*) [CStarAlgebra A] :
    K1 A ≃+ K1Unital A :=
  let e : K1Unital (Unitization ℂ A) ≃+ K1Unital ℂ × K1Unital A :=
    (K1Unital.ofStarAlgEquiv (K0.unitizationSplitEquiv A)
      (map_continuous (K0.unitizationSplitEquiv A).toStarAlgHom)
      (map_continuous (K0.unitizationSplitEquiv A).symm.toStarAlgHom)).trans
      (K1Unital.prodEquiv ℂ A)
  e.trans
    { toFun := Prod.snd
      invFun := fun y => (0, y)
      left_inv := fun ⟨x, _⟩ => Prod.ext (Subsingleton.elim 0 x) rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }

end ComplexKGroups

end TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory
