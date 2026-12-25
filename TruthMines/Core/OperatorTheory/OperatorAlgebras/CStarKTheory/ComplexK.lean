module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TruthMines.Core.LinearAlgebra.UnitarySpectrum
public import TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory.K1

import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix

/-!
# K-theory of `ℂ` and path-connectedness of `U(n, ℂ)`

This file proves the fundamental computations for the complex numbers `ℂ`:

* `unitary_complex_joined_one`: every unitary matrix `u ∈ unitary (Mat n ℂ)` is joined by a
  continuous path in `unitary (Mat n ℂ)` to `1` (via unitary diagonalization and
  `t ↦ W * diag(exp(i t arg λ_j)) * W⋆`).
* `vMonoidComplexEquiv : VMonoid ℂ ≃+ ℕ`: via `Matrix.rank` and `Matrix.trace` together with
  Mathlib's `isStarProjection_iff_spectrum_subset_and_isSelfAdjoint`,
  `Matrix.IsHermitian.eigenvalues_mem_spectrum_real`, and
  `Matrix.IsHermitian.conjStarAlgAut_star_eigenvectorUnitary`.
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
  Ch. III–IV.
* N. E. Wegge-Olsen, *K-Theory and C*-Algebras*, Oxford University Press, 1993, Ch. 6–7.
-/

@[expose] public section

open scoped Matrix ComplexOrder CStarAlgebra

namespace TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory

section UnitaryConnected

/-- The unitary group `U(n, ℂ)` is path-connected: every unitary matrix is joined to `1`
(Rørdam Section 2.1). -/
theorem unitary_complex_joined_one {n : ℕ} (u : unitary (Mat n ℂ)) : Joined u 1 := by
  obtain ⟨W, d, hd, hu⟩ := TruthMines.Core.LinearAlgebra.unitary_spectral_diagonalization u
  let diagPath : unitInterval → unitary (Mat n ℂ) := fun t =>
    ⟨Matrix.diagonal (fun i => Complex.exp (Complex.I * (((1 - (t : ℝ)) * Complex.arg (d i) : ℝ) : ℂ))),
      Matrix.diagonal_mem_unitary.mpr (Pi.mem_unitary_iff.mpr fun i => by
        have hnorm : ‖Complex.exp (Complex.I * (((1 - (t : ℝ)) * Complex.arg (d i) : ℝ) : ℂ))‖ = 1 := by
          rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
        rw [Unitary.mem_iff, Complex.star_def]
        have hmul : Complex.exp (Complex.I * (((1 - (t : ℝ)) * Complex.arg (d i) : ℝ) : ℂ)) *
            starRingEnd ℂ (Complex.exp (Complex.I * (((1 - (t : ℝ)) * Complex.arg (d i) : ℝ) : ℂ))) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
          norm_num
        exact ⟨by rwa [mul_comm], hmul⟩)⟩
  refine ⟨{
    toFun := fun t => W * diagPath t * star W
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      have hcd : Continuous (fun t : unitInterval => (diagPath t).1) :=
        Continuous.matrix_diagonal (continuous_pi fun i =>
          Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp
              ((continuous_const.sub continuous_subtype_val).mul continuous_const))))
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
  have hsub : spectrum ℝ p ⊆ {0, 1} :=
    (isStarProjection_iff_spectrum_subset_and_isSelfAdjoint.mp hp).1
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
    hsub (hH.eigenvalues_mem_spectrum_real i)

lemma proj_complex_trace_eq_rank {n : ℕ} {p : Mat n ℂ} (hp : IsStarProjection p) :
    p.trace = (p.rank : ℂ) := by
  have he : IsIdempotentElem (Matrix.toLin' p) := by
    change (Matrix.toLin' p).comp (Matrix.toLin' p) = Matrix.toLin' p
    rw [← Matrix.toLin'_mul, hp.isIdempotentElem.eq]
  have hproj : LinearMap.IsProj (LinearMap.range (Matrix.toLin' p)) (Matrix.toLin' p) :=
    ⟨fun x => LinearMap.mem_range_self _ x, by rintro _ ⟨x, rfl⟩; exact LinearMap.congr_fun he x⟩
  rw [← Matrix.trace_toLin'_eq p, LinearMap.IsProj.trace hproj]; rfl

lemma rank_diagSum_complex {m n : ℕ} {p : Mat m ℂ} {q : Mat n ℂ}
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    (diagSum p q).rank = p.rank + q.rank := by
  have htr : (diagSum p q).trace = p.trace + q.trace := trace_diagSum p q
  rw [proj_complex_trace_eq_rank (isStarProjection_diagSum hp hq),
    proj_complex_trace_eq_rank hp, proj_complex_trace_eq_rank hq] at htr
  exact_mod_cast htr

/-- Compatibility alias for the shared permutation unitary. -/
abbrev permUnitary {k : ℕ} (e : Fin k ≃ Fin k) : unitary (Mat k ℂ) :=
  TruthMines.Core.LinearAlgebra.permUnitary e

/-- Conjugation by a permutation matrix equals `reindexStarAlgEquiv`, via Mathlib's
`PEquiv.toMatrix_toPEquiv_mul` and `PEquiv.mul_toMatrix_toPEquiv`. -/
lemma permMatrix_conj_eq_reindex {C : Type*} [Ring C] [StarRing C] [Algebra ℂ C]
    {k : ℕ} (e : Fin k ≃ Fin k) (M : Mat k C) :
    Matrix.permMatrixHom (R := C) e * M * star (Matrix.permMatrixHom (R := C) e) =
      reindexStarAlgEquiv e M := by
  have hstar : star (Matrix.permMatrixHom (n := Fin k) (R := C) e) =
      Matrix.permMatrixHom (R := C) e⁻¹ := by
    simp [Matrix.star_eq_conjTranspose, Matrix.permMatrixHom_apply]
  rw [hstar]
  ext i j
  simp only [Matrix.permMatrixHom_apply, Equiv.Perm.permMatrix, inv_inv,
    PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul, Matrix.submatrix_apply, id_eq]
  rfl

/-- The diagonal projection `diag(1, …, 1, 0, …, 0)` in `Mat N ℂ`, of rank `min N r`
(rank `r` when `r ≤ N`). -/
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
    simp only [T, Fin.card_filter_val_lt, Nat.min_eq_right hr]
  have hS_eq : S.card = T.card := by rw [hTcard]
  let fST : {i // i ∈ S} ≃ {i // i ∈ T} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hS_eq])
  let e : Equiv.Perm (Fin N) := fST.extendSubtype
  let P : unitary (Mat N ℂ) := permUnitary e
  refine ⟨r, P * star U, hr, ?_⟩
  have hD : Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) =
      Matrix.diagonal (fun j => if j ∈ S then (1 : ℂ) else 0) := by
    congr 1; ext j
    rcases heig j with h0 | h1
    · simp [S, h0]
    · simp [S, h1]
  have hconjU : star U.1 * q * U.1 = Matrix.diagonal (fun j => if j ∈ S then (1 : ℂ) else 0) := by
    have hu := hH.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star] at hu
    exact hu.trans hD
  have hstep : (P * star U).1 * q * star (P * star U).1 =
      P.1 * Matrix.diagonal (fun j => if j ∈ S then (1 : ℂ) else 0) * star P.1 := by
    change (P.1 * star U.1) * q * star (P.1 * star U.1) = _
    rw [star_mul, star_star, ← hconjU]
    simp only [mul_assoc]
  rw [hstep, show P.1 = Matrix.permMatrixHom e from rfl, permMatrix_conj_eq_reindex]
  ext i j
  by_cases hij : i = j
  · subst hij
    have hmem_iff : e.symm i ∈ S ↔ i.val < r := by
      have hi_iff : e.symm i ∈ S ↔ i ∈ T := by
        constructor
        · intro hi
          have h := fST.extendSubtype_mem (e.symm i) hi
          rwa [Equiv.apply_symm_apply] at h
        · intro hi
          by_contra hns
          have h := fST.extendSubtype_not_mem (e.symm i) hns
          rw [Equiv.apply_symm_apply] at h
          exact h hi
      simpa [T] using hi_iff
    simp [reindexStarAlgEquiv, stdProjℂ, Matrix.reindex_apply, hmem_iff]
  · have hne : e.symm i ≠ e.symm j := fun h => hij (e.symm.injective h)
    simp [reindexStarAlgEquiv, stdProjℂ, Matrix.reindex_apply, hij, hne]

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
    rw [Matrix.rank_one, Fintype.card_fin]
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

/-- **`K₁(ℂ) = 0`** as a subsingleton for the general definition. -/
instance : Subsingleton (K1 ℂ) :=
  (K1.equivK1Unital ℂ).toEquiv.subsingleton

/-- **`K₁(ℂ) ≅ Unit`** (Rørdam Section 8.1). -/
noncomputable def k1ComplexEquiv : K1 ℂ ≃+ Unit :=
  { toFun := fun _ => ()
    invFun := fun _ => 0
    left_inv := fun x => Subsingleton.elim 0 x
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl }

end ComplexKGroups

end TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory
