module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.TensorPower
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Algebra.Polynomial.Roots

/-! # The unitary tensor-power commutant

The SU(N) and U(N) tensor powers have the same commutant. Primitive-root
diagonal phases distinguish every occupation number up to the given
tensor degree, hence commutation with unitary tensor powers implies
commutation with all diagonal tensor powers. Hermitian spectral
diagonalization and a polynomial identity then give the full
complex-matrix tensor-power commutant, including singular matrices.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix Polynomial
open Finset Matrix
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten

variable {N k : ℕ}
abbrev FundamentalMat (N : ℕ) := Matrix (Fin N) (Fin N) ℂ
abbrev TensorMat (N k : ℕ) := Matrix (MultiIndex N k) (MultiIndex N k) ℂ

/-- Commutant membership for the genuine special-unitary action. -/
def CommutesSUN (T : TensorMat N k) : Prop :=
  ∀ U : SUN N, Commute T (tensorPower k U.val)

private theorem scalar_times_sun (hN : 0 < N) {U : FundamentalMat N}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    ∃ z : ℂ, ∃ V : SUN N, U = z • V.val := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq U.det hN
  have hd : ‖U.det‖ = 1 := CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary hU)
  have hn : ‖z‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg z) hN.ne').mp
    (by rw [← norm_pow,hz,hd])
  have hz0 : z ≠ 0 := by intro h; simp [h] at hn
  let V : FundamentalMat N := z⁻¹ • U
  have hV : V ∈ Matrix.specialUnitaryGroup (Fin N) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    constructor
    · have hs : z⁻¹ * star z⁻¹ = 1 := by
        rw [complex_mul_star_eq_norm_sq, norm_inv, hn]
        norm_num
      have hu : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      simp only [V, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hu]
      rw [mul_comm (star z⁻¹) z⁻¹, hs, one_smul]
    · have hd0 : U.det ≠ 0 := by rw [← hz]; exact pow_ne_zero _ hz0
      simp [V, inv_pow, hz, hd0]
  exact ⟨z, ⟨V,hV⟩, by simp [V, smul_smul, hz0]⟩

theorem commute_all_unitary (hN : 0 < N) {T : TensorMat N k} (hT : CommutesSUN T)
    {U : FundamentalMat N} (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    Commute T (tensorPower k U) := by
  obtain ⟨z,V,rfl⟩ := scalar_times_sun hN hU
  rw [tensorPower_scalar]
  exact (hT V).smul_right _

private def occupation (i : MultiIndex N k) (a : Fin N) : ℕ :=
  Fintype.card {t : Fin k // i t = a}

private theorem occupation_le (i : MultiIndex N k) (a : Fin N) : occupation i a ≤ k := by
  simpa [occupation] using Fintype.card_le_of_injective
    (fun x : {t : Fin k // i t = a} => x.val) Subtype.val_injective

private theorem prod_by_occupation (i : MultiIndex N k) (D : Fin N → ℂ) :
    (∏ t, D (i t)) = ∏ a, D a ^ occupation i a := by
  rw [← Fintype.prod_fiberwise' i D]
  simp [occupation]

private theorem tensorPower_diag (D : Fin N → ℂ) :
    tensorPower k (Matrix.diagonal D) =
      Matrix.diagonal (fun i : MultiIndex N k => ∏ t, D (i t)) := by
  ext i j
  by_cases h : i = j
  · subst j; simp [tensorMatrix_apply]
  · simp only [tensorMatrix_apply, Matrix.diagonal_apply_ne _ h]
    obtain ⟨t, ht⟩ : ∃ t, i t ≠ j t := by by_contra! h'; exact h (funext h')
    exact Finset.prod_eq_zero (Finset.mem_univ t) (Matrix.diagonal_apply_ne _ ht)

private theorem diagonal_unitary (D : Fin N → ℂ) (hD : ∀ i, ‖D i‖ = 1) :
    Matrix.diagonal D ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  have h (i : Fin N) : D i * star (D i) = 1 := by
    rw [complex_mul_star_eq_norm_sq,hD]; norm_num
  rw [← Matrix.diagonal_one]
  congr 1
  funext i
  exact h i

private theorem diag_comm_eq {T : TensorMat N k} (D : MultiIndex N k → ℂ)
    (hT : Commute T (Matrix.diagonal D)) (i j : MultiIndex N k) :
    T i j * D j = D i * T i j := by
  simpa only [Matrix.mul_diagonal, Matrix.diagonal_mul] using congrArg (fun M : TensorMat N k => M i j) hT.eq

private theorem nonzero_occupation_eq (hN : 0 < N) {T : TensorMat N k} (hT : CommutesSUN T)
    (i j : MultiIndex N k) (hij : T i j ≠ 0) (a : Fin N) :
    occupation i a = occupation j a := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (k + 1))
  have hζ : IsPrimitiveRoot ζ (k+1) := by
    simpa [ζ, Nat.cast_add, Nat.cast_one] using Complex.isPrimitiveRoot_exp (k+1) (by omega)
  have hnζ : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one (by omega)
  let D (b : Fin N) := if b = a then ζ else 1
  have hD (b : Fin N) : ‖D b‖ = 1 := by by_cases h : b = a <;> simp [D,h,hnζ]
  have hcomm := commute_all_unitary hN hT (diagonal_unitary D hD)
  rw [tensorPower_diag] at hcomm
  have hh := diag_comm_eq _ hcomm i j
  have hprod (x : MultiIndex N k) : (∏ t, D (x t)) = ζ ^ occupation x a := by
    rw [prod_by_occupation]
    simp [D, ite_pow, Finset.prod_ite_eq']
  rw [hprod i,hprod j, mul_comm _ (T i j)] at hh
  have he := mul_left_cancel₀ hij hh
  exact (hζ.pow_inj (Nat.lt_succ_of_le (occupation_le j a))
    (Nat.lt_succ_of_le (occupation_le i a)) he).symm

theorem commute_all_diagonal (hN : 0 < N) {T : TensorMat N k} (hT : CommutesSUN T)
    (D : Fin N → ℂ) : Commute T (tensorPower k (Matrix.diagonal D)) := by
  rw [tensorPower_diag]
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hij : T i j = 0
  · simp [hij]
  · rw [prod_by_occupation i D, prod_by_occupation j D]
    simp only [nonzero_occupation_eq hN hT i j hij, mul_comm]

theorem commute_all_hermitian (hN : 0 < N) {T : TensorMat N k} (hT : CommutesSUN T)
    {H : FundamentalMat N} (hH : H.IsHermitian) :
    Commute T (tensorPower k H) := by
  let U : FundamentalMat N := hH.eigenvectorUnitary
  let D : Fin N → ℂ := fun i => hH.eigenvalues i
  have hh : H = U * Matrix.diagonal D * Uᴴ := hH.spectral_theorem
  have hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ := hH.eigenvectorUnitary.2
  have hUa : Uᴴ ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hU
  rw [hh, tensorPower_mul, tensorPower_mul]
  exact ((commute_all_unitary hN hT hU).mul_right (commute_all_diagonal hN hT D)).mul_right
    (commute_all_unitary hN hT hUa)

private theorem hermitian_decompose (A : FundamentalMat N) :
    ∃ H J : FundamentalMat N, H.IsHermitian ∧ J.IsHermitian ∧ A = H + Complex.I • J := by
  let H : FundamentalMat N := (1/2 : ℂ) • (A+Aᴴ)
  let J : FundamentalMat N := (-Complex.I/2) • (A-Aᴴ)
  refine ⟨H,J,?_,?_,?_⟩
  · simp [H, Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, add_comm]
  · change Jᴴ = J
    dsimp only [J]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose]
    have h : star (-Complex.I/2) = -(-Complex.I/2) := by simp [star_div₀, neg_div]
    rw [h, neg_smul, ← smul_neg, neg_sub]
  · have h : Complex.I * (-Complex.I/2) = 1/2 := by
      rw [← mul_div_assoc, mul_neg, Complex.I_mul_I]; norm_num
    simp only [H,J, smul_smul,h]
    module

/-- The full matrix tensor-power commutant, not merely the commutant of
a dense unitary subset or of diagonal matrices. -/
theorem commute_all_tensorPower (hN : 0 < N) {T : TensorMat N k} (hT : CommutesSUN T)
    (A : FundamentalMat N) :
    Commute T (tensorPower k A) := by
  obtain ⟨H,J,hH,hJ,rfl⟩ := hermitian_decompose A
  apply Matrix.ext
  intro i j
  let P : Polynomial ℂ :=
    ∑ l : MultiIndex N k, Polynomial.C (T i l) *
      ∏ t, (Polynomial.C (H (l t) (j t)) + Polynomial.X * Polynomial.C (J (l t) (j t))) -
    ∑ l : MultiIndex N k, (∏ t, (Polynomial.C (H (i t) (l t)) +
      Polynomial.X * Polynomial.C (J (i t) (l t)))) * Polynomial.C (T l j)
  have hp (z : ℂ) : P.eval z =
      (T * tensorPower k (H + z • J)) i j - (tensorPower k (H + z • J) * T) i j := by
    simp only [P, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      Matrix.mul_apply, tensorMatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hz (x : ℝ) : Polynomial.IsRoot P (x : ℂ) := by
    have hh : (H + (x : ℂ) • J).IsHermitian :=
      hH.add (hJ.smul (by simp [IsSelfAdjoint]))
    rw [Polynomial.IsRoot, hp, (commute_all_hermitian hN hT hh).eq, sub_self]
  have hinf : Set.Infinite (Set.range (Complex.ofReal : ℝ → ℂ)) :=
    Set.infinite_range_of_injective Complex.ofReal_injective
  have hzero := Polynomial.eq_zero_of_infinite_isRoot P (hinf.mono (by
    rintro z ⟨x,rfl⟩; exact hz x))
  have hI := hp Complex.I
  rw [hzero, Polynomial.eval_zero] at hI
  exact sub_eq_zero.mp hI.symm

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten
