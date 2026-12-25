module

public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.AdjoinRoot
public import TruthMines.Results.QuadraticPermutationEquivalence.Equivalence

/-!
# Universal Refutation of the Section 4 Conjecture of `arXiv:2508.01143`

For every field `K`, every `n ≥ 3`, and every `delta : K`, we define the universal quadratic shear
`nonSquareShear delta hDim : PolySystem K n`:
- coordinate `0`: `X 0`
- coordinate `1`: `X 1 + X 0 * X 2`
- coordinate `2`: `X 2 + C delta * (X 0 * X 1)`
- coordinates `≥ 3`: `X idx`

We prove:
1. `nonSquareShear_isQuadratic`: `nonSquareShear delta hDim` has total degree at most `2` in every
   coordinate.
2. `nonSquareShear_bijective_of_not_isSquare`: whenever `¬ IsSquare delta`, `nonSquareShear`
   induces a bijection on `K^n`.
3. `nonSquareShear_not_tameEquiv_id`: whenever `delta ≠ 0`, `nonSquareShear` is NOT tame-equivalent
   (and hence NOT paper-equivalent) to `idSystem K n`, witnessed by base change to the `K`-algebra
   `AdjoinRoot (C delta * X^2 - 1)`.
4. `exists_not_isSquare_of_odd_finiteField` and `exists_quadratic_bijection_not_tameEquiv_id`: for
   every finite field `K` of odd order and every `n ≥ 3`, there exists a quadratic polynomial
   system inducing a bijection on `K^n` that is neither tame-equivalent nor paper-equivalent to
   `idSystem K n`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.QuadraticPermutationEquivalence

universe u

/-- Auxiliary total-degree bound `(X idx).totalDegree ≤ 1` valid over any commutative semiring. -/
theorem totalDegree_X_le_one {K : Type u} [CommSemiring K] {n : ℕ} (idx : Fin n) :
    (MvPolynomial.X idx : MvPolynomial (Fin n) K).totalDegree ≤ 1 := by
  by_cases hNontriv : Nontrivial K
  · rw [MvPolynomial.totalDegree_X]
  · rw [not_nontrivial_iff_subsingleton] at hNontriv
    simp [Subsingleton.elim (MvPolynomial.X idx : MvPolynomial (Fin n) K) 0]

/-- Auxiliary total-degree bound `(C coeff * poly).totalDegree ≤ poly.totalDegree`. -/
theorem totalDegree_C_mul_le {K : Type u} [CommSemiring K] {n : ℕ}
    (coeff : K) (poly : MvPolynomial (Fin n) K) :
    (MvPolynomial.C coeff * poly).totalDegree ≤ poly.totalDegree := by
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]

/-- Universal quadratic shear `nonSquareShear delta hDim` in `n ≥ 3` variables:
`(X 0, X 1 + X 0 * X 2, X 2 + delta * X 0 * X 1, X 3, ..., X (n - 1))`. -/
noncomputable def nonSquareShear {K : Type u} [CommRing K] {n : ℕ}
    (delta : K) (hDim : 3 ≤ n) : PolySystem K n :=
  fun idx =>
    if idx.val = 0 then
      MvPolynomial.X ⟨0, by omega⟩
    else if idx.val = 1 then
      MvPolynomial.X ⟨1, by omega⟩ +
        MvPolynomial.X ⟨0, by omega⟩ * MvPolynomial.X ⟨2, by omega⟩
    else if idx.val = 2 then
      MvPolynomial.X ⟨2, by omega⟩ +
        MvPolynomial.C delta * (MvPolynomial.X ⟨0, by omega⟩ * MvPolynomial.X ⟨1, by omega⟩)
    else
      MvPolynomial.X idx

theorem nonSquareShear_isQuadratic {K : Type u} [CommRing K] {n : ℕ}
    (delta : K) (hDim : 3 ≤ n) :
    IsQuadraticSystem (nonSquareShear delta hDim) := by
  intro idx
  unfold nonSquareShear
  split_ifs
  · exact le_trans (totalDegree_X_le_one _) (by decide)
  · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · exact le_trans (totalDegree_X_le_one _) (by decide)
    · exact le_trans (MvPolynomial.totalDegree_mul _ _)
        (Nat.add_le_add (totalDegree_X_le_one _) (totalDegree_X_le_one _))
  · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · exact le_trans (totalDegree_X_le_one _) (by decide)
    · refine le_trans (totalDegree_C_mul_le _ _) ?_
      exact le_trans (MvPolynomial.totalDegree_mul _ _)
        (Nat.add_le_add (totalDegree_X_le_one _) (totalDegree_X_le_one _))
  · exact le_trans (totalDegree_X_le_one _) (by decide)

theorem one_sub_mul_sq_ne_zero_of_not_isSquare {K : Type u} [Field K]
    {delta : K} (hNonSq : ¬ IsSquare delta) (baseVal : K) :
    1 - delta * baseVal ^ 2 ≠ 0 := by
  intro hDenomVanish
  by_cases hBase : baseVal = 0
  · rw [hBase] at hDenomVanish
    norm_num at hDenomVanish
  · have hProd : delta * baseVal ^ 2 = 1 := (sub_eq_zero.mp hDenomVanish).symm
    refine hNonSq ⟨baseVal⁻¹, ?_⟩
    have hSqNe : baseVal ^ 2 ≠ 0 := pow_ne_zero 2 hBase
    calc
      delta = (delta * baseVal ^ 2) * (baseVal ^ 2)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hSqNe, mul_one]
      _ = 1 * (baseVal ^ 2)⁻¹ := by rw [hProd]
      _ = baseVal⁻¹ * baseVal⁻¹ := by rw [one_mul, ← inv_pow, sq]

theorem nonSquareShear_bijective_of_not_isSquare {K : Type u} [Field K] {n : ℕ}
    {delta : K} (hNonSq : ¬ IsSquare delta) (hDim : 3 ≤ n) :
    Function.Bijective (evalSystem (nonSquareShear delta hDim) (R := K)) := by
  rw [Function.bijective_iff_has_inverse]
  let denom : (Fin n → K) → K := fun out => 1 - delta * (out ⟨0, by omega⟩) ^ 2
  let invMap : (Fin n → K) → (Fin n → K) := fun out idx =>
    if idx.val = 0 then
      out ⟨0, by omega⟩
    else if idx.val = 1 then
      (out ⟨1, by omega⟩ - out ⟨0, by omega⟩ * out ⟨2, by omega⟩) * (denom out)⁻¹
    else if idx.val = 2 then
      (out ⟨2, by omega⟩ - delta * out ⟨0, by omega⟩ * out ⟨1, by omega⟩) * (denom out)⁻¹
    else
      out idx
  refine ⟨invMap, ?_, ?_⟩
  · intro pt
    funext idx
    have hDenomNe : 1 - delta * (pt ⟨0, by omega⟩) ^ 2 ≠ 0 :=
      one_sub_mul_sq_ne_zero_of_not_isSquare hNonSq (pt ⟨0, by omega⟩)
    dsimp only [invMap, denom]
    split_ifs with hBase hUpper hLower
    · have hIdx : idx = ⟨0, by omega⟩ := Fin.ext hBase
      rw [hIdx]
      simp [evalSystem, nonSquareShear]
    · have hIdx : idx = ⟨1, by omega⟩ := Fin.ext hUpper
      rw [hIdx]
      simp only [evalSystem, nonSquareShear, map_add, map_mul, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, ↓reduceIte,
        Nat.one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
      rw [mul_inv_eq_iff_eq_mul₀ hDenomNe]
      ring
    · have hIdx : idx = ⟨2, by omega⟩ := Fin.ext hLower
      rw [hIdx]
      simp only [evalSystem, nonSquareShear, map_add, map_mul, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, ↓reduceIte,
        Nat.one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
      rw [mul_inv_eq_iff_eq_mul₀ hDenomNe]
      ring
    · simp [evalSystem, nonSquareShear, hBase, hUpper, hLower]
  · intro out
    funext idx
    have hDenomNe : 1 - delta * (out ⟨0, by omega⟩) ^ 2 ≠ 0 :=
      one_sub_mul_sq_ne_zero_of_not_isSquare hNonSq (out ⟨0, by omega⟩)
    simp only [evalSystem, nonSquareShear]
    split_ifs with hBase hUpper hLower
    · have hIdx : idx = ⟨0, by omega⟩ := Fin.ext hBase
      rw [hIdx]
      simp [invMap]
    · have hIdx : idx = ⟨1, by omega⟩ := Fin.ext hUpper
      rw [hIdx]
      simp only [map_add, map_mul, MvPolynomial.aeval_X, invMap, denom, ↓reduceIte,
        Nat.one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
      apply mul_right_cancel₀ hDenomNe
      simp only [add_mul, mul_assoc, inv_mul_cancel₀ hDenomNe, mul_one]
      ring
    · have hIdx : idx = ⟨2, by omega⟩ := Fin.ext hLower
      rw [hIdx]
      simp only [map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        Algebra.algebraMap_self, RingHom.id_apply, invMap, denom, ↓reduceIte,
        Nat.one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
      apply mul_right_cancel₀ hDenomNe
      simp only [add_mul, mul_assoc, inv_mul_cancel₀ hDenomNe, mul_one]
      ring
    · simp [invMap, hBase, hUpper, hLower]

theorem nonSquareShear_not_tameEquiv_id {K : Type u} [Field K] {n : ℕ}
    {delta : K} (hDelta : delta ≠ 0) (hDim : 3 ≤ n) :
    ¬ TameEquiv (nonSquareShear delta hDim) (idSystem K n) := by
  intro hEquiv
  let poly : Polynomial K := Polynomial.C delta * Polynomial.X ^ 2 - 1
  have hLeadDeg : (Polynomial.C delta * Polynomial.X ^ 2).natDegree = 2 :=
    Polynomial.natDegree_C_mul_X_pow 2 delta hDelta
  have hPolyDeg : poly.natDegree = 2 := by
    dsimp only [poly]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact hLeadDeg
    · rw [hLeadDeg, Polynomial.natDegree_one]
      decide
  have hNotUnit : ¬ IsUnit poly := by
    intro hUnit
    have hDegNull := Polynomial.natDegree_eq_zero_of_isUnit hUnit
    omega
  have hNontriv : Nontrivial (AdjoinRoot poly) := by
    change Nontrivial (Polynomial K ⧸ Ideal.span {poly})
    rw [Ideal.Quotient.nontrivial_iff, Ne, Ideal.span_singleton_eq_top]
    exact hNotUnit
  have hBij : Function.Bijective
      (evalSystem (nonSquareShear delta hDim) (R := AdjoinRoot poly)) :=
    bijective_over_algebra_of_tameEquiv hEquiv (AdjoinRoot poly)
  let rootVal : AdjoinRoot poly := AdjoinRoot.root poly
  have hRootEq : algebraMap K (AdjoinRoot poly) delta * rootVal ^ 2 = 1 := by
    have hEval : Polynomial.aeval rootVal poly = 0 := by
      dsimp only [rootVal]
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    dsimp only [poly] at hEval
    simp only [map_sub, map_mul, map_pow, map_one, Polynomial.aeval_C, Polynomial.aeval_X] at hEval
    exact sub_eq_zero.mp hEval
  let witnessPt : Fin n → AdjoinRoot poly := fun idx =>
    if idx.val = 0 then rootVal
    else if idx.val = 1 then rootVal
    else if idx.val = 2 then -1
    else 0
  let basePt : Fin n → AdjoinRoot poly := fun idx =>
    if idx.val = 0 then rootVal else 0
  have hSameImg :
      evalSystem (nonSquareShear delta hDim) witnessPt =
        evalSystem (nonSquareShear delta hDim) basePt := by
    funext idx
    simp only [evalSystem, nonSquareShear]
    split_ifs with hBase hUpper hLower
    · simp [witnessPt, basePt]
    · simp only [map_add, map_mul, MvPolynomial.aeval_X, witnessPt, basePt, ↓reduceIte,
        Nat.one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
      ring
    · simp only [map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C, witnessPt, basePt,
        ↓reduceIte, Nat.one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
      rw [← sq, hRootEq]
      ring
    · simp [witnessPt, basePt, hBase, hUpper, hLower]
  have hPtsEq : witnessPt = basePt := hBij.1 hSameImg
  have hLowerCoord := congr_fun hPtsEq ⟨2, by omega⟩
  simp only [witnessPt, basePt, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] at hLowerCoord
  exact one_ne_zero (neg_eq_zero.mp hLowerCoord)

theorem nonSquareShear_not_paperEquiv_id {K : Type u} [Field K] {n : ℕ}
    {delta : K} (hDelta : delta ≠ 0) (hDim : 3 ≤ n) :
    ¬ PaperEquiv (nonSquareShear delta hDim) (idSystem K n) :=
  fun hPaper => nonSquareShear_not_tameEquiv_id hDelta hDim (paperEquiv_imp_tameEquiv hPaper)

theorem exists_not_isSquare_of_odd_finiteField {K : Type u} [Field K] [Fintype K]
    (hOdd : Odd (Fintype.card K)) :
    ∃ delta : K, delta ≠ 0 ∧ ¬ IsSquare delta := by
  have hNegUnitNeUnit : (-1 : K) ≠ 1 := by
    intro hEq
    have hDoubleUnitNull : (2 : ℕ) • (1 : K) = 0 := by
      rw [two_smul]
      calc
        (1 : K) + 1 = (-1 : K) + 1 := by rw [hEq]
        _ = 0 := neg_add_cancel 1
    have hOrderDouble : addOrderOf (1 : K) = 2 := by
      have hDvd : addOrderOf (1 : K) ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero hDoubleUnitNull
      have hOrderPos : addOrderOf (1 : K) ≠ 0 := by
        intro hOrderNull
        rw [hOrderNull] at hDvd
        exact absurd (zero_dvd_iff.mp hDvd) (by decide)
      have hOrderNeUnit : addOrderOf (1 : K) ≠ 1 := by
        intro hOrderUnit
        have hUnitSmulNull : (1 : ℕ) • (1 : K) = 0 := by
          rw [← hOrderUnit]
          exact addOrderOf_nsmul_eq_zero 1
        simp at hUnitSmulNull
      have hLe : addOrderOf (1 : K) ≤ 2 := Nat.le_of_dvd (by decide) hDvd
      omega
    have hEven : 2 ∣ Fintype.card K := by
      rw [← hOrderDouble]
      exact addOrderOf_dvd_card
    rcases hOdd with ⟨half, hCard⟩
    omega
  have : Finite Kˣ := Finite.of_injective Units.val (fun _ _ hEq => Units.ext hEq)
  have hNotInj : ¬ Function.Injective (fun unit : Kˣ => unit ^ 2) := by
    intro hInj
    have hEqUnit : (-1 : Kˣ) = 1 := hInj (by simp)
    exact hNegUnitNeUnit (congrArg Units.val hEqUnit)
  have hNotSurj : ¬ Function.Surjective (fun unit : Kˣ => unit ^ 2) :=
    fun hSurj => hNotInj ((Finite.injective_iff_surjective).mpr hSurj)
  simp only [Function.Surjective, not_forall, not_exists] at hNotSurj
  rcases hNotSurj with ⟨unit, hNotInRange⟩
  refine ⟨(unit : K), unit.ne_zero, ?_⟩
  rintro ⟨root, hSq⟩
  have hRootNe : root ≠ 0 := by
    intro hRootNull
    rw [hRootNull, mul_zero] at hSq
    exact unit.ne_zero hSq
  refine hNotInRange (Units.mk0 root hRootNe) ?_
  apply Units.ext
  simpa [sq] using hSq.symm

/-- **Universal Refutation of the Section 4 Conjecture of `arXiv:2508.01143`**: for every finite
field `K` of odd order and every `n ≥ 3`, there exists a quadratic polynomial system over `K` that
induces a bijection on `K^n` yet is neither tame-equivalent nor paper-equivalent to `idSystem K n`. -/
theorem exists_quadratic_bijection_not_tameEquiv_id
    {K : Type u} [Field K] [Fintype K] (hOdd : Odd (Fintype.card K))
    {n : ℕ} (hDim : 3 ≤ n) :
    ∃ sys : PolySystem K n,
      IsQuadraticSystem sys ∧
      Function.Bijective (evalSystem sys (R := K)) ∧
      ¬ TameEquiv sys (idSystem K n) ∧
      ¬ PaperEquiv sys (idSystem K n) := by
  rcases exists_not_isSquare_of_odd_finiteField hOdd with ⟨delta, hDelta, hNonSq⟩
  exact ⟨nonSquareShear delta hDim,
    nonSquareShear_isQuadratic delta hDim,
    nonSquareShear_bijective_of_not_isSquare hNonSq hDim,
    nonSquareShear_not_tameEquiv_id hDelta hDim,
    nonSquareShear_not_paperEquiv_id hDelta hDim⟩

end TruthMines.Results.QuadraticPermutationEquivalence
