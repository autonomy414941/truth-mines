import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Rank-Four Non-Similar Gluing Counterexample and Cocharacter-Intertwining Goursat Dichotomy

Formalizes the rank-four (`so(2, 2) ≅ sl_2 × sl_2`) `sl_2^3` non-similar proper joint-subalgebra
counterexample (`End = K · id`, `Hom = 0`, proper joint Lie image) alongside the
cocharacter-intertwining Goursat dichotomy for simple Lie algebras and injectivity of
`orthogonalLieDim` on `r ≥ 2`.
-/

set_option autoImplicit false

namespace TruthMines.HodgeConjecture

open scoped BigOperators
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section RankFourNonSimilarGluingCounterexample

variable {K : Type*} [Field K]

/-- The `4`-dimensional space `M_2(K)` equipped with the polarized determinant symmetric bilinear
form `β_det(M, N) = M_00 N_11 + M_11 N_00 - M_01 N_10 - M_10 N_01` of signature `(2, 2)`. -/
def detPolarBilin : LinearMap.BilinForm K (Matrix Bool Bool K) where
  toFun M :=
    { toFun := fun N =>
        M false false * N true true + M true true * N false false -
        M false true * N true false - M true false * N false true
      map_add' := fun N P => by simp; ring
      map_smul' := fun c N => by simp; ring }
  map_add' M N := by ext P; simp; ring
  map_smul' c M := by ext P; simp; ring

theorem detPolarBilin_isSymm : (detPolarBilin (K := K)).IsSymm where
  eq M N := by
    change M false false * N true true + M true true * N false false -
        M false true * N true false - M true false * N false true =
      N false false * M true true + N true true * M false false -
        N false true * M true false - N true false * M false true
    ring

theorem detPolarBilin_nondegenerate : (detPolarBilin (K := K)).Nondegenerate := by
  constructor
  · intro M hZero
    ext i j
    cases i <;> cases j
    · have h := hZero (Matrix.of fun a b => if a = true ∧ b = true then 1 else 0)
      simpa [detPolarBilin] using h
    · have h := hZero (Matrix.of fun a b => if a = true ∧ b = false then -1 else 0)
      simpa [detPolarBilin] using h
    · have h := hZero (Matrix.of fun a b => if a = false ∧ b = true then -1 else 0)
      simpa [detPolarBilin] using h
    · have h := hZero (Matrix.of fun a b => if a = false ∧ b = false then 1 else 0)
      simpa [detPolarBilin] using h
  · intro N hZero
    ext i j
    cases i <;> cases j
    · have h := hZero (Matrix.of fun a b => if a = true ∧ b = true then 1 else 0)
      simpa [detPolarBilin] using h
    · have h := hZero (Matrix.of fun a b => if a = true ∧ b = false then -1 else 0)
      simpa [detPolarBilin] using h
    · have h := hZero (Matrix.of fun a b => if a = false ∧ b = true then -1 else 0)
      simpa [detPolarBilin] using h
    · have h := hZero (Matrix.of fun a b => if a = false ∧ b = false then 1 else 0)
      simpa [detPolarBilin] using h

/-- Bimatrix action `ρ_{sl2 × sl2}(A, B)(M) = A * M - M * B` of `sl_2(K) × sl_2(K)` on `M_2(K)`. -/
def slTwoPairEnd (A B : LieAlgebra.SpecialLinear.sl Bool K) :
    Matrix Bool Bool K →ₗ[K] Matrix Bool Bool K where
  toFun M := A.val * M - M * B.val
  map_add' M N := by simp [mul_add, add_mul, sub_add_sub_comm]
  map_smul' c M := by simp [smul_sub]

/-- Every `(A, B) ∈ sl_2(K) × sl_2(K)` acts skew-symmetrically with respect to `detPolarBilin`. -/
theorem slTwoPairEnd_skew_detPolarBilin
    (A B : LieAlgebra.SpecialLinear.sl Bool K) (M N : Matrix Bool Bool K) :
    detPolarBilin (slTwoPairEnd A B M) N + detPolarBilin M (slTwoPairEnd A B N) = 0 := by
  have hTrA : A.val true true + A.val false false = 0 := by
    have h : Matrix.trace A.val = 0 := A.property
    simpa [Matrix.trace, Matrix.diag] using h
  have hTrB : B.val true true + B.val false false = 0 := by
    have h : Matrix.trace B.val = 0 := B.property
    simpa [Matrix.trace, Matrix.diag] using h
  let P : Matrix Bool Bool K := A.val * M - M * B.val
  let Q : Matrix Bool Bool K := A.val * N - N * B.val
  change (P false false * N true true + P true true * N false false -
      P false true * N true false - P true false * N false true) +
    (M false false * Q true true + M true true * Q false false -
      M false true * Q true false - M true false * Q false true) = 0
  dsimp [P, Q]
  simp only [Matrix.mul_apply, Fintype.sum_bool]
  have hA : A.val true true = -A.val false false := by linear_combination hTrA
  have hB : B.val true true = -B.val false false := by linear_combination hTrB
  rw [hA, hB]
  ring

/-- Faithfulness of `sl_2(K) × sl_2(K) → End(M_2(K))`: `slTwoPairEnd A B = 0 → A = 0 ∧ B = 0`. -/
theorem slTwoPairEnd_injective [CharZero K]
    {A B : LieAlgebra.SpecialLinear.sl Bool K} (hZero : slTwoPairEnd A B = 0) :
    A = 0 ∧ B = 0 := by
  have hId : A.val = B.val := by
    have hAtId := LinearMap.congr_fun hZero 1
    change A.val * 1 - 1 * B.val = 0 at hAtId
    rw [Matrix.mul_one, Matrix.one_mul, sub_eq_zero] at hAtId
    exact hAtId
  have hTrA : A.val true true + A.val false false = 0 := by
    have h : Matrix.trace A.val = 0 := A.property
    simpa [Matrix.trace, Matrix.diag] using h
  have hAtDiag :=
    LinearMap.congr_fun hZero (Matrix.of fun i j => if i = false ∧ j = false then 1 else 0)
  change A.val * _ - _ * B.val = 0 at hAtDiag
  rw [← hId] at hAtDiag
  have hTF := congrFun (congrFun hAtDiag true) false
  have hFT := congrFun (congrFun hAtDiag false) true
  simp [Matrix.mul_apply] at hTF hFT
  have hAtUpper :=
    LinearMap.congr_fun hZero (Matrix.of fun i j => if i = false ∧ j = true then 1 else 0)
  change A.val * _ - _ * B.val = 0 at hAtUpper
  rw [← hId] at hAtUpper
  have hFF := congrFun (congrFun hAtUpper false) true
  simp [Matrix.mul_apply] at hFF
  have hAVal : A.val = 0 := by
    ext i j
    cases i <;> cases j
    · change A.val false false = 0
      linear_combination (hTrA + hFF) / 2
    · change A.val false true = 0
      exact hFT
    · change A.val true false = 0
      exact hTF
    · change A.val true true = 0
      linear_combination (hTrA - hFF) / 2
  refine ⟨Subtype.ext hAVal, Subtype.ext (hId.symm.trans hAVal)⟩

/-- **Rank-Four Non-Similar Gluing Theorem (Counterexample to Naive Pairwise Non-Similarity)**:
For the `3`-factor Lie algebra `sl_2(K) × sl_2(K) × sl_2(K)` acting on `T_left = M_2(K)` via
`ρ_left(A_first, A_second, A_third) = slTwoPairEnd A_first A_second` and on `T_right = M_2(K)` via
`ρ_right(A_first, A_second, A_third) = slTwoPairEnd A_first A_third`:
1. Every `K`-linear endomorphism of `T_left` commuting with `slTwoPairEnd` is scalar (`K · id`).
2. **Zero intertwiners**: every `K`-linear map `Φ : T_left →ₗ[K] T_right` intertwining `ρ_left` and
   `ρ_right` vanishes identically (`Φ = 0`, so `T_left` and `T_right` admit no similarity).
3. Yet the joint Lie algebra image `{ (ρ_left x, ρ_right x) }` is a **strict proper subset** of the
   product `{ (slTwoPairEnd A B, slTwoPairEnd C D) }` of the two individual `so(2, 2)` actions. -/
theorem rankFour_nonSimilar_proper_joint_gluing [CharZero K] :
    (∀ Ψ : Matrix Bool Bool K →ₗ[K] Matrix Bool Bool K,
      (∀ Afirst Asecond : LieAlgebra.SpecialLinear.sl Bool K,
        Ψ.comp (slTwoPairEnd Afirst Asecond) = (slTwoPairEnd Afirst Asecond).comp Ψ) →
      ∃ c : K, Ψ = c • LinearMap.id) ∧
    (∀ Φ : Matrix Bool Bool K →ₗ[K] Matrix Bool Bool K,
      (∀ Afirst Asecond Athird : LieAlgebra.SpecialLinear.sl Bool K,
        Φ.comp (slTwoPairEnd Afirst Asecond) = (slTwoPairEnd Afirst Athird).comp Φ) →
      Φ = 0) ∧
    (∃ pairEnd : (Matrix Bool Bool K →ₗ[K] Matrix Bool Bool K) ×
        (Matrix Bool Bool K →ₗ[K] Matrix Bool Bool K),
      (∃ A B : LieAlgebra.SpecialLinear.sl Bool K, pairEnd.1 = slTwoPairEnd A B) ∧
      (∃ C D : LieAlgebra.SpecialLinear.sl Bool K, pairEnd.2 = slTwoPairEnd C D) ∧
      ¬ ∃ Afirst Asecond Athird : LieAlgebra.SpecialLinear.sl Bool K,
        pairEnd = (slTwoPairEnd Afirst Asecond, slTwoPairEnd Afirst Athird)) := by
  let Eupper : LieAlgebra.SpecialLinear.sl Bool K :=
    ⟨Matrix.of fun i j => if i = false ∧ j = true then 1 else 0, by
      simp [LieAlgebra.SpecialLinear.sl, Matrix.trace, Matrix.diag]⟩
  let Elower : LieAlgebra.SpecialLinear.sl Bool K :=
    ⟨Matrix.of fun i j => if i = true ∧ j = false then 1 else 0, by
      simp [LieAlgebra.SpecialLinear.sl, Matrix.trace, Matrix.diag]⟩
  refine ⟨?_, ?_, ?_⟩
  · intro Ψ hComm
    let mFF : Matrix Bool Bool K := Matrix.of fun i j => if i = false ∧ j = false then 1 else 0
    let mFT : Matrix Bool Bool K := Matrix.of fun i j => if i = false ∧ j = true then 1 else 0
    let mTF : Matrix Bool Bool K := Matrix.of fun i j => if i = true ∧ j = false then 1 else 0
    let mTT : Matrix Bool Bool K := Matrix.of fun i j => if i = true ∧ j = true then 1 else 0
    refine ⟨(Ψ mFT) false true, ?_⟩
    have hPsiFT : Ψ mFT = (Ψ mFT) false true • mFT := by
      have hFirst : Eupper.val * Ψ mFT = 0 := by
        have h := (LinearMap.congr_fun (hComm Eupper 0) mFT).symm
        change (Eupper.val * Ψ mFT - Ψ mFT * (0 : Matrix Bool Bool K)) =
          Ψ (Eupper.val * mFT - mFT * 0) at h
        have hRhs : Eupper.val * mFT - mFT * 0 = 0 := by
          ext a b; cases a <;> cases b <;> simp [Eupper, mFT, Matrix.mul_apply]
        rw [hRhs, map_zero, Matrix.mul_zero, sub_zero] at h
        exact h
      have hSecond : Ψ mFT * Eupper.val = 0 := by
        have h := (LinearMap.congr_fun (hComm 0 Eupper) mFT).symm
        change ((0 : Matrix Bool Bool K) * Ψ mFT - Ψ mFT * Eupper.val) =
          Ψ (0 * mFT - mFT * Eupper.val) at h
        have hRhs : (0 : Matrix Bool Bool K) * mFT - mFT * Eupper.val = 0 := by
          ext a b; cases a <;> cases b <;> simp [Eupper, mFT, Matrix.mul_apply]
        rw [hRhs, map_zero, Matrix.zero_mul, zero_sub, neg_eq_zero] at h
        exact h
      have hTFZero : (Ψ mFT) true false = 0 := by
        have h := congrFun (congrFun hFirst false) false
        simpa [Eupper, Matrix.mul_apply] using h
      have hTTZero : (Ψ mFT) true true = 0 := by
        have h := congrFun (congrFun hFirst false) true
        simpa [Eupper, Matrix.mul_apply] using h
      have hFFZero : (Ψ mFT) false false = 0 := by
        have h := congrFun (congrFun hSecond false) true
        simpa [Eupper, Matrix.mul_apply] using h
      ext a b
      cases a <;> cases b <;> simp [mFT, hFFZero, hTFZero, hTTZero]
    have hPsiFF : Ψ mFF = (Ψ mFT) false true • mFF := by
      have hStep : Ψ mFF = Ψ mFT * Elower.val := by
        have h := LinearMap.congr_fun (hComm 0 Elower) mFT
        change Ψ (0 * mFT - mFT * Elower.val) = 0 * Ψ mFT - Ψ mFT * Elower.val at h
        have hIn : (0 : Matrix Bool Bool K) * mFT - mFT * Elower.val = -mFF := by
          ext a b; cases a <;> cases b <;> simp [Elower, mFT, mFF, Matrix.mul_apply]
        rw [hIn, map_neg, Matrix.zero_mul, zero_sub] at h
        exact neg_inj.mp h
      rw [hStep, hPsiFT]
      ext a b; cases a <;> cases b <;> simp [Elower, mFT, mFF, Matrix.mul_apply]
    have hPsiTT : Ψ mTT = (Ψ mFT) false true • mTT := by
      have hStep : Ψ mTT = Elower.val * Ψ mFT := by
        have h := LinearMap.congr_fun (hComm Elower 0) mFT
        change Ψ (Elower.val * mFT - mFT * 0) = Elower.val * Ψ mFT - Ψ mFT * 0 at h
        have hIn : Elower.val * mFT - mFT * 0 = mTT := by
          ext a b; cases a <;> cases b <;> simp [Elower, mFT, mTT, Matrix.mul_apply]
        rw [hIn, Matrix.mul_zero, sub_zero] at h
        exact h
      rw [hStep, hPsiFT]
      ext a b; cases a <;> cases b <;> simp [Elower, mFT, mTT, Matrix.mul_apply]
    have hPsiTF : Ψ mTF = (Ψ mFT) false true • mTF := by
      have hStep : Ψ mTF = Elower.val * Ψ mFF := by
        have h := LinearMap.congr_fun (hComm Elower 0) mFF
        change Ψ (Elower.val * mFF - mFF * 0) = Elower.val * Ψ mFF - Ψ mFF * 0 at h
        have hIn : Elower.val * mFF - mFF * 0 = mTF := by
          ext a b; cases a <;> cases b <;> simp [Elower, mFF, mTF, Matrix.mul_apply]
        rw [hIn, Matrix.mul_zero, sub_zero] at h
        exact h
      rw [hStep, hPsiFF]
      ext a b; cases a <;> cases b <;> simp [Elower, mFF, mTF, Matrix.mul_apply]
    apply LinearMap.ext
    intro M
    have hDecomp :
        M = M false false • mFF + M false true • mFT + M true false • mTF + M true true • mTT := by
      ext a b
      dsimp [mFF, mFT, mTF, mTT]
      cases a <;> cases b <;>
        simp only [and_self, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
          false_and, and_false, mul_one, mul_zero, add_zero, zero_add]
    have hPsiM :
        Ψ M = M false false • ((Ψ mFT) false true • mFF) +
          M false true • ((Ψ mFT) false true • mFT) +
          M true false • ((Ψ mFT) false true • mTF) +
          M true true • ((Ψ mFT) false true • mTT) := by
      conv_lhs => rw [hDecomp]
      rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
      nth_rw 1 [hPsiFT]
      rw [hPsiFF, hPsiTF, hPsiTT]
    rw [hPsiM, LinearMap.smul_apply, LinearMap.id_apply]
    conv_rhs => rw [hDecomp]
    rw [smul_add, smul_add, smul_add,
      smul_comm (M false false) ((Ψ mFT) false true) mFF,
      smul_comm (M false true) ((Ψ mFT) false true) mFT,
      smul_comm (M true false) ((Ψ mFT) false true) mTF,
      smul_comm (M true true) ((Ψ mFT) false true) mTT]
  · intro Φ hIntertwine
    ext M i j
    have hU := LinearMap.congr_fun (hIntertwine 0 0 Eupper) M
    have hL := LinearMap.congr_fun (hIntertwine 0 0 Elower) M
    have hZeroEnd : slTwoPairEnd (0 : LieAlgebra.SpecialLinear.sl Bool K) 0 M = 0 := by
      change (0 : Matrix Bool Bool K) * M - M * (0 : Matrix Bool Bool K) = 0
      simp
    change Φ (slTwoPairEnd 0 0 M) = (0 : Matrix Bool Bool K) * Φ M - Φ M * Eupper.val at hU
    change Φ (slTwoPairEnd 0 0 M) = (0 : Matrix Bool Bool K) * Φ M - Φ M * Elower.val at hL
    rw [hZeroEnd, map_zero, Matrix.zero_mul, zero_sub] at hU hL
    cases j
    · have hEntry := congrFun (congrFun hU i) true
      simpa [Eupper, Matrix.mul_apply] using hEntry.symm
    · have hEntry := congrFun (congrFun hL i) false
      simpa [Elower, Matrix.mul_apply] using hEntry.symm
  · refine ⟨(slTwoPairEnd Eupper 0, slTwoPairEnd 0 0), ⟨Eupper, 0, rfl⟩, ⟨0, 0, rfl⟩, ?_⟩
    rintro ⟨Afirst, Asecond, Athird, hPairEq⟩
    have hFst : slTwoPairEnd Eupper 0 = slTwoPairEnd Afirst Asecond := (Prod.mk.inj hPairEq).1
    have hSnd : slTwoPairEnd 0 0 = slTwoPairEnd Afirst Athird := (Prod.mk.inj hPairEq).2
    have hDiffSnd : slTwoPairEnd Afirst Athird = 0 := by
      rw [← hSnd]
      ext M i j
      change ((0 : Matrix Bool Bool K) * M - M * (0 : Matrix Bool Bool K)) i j = 0
      simp
    have hAfirstZero : Afirst = 0 := (slTwoPairEnd_injective hDiffSnd).1
    rw [hAfirstZero] at hFst
    have hDiffFst : slTwoPairEnd Eupper (-Asecond) = 0 := by
      ext M i j
      have hM := LinearMap.congr_fun hFst M
      change (Eupper.val * M - M * (0 : Matrix Bool Bool K)) =
        ((0 : Matrix Bool Bool K) * M - M * Asecond.val) at hM
      simp only [Matrix.mul_zero, Matrix.zero_mul, sub_zero, zero_sub] at hM
      change (Eupper.val * M - M * (-Asecond.val)) i j = 0
      rw [Matrix.mul_neg, sub_neg_eq_add, hM, neg_add_cancel]
      rfl
    have hEupperZero : Eupper = 0 := (slTwoPairEnd_injective hDiffFst).1
    have hOneZero : (1 : K) = 0 := by
      have h := congrFun (congrFun (congrArg Subtype.val hEupperZero) false) true
      simp [Eupper] at h
    exact one_ne_zero hOneZero

end RankFourNonSimilarGluingCounterexample

section GoursatDichotomyAndRankInjectivity

variable {K : Type*} [CommRing K]

/-- Abstract simplicity predicate for a `K`-Lie algebra `L`: `L` is nontrivial and every `K`-linear
subspace `I ≤ L` closed under brackets with `L` (`∀ x y, y ∈ I → ⁅x, y⁆ ∈ I`) equals `⊥` or `⊤`. -/
def IsSimpleLieAlgebra (K : Type*) [CommRing K] (L : Type*) [LieRing L] [LieAlgebra K L] : Prop :=
  Nontrivial L ∧
    ∀ I : Submodule K L, (∀ (x : L) {y : L}, y ∈ I → ⁅x, y⁆ ∈ I) → I = ⊥ ∨ I = ⊤

/-- **Cocharacter-Intertwining Goursat Dichotomy for Simple Lie Algebras**:
Let `Lleft` and `Lright` be simple `K`-Lie algebras, and let `H ≤ Lleft × Lright` be a Lie
subalgebra projecting surjectively onto both factors and containing a joint cocharacter
`(Xleft, Xright) ∈ H`. Then **either** `H = ⊤` (`H = Lleft × Lright`), **or** there exists a
`K`-Lie algebra equivalence `φ : Lleft ≃ₗ⁅K⁆ Lright` whose graph is `H` and which satisfies
`φ Xleft = Xright`. -/
theorem goursat_lieSubalgebra_direct_sum_or_isomorphism_graph
    {Lleft Lright : Type*} [LieRing Lleft] [LieAlgebra K Lleft]
    [LieRing Lright] [LieAlgebra K Lright]
    (hSimpleLeft : IsSimpleLieAlgebra K Lleft)
    (hSimpleRight : IsSimpleLieAlgebra K Lright)
    (H : LieSubalgebra K (Lleft × Lright))
    (hSurjLeft : ∀ x : Lleft, ∃ y : Lright, (x, y) ∈ H)
    (hSurjRight : ∀ y : Lright, ∃ x : Lleft, (x, y) ∈ H)
    (Xleft : Lleft) (Xright : Lright) (hJointMem : (Xleft, Xright) ∈ H) :
    H = ⊤ ∨
      ∃ φ : Lleft ≃ₗ⁅K⁆ Lright,
        (∀ p : Lleft × Lright, p ∈ H ↔ p.2 = φ p.1) ∧ φ Xleft = Xright := by
  let kerRightSlice : Submodule K Lleft :=
    { carrier := {x : Lleft | (x, (0 : Lright)) ∈ H}
      zero_mem' := H.zero_mem
      add_mem' := fun {a b} ha hb => by simpa using H.add_mem ha hb
      smul_mem' := fun c {a} ha => by simpa using H.smul_mem c ha }
  let kerLeftSlice : Submodule K Lright :=
    { carrier := {y : Lright | ((0 : Lleft), y) ∈ H}
      zero_mem' := H.zero_mem
      add_mem' := fun {a b} ha hb => by simpa using H.add_mem ha hb
      smul_mem' := fun c {a} ha => by simpa using H.smul_mem c ha }
  have hIdealLeft : ∀ (x : Lleft) {z : Lleft}, z ∈ kerRightSlice → ⁅x, z⁆ ∈ kerRightSlice := by
    intro x z hz
    obtain ⟨y, hxy⟩ := hSurjLeft x
    change (⁅x, z⁆, (0 : Lright)) ∈ H
    have hEq : (⁅(x, y), (z, (0 : Lright))⁆ : Lleft × Lright) = (⁅x, z⁆, (0 : Lright)) := by
      ext <;> simp
    rw [← hEq]
    exact H.lie_mem hxy hz
  have hIdealRight : ∀ (y : Lright) {w : Lright}, w ∈ kerLeftSlice → ⁅y, w⁆ ∈ kerLeftSlice := by
    intro y w hw
    obtain ⟨x, hxy⟩ := hSurjRight y
    change ((0 : Lleft), ⁅y, w⁆) ∈ H
    have hEq : (⁅(x, y), ((0 : Lleft), w)⁆ : Lleft × Lright) = ((0 : Lleft), ⁅y, w⁆) := by
      ext <;> simp
    rw [← hEq]
    exact H.lie_mem hxy hw
  rcases hSimpleLeft.2 kerRightSlice hIdealLeft with hLeftBot | hLeftTop
  · rcases hSimpleRight.2 kerLeftSlice hIdealRight with hRightBot | hRightTop
    · right
      have hUniqueRight : ∀ (x : Lleft) (ya yb : Lright),
          (x, ya) ∈ H → (x, yb) ∈ H → ya = yb := by
        intro x ya yb hya hyb
        have hSub : ((0 : Lleft), ya - yb) ∈ H := by
          simpa using H.sub_mem hya hyb
        have hMemBot : ya - yb ∈ (⊥ : Submodule K Lright) :=
          hRightBot ▸ (show ya - yb ∈ kerLeftSlice from hSub)
        exact sub_eq_zero.mp ((Submodule.mem_bot K).mp hMemBot)
      have hUniqueLeft : ∀ (xa xb : Lleft) (y : Lright),
          (xa, y) ∈ H → (xb, y) ∈ H → xa = xb := by
        intro xa xb y hxa hxb
        have hSub : (xa - xb, (0 : Lright)) ∈ H := by
          simpa using H.sub_mem hxa hxb
        have hMemBot : xa - xb ∈ (⊥ : Submodule K Lleft) :=
          hLeftBot ▸ (show xa - xb ∈ kerRightSlice from hSub)
        exact sub_eq_zero.mp ((Submodule.mem_bot K).mp hMemBot)
      classical
      let fFun : Lleft → Lright := fun x => Classical.choose (hSurjLeft x)
      have hfMem : ∀ x : Lleft, (x, fFun x) ∈ H := fun x => Classical.choose_spec (hSurjLeft x)
      let gFun : Lright → Lleft := fun y => Classical.choose (hSurjRight y)
      have hgMem : ∀ y : Lright, (gFun y, y) ∈ H := fun y => Classical.choose_spec (hSurjRight y)
      let φ : Lleft ≃ₗ⁅K⁆ Lright :=
        { toFun := fFun
          invFun := gFun
          map_add' := fun a b =>
            hUniqueRight (a + b) (fFun (a + b)) (fFun a + fFun b) (hfMem (a + b))
              (by simpa using H.add_mem (hfMem a) (hfMem b))
          map_smul' := fun c a =>
            hUniqueRight (c • a) (fFun (c • a)) (c • fFun a) (hfMem (c • a))
              (by simpa using H.smul_mem c (hfMem a))
          map_lie' := fun {a b} =>
            hUniqueRight ⁅a, b⁆ (fFun ⁅a, b⁆) ⁅fFun a, fFun b⁆ (hfMem ⁅a, b⁆)
              (by simpa using H.lie_mem (hfMem a) (hfMem b))
          left_inv := fun x => hUniqueLeft (gFun (fFun x)) x (fFun x) (hgMem (fFun x)) (hfMem x)
          right_inv := fun y => hUniqueRight (gFun y) (fFun (gFun y)) y (hfMem (gFun y)) (hgMem y) }
      refine ⟨φ, ?_, (hUniqueRight Xleft (fFun Xleft) Xright (hfMem Xleft) hJointMem)⟩
      intro p
      constructor
      · intro hp
        exact hUniqueRight p.1 p.2 (fFun p.1) hp (hfMem p.1)
      · intro hEq
        rcases p with ⟨px, py⟩
        dsimp at hEq
        rw [hEq]
        exact hfMem px
    · left
      rw [eq_top_iff]
      intro p _
      rcases p with ⟨x, y⟩
      obtain ⟨yAux, hxyAux⟩ := hSurjLeft x
      have hZeroDiff : ((0 : Lleft), y - yAux) ∈ H := by
        have hTopMem : y - yAux ∈ kerLeftSlice := by
          rw [hRightTop]
          trivial
        exact hTopMem
      simpa using H.add_mem hxyAux hZeroDiff
  · left
    rw [eq_top_iff]
    intro p _
    rcases p with ⟨x, y⟩
    obtain ⟨xAux, hxAuxy⟩ := hSurjRight y
    have hDiffZero : (x - xAux, (0 : Lright)) ∈ H := by
      have hTopMem : x - xAux ∈ kerRightSlice := by
        rw [hLeftTop]
        trivial
      exact hTopMem
    simpa using H.add_mem hxAuxy hDiffZero

/-- Orthogonal Lie algebra dimension `r * (r - 1) / 2` is strictly increasing on `r ≥ 2`, hence
injective on `r ≥ 2`, and strictly exceeds `6` (`dim so_4`) for all `r ≥ 5`. -/
def orthogonalLieDim (r : ℕ) : ℕ :=
  r * (r - 1) / 2

theorem two_mul_orthogonalLieDim (r : ℕ) :
    2 * orthogonalLieDim r = r * (r - 1) := by
  dsimp [orthogonalLieDim]
  rcases r with _ | t
  · simp
  · simp only [Nat.add_sub_cancel]
    rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hEq : (k + k + 1) * (k + k) = 2 * ((2 * k + 1) * k) := by ring
      rw [hEq, Nat.mul_div_cancel_left _ (by norm_num)]
    · have hEq : (2 * k + 1 + 1) * (2 * k + 1) = 2 * ((k + 1) * (2 * k + 1)) := by ring
      rw [hEq, Nat.mul_div_cancel_left _ (by norm_num)]

theorem orthogonalLieDim_inj_and_gt_six :
    (∀ {rLeft rRight : ℕ}, 2 ≤ rLeft → 2 ≤ rRight →
      orthogonalLieDim rLeft = orthogonalLieDim rRight → rLeft = rRight) ∧
    (∀ {r : ℕ}, 5 ≤ r → 6 < orthogonalLieDim r) := by
  constructor
  · intro rLeft rRight hL hR hEq
    have hTwoL := two_mul_orthogonalLieDim rLeft
    have hTwoR := two_mul_orthogonalLieDim rRight
    have hProdEq : rLeft * (rLeft - 1) = rRight * (rRight - 1) := by omega
    by_contra hNe
    rcases lt_or_gt_of_ne hNe with hLt | hGt
    · have hSubLt : rLeft - 1 < rRight - 1 := by omega
      have hStrict : rLeft * (rLeft - 1) < rRight * (rRight - 1) :=
        Nat.mul_lt_mul_of_lt_of_lt hLt hSubLt
      omega
    · have hSubGt : rRight - 1 < rLeft - 1 := by omega
      have hStrict : rRight * (rRight - 1) < rLeft * (rLeft - 1) :=
        Nat.mul_lt_mul_of_lt_of_lt hGt hSubGt
      omega
  · intro r hr
    have hTwo := two_mul_orthogonalLieDim r
    have hSub : 4 ≤ r - 1 := by omega
    have hProd : 5 * 4 ≤ r * (r - 1) := Nat.mul_le_mul hr hSub
    omega

end GoursatDichotomyAndRankInjectivity

end TruthMines.HodgeConjecture
