import TruthMines.HodgeConjecture.OrthogonalKillingFormula
import TruthMines.HodgeConjecture.LowRankGluingAndGoursat

/-!
# Hodge–Riemann Signature-`(2, 6)` Killing-Form Obstruction to Rank-Eight `D_4` Spin Triality

Proves that on `soTwoSix K` (`so(2, 6)`), every element in the derived centralizer of `c • J_vec`
(`c ≠ 0`) has nonpositive Killing norm (`≤ 0`), whereas the `D_4` spin-triality K3 cocharacter
`J_spin` (`J_spin^2 = -I_8`) admits an explicit derived-centralizer commutator of Killing norm
`+96 > 0`, ruling out any `K`-Lie algebra equivalence mapping `J_spin` to `c • J_vec` (`c ≠ 0`).
Also re-exports `OrthogonalKillingFormula` and `LowRankGluingAndGoursat`.
-/

set_option autoImplicit false

namespace TruthMines.HodgeConjecture

open scoped BigOperators
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section SpinTrialitySignatureObstruction

/-- Signature `(2, 6)` sign vector on `Fin 8`: `+1` on indices `< 2`, `-1` on indices `≥ 2`. -/
def hodgeRiemannTwoSixSign {K : Type*} [Ring K] (i : Fin 8) : K :=
  if i.val < 2 then 1 else -1

theorem hodgeRiemannTwoSixSign_sq {K : Type*} [CommRing K] (i : Fin 8) :
    hodgeRiemannTwoSixSign (K := K) i * hodgeRiemannTwoSixSign (K := K) i = 1 := by
  dsimp [hodgeRiemannTwoSixSign]
  split_ifs <;> ring

/-- The rank-eight signature-`(2, 6)` orthogonal Lie algebra `so(2, 6)`. -/
abbrev soTwoSix (K : Type*) [Field K] : LieSubalgebra K (Matrix (Fin 8) (Fin 8) K) :=
  soDiag (hodgeRiemannTwoSixSign (K := K))

theorem killingForm_soTwoSix_eq {K : Type*} [Field K] [CharZero K]
    (X Y : soTwoSix K) :
    killingForm K (soTwoSix K) X Y = (6 : K) * Matrix.trace (X.val * Y.val) := by
  rw [killingForm_soDiag_eq hodgeRiemannTwoSixSign_sq X Y]
  norm_num

/-- The vector `K3`-type Hodge cocharacter `J_vec ∈ so(2, 6)` acting by `[[0, -2], [2, 0]]` on the
positive-definite `2`-plane `{0, 1}` and `0` on the negative-definite `6`-space `{2, ..., 7}`. -/
def vectorKthreeCocharacterMatrix (K : Type*) [Ring K] : Matrix (Fin 8) (Fin 8) K :=
  Matrix.of fun a b =>
    if a.val = 0 ∧ b.val = 1 then -2
    else if a.val = 1 ∧ b.val = 0 then 2
    else 0

theorem vectorKthreeCocharacter_mem (K : Type*) [Field K] :
    vectorKthreeCocharacterMatrix K ∈ soTwoSix K := by
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  change (vectorKthreeCocharacterMatrix K).transpose * Matrix.diagonal hodgeRiemannTwoSixSign =
    Matrix.diagonal hodgeRiemannTwoSixSign * (-vectorKthreeCocharacterMatrix K)
  ext a b
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply, Matrix.neg_apply,
    vectorKthreeCocharacterMatrix, hodgeRiemannTwoSixSign, Matrix.of_apply]
  fin_cases a <;> fin_cases b <;> norm_num

def vectorKthreeCocharacter (K : Type*) [Field K] : soTwoSix K :=
  ⟨vectorKthreeCocharacterMatrix K, vectorKthreeCocharacter_mem K⟩

/-- Every element `A ∈ so(2, 6)` commuting with `c • J_vec` (`c ≠ 0`) vanishes on all cross-blocks
between `{0, 1}` and `{2, ..., 7}` and lies in `so(2) ⊕ so(6)`. -/
theorem mem_centralizer_vectorKthree_structure
    {K : Type*} [Field K] [CharZero K] {c : K} (hc : c ≠ 0)
    (A : soTwoSix K) (hComm : ⁅A, c • vectorKthreeCocharacter K⁆ = 0) :
    (∀ i j : Fin 8, i.val < 2 → 2 ≤ j.val → A.val i j = 0 ∧ A.val j i = 0) ∧
      A.val 0 0 = 0 ∧ A.val 1 1 = 0 ∧ A.val 1 0 = -A.val 0 1 := by
  have hMatZero : A.val * (c • vectorKthreeCocharacterMatrix K) -
      (c • vectorKthreeCocharacterMatrix K) * A.val = 0 :=
    congrArg Subtype.val hComm
  have hBaseComm :
      A.val * vectorKthreeCocharacterMatrix K - vectorKthreeCocharacterMatrix K * A.val = 0 := by
    ext i j
    have hEntry := congrFun (congrFun hMatZero i) j
    simp only [Matrix.sub_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
      smul_eq_mul, Matrix.zero_apply] at hEntry
    have hFactor :
        c * ((A.val * vectorKthreeCocharacterMatrix K -
          vectorKthreeCocharacterMatrix K * A.val) i j) = 0 := by
      simp only [Matrix.sub_apply]
      linear_combination hEntry
    exact (mul_eq_zero.mp hFactor).resolve_left hc
  refine ⟨?_, soDiag_diag_zero hodgeRiemannTwoSixSign_sq A 0,
    soDiag_diag_zero hodgeRiemannTwoSixSign_sq A 1, ?_⟩
  · intro i j hi hj
    have hColZero : (A.val * vectorKthreeCocharacterMatrix K -
        vectorKthreeCocharacterMatrix K * A.val) j 0 = 0 :=
      congrFun (congrFun hBaseComm j) 0
    have hColOne : (A.val * vectorKthreeCocharacterMatrix K -
        vectorKthreeCocharacterMatrix K * A.val) j 1 = 0 :=
      congrFun (congrFun hBaseComm j) 1
    have hjNeZero : j.val ≠ 0 := by omega
    have hjNeOne : j.val ≠ 1 := by omega
    simp only [Matrix.sub_apply, Matrix.mul_apply, vectorKthreeCocharacterMatrix,
      Matrix.of_apply, hjNeZero, hjNeOne, false_and, ↓reduceIte, zero_mul,
      Finset.sum_const_zero, sub_zero] at hColZero hColOne
    rw [Fin.sum_univ_eight] at hColZero hColOne
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hColZero hColOne
    have hAOne : A.val j 1 = 0 := by
      have hSimp : A.val j 1 * (2 : K) = 0 := by
        simpa [vectorKthreeCocharacterMatrix] using hColZero
      exact (mul_eq_zero.mp hSimp).resolve_right two_ne_zero
    have hAZero : A.val j 0 = 0 := by
      have hSimp : A.val j 0 * (-2 : K) = 0 := by
        simpa [vectorKthreeCocharacterMatrix] using hColOne
      have hTwo : (2 : K) * A.val j 0 = 0 := by linear_combination -hSimp
      exact (mul_eq_zero.mp hTwo).resolve_left two_ne_zero
    have hiCases : i = 0 ∨ i = 1 := by
      fin_cases i <;> simp_all
    rcases hiCases with rfl | rfl
    · refine ⟨?_, hAZero⟩
      have hSwap := soDiag_entry_swap hodgeRiemannTwoSixSign_sq A j 0
      rw [hAZero, mul_zero, neg_zero] at hSwap
      exact hSwap
    · refine ⟨?_, hAOne⟩
      have hSwap := soDiag_entry_swap hodgeRiemannTwoSixSign_sq A j 1
      rw [hAOne, mul_zero, neg_zero] at hSwap
      exact hSwap
  · have hSwap := soDiag_entry_swap hodgeRiemannTwoSixSign_sq A 0 1
    simpa [hodgeRiemannTwoSixSign] using hSwap

/-- Submodule spanned by commutators `[a, b]` of elements commuting with `J`. -/
def DerivedCentralizerSubmodule (K : Type*) [CommRing K]
    {L : Type*} [LieRing L] [LieAlgebra K L] (J : L) : Submodule K L :=
  Submodule.span K
    {y : L | ∃ a b : L, ⁅a, J⁆ = 0 ∧ ⁅b, J⁆ = 0 ∧ y = ⁅a, b⁆}

/-- Every element in the `K`-linear span of commutators `[A, B]` of centralizer elements of
`c • J_vec` (`c ≠ 0`) vanishes identically whenever either index lies in `{0, 1}`, and therefore
has **nonpositive Killing norm** (`killingForm Y Y ≤ 0`) over any `LinearOrderedField K`. -/
theorem derivedCentralizer_vectorKthree_killing_nonpos
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {c : K} (hc : c ≠ 0)
    {Y : soTwoSix K} (hY : Y ∈ DerivedCentralizerSubmodule K (c • vectorKthreeCocharacter K)) :
    killingForm K (soTwoSix K) Y Y ≤ 0 := by
  have hVanishPos : ∀ Z ∈ DerivedCentralizerSubmodule K (c • vectorKthreeCocharacter K),
      ∀ i j : Fin 8, (i.val < 2 ∨ j.val < 2) → Z.val i j = 0 := by
    intro Z hZ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hZ
    · rintro W ⟨A, B, hA, hB, rfl⟩ i j hij
      obtain ⟨hACross, hAzz, hAoo, hAzo⟩ := mem_centralizer_vectorKthree_structure hc A hA
      obtain ⟨hBCross, hBzz, hBoo, hBzo⟩ := mem_centralizer_vectorKthree_structure hc B hB
      change (A.val * B.val - B.val * A.val) i j = 0
      simp only [Matrix.sub_apply, Matrix.mul_apply]
      rcases hij with hi | hj
      · by_cases hjLt : j.val < 2
        · rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
          have hSplit : ∀ k : Fin 8, 2 ≤ k.val → A.val i k = 0 ∧ B.val i k = 0 :=
            fun k hk => ⟨(hACross i k hi hk).1, (hBCross i k hi hk).1⟩
          have hiCases : i = 0 ∨ i = 1 := by fin_cases i <;> simp_all
          have hjCases : j = 0 ∨ j = 1 := by fin_cases j <;> simp_all
          rcases hiCases with rfl | rfl <;> rcases hjCases with rfl | rfl <;>
            simp [hAzz, hAoo, hAzo, hBzz, hBoo, hBzo,
              (hSplit 2 (by decide)).1, (hSplit 2 (by decide)).2,
              (hSplit 3 (by decide)).1, (hSplit 3 (by decide)).2,
              (hSplit 4 (by decide)).1, (hSplit 4 (by decide)).2,
              (hSplit 5 (by decide)).1, (hSplit 5 (by decide)).2,
              (hSplit 6 (by decide)).1, (hSplit 6 (by decide)).2,
              (hSplit 7 (by decide)).1, (hSplit 7 (by decide)).2] <;> ring
        · have hjGe : 2 ≤ j.val := by omega
          have hZeroEach : ∀ k : Fin 8, A.val i k * B.val k j = 0 ∧ B.val i k * A.val k j = 0 := by
            intro k
            by_cases hk : k.val < 2
            · rw [(hBCross k j hk hjGe).1, (hACross k j hk hjGe).1, mul_zero, mul_zero]
              exact ⟨rfl, rfl⟩
            · have hkGe : 2 ≤ k.val := by omega
              rw [(hACross i k hi hkGe).1, (hBCross i k hi hkGe).1, zero_mul, zero_mul]
              exact ⟨rfl, rfl⟩
          rw [Finset.sum_eq_zero (fun k _ => (hZeroEach k).1),
            Finset.sum_eq_zero (fun k _ => (hZeroEach k).2), sub_zero]
      · rcases lt_or_ge i.val 2 with hiLt | hiGe
        · rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
          have hSplit : ∀ k : Fin 8, 2 ≤ k.val → A.val i k = 0 ∧ B.val i k = 0 :=
            fun k hk => ⟨(hACross i k hiLt hk).1, (hBCross i k hiLt hk).1⟩
          have hiCases : i = 0 ∨ i = 1 := by fin_cases i <;> simp_all
          have hjCases : j = 0 ∨ j = 1 := by fin_cases j <;> simp_all
          rcases hiCases with rfl | rfl <;> rcases hjCases with rfl | rfl <;>
            simp [hAzz, hAoo, hAzo, hBzz, hBoo, hBzo,
              (hSplit 2 (by decide)).1, (hSplit 2 (by decide)).2,
              (hSplit 3 (by decide)).1, (hSplit 3 (by decide)).2,
              (hSplit 4 (by decide)).1, (hSplit 4 (by decide)).2,
              (hSplit 5 (by decide)).1, (hSplit 5 (by decide)).2,
              (hSplit 6 (by decide)).1, (hSplit 6 (by decide)).2,
              (hSplit 7 (by decide)).1, (hSplit 7 (by decide)).2] <;> ring
        · have hZeroEach : ∀ k : Fin 8, A.val i k * B.val k j = 0 ∧ B.val i k * A.val k j = 0 := by
            intro k
            by_cases hk : k.val < 2
            · rw [(hACross k i hk hiGe).2, (hBCross k i hk hiGe).2, zero_mul, zero_mul]
              exact ⟨rfl, rfl⟩
            · have hkGe : 2 ≤ k.val := by omega
              rw [(hBCross j k hj hkGe).2, (hACross j k hj hkGe).2, mul_zero, mul_zero]
              exact ⟨rfl, rfl⟩
          rw [Finset.sum_eq_zero (fun k _ => (hZeroEach k).1),
            Finset.sum_eq_zero (fun k _ => (hZeroEach k).2), sub_zero]
    · intro _ _ _
      rfl
    · intro U W _ _ ihU ihW i j hij
      change U.val i j + W.val i j = 0
      rw [ihU i j hij, ihW i j hij, add_zero]
    · intro r U _ ihU i j hij
      change r * U.val i j = 0
      rw [ihU i j hij, mul_zero]
  rw [killingForm_soTwoSix_eq Y Y]
  have hTraceNegSq :
      Matrix.trace (Y.val * Y.val) = -(∑ i : Fin 8, ∑ j : Fin 8, Y.val i j * Y.val i j) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : i.val < 2
    · rw [hVanishPos Y hY i j (Or.inl hi)]
      ring
    · by_cases hj : j.val < 2
      · rw [hVanishPos Y hY i j (Or.inr hj)]
        ring
      · have hSwap := soDiag_entry_swap hodgeRiemannTwoSixSign_sq Y i j
        have hSignI : hodgeRiemannTwoSixSign (K := K) i = -1 := by
          simp [hodgeRiemannTwoSixSign, hi]
        have hSignJ : hodgeRiemannTwoSixSign (K := K) j = -1 := by
          simp [hodgeRiemannTwoSixSign, hj]
        rw [hSwap, hSignI, hSignJ]
        ring
  have hSumSqNonneg : (0 : K) ≤ ∑ i : Fin 8, ∑ j : Fin 8, Y.val i j * Y.val i j :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [hTraceNegSq]
  linarith

/-- The spin-triality `K3` cocharacter `J_spin ∈ so(2, 6)` (`J_spin^2 = -I_8`), obtained via `D_4`
outer triality from a half-spin `K3`-weight cocharacter `{± 2, 0^6}`. -/
def spinTrialityCocharacterMatrix (K : Type*) [Ring K] : Matrix (Fin 8) (Fin 8) K :=
  Matrix.of fun a b =>
    if (a.val = 0 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨
       (a.val = 4 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) then -1
    else if (a.val = 1 ∧ b.val = 0) ∨ (a.val = 3 ∧ b.val = 2) ∨
            (a.val = 5 ∧ b.val = 4) ∨ (a.val = 7 ∧ b.val = 6) then 1
    else 0

theorem spinTrialityCocharacterMatrix_sq_eq_neg_one (K : Type*) [CommRing K] :
    spinTrialityCocharacterMatrix K * spinTrialityCocharacterMatrix K = -1 := by
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_eight]
  simp only [Matrix.neg_apply, Matrix.one_apply, spinTrialityCocharacterMatrix, Matrix.of_apply]
  fin_cases a <;> (simp only [Fin.isValue]; fin_cases b <;> norm_num)

theorem spinTrialityCocharacter_mem (K : Type*) [Field K] :
    spinTrialityCocharacterMatrix K ∈ soTwoSix K := by
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  change (spinTrialityCocharacterMatrix K).transpose * Matrix.diagonal hodgeRiemannTwoSixSign =
    Matrix.diagonal hodgeRiemannTwoSixSign * (-spinTrialityCocharacterMatrix K)
  ext a b
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply, Matrix.neg_apply,
    spinTrialityCocharacterMatrix, hodgeRiemannTwoSixSign, Matrix.of_apply]
  fin_cases a <;> fin_cases b <;> norm_num

def spinTrialityCocharacter (K : Type*) [Field K] : soTwoSix K :=
  ⟨spinTrialityCocharacterMatrix K, spinTrialityCocharacter_mem K⟩

/-- Compact generator `H_spin ∈ z(J_spin)` and noncompact boost partner `B_aux ∈ z(J_spin)` in the
`su(1, 1)` subalgebra spanning `{0, 1, 2, 3}`. -/
def spinCentralizerCompactMatrix (K : Type*) [Ring K] : Matrix (Fin 8) (Fin 8) K :=
  Matrix.of fun a b =>
    if a.val = 0 ∧ b.val = 1 then -1
    else if a.val = 1 ∧ b.val = 0 then 1
    else if a.val = 2 ∧ b.val = 3 then 1
    else if a.val = 3 ∧ b.val = 2 then -1
    else 0

def spinCentralizerAuxBoostMatrix (K : Type*) [Ring K] : Matrix (Fin 8) (Fin 8) K :=
  Matrix.of fun a b =>
    if a.val = 0 ∧ b.val = 3 then -1
    else if a.val = 1 ∧ b.val = 2 then 1
    else if a.val = 2 ∧ b.val = 1 then 1
    else if a.val = 3 ∧ b.val = 0 then -1
    else 0

theorem spinCentralizerCompact_mem (K : Type*) [Field K] :
    spinCentralizerCompactMatrix K ∈ soTwoSix K := by
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  change (spinCentralizerCompactMatrix K).transpose * Matrix.diagonal hodgeRiemannTwoSixSign =
    Matrix.diagonal hodgeRiemannTwoSixSign * (-spinCentralizerCompactMatrix K)
  ext a b
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply, Matrix.neg_apply,
    spinCentralizerCompactMatrix, hodgeRiemannTwoSixSign, Matrix.of_apply]
  fin_cases a <;> fin_cases b <;> norm_num

theorem spinCentralizerAuxBoost_mem (K : Type*) [Field K] :
    spinCentralizerAuxBoostMatrix K ∈ soTwoSix K := by
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  change (spinCentralizerAuxBoostMatrix K).transpose * Matrix.diagonal hodgeRiemannTwoSixSign =
    Matrix.diagonal hodgeRiemannTwoSixSign * (-spinCentralizerAuxBoostMatrix K)
  ext a b
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply, Matrix.neg_apply,
    spinCentralizerAuxBoostMatrix, hodgeRiemannTwoSixSign, Matrix.of_apply]
  fin_cases a <;> fin_cases b <;> norm_num

def spinCentralizerCompact (K : Type*) [Field K] : soTwoSix K :=
  ⟨spinCentralizerCompactMatrix K, spinCentralizerCompact_mem K⟩

def spinCentralizerAuxBoost (K : Type*) [Field K] : soTwoSix K :=
  ⟨spinCentralizerAuxBoostMatrix K, spinCentralizerAuxBoost_mem K⟩

def spinBoostMatrix (K : Type*) [Ring K] : Matrix (Fin 8) (Fin 8) K :=
  Matrix.of fun a b =>
    if (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0) ∨
       (a.val = 1 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 1) then -2
    else 0

theorem spinCentralizerCompact_comm_spinTriality {K : Type*} [Field K] :
    ⁅spinCentralizerCompact K, spinTrialityCocharacter K⁆ = 0 := by
  ext a b
  change (spinCentralizerCompactMatrix K * spinTrialityCocharacterMatrix K -
    spinTrialityCocharacterMatrix K * spinCentralizerCompactMatrix K) a b = 0
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_eight, Fin.sum_univ_eight]
  fin_cases a <;>
    (simp only [spinCentralizerCompactMatrix, spinTrialityCocharacterMatrix, Matrix.of_apply,
      Fin.isValue];
     fin_cases b <;> norm_num)

theorem spinCentralizerAuxBoost_comm_spinTriality {K : Type*} [Field K] :
    ⁅spinCentralizerAuxBoost K, spinTrialityCocharacter K⁆ = 0 := by
  ext a b
  change (spinCentralizerAuxBoostMatrix K * spinTrialityCocharacterMatrix K -
    spinTrialityCocharacterMatrix K * spinCentralizerAuxBoostMatrix K) a b = 0
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_eight, Fin.sum_univ_eight]
  fin_cases a <;>
    (simp only [spinCentralizerAuxBoostMatrix, spinTrialityCocharacterMatrix, Matrix.of_apply,
      Fin.isValue];
     fin_cases b <;> norm_num)

theorem spinCentralizer_bracket_val_eq_spinBoostMatrix {K : Type*} [Field K] :
    (⁅spinCentralizerCompact K, spinCentralizerAuxBoost K⁆ : soTwoSix K).val =
      spinBoostMatrix K := by
  ext a b
  change (spinCentralizerCompactMatrix K * spinCentralizerAuxBoostMatrix K -
    spinCentralizerAuxBoostMatrix K * spinCentralizerCompactMatrix K) a b = spinBoostMatrix K a b
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_eight, Fin.sum_univ_eight]
  fin_cases a <;>
    (simp only [spinCentralizerCompactMatrix, spinCentralizerAuxBoostMatrix, spinBoostMatrix,
      Matrix.of_apply, Fin.isValue];
     fin_cases b <;> norm_num)

theorem trace_spinBoostMatrix_sq {K : Type*} [Field K] [CharZero K] :
    Matrix.trace (spinBoostMatrix K * spinBoostMatrix K) = 16 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_eight, spinBoostMatrix,
    Matrix.of_apply]
  norm_num

/-- Explicit noncompact commutator `B_boost = [H_spin, B_aux] ∈ [z(J_spin), z(J_spin)]` with
strictly positive intrinsic Killing norm `+96 > 0`. -/
theorem spinTriality_derivedCentralizer_has_positive_killing
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ⁅spinCentralizerCompact K, spinCentralizerAuxBoost K⁆ ∈
      DerivedCentralizerSubmodule K (spinTrialityCocharacter K) ∧
    killingForm K (soTwoSix K)
      ⁅spinCentralizerCompact K, spinCentralizerAuxBoost K⁆
      ⁅spinCentralizerCompact K, spinCentralizerAuxBoost K⁆ = 96 ∧
    (0 : K) < killingForm K (soTwoSix K)
      ⁅spinCentralizerCompact K, spinCentralizerAuxBoost K⁆
      ⁅spinCentralizerCompact K, spinCentralizerAuxBoost K⁆ := by
  have hMem : ⁅spinCentralizerCompact K, spinCentralizerAuxBoost K⁆ ∈
      DerivedCentralizerSubmodule K (spinTrialityCocharacter K) :=
    Submodule.subset_span
      ⟨spinCentralizerCompact K, spinCentralizerAuxBoost K,
        spinCentralizerCompact_comm_spinTriality, spinCentralizerAuxBoost_comm_spinTriality, rfl⟩
  have hKill :
      killingForm K (soTwoSix K)
        ⁅spinCentralizerCompact K, spinCentralizerAuxBoost K⁆
        ⁅spinCentralizerCompact K, spinCentralizerAuxBoost K⁆ = 96 := by
    rw [killingForm_soTwoSix_eq, spinCentralizer_bracket_val_eq_spinBoostMatrix,
      trace_spinBoostMatrix_sq]
    norm_num
  refine ⟨hMem, hKill, ?_⟩
  rw [hKill]
  norm_num

/-- **Hodge–Riemann Killing-Form Obstruction to `D_4` Spin Triality in Rank `8`**:
Over any linearly ordered field `K` (such as `ℚ` or `ℝ`), **no** `K`-Lie algebra equivalence
`φ : soTwoSix K ≃ₗ⁅K⁆ soTwoSix K` can map `spinTrialityCocharacter K` to any nonzero scalar multiple
`c • vectorKthreeCocharacter K`. -/
theorem no_lieEquiv_maps_spinTriality_to_vectorKthree_cocharacter
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (φ : soTwoSix K ≃ₗ⁅K⁆ soTwoSix K) {c : K} (hc : c ≠ 0) :
    φ (spinTrialityCocharacter K) ≠ c • vectorKthreeCocharacter K := by
  intro hMap
  obtain ⟨_, _, hPos⟩ :=
    spinTriality_derivedCentralizer_has_positive_killing (K := K)
  let Bboost : soTwoSix K := ⁅spinCentralizerCompact K, spinCentralizerAuxBoost K⁆
  have hImgMem : φ Bboost ∈ DerivedCentralizerSubmodule K (c • vectorKthreeCocharacter K) := by
    apply Submodule.subset_span
    refine ⟨φ (spinCentralizerCompact K), φ (spinCentralizerAuxBoost K), ?_, ?_, ?_⟩
    · rw [← hMap, ← φ.map_lie, spinCentralizerCompact_comm_spinTriality, map_zero]
    · rw [← hMap, ← φ.map_lie, spinCentralizerAuxBoost_comm_spinTriality, map_zero]
    · exact φ.map_lie _ _
  have hNonpos := derivedCentralizer_vectorKthree_killing_nonpos hc hImgMem
  rw [killingForm_lieEquiv_eq φ Bboost Bboost] at hNonpos
  exact not_lt_of_ge hNonpos hPos

/-- **`D_4` Walsh–Hadamard Weight-System Bridge**:
For any Cartan cocharacter `(a, b, c, d)` over a characteristic-zero field `K`, the sum of squares
of its eight positive half-spin weights equals `2 * (a^2 + b^2 + c^2 + d^2)`, and whenever three of
the four positive half-spin lines vanish while the fourth has half-spin weight `2`, every vector
coordinate satisfies `a^2 = b^2 = c^2 = d^2 = 1` (vector weights `{± 1^4}`). -/
theorem dFour_halfSpin_sum_sq_identity {K : Type*} [Field K] [CharZero K]
    (a b c d : K) :
    ((a + b + c + d) / 2) ^ 2 +
    ((a + b - c - d) / 2) ^ 2 +
    ((a - b + c - d) / 2) ^ 2 +
    ((a - b - c + d) / 2) ^ 2 +
    ((-a - b - c - d) / 2) ^ 2 +
    ((-a - b + c + d) / 2) ^ 2 +
    ((-a + b - c + d) / 2) ^ 2 +
    ((-a + b + c - d) / 2) ^ 2 =
      2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  ring

theorem dFour_halfSpin_kthree_forces_unit_vector_weights
    {K : Type*} [Field K] [CharZero K] (a b c d : K)
    (hPeak : (a + b + c + d) / 2 = 2 ∨ (a + b - c - d) / 2 = 2 ∨
             (a - b + c - d) / 2 = 2 ∨ (a - b - c + d) / 2 = 2)
    (hZeroCount :
      ((a + b + c + d = 0 ∧ a + b - c - d = 0 ∧ a - b + c - d = 0) ∨
       (a + b + c + d = 0 ∧ a + b - c - d = 0 ∧ a - b - c + d = 0) ∨
       (a + b + c + d = 0 ∧ a - b + c - d = 0 ∧ a - b - c + d = 0) ∨
       (a + b - c - d = 0 ∧ a - b + c - d = 0 ∧ a - b - c + d = 0))) :
    a ^ 2 = 1 ∧ b ^ 2 = 1 ∧ c ^ 2 = 1 ∧ d ^ 2 = 1 := by
  let wA : K := a + b + c + d
  let wB : K := a + b - c - d
  let wC : K := a - b + c - d
  let wD : K := a - b - c + d
  have hInvA : a = (wA + wB + wC + wD) / 4 := by dsimp [wA, wB, wC, wD]; ring
  have hInvB : b = (wA + wB - wC - wD) / 4 := by dsimp [wA, wB, wC, wD]; ring
  have hInvC : c = (wA - wB + wC - wD) / 4 := by dsimp [wA, wB, wC, wD]; ring
  have hInvD : d = (wA - wB - wC + wD) / 4 := by dsimp [wA, wB, wC, wD]; ring
  change (wA / 2 = 2 ∨ wB / 2 = 2 ∨ wC / 2 = 2 ∨ wD / 2 = 2) at hPeak
  change ((wA = 0 ∧ wB = 0 ∧ wC = 0) ∨ (wA = 0 ∧ wB = 0 ∧ wD = 0) ∨
    (wA = 0 ∧ wC = 0 ∧ wD = 0) ∨ (wB = 0 ∧ wC = 0 ∧ wD = 0)) at hZeroCount
  rcases hZeroCount with ⟨zA, zB, zC⟩ | ⟨zA, zB, zD⟩ | ⟨zA, zC, zD⟩ | ⟨zB, zC, zD⟩
  · rcases hPeak with hP | hP | hP | hP
    · exfalso; rw [zA] at hP; norm_num at hP
    · exfalso; rw [zB] at hP; norm_num at hP
    · exfalso; rw [zC] at hP; norm_num at hP
    · have hwD : wD = 4 := by linear_combination 2 * hP
      rw [hInvA, hInvB, hInvC, hInvD, zA, zB, zC, hwD]; norm_num
  · rcases hPeak with hP | hP | hP | hP
    · exfalso; rw [zA] at hP; norm_num at hP
    · exfalso; rw [zB] at hP; norm_num at hP
    · have hwC : wC = 4 := by linear_combination 2 * hP
      rw [hInvA, hInvB, hInvC, hInvD, zA, zB, zD, hwC]; norm_num
    · exfalso; rw [zD] at hP; norm_num at hP
  · rcases hPeak with hP | hP | hP | hP
    · exfalso; rw [zA] at hP; norm_num at hP
    · have hwB : wB = 4 := by linear_combination 2 * hP
      rw [hInvA, hInvB, hInvC, hInvD, zA, zC, zD, hwB]; norm_num
    · exfalso; rw [zC] at hP; norm_num at hP
    · exfalso; rw [zD] at hP; norm_num at hP
  · rcases hPeak with hP | hP | hP | hP
    · have hwA : wA = 4 := by linear_combination 2 * hP
      rw [hInvA, hInvB, hInvC, hInvD, zB, zC, zD, hwA]; norm_num
    · exfalso; rw [zB] at hP; norm_num at hP
    · exfalso; rw [zC] at hP; norm_num at hP
    · exfalso; rw [zD] at hP; norm_num at hP

end SpinTrialitySignatureObstruction

end TruthMines.HodgeConjecture
