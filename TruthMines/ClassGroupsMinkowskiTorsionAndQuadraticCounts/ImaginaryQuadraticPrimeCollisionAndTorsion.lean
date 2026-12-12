import TruthMines.ClassGroupsMinkowskiTorsionAndQuadraticCounts.MinkowskiIdealCountAndTorsionBounds

/-!
# Imaginary Quadratic Trace-Matrix Discriminant Lower Bounds, Unconditional Prime-Class Zero-Collision, and Ellenberg–Venkatesh `l`-Torsion Amplification

While `MinkowskiIdealCountAndTorsionBounds` establishes the all-degree Minkowski–Dedekind bound
`NumberField.classNumber K ≤ minkowskiDedekindConst d k * |discr K| ^ (1 / 2 + 1 / (2 * k))`
(settling the `g = 0` and `d ≤ 1` slices of Alpöge's `ClassGroupTorsionWith`), breaking below the
Minkowski `|discr K| ^ (1 / 2)` threshold (needed for `g ≥ 1` when `d ≥ 2`) requires bounding
**prime-class collisions** modulo the `l`-torsion subgroup `Cl(𝓞 K)[l]` (Soundararajan 2000;
Ellenberg–Venkatesh 2007, *Annals of Mathematics* 165, Lemma 2.3 / Proposition 2.2).

This module proves unconditionally in pure-kernel Lean 4 for **every** imaginary quadratic number
field `K` (`Module.finrank ℚ K = 2`, `NumberField.discr K < 0`):

1. **Trace-Matrix Integral Basis-Change Discriminant Identity and Norm Lower Bound**:
   - `trace_sq_sub_four_mul_norm_eq_det_sq_mul_discr`: for every non-rational algebraic integer
     `γ ∈ 𝓞 K \ Set.range (algebraMap ℤ (𝓞 K))`, there exists an integer basis-change matrix
     `P : Matrix (Fin 2) (Fin 2) ℤ` with `P.det ≠ 0` such that
     `(Algebra.trace ℤ (𝓞 K) γ) ^ 2 - 4 * Algebra.norm ℤ γ = P.det ^ 2 * NumberField.discr K`.
   - `abs_discr_add_trace_sq_le_four_mul_norm` & `abs_discr_le_four_mul_norm_of_not_mem_int`:
     when `NumberField.discr K < 0`, every `γ ∈ 𝓞 K \ Set.range (algebraMap ℤ (𝓞 K))` satisfies
     `|NumberField.discr K| + (Algebra.trace ℤ (𝓞 K) γ) ^ 2 ≤ 4 * Algebra.norm ℤ γ`
     (in particular `|NumberField.discr K| ≤ 4 * Algebra.norm ℤ γ`).
2. **Unconditional Zero-Collision Theorem for Split Degree-One Prime Ideals Modulo `Cl(𝓞 K)[l]`**:
   - `exists_conjugate_of_splitPrimeIdealsLe` & `split_prime_gives_two_splitPrimeIdealsLe`: every
     split prime ideal `P ∈ splitPrimeIdealsLe K B` of prime norm `p ≤ B` admits a distinct prime
     conjugate `Q ∈ splitPrimeIdealsLe K B` (`Q ≠ P`) with `P * Q = Ideal.span {(p : 𝓞 K)}` and
     `ClassGroup.mk0 P * ClassGroup.mk0 Q = 1`.
   - `splitPrimeIdealsLe_pow_class_inj_of_lt_discr`: whenever `0 < l` and
     `4 * (B : ℤ) ^ (2 * l) < |NumberField.discr K|`, the `l`-th power class map
     `P ↦ (ClassGroup.mk0 P) ^ l` is **strictly injective** on the entire set
     `splitPrimeIdealsLe K B` (even across conjugate pairs `{P, Q}` over the same rational prime!).
3. **Ellenberg–Venkatesh `l`-Torsion Amplification Inequality**:
   - `ellenberg_venkatesh_torsion_mul_splitPrimes_le_classNumber`: whenever `0 < l` and
     `4 * (B : ℤ) ^ (2 * l) < |NumberField.discr K|`, the group multiplication map
     `(t, P) ↦ t * ClassGroup.mk0 P` on `Cl(𝓞 K)[l] × splitPrimeIdealsLe K B` is injective, giving
     `Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} * Nat.card ↥(splitPrimeIdealsLe K B) ≤ NumberField.classNumber K`.
   - `imaginary_quadratic_torsion_le_minkowski_div_splitPrimes`: combines amplification with the
     Minkowski–Dedekind bound to divide `|discr K| ^ (1 / 2 + 1 / (2 * k))` by the exact split
     prime ideal count `Nat.card ↥(splitPrimeIdealsLe K B)`.
-/

set_option autoImplicit false

namespace TruthMines.ClassGroupsMinkowskiTorsionAndQuadraticCounts

open scoped Classical Finset BigOperators NumberField nonZeroDivisors Matrix

/-! ## Section 1: Trace-Matrix Integral Basis-Change Discriminant Identity and Norm Lower Bound -/

lemma not_mem_rat_range_of_not_mem_int_range {K : Type*} [Field K] [NumberField K]
    {γ : 𝓞 K} (hγ : γ ∉ Set.range (algebraMap ℤ (𝓞 K))) :
    (γ : K) ∉ Set.range (algebraMap ℚ K) := by
  rintro ⟨r, hr⟩
  have hx_int : IsIntegral ℤ (algebraMap ℚ K r) := by
    rw [hr]
    exact NumberField.RingOfIntegers.isIntegral_coe γ
  obtain ⟨p, hp_monic, hp_eval⟩ := hx_int
  have hr_int : IsIntegral ℤ r := by
    refine ⟨p, hp_monic, ?_⟩
    apply (algebraMap ℚ K).injective
    rw [map_zero, Polynomial.hom_eval₂, ← IsScalarTower.algebraMap_eq ℤ ℚ K]
    exact hp_eval
  obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hr_int
  apply hγ
  refine ⟨z, ?_⟩
  apply Subtype.ext
  change algebraMap ℤ K z = (γ : K)
  rw [IsScalarTower.algebraMap_apply ℤ ℚ K]
  exact hr

/-- **Trace-Matrix Integral Basis-Change Discriminant Identity in Quadratic Number Fields**:
For any quadratic number field `K` (`Module.finrank ℚ K = 2`) and any non-rational algebraic integer
`γ ∈ 𝓞 K \ Set.range (algebraMap ℤ (𝓞 K))`, there exists an integer matrix
`P : Matrix (Fin 2) (Fin 2) ℤ` with `P.det ≠ 0` such that
`(Algebra.trace ℤ (𝓞 K) γ) ^ 2 - 4 * Algebra.norm ℤ γ = P.det ^ 2 * NumberField.discr K`. -/
theorem trace_sq_sub_four_mul_norm_eq_det_sq_mul_discr {K : Type*} [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 2) {γ : 𝓞 K}
    (hγ : γ ∉ Set.range (algebraMap ℤ (𝓞 K))) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℤ, P.det ≠ 0 ∧
      (Algebra.trace ℤ (𝓞 K) γ) ^ 2 - 4 * Algebra.norm ℤ γ =
        P.det ^ 2 * NumberField.discr K := by
  have hγ_rat : (γ : K) ∉ Set.range (algebraMap ℚ K) :=
    not_mem_rat_range_of_not_mem_int_range hγ
  have hLin : LinearIndependent ℚ ![(1 : K), (γ : K)] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_two] at hg
    dsimp at hg
    have hg1 : g 1 = 0 := by
      by_contra hne
      apply hγ_rat
      refine ⟨-g 0 / g 1, ?_⟩
      have hsmul : algebraMap ℚ K (g 0) + (γ : K) * algebraMap ℚ K (g 1) = 0 := by
        have h0 : algebraMap ℚ K (g 0) + algebraMap ℚ K (g 1) * (γ : K) = 0 := by
          simpa [Algebra.smul_def] using hg
        rwa [mul_comm (algebraMap ℚ K (g 1))] at h0
      have hg1K : algebraMap ℚ K (g 1) ≠ 0 :=
        (map_ne_zero_iff (algebraMap ℚ K) (algebraMap ℚ K).injective).mpr hne
      rw [map_div₀, map_neg, div_eq_iff hg1K]
      calc
        -(algebraMap ℚ K (g 0))
          = -(algebraMap ℚ K (g 0) + (γ : K) * algebraMap ℚ K (g 1)) +
              (γ : K) * algebraMap ℚ K (g 1) := by ring
        _ = (γ : K) * algebraMap ℚ K (g 1) := by rw [hsmul, neg_zero, zero_add]
    have hg0 : g 0 = 0 := by
      rw [hg1, zero_smul, add_zero, Algebra.smul_def, mul_one] at hg
      exact (map_eq_zero_iff (algebraMap ℚ K) (algebraMap ℚ K).injective).mp hg
    fin_cases i
    · exact hg0
    · exact hg1
  let b_γ : Module.Basis (Fin 2) ℚ K :=
    basisOfLinearIndependentOfCardEqFinrank hLin (by simp [hd])
  have hb0 : b_γ 0 = 1 := by simp [b_γ]
  have hb1 : b_γ 1 = (γ : K) := by simp [b_γ]
  let c₀ : ℚ := b_γ.repr ((γ : K) ^ 2) 0
  let c₁ : ℚ := b_γ.repr ((γ : K) ^ 2) 1
  have hγ_sq_decomp : (γ : K) ^ 2 = c₀ • b_γ 0 + c₁ • b_γ 1 := by
    have hsum := b_γ.sum_repr ((γ : K) ^ 2)
    rw [Fin.sum_univ_two] at hsum
    exact hsum.symm
  have hM00 : Algebra.leftMulMatrix b_γ (γ : K) 0 0 = 0 := by
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    have hmul : (γ : K) * b_γ 0 = (0 : ℚ) • b_γ 0 + (1 : ℚ) • b_γ 1 := by
      rw [hb0, hb1]; simp
    rw [hmul, map_add, map_smul, map_smul, b_γ.repr_self, b_γ.repr_self]
    simp
  have hM10 : Algebra.leftMulMatrix b_γ (γ : K) 1 0 = 1 := by
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    have hmul : (γ : K) * b_γ 0 = (0 : ℚ) • b_γ 0 + (1 : ℚ) • b_γ 1 := by
      rw [hb0, hb1]; simp
    rw [hmul, map_add, map_smul, map_smul, b_γ.repr_self, b_γ.repr_self]
    simp
  have hM01 : Algebra.leftMulMatrix b_γ (γ : K) 0 1 = c₀ := by
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    have hmul : (γ : K) * b_γ 1 = c₀ • b_γ 0 + c₁ • b_γ 1 := by
      nth_rw 1 [hb1]
      rw [← sq]
      exact hγ_sq_decomp
    rw [hmul, map_add, map_smul, map_smul, b_γ.repr_self, b_γ.repr_self]
    simp
  have hM11 : Algebra.leftMulMatrix b_γ (γ : K) 1 1 = c₁ := by
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    have hmul : (γ : K) * b_γ 1 = c₀ • b_γ 0 + c₁ • b_γ 1 := by
      nth_rw 1 [hb1]
      rw [← sq]
      exact hγ_sq_decomp
    rw [hmul, map_add, map_smul, map_smul, b_γ.repr_self, b_γ.repr_self]
    simp
  have htr_γ : Algebra.trace ℚ K (γ : K) = c₁ := by
    rw [Algebra.trace_eq_matrix_trace b_γ, Matrix.trace_fin_two, hM00, hM11, zero_add]
  have hnorm_γ : Algebra.norm ℚ (γ : K) = -c₀ := by
    rw [Algebra.norm_eq_matrix_det b_γ, Matrix.det_fin_two, hM00, hM11, hM01, hM10]
    ring
  have htr_one : Algebra.trace ℚ K (1 : K) = 2 := by
    have := Algebra.trace_algebraMap (R := ℚ) (S := K) (1 : ℚ)
    rw [map_one] at this
    simpa [hd] using this
  have htr_γ2 : Algebra.trace ℚ K ((γ : K) ^ 2) = 2 * c₀ + c₁ ^ 2 := by
    rw [hγ_sq_decomp, map_add, map_smul, map_smul, hb0, hb1, htr_one, htr_γ]
    simp only [smul_eq_mul]
    ring
  have hdiscr_Q :
      Algebra.discr ℚ ⇑b_γ =
        (Algebra.trace ℚ K (γ : K)) ^ 2 - 4 * Algebra.norm ℚ (γ : K) := by
    rw [Algebra.discr_def, Matrix.det_fin_two]
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, hb0, hb1,
      mul_one, one_mul, ← sq, htr_γ, htr_γ2, hnorm_γ]
    rw [one_pow, htr_one]
    ring
  have hdiscr_Q_ne : Algebra.discr ℚ ⇑b_γ ≠ 0 :=
    Algebra.discr_not_zero_of_basis ℚ b_γ
  let v : Fin 2 → 𝓞 K := ![(1 : 𝓞 K), γ]
  have hdiscr_Z_cast : ((Algebra.discr ℤ v : ℤ) : ℚ) = Algebra.discr ℚ ⇑b_γ := by
    have htr_loc : ∀ a : 𝓞 K, ((Algebra.trace ℤ (𝓞 K) a : ℤ) : ℚ) = Algebra.trace ℚ K (a : K) :=
      fun a => (Algebra.trace_localization ℤ (ℤ⁰) (Rₘ := ℚ) (Sₘ := K) a).symm
    rw [Algebra.discr_def, Algebra.discr_def, Matrix.det_fin_two, Matrix.det_fin_two]
    push_cast
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, v, hb0, hb1,
      Matrix.cons_val_zero, Matrix.cons_val_one, htr_loc]
    push_cast
    ring
  have hdiscr_Z_eq_tr_norm :
      Algebra.discr ℤ v = (Algebra.trace ℤ (𝓞 K) γ) ^ 2 - 4 * Algebra.norm ℤ γ := by
    apply Int.cast_injective (α := ℚ)
    rw [hdiscr_Z_cast, hdiscr_Q]
    have htr_c : Algebra.trace ℚ K (γ : K) = (Algebra.trace ℤ (𝓞 K) γ : ℚ) := by
      simpa using Algebra.trace_localization ℤ (ℤ⁰) (Rₘ := ℚ) (Sₘ := K) γ
    have hnm_c : Algebra.norm ℚ (γ : K) = (Algebra.norm ℤ γ : ℚ) := by
      simpa using Algebra.norm_localization ℤ (ℤ⁰) (Rₘ := ℚ) (Sₘ := K) γ
    rw [htr_c, hnm_c]
    push_cast
    ring
  have hrank_Z : Module.finrank ℤ (𝓞 K) = 2 := by
    rw [NumberField.RingOfIntegers.rank K, hd]
  let b_Z : Module.Basis (Fin 2) ℤ (𝓞 K) := Module.finBasisOfFinrankEq ℤ (𝓞 K) hrank_Z
  let P : Matrix (Fin 2) (Fin 2) ℤ := fun i j => b_Z.repr (v i) j
  have hmulVec : (P.map ⇑(algebraMap ℤ (𝓞 K))).mulVec ⇑b_Z = v := by
    funext i
    rw [Matrix.mulVec, dotProduct]
    conv_rhs => rw [← b_Z.sum_repr (v i)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.map_apply, Algebra.smul_def]
  have hdiscr_mulVec : Algebra.discr ℤ v = P.det ^ 2 * NumberField.discr K := by
    rw [← hmulVec, Algebra.discr_of_matrix_mulVec, NumberField.discr_eq_discr K b_Z]
  have hPdet_ne : P.det ≠ 0 := by
    intro hzero
    apply hdiscr_Q_ne
    rw [← hdiscr_Z_cast, hdiscr_mulVec, hzero, zero_pow (by decide), zero_mul, Int.cast_zero]
  exact ⟨P, hPdet_ne, hdiscr_Z_eq_tr_norm.symm.trans hdiscr_mulVec⟩

/-- **Trace-Augmented Imaginary Quadratic Norm Lower Bound**:
In any imaginary quadratic number field `K` (`Module.finrank ℚ K = 2`, `NumberField.discr K < 0`),
every non-rational algebraic integer `γ ∈ 𝓞 K \ Set.range (algebraMap ℤ (𝓞 K))` satisfies
`|NumberField.discr K| + (Algebra.trace ℤ (𝓞 K) γ) ^ 2 ≤ 4 * Algebra.norm ℤ γ`. -/
theorem abs_discr_add_trace_sq_le_four_mul_norm {K : Type*} [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 2) (hneg : NumberField.discr K < 0) {γ : 𝓞 K}
    (hγ : γ ∉ Set.range (algebraMap ℤ (𝓞 K))) :
    |NumberField.discr K| + (Algebra.trace ℤ (𝓞 K) γ) ^ 2 ≤ 4 * Algebra.norm ℤ γ := by
  obtain ⟨P, hPdet_ne, hid⟩ := trace_sq_sub_four_mul_norm_eq_det_sq_mul_discr hd hγ
  have hdet_sq : (1 : ℤ) ≤ P.det ^ 2 := by
    have habs : (1 : ℤ) ≤ |P.det| := Int.one_le_abs hPdet_ne
    nlinarith [sq_abs P.det]
  have habs_discr : |NumberField.discr K| = -NumberField.discr K := abs_of_neg hneg
  rw [habs_discr]
  nlinarith

/-- Every non-rational algebraic integer `γ ∈ 𝓞 K \ ℤ` in an imaginary quadratic field satisfies
`|NumberField.discr K| ≤ 4 * Algebra.norm ℤ γ`. -/
theorem abs_discr_le_four_mul_norm_of_not_mem_int {K : Type*} [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 2) (hneg : NumberField.discr K < 0) {γ : 𝓞 K}
    (hγ : γ ∉ Set.range (algebraMap ℤ (𝓞 K))) :
    |NumberField.discr K| ≤ 4 * Algebra.norm ℤ γ := by
  have h := abs_discr_add_trace_sq_le_four_mul_norm hd hneg hγ
  nlinarith [sq_nonneg (Algebra.trace ℤ (𝓞 K) γ)]

/-! ## Section 2: Split Degree-One Prime Ideals and Unconditional Zero-Collision Modulo `Cl(𝓞 K)[l]` -/

/-- The finite set of unramified (split) degree-one prime ideals of `𝓞 K` of prime absolute norm
`≤ B` (including both prime ideals `P` and `Q` over each split rational prime `p ≤ B`). -/
def splitPrimeIdealsLe (K : Type*) [Field K] [NumberField K] (B : ℕ) :
    Set ((Ideal (𝓞 K))⁰) :=
  {P : (Ideal (𝓞 K))⁰ |
    (Ideal.absNorm (P : Ideal (𝓞 K))).Prime ∧
    Ideal.absNorm (P : Ideal (𝓞 K)) ≤ B ∧
    (P : Ideal (𝓞 K)) ^ 2 ≠ Ideal.span {((Ideal.absNorm (P : Ideal (𝓞 K)) : ℕ) : 𝓞 K)}}

theorem finite_splitPrimeIdealsLe (K : Type*) [Field K] [NumberField K] (B : ℕ) :
    (splitPrimeIdealsLe K B).Finite :=
  (Ideal.finite_setOfPred_absNorm_le₀ B).subset fun _ h => h.2.1

/-- Every split prime ideal `P ∈ splitPrimeIdealsLe K B` in a quadratic field admits a distinct
conjugate prime ideal `Q ∈ splitPrimeIdealsLe K B` (`Q ≠ P`) of the same prime norm `p` with
`P * Q = (p)` and `ClassGroup.mk0 P * ClassGroup.mk0 Q = 1`. -/
theorem exists_conjugate_of_splitPrimeIdealsLe {K : Type*} [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 2) {B : ℕ} {P : (Ideal (𝓞 K))⁰}
    (hP : P ∈ splitPrimeIdealsLe K B) :
    ∃ Q : (Ideal (𝓞 K))⁰,
      Q ∈ splitPrimeIdealsLe K B ∧
      (P : Ideal (𝓞 K)) * (Q : Ideal (𝓞 K)) =
        Ideal.span {((Ideal.absNorm (P : Ideal (𝓞 K)) : ℕ) : 𝓞 K)} ∧
      Ideal.absNorm (Q : Ideal (𝓞 K)) = Ideal.absNorm (P : Ideal (𝓞 K)) ∧
      Prime (Q : Ideal (𝓞 K)) ∧
      (Q : Ideal (𝓞 K)) ≠ (P : Ideal (𝓞 K)) ∧
      ClassGroup.mk0 P * ClassGroup.mk0 Q = 1 := by
  obtain ⟨hp, hp_le, hnot_sq⟩ := hP
  let p := Ideal.absNorm (P : Ideal (𝓞 K))
  have hp_mem : (p : 𝓞 K) ∈ (P : Ideal (𝓞 K)) := Ideal.absNorm_mem (P : Ideal (𝓞 K))
  have hPdvd : (P : Ideal (𝓞 K)) ∣ Ideal.span {(p : 𝓞 K)} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hp_mem)
  obtain ⟨Q₀, hmul⟩ := hPdvd
  have hnorm_mul : p ^ 2 = p * Ideal.absNorm Q₀ := by
    have h1 := congrArg Ideal.absNorm hmul
    rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank K, hd, map_mul] at h1
    exact h1
  have hQ_norm : Ideal.absNorm Q₀ = p := by
    have hp_pos : 0 < p := hp.pos
    nlinarith
  have hQ_ne : Q₀ ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.absNorm_bot] at hQ_norm
    exact hp.ne_zero hQ_norm.symm
  let Q : (Ideal (𝓞 K))⁰ := ⟨Q₀, mem_nonZeroDivisors_of_ne_zero hQ_ne⟩
  have hQ_prime : Prime Q₀ :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp
      (Ideal.irreducible_of_irreducible_absNorm (hQ_norm.symm ▸ hp))
  have hQ_ne_P : Q₀ ≠ (P : Ideal (𝓞 K)) := by
    intro hEq
    have hP_sq : (P : Ideal (𝓞 K)) ^ 2 = Ideal.span {(p : 𝓞 K)} := by
      rw [sq]
      nth_rw 2 [← hEq]
      exact hmul.symm
    exact hnot_sq hP_sq
  have hQ_not_sq : Q₀ ^ 2 ≠ Ideal.span {(Ideal.absNorm Q₀ : 𝓞 K)} := by
    intro hsq
    apply hQ_ne_P
    have hcancel : (P : Ideal (𝓞 K)) * Q₀ = Q₀ * Q₀ := by
      calc
        (P : Ideal (𝓞 K)) * Q₀ = Ideal.span {(p : 𝓞 K)} := hmul.symm
        _ = Ideal.span {((Ideal.absNorm Q₀ : ℕ) : 𝓞 K)} := by
            dsimp [p] at hQ_norm ⊢; rw [hQ_norm]
        _ = Q₀ ^ 2 := hsq.symm
        _ = Q₀ * Q₀ := sq Q₀
    exact (mul_right_cancel₀ hQ_ne hcancel).symm
  have hQ_mem : Q ∈ splitPrimeIdealsLe K B :=
    ⟨hQ_norm.symm ▸ hp, hQ_norm.symm ▸ hp_le, hQ_not_sq⟩
  have hclass : ClassGroup.mk0 P * ClassGroup.mk0 Q = 1 := by
    rw [← map_mul]
    have hprinc : Submodule.IsPrincipal ((P * Q : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) := by
      rw [Submodule.isPrincipal_iff]
      refine ⟨(p : 𝓞 K), ?_⟩
      change (P : Ideal (𝓞 K)) * Q₀ = Submodule.span (𝓞 K) {(p : 𝓞 K)}
      rw [Ideal.submodule_span_eq]
      exact hmul.symm
    exact (ClassGroup.mk0_eq_one_iff (P * Q).2).mpr hprinc
  exact ⟨Q, hQ_mem, hmul.symm, hQ_norm, hQ_prime, hQ_ne_P, hclass⟩

/-- Every split rational prime `p ≤ B` (witnessed by any `P ∈ splitPrimeIdealsLe K B` of norm `p`)
contributes two distinct ideals `P ≠ Q` of norm `p` to `splitPrimeIdealsLe K B`. -/
theorem split_prime_gives_two_splitPrimeIdealsLe {K : Type*} [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 2) {B p : ℕ} {P : (Ideal (𝓞 K))⁰}
    (hP : P ∈ splitPrimeIdealsLe K B) (hnorm : Ideal.absNorm (P : Ideal (𝓞 K)) = p) :
    ∃ Q : (Ideal (𝓞 K))⁰, Q ∈ splitPrimeIdealsLe K B ∧
      Ideal.absNorm (Q : Ideal (𝓞 K)) = p ∧ Q ≠ P := by
  obtain ⟨Q, hQ_mem, _, hQ_norm, _, hQ_ne_P, _⟩ :=
    exists_conjugate_of_splitPrimeIdealsLe hd hP
  refine ⟨Q, hQ_mem, hQ_norm.trans hnorm, ?_⟩
  exact fun hEq => hQ_ne_P (congrArg Subtype.val hEq)

/-- **Unconditional Zero-Collision Theorem for Split Prime Ideals Modulo `Cl(𝓞 K)[l]`**:
In any imaginary quadratic number field `K` (`Module.finrank ℚ K = 2`, `NumberField.discr K < 0`),
whenever `0 < l` and `4 * (B : ℤ) ^ (2 * l) < |NumberField.discr K|`, no two distinct split prime
ideals `P₁, P₂ ∈ splitPrimeIdealsLe K B` (not even conjugate primes over the same rational prime!)
have equal `l`-th power classes in `ClassGroup (𝓞 K)`:
`ClassGroup.mk0 P₁ ^ l = ClassGroup.mk0 P₂ ^ l → P₁ = P₂`. -/
theorem splitPrimeIdealsLe_pow_class_inj_of_lt_discr {K : Type*} [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 2) (hneg : NumberField.discr K < 0)
    {l B : ℕ} (hl : 0 < l) (hB : 4 * (B : ℤ) ^ (2 * l) < |NumberField.discr K|)
    {P₁ P₂ : (Ideal (𝓞 K))⁰}
    (hP₁ : P₁ ∈ splitPrimeIdealsLe K B) (hP₂ : P₂ ∈ splitPrimeIdealsLe K B)
    (hpow : ClassGroup.mk0 P₁ ^ l = ClassGroup.mk0 P₂ ^ l) :
    P₁ = P₂ := by
  obtain ⟨Q₁, _, hmul₁, hQ₁_norm, hQ₁_prime, hQ₁_ne_P₁, _⟩ :=
    exists_conjugate_of_splitPrimeIdealsLe hd hP₁
  obtain ⟨Q₂, _, hmul₂, hQ₂_norm, hQ₂_prime, _, hclass₂⟩ :=
    exists_conjugate_of_splitPrimeIdealsLe hd hP₂
  let p₁ := Ideal.absNorm (P₁ : Ideal (𝓞 K))
  let p₂ := Ideal.absNorm (P₂ : Ideal (𝓞 K))
  have hp₁ : p₁.Prime := hP₁.1
  have hp₂ : p₂.Prime := hP₂.1
  have hprod_class_one : ClassGroup.mk0 (P₁ ^ l * Q₂ ^ l) = 1 := by
    rw [map_mul, map_pow, map_pow, hpow, ← mul_pow, hclass₂, one_pow]
  have hprinc : Submodule.IsPrincipal
      (((P₁ ^ l * Q₂ ^ l : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K))) :=
    (ClassGroup.mk0_eq_one_iff (P₁ ^ l * Q₂ ^ l).2).mp hprod_class_one
  obtain ⟨γ, hγ_sub⟩ := (Submodule.isPrincipal_iff _).mp hprinc
  have hγ_span : Ideal.span {γ} = (P₁ : Ideal (𝓞 K)) ^ l * (Q₂ : Ideal (𝓞 K)) ^ l := by
    rw [← Ideal.submodule_span_eq]
    exact hγ_sub.symm
  have hγ_absNorm : (Algebra.norm ℤ γ).natAbs = p₁ ^ l * p₂ ^ l := by
    rw [← Ideal.absNorm_span_singleton, hγ_span, map_mul, map_pow, map_pow, hQ₂_norm]
  have hnorm_le_B : (Algebra.norm ℤ γ).natAbs ≤ B ^ (2 * l) := by
    have hmul_le : p₁ * p₂ ≤ B ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul hP₁.2.1 hP₂.2.1
    calc
      (Algebra.norm ℤ γ).natAbs = (p₁ * p₂) ^ l := by rw [hγ_absNorm, mul_pow]
      _ ≤ (B ^ 2) ^ l := Nat.pow_le_pow_left hmul_le l
      _ = B ^ (2 * l) := by rw [← pow_mul]
  have hfour_norm_lt : 4 * Algebra.norm ℤ γ < |NumberField.discr K| := by
    have hle_abs : Algebra.norm ℤ γ ≤ ((Algebra.norm ℤ γ).natAbs : ℤ) := by
      have := le_abs_self (Algebra.norm ℤ γ)
      rwa [Int.abs_eq_natAbs] at this
    have hB_int : ((Algebra.norm ℤ γ).natAbs : ℤ) ≤ (B : ℤ) ^ (2 * l) := by
      exact_mod_cast hnorm_le_B
    linarith
  have hγ_int : γ ∈ Set.range (algebraMap ℤ (𝓞 K)) := by
    by_contra hnot
    have hge := abs_discr_le_four_mul_norm_of_not_mem_int hd hneg hnot
    linarith
  obtain ⟨z, rfl⟩ := hγ_int
  let m : ℕ := z.natAbs
  have hm_span : Ideal.span {(m : 𝓞 K)} = (P₁ : Ideal (𝓞 K)) ^ l * (Q₂ : Ideal (𝓞 K)) ^ l := by
    rw [← hγ_span]
    rcases Int.natAbs_eq z with hz | hz
    · have hcast : ((z.natAbs : ℕ) : 𝓞 K) = algebraMap ℤ (𝓞 K) z := by
        nth_rw 2 [hz]
        simp
      dsimp [m]
      rw [hcast]
      rfl
    · rw [← Ideal.span_singleton_neg ((m : 𝓞 K))]
      have hcast : -((z.natAbs : ℕ) : 𝓞 K) = algebraMap ℤ (𝓞 K) z := by
        nth_rw 2 [hz]
        simp
      dsimp [m]
      rw [hcast]
      rfl
  have hm_sq : m ^ 2 = p₁ ^ l * p₂ ^ l := by
    have h1 := congrArg Ideal.absNorm hm_span
    rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank K, hd,
      map_mul, map_pow, map_pow, hQ₂_norm] at h1
    exact h1
  have hp₁_dvd_m : p₁ ∣ m := by
    have hdvd_sq : p₁ ∣ m ^ 2 := by
      rw [hm_sq]
      exact (dvd_pow_self p₁ hl.ne').trans (dvd_mul_right _ _)
    exact hp₁.dvd_of_dvd_pow hdvd_sq
  have hspan_p₁_dvd_m : Ideal.span {(p₁ : 𝓞 K)} ∣ Ideal.span {(m : 𝓞 K)} := by
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    obtain ⟨k, hk⟩ := hp₁_dvd_m
    rw [hk]
    exact ⟨(k : 𝓞 K), by push_cast; ring⟩
  have hQ₁_dvd_prod :
      (Q₁ : Ideal (𝓞 K)) ∣ (P₁ : Ideal (𝓞 K)) ^ l * (Q₂ : Ideal (𝓞 K)) ^ l := by
    have hQ₁_dvd_p₁ : (Q₁ : Ideal (𝓞 K)) ∣ Ideal.span {(p₁ : 𝓞 K)} :=
      ⟨(P₁ : Ideal (𝓞 K)), by rw [← hmul₁, mul_comm]⟩
    rw [← hm_span]
    exact hQ₁_dvd_p₁.trans hspan_p₁_dvd_m
  have hP₁_max : (P₁ : Ideal (𝓞 K)).IsMaximal :=
    (Ideal.isPrime_of_irreducible_absNorm hp₁).isMaximal
      (nonZeroDivisors.coe_ne_zero P₁)
  have hQ₁_max : (Q₁ : Ideal (𝓞 K)).IsMaximal :=
    (Ideal.isPrime_of_irreducible_absNorm (hQ₁_norm.symm ▸ hp₁)).isMaximal
      (nonZeroDivisors.coe_ne_zero Q₁)
  have hQ₂_max : (Q₂ : Ideal (𝓞 K)).IsMaximal :=
    (Ideal.isPrime_of_irreducible_absNorm (hQ₂_norm.symm ▸ hp₂)).isMaximal
      (nonZeroDivisors.coe_ne_zero Q₂)
  have hQ₁_eq_Q₂ : (Q₁ : Ideal (𝓞 K)) = (Q₂ : Ideal (𝓞 K)) := by
    rcases hQ₁_prime.dvd_or_dvd hQ₁_dvd_prod with h1 | h2
    · have hle : (P₁ : Ideal (𝓞 K)) ≤ (Q₁ : Ideal (𝓞 K)) :=
        Ideal.dvd_iff_le.mp (hQ₁_prime.dvd_of_dvd_pow h1)
      have hEq : (P₁ : Ideal (𝓞 K)) = (Q₁ : Ideal (𝓞 K)) :=
        hP₁_max.eq_of_le hQ₁_max.ne_top hle
      exact False.elim (hQ₁_ne_P₁ hEq.symm)
    · have hle : (Q₂ : Ideal (𝓞 K)) ≤ (Q₁ : Ideal (𝓞 K)) :=
        Ideal.dvd_iff_le.mp (hQ₁_prime.dvd_of_dvd_pow h2)
      exact (hQ₂_max.eq_of_le hQ₁_max.ne_top hle).symm
  have hp₁_eq_p₂ : Ideal.absNorm (P₁ : Ideal (𝓞 K)) = Ideal.absNorm (P₂ : Ideal (𝓞 K)) := by
    rw [← hQ₁_norm, hQ₁_eq_Q₂, hQ₂_norm]
  have hmul_eq : (P₁ : Ideal (𝓞 K)) * (Q₁ : Ideal (𝓞 K)) =
      (P₂ : Ideal (𝓞 K)) * (Q₁ : Ideal (𝓞 K)) := by
    rw [hmul₁, hp₁_eq_p₂, ← hmul₂, hQ₁_eq_Q₂]
  apply Subtype.ext
  exact mul_right_cancel₀ (nonZeroDivisors.coe_ne_zero Q₁) hmul_eq

/-! ## Section 3: Ellenberg–Venkatesh `l`-Torsion Amplification Inequality -/

/-- **Ellenberg–Venkatesh `l`-Torsion Amplification Inequality**:
For every imaginary quadratic number field `K` (`Module.finrank ℚ K = 2`, `NumberField.discr K < 0`),
every `0 < l`, and every norm cutoff `B` with `4 * (B : ℤ) ^ (2 * l) < |NumberField.discr K|`,
the multiplication map `(t, P) ↦ t * ClassGroup.mk0 P` from
`{c : ClassGroup (𝓞 K) // c ^ l = 1} × ↥(splitPrimeIdealsLe K B)` into `ClassGroup (𝓞 K)` is
injective, yielding the unconditional bound
`Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} * Nat.card ↥(splitPrimeIdealsLe K B) ≤ NumberField.classNumber K`. -/
theorem ellenberg_venkatesh_torsion_mul_splitPrimes_le_classNumber
    {K : Type*} [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 2) (hneg : NumberField.discr K < 0)
    {l B : ℕ} (hl : 0 < l) (hB : 4 * (B : ℤ) ^ (2 * l) < |NumberField.discr K|) :
    Function.Injective
      (fun x : {c : ClassGroup (𝓞 K) // c ^ l = 1} × ↥(splitPrimeIdealsLe K B) =>
        x.1.1 * ClassGroup.mk0 x.2.1) ∧
    Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} * Nat.card ↥(splitPrimeIdealsLe K B) ≤
      NumberField.classNumber K := by
  let Φ : {c : ClassGroup (𝓞 K) // c ^ l = 1} × ↥(splitPrimeIdealsLe K B) →
      ClassGroup (𝓞 K) := fun x => x.1.1 * ClassGroup.mk0 x.2.1
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨t₁, P₁⟩ ⟨t₂, P₂⟩ hEq
    dsimp [Φ] at hEq
    have hpow : ClassGroup.mk0 P₁.1 ^ l = ClassGroup.mk0 P₂.1 ^ l := by
      have hp := congrArg (· ^ l) hEq
      rw [mul_pow, mul_pow, t₁.2, t₂.2, one_mul, one_mul] at hp
      exact hp
    have hP_eq : P₁.1 = P₂.1 :=
      splitPrimeIdealsLe_pow_class_inj_of_lt_discr hd hneg hl hB P₁.2 P₂.2 hpow
    have hP_sub : P₁ = P₂ := Subtype.ext hP_eq
    subst hP_sub
    have ht_eq : t₁.1 = t₂.1 := mul_right_cancel hEq
    exact Prod.ext (Subtype.ext ht_eq) rfl
  refine ⟨hΦ_inj, ?_⟩
  have : Finite ↥(splitPrimeIdealsLe K B) := finite_splitPrimeIdealsLe K B
  let _ : Fintype {c : ClassGroup (𝓞 K) // c ^ l = 1} := Fintype.ofFinite _
  let _ : Fintype ↥(splitPrimeIdealsLe K B) := Fintype.ofFinite _
  unfold NumberField.classNumber
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Fintype.card_prod]
  exact Fintype.card_le_of_injective Φ hΦ_inj

/-- **Combined Minkowski–Ellenberg–Venkatesh Sub-Convexity Bound via Split-Prime Amplification**:
In any imaginary quadratic number field `K` (`Module.finrank ℚ K = 2`, `NumberField.discr K < 0`),
whenever `0 < k`, `0 < l`, `4 * (B : ℤ) ^ (2 * l) < |NumberField.discr K|`, and at least one split
prime ideal has norm `≤ B` (`0 < Nat.card ↥(splitPrimeIdealsLe K B)`),
`#Cl(𝓞 K)[l] ≤ minkowskiDedekindConst 2 k * |discr K| ^ (1 / 2 + 1 / (2 * k)) / #splitPrimeIdealsLe K B`. -/
theorem imaginary_quadratic_torsion_le_minkowski_div_splitPrimes
    {K : Type*} [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 2) (hneg : NumberField.discr K < 0)
    {k l B : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hB : 4 * (B : ℤ) ^ (2 * l) < |NumberField.discr K|)
    (hpos : 0 < Nat.card ↥(splitPrimeIdealsLe K B)) :
    (Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} : ℝ) ≤
      (minkowskiDedekindConst 2 k : ℝ) *
        |(NumberField.discr K : ℝ)| ^ (1 / 2 + 1 / (2 * (k : ℝ))) /
        (Nat.card ↥(splitPrimeIdealsLe K B) : ℝ) := by
  have hamp := (ellenberg_venkatesh_torsion_mul_splitPrimes_le_classNumber hd hneg hl hB).2
  have hamp_real :
      (Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} : ℝ) *
        (Nat.card ↥(splitPrimeIdealsLe K B) : ℝ) ≤
        (NumberField.classNumber K : ℝ) := by
    exact_mod_cast hamp
  have hmink := classNumber_le_minkowski_dedekind_subpoly K hk
  rw [hd] at hmink
  have hS_pos : (0 : ℝ) < (Nat.card ↥(splitPrimeIdealsLe K B) : ℝ) := by
    exact_mod_cast hpos
  rw [le_div_iff₀ hS_pos]
  exact hamp_real.trans hmink

end TruthMines.ClassGroupsMinkowskiTorsionAndQuadraticCounts
