module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.RingTheory.Discriminant
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TruthMines.Core.NumberTheory.EuclideanNumberFields.UniverseTransfer

/-!
# Classification of Euclidean Rings of Algebraic Integers in the Finite-Unit-Group Regime

This module proves `exists_euclideanDomain_of_not_infinite_units_iff`: for every algebraic number
field `K` whose ring of integers `𝓞 K` has finitely many units (`¬ Infinite (𝓞 K)ˣ`),
`(∃ E : EuclideanDomain (𝓞 K), E.toCommRing = (inferInstance : CommRing (𝓞 K)))` (equivalently
`IsEuclideanDomain (𝓞 K)`) holds if and only if `(NumberField.discr K).natAbs ≤ 11`.

## Proof Outline

1. **Dirichlet Unit-Rank Dichotomy (`finrank_one_or_imag_quad_of_not_infinite_units`)**:
   If `2 ≤ Fintype.card (InfinitePlace K)`, `NumberField.Units.dirichletUnitTheorem.exists_unit`
   produces a unit `u : (𝓞 K)ˣ` with `0 < w₂ u < 1` at a second infinite place `w₂ ≠ w₁`, making
   `n ↦ u ^ n` injective and `(𝓞 K)ˣ` infinite. Hence `¬ Infinite (𝓞 K)ˣ` forces
   `Fintype.card (InfinitePlace K) ≤ 1`, i.e., either `Module.finrank ℚ K = 1` (`K ≃ₐ[ℚ] ℚ`,
   `𝓞 K ≃+* ℤ`, `discr K = 1`) or `Module.finrank ℚ K = 2 ∧ nrRealPlaces K = 0`.
2. **Motzkin Stagnation Obstruction (`not_isEuclideanDomain_of_units_pm_one_of_absNorm_ge_four`)**:
   Whenever every unit of `𝓞 K` is `±1` and every nonzero non-unit `b ∈ 𝓞 K` has
   `4 ≤ Ideal.absNorm (Ideal.span {b})`, the first Motzkin stage `motzkinSet (𝓞 K) 1 = {0, 1, -1}`
   has at most `3` elements and therefore cannot surject onto `𝓞 K ⧸ Ideal.span {b}` for any
   nonzero non-unit `b`. By induction `motzkinSet (𝓞 K) n ⊆ {0, 1, -1}` for all `n`, excluding `2`
   and refuting `IsEuclideanDomain (𝓞 K)` for *every* candidate Euclidean function.
3. **Imaginary Quadratic Integral Basis, Discriminant, and Norm-Euclideanity**:
   Every field `K` with `Module.finrank ℚ K = 2` and `nrRealPlaces K = 0` contains `ω ∈ 𝓞 K` with
   `ω ^ 2 = -(m : K)` for a positive squarefree integer `m : ℕ`:
   - When `m % 4 ≠ 3`, `𝓞 K` has `ℤ`-basis `{1, ω}` and `(discr K).natAbs = 4 * m` (norm-Euclidean
     for `m ∈ {1, 2}`, Motzkin-stagnant for `m ≥ 4`).
   - When `m % 4 = 3`, `𝓞 K` has `ℤ`-basis `{1, (1 + ω) / 2}` and `(discr K).natAbs = m`
     (norm-Euclidean for `m ∈ {3, 7, 11}`, Motzkin-stagnant for `m ≥ 15`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EuclideanNumberFields

open scoped Classical Matrix IntermediateField
open NumberField NumberField.InfinitePlace Polynomial Module

/-! ## Section 1: Unit-Rank Zero Dichotomy and Motzkin Stagnation -/

/-- If `¬ Infinite (𝓞 K)ˣ`, then `K` has at most one infinite place, so either
`Module.finrank ℚ K = 1` or `Module.finrank ℚ K = 2 ∧ nrRealPlaces K = 0`. -/
lemma finrank_one_or_imag_quad_of_not_infinite_units (K : Type*) [Field K] [NumberField K]
    (hfin : ¬ Infinite (𝓞 K)ˣ) :
    Module.finrank ℚ K = 1 ∨ (Module.finrank ℚ K = 2 ∧ nrRealPlaces K = 0) := by
  have hcard_le : Fintype.card (InfinitePlace K) ≤ 1 := by
    by_contra hgt
    push Not at hgt
    let w₁ : InfinitePlace K := NumberField.Units.dirichletUnitTheorem.w₀ (K := K)
    have hex_ne : ∃ w₂ : InfinitePlace K, w₂ ≠ w₁ := by
      have : Nontrivial (InfinitePlace K) := Fintype.one_lt_card_iff_nontrivial.mp hgt
      exact exists_ne w₁
    obtain ⟨w₂, hw₂⟩ := hex_ne
    obtain ⟨u, hu⟩ := NumberField.Units.dirichletUnitTheorem.exists_unit K w₁
    have hlog_lt : Real.log (w₂ (u : K)) < 0 := hu w₂ hw₂
    have hu_ne : (algebraMap (𝓞 K) K) u ≠ 0 :=
      (map_ne_zero_iff (algebraMap (𝓞 K) K) (RingOfIntegers.coe_injective)).mpr u.ne_zero
    have hw_pos : 0 < w₂ (u : K) := InfinitePlace.pos_iff.mpr hu_ne
    have hw_lt_one : w₂ (u : K) < 1 := by
      have hexp := Real.exp_lt_exp.mpr hlog_lt
      rwa [Real.exp_log hw_pos, Real.exp_zero] at hexp
    have hinj : Function.Injective (fun n : ℕ => u ^ n) := by
      intro a b hab
      dsimp only at hab
      have hval : (w₂ (u : K)) ^ a = (w₂ (u : K)) ^ b := by
        have h1 : w₂ (((u ^ a : (𝓞 K)ˣ) : K)) = (w₂ (u : K)) ^ a := by
          simp [Units.val_pow_eq_pow_val]
        have h2 : w₂ (((u ^ b : (𝓞 K)ˣ) : K)) = (w₂ (u : K)) ^ b := by
          simp [Units.val_pow_eq_pow_val]
        rw [← h1, ← h2, hab]
      exact (pow_right_strictAnti₀ hw_pos hw_lt_one).injective hval
    exact hfin (Infinite.of_injective _ hinj)
  have hplaces := card_eq_nrRealPlaces_add_nrComplexPlaces (K := K)
  have hdeg := card_add_two_mul_card_eq_rank (K := K)
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  omega

/-- **Motzkin Stagnation Lemma**: if `(𝓞 K)ˣ = {±1}` and every nonzero non-unit `b ∈ 𝓞 K` has
`4 ≤ Ideal.absNorm (Ideal.span {b})`, then `motzkinSet (𝓞 K) n ⊆ {0, 1, -1}` for all `n : ℕ`, so
`𝓞 K` is not a Euclidean domain for any function `φ : 𝓞 K → ℕ`. -/
lemma not_isEuclideanDomain_of_units_pm_one_of_absNorm_ge_four
    {K : Type*} [Field K] [NumberField K]
    (hunits : ∀ u : 𝓞 K, IsUnit u → u = 1 ∨ u = -1)
    (hnorm : ∀ b : 𝓞 K, b ≠ 0 → ¬ IsUnit b → 4 ≤ Ideal.absNorm (Ideal.span ({b} : Set (𝓞 K)))) :
    ¬ IsEuclideanDomain (𝓞 K) := by
  let S : Finset (𝓞 K) := {0, 1, -1}
  have hS_card : S.card ≤ 3 := by
    calc
      S.card ≤ ({1, -1} : Finset (𝓞 K)).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({(-1 : 𝓞 K)} : Finset (𝓞 K)).card + 1 + 1 := by
          gcongr; exact Finset.card_insert_le _ _
      _ = 3 := by simp
  have hstag : ∀ n : ℕ, motzkinSet (𝓞 K) n ⊆ (S : Set (𝓞 K)) := by
    intro n
    induction n with
    | zero =>
      intro x hx
      rw [mem_motzkinSet_zero.mp hx]
      simp [S]
    | succ n ih =>
      intro b hb
      rcases hb with hprev | ⟨hb_ne, hrep⟩
      · exact ih hprev
      · by_cases hbu : IsUnit b
        · rcases hunits b hbu with rfl | rfl <;> simp [S]
        · exfalso
          let mkQ : 𝓞 K → 𝓞 K ⧸ Ideal.span ({b} : Set (𝓞 K)) :=
            Ideal.Quotient.mk (Ideal.span ({b} : Set (𝓞 K)))
          have hsurj_S : Set.univ ⊆ (S.image mkQ : Set (𝓞 K ⧸ Ideal.span ({b} : Set (𝓞 K)))) := by
            intro q _
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
            obtain ⟨r, hr_mem, hdvd⟩ := hrep a
            have hrS : r ∈ S := ih hr_mem
            have hmk_eq : mkQ a = mkQ r := by
              rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
              exact hdvd
            rw [Finset.mem_coe]
            change mkQ a ∈ S.image mkQ
            rw [hmk_eq]
            exact Finset.mem_image_of_mem mkQ hrS
          have hfinQ : Finite (𝓞 K ⧸ Ideal.span ({b} : Set (𝓞 K))) :=
            finite_quotient_span_singleton_ringOfIntegers b hb_ne
          let _ : Fintype (𝓞 K ⧸ Ideal.span ({b} : Set (𝓞 K))) := Fintype.ofFinite _
          have hcardQ : Nat.card (𝓞 K ⧸ Ideal.span ({b} : Set (𝓞 K))) ≤ 3 := by
            rw [Nat.card_eq_fintype_card]
            calc
              Fintype.card (𝓞 K ⧸ Ideal.span ({b} : Set (𝓞 K)))
                = (Finset.univ : Finset (𝓞 K ⧸ Ideal.span ({b} : Set (𝓞 K)))).card := rfl
              _ ≤ (S.image mkQ).card := Finset.card_le_card fun q _ =>
                    Finset.mem_coe.mp (hsurj_S trivial)
              _ ≤ S.card := Finset.card_image_le
              _ ≤ 3 := hS_card
          have hge4 : 4 ≤ Nat.card (𝓞 K ⧸ Ideal.span ({b} : Set (𝓞 K))) := by
            simpa only [Ideal.absNorm_apply, Submodule.cardQuot_apply] using hnorm b hb_ne hbu
          omega
  intro hE
  have hcover := (isEuclideanDomain_ringOfIntegers_iff_forall_mem_motzkinSet K).mp hE
  obtain ⟨n, hn⟩ := hcover (2 : 𝓞 K)
  have h2S : (2 : 𝓞 K) ∈ (S : Set (𝓞 K)) := hstag n hn
  simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at h2S
  rcases h2S with h0 | h1 | hm1
  · have h := congrArg (algebraMap (𝓞 K) K) h0
    simp only [map_ofNat, map_zero] at h
    norm_num at h
  · have h := congrArg (algebraMap (𝓞 K) K) h1
    simp only [map_ofNat, map_one] at h
    norm_num at h
  · have h := congrArg (algebraMap (𝓞 K) K) hm1
    simp only [map_ofNat, map_neg, map_one] at h
    norm_num at h

/-- The rational integers `ℤ` satisfy `IsEuclideanDomain ℤ`. -/
lemma isEuclideanDomain_int : IsEuclideanDomain ℤ := by
  refine ⟨inferInstance, Int.natAbs, fun a b hb => ⟨a / b, a % b, (Int.mul_ediv_add_emod a b).symm, ?_⟩⟩
  by_cases hr : a % b = 0
  · exact Or.inl hr
  · right
    have h1 : 0 ≤ a % b := Int.emod_nonneg a hb
    have h2 : a % b < |b| := Int.emod_lt_abs a hb
    have hcast : (((a % b).natAbs : ℕ) : ℤ) < ((b.natAbs : ℕ) : ℤ) := by
      rwa [Int.natAbs_of_nonneg h1, Int.natCast_natAbs]
    exact Int.ofNat_lt.mp hcast

/-- In degree `1` (`Module.finrank ℚ K = 1`), `𝓞 K ≃+* ℤ` is Euclidean and `(discr K).natAbs = 1`. -/
lemma degree_one_euclidean_and_discr (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 1) :
    IsEuclideanDomain (𝓞 K) ∧ (NumberField.discr K).natAbs ≤ 11 := by
  let f : ℚ →ₐ[ℚ] K := Algebra.ofId ℚ K
  have hbij : Function.Bijective f := by
    have hbij_lin : Function.Bijective f.toLinearMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [Module.finrank_self, hdeg])).mp f.injective
      |> fun hsurj => ⟨f.injective, hsurj⟩
    exact hbij_lin
  let e : ℚ ≃ₐ[ℚ] K := AlgEquiv.ofBijective f hbij
  have hdiscr : NumberField.discr K = 1 := by
    rw [← NumberField.discr_eq_discr_of_algEquiv ℚ e, Rat.numberField_discr]
  let e𝓞 : 𝓞 K ≃+* ℤ :=
    (RingOfIntegers.mapRingEquiv e.symm.toRingEquiv).trans Rat.ringOfIntegersEquiv
  exact ⟨(isEuclideanDomain_iff_of_ringEquiv e𝓞).mpr isEuclideanDomain_int, by simp [hdiscr]⟩

/-! ## Section 2: Imaginary Quadratic Generator `ω ^ 2 = -m` (`Squarefree m`) -/

/-- Monic quadratic integer polynomial decomposition. -/
private lemma monic_natDegree_two_eq {P : ℤ[X]} (hmon : P.Monic) (hdeg : P.natDegree = 2) :
    P = X ^ 2 + C (P.coeff 1) * X + C (P.coeff 0) := by
  ext n
  rcases n with _ | _ | _ | n
  · simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  · simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  · have h2 : P.coeff 2 = 1 := by
      rw [← hdeg]
      exact hmon.leadingCoeff
    simp only [h2, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  · have hgt : P.natDegree < n + 3 := by omega
    simp only [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Polynomial.coeff_add,
      Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num

/-- Every field `K` with `Module.finrank ℚ K = 2` and `nrRealPlaces K = 0` admits `ω : K` and a
positive squarefree natural number `m` such that `ω ^ 2 = -(m : K)`. -/
lemma exists_imag_quad_gen (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) (hreal : nrRealPlaces K = 0) :
    ∃ (m : ℕ) (ω : K), 0 < m ∧ Squarefree m ∧ ω ^ 2 = -(m : K) := by
  have hex_nonrat : ∃ y₀ : 𝓞 K, (y₀ : K) ∉ Set.range (algebraMap ℚ K) := by
    by_contra hall
    push Not at hall
    let b₀ := NumberField.integralBasis K
    have hrange : Set.range b₀ ⊆ (LinearMap.range (Algebra.ofId ℚ K).toLinearMap : Set K) := by
      rintro _ ⟨i, rfl⟩
      rw [NumberField.integralBasis_apply]
      obtain ⟨q, hq⟩ := hall (RingOfIntegers.basis K i)
      exact ⟨q, hq⟩
    have htop : (⊤ : Submodule ℚ K) ≤ LinearMap.range (Algebra.ofId ℚ K).toLinearMap := by
      rw [← b₀.span_eq]
      exact Submodule.span_le.mpr hrange
    have hle1 : Module.finrank ℚ K ≤ 1 := by
      calc
        Module.finrank ℚ K = Module.finrank ℚ (⊤ : Submodule ℚ K) := (finrank_top ℚ K).symm
        _ ≤ Module.finrank ℚ (LinearMap.range (Algebra.ofId ℚ K).toLinearMap) :=
            Submodule.finrank_mono htop
        _ ≤ Module.finrank ℚ ℚ := LinearMap.finrank_range_le _
        _ = 1 := Module.finrank_self ℚ
    omega
  obtain ⟨y₀, hy₀⟩ := hex_nonrat
  have hint_Z : IsIntegral ℤ (y₀ : K) := RingOfIntegers.isIntegral_coe y₀
  have hint_Q : IsIntegral ℚ (y₀ : K) := Algebra.IsIntegral.isIntegral (y₀ : K)
  let P : ℤ[X] := minpoly ℤ (y₀ : K)
  have hP_map : minpoly ℚ (y₀ : K) = P.map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint_Z
  have hfin_adj : Module.finrank ℚ ℚ⟮(y₀ : K)⟯ = (minpoly ℚ (y₀ : K)).natDegree :=
    IntermediateField.adjoin.finrank hint_Q
  have hmul_deg := Module.finrank_mul_finrank ℚ ℚ⟮(y₀ : K)⟯ K
  have hadj_pos : 0 < Module.finrank ℚ ℚ⟮(y₀ : K)⟯ := Module.finrank_pos
  have hadj_ne_one : (minpoly ℚ (y₀ : K)).natDegree ≠ 1 := by
    intro h1
    have hmonQ : (minpoly ℚ (y₀ : K)).Monic := minpoly.monic hint_Q
    have hlin : minpoly ℚ (y₀ : K) = X + C ((minpoly ℚ (y₀ : K)).coeff 0) := by
      have h := Polynomial.eq_X_add_C_of_natDegree_le_one h1.le
      have hlead : (minpoly ℚ (y₀ : K)).coeff 1 = 1 := by
        rw [← h1]
        exact hmonQ.leadingCoeff
      nth_rw 1 [h]
      rw [hlead, C_1, one_mul]
    have haev := minpoly.aeval ℚ (y₀ : K)
    rw [hlin] at haev
    simp only [map_add, aeval_X, aeval_C] at haev
    apply hy₀
    refine ⟨-(minpoly ℚ (y₀ : K)).coeff 0, ?_⟩
    rw [map_neg]
    linear_combination -haev
  have hdegQ : (minpoly ℚ (y₀ : K)).natDegree = 2 := by
    have : Module.finrank ℚ ℚ⟮(y₀ : K)⟯ ≤ 2 := by
      have hpos2 : 0 < Module.finrank ℚ⟮(y₀ : K)⟯ K := Module.finrank_pos
      nlinarith
    omega
  have hP_mon : P.Monic := minpoly.monic hint_Z
  have hP_deg : P.natDegree = 2 := by
    have hmap_deg : (P.map (algebraMap ℤ ℚ)).natDegree = P.natDegree :=
      hP_mon.natDegree_map (algebraMap ℤ ℚ)
    rw [← hmap_deg, ← hP_map, hdegQ]
  let a : ℤ := P.coeff 1
  let b : ℤ := P.coeff 0
  have hP_eq : P = X ^ 2 + C a * X + C b := monic_natDegree_two_eq hP_mon hP_deg
  have hy_eq : (y₀ : K) ^ 2 + (a : K) * (y₀ : K) + (b : K) = 0 := by
    have haev := minpoly.aeval ℤ (y₀ : K)
    change aeval (y₀ : K) P = 0 at haev
    rw [hP_eq] at haev
    simpa [a, b] using haev
  let z₀ : K := 2 * (y₀ : K) + (a : K)
  let D₀ : ℤ := a ^ 2 - 4 * b
  have hz₀_sq : z₀ ^ 2 = (D₀ : K) := by
    dsimp [z₀, D₀]
    push_cast
    linear_combination 4 * hy_eq
  have hD₀_ne : D₀ ≠ 0 := by
    intro h0
    have hz0 : z₀ = 0 := sq_eq_zero_iff.mp (by simpa [h0] using hz₀_sq)
    apply hy₀
    refine ⟨-(a : ℚ) / 2, ?_⟩
    simp only [map_div₀, map_neg, map_intCast, map_ofNat]
    have h2 : (2 : K) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h2
    calc
      2 * (-(a : K) / 2) = -(a : K) := by ring
      _ = 2 * (y₀ : K) := by dsimp [z₀] at hz0; linear_combination -hz0
  have hD₀_neg : D₀ < 0 := by
    by_contra hnn
    push Not at hnn
    have hD₀_pos : 0 < D₀ := lt_of_le_of_ne hnn hD₀_ne.symm
    have hD₀_real_nn : (0 : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast hD₀_pos.le
    let r : ℝ := Real.sqrt (D₀ : ℝ)
    have hr_sq : r ^ 2 = (D₀ : ℝ) := Real.sq_sqrt hD₀_real_nn
    let ρ : ℝ := (-(a : ℝ) + r) / 2
    have hρ_root : aeval ρ (minpoly ℚ (y₀ : K)) = 0 := by
      rw [hP_map, hP_eq]
      simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_X,
        eq_intCast, Polynomial.map_intCast, map_add, map_pow, map_mul, aeval_X, map_intCast]
      have hcalc : 4 * (ρ ^ 2 + (a : ℝ) * ρ + (b : ℝ)) = r ^ 2 - (D₀ : ℝ) := by
        dsimp [ρ, D₀]
        push_cast
        ring
      linarith
    have hadj_top : ℚ⟮(y₀ : K)⟯ = ⊤ := by
      apply IntermediateField.toSubalgebra_injective
      apply Subalgebra.toSubmodule_injective
      exact Submodule.eq_top_of_finrank_eq (by
        change Module.finrank ℚ ℚ⟮(y₀ : K)⟯ = Module.finrank ℚ K
        omega)
    let pb_adj : PowerBasis ℚ ℚ⟮(y₀ : K)⟯ := IntermediateField.adjoin.powerBasis hint_Q
    let e_top : ℚ⟮(y₀ : K)⟯ ≃ₐ[ℚ] K :=
      (IntermediateField.equivOfEq hadj_top).trans IntermediateField.topEquiv
    let pb : PowerBasis ℚ K := pb_adj.map e_top
    have hpb_gen : pb.gen = (y₀ : K) := by
      simp [pb, pb_adj, e_top]
    let ψ : K →ₐ[ℚ] ℝ := pb.lift ρ (by rwa [hpb_gen])
    let φ : K →+* ℂ := Complex.ofRealHom.comp ψ.toRingHom
    have hφ_real : ComplexEmbedding.IsReal φ := by
      ext x
      simp [φ]
    let w_real : {w : InfinitePlace K // IsReal w} := InfinitePlace.mkReal ⟨φ, hφ_real⟩
    have hcard_pos : 0 < nrRealPlaces K := Fintype.card_pos_iff.mpr ⟨w_real⟩
    omega
  have hpos_nat : 0 < (-D₀).toNat := by omega
  obtain ⟨m, s, hm_pos, hs_pos, hsm, hsqf⟩ := Nat.sq_mul_squarefree_of_pos hpos_nat
  have hD₀_eq : D₀ = -((s : ℤ) ^ 2 * (m : ℤ)) := by
    have hnat : ((-D₀).toNat : ℤ) = -D₀ := Int.toNat_of_nonneg (by omega)
    have hcast : ((s ^ 2 * m : ℕ) : ℤ) = -D₀ := by rw [hsm, hnat]
    push_cast at hcast
    linarith
  have hs_ne : (s : K) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
  refine ⟨m, z₀ / (s : K), hm_pos, hsqf, ?_⟩
  rw [div_pow, hz₀_sq, hD₀_eq]
  push_cast
  field_simp [hs_ne]

/-! ## Section 3: Trace, Norm, Integrality, and Discriminant of `ℚ(√-m)` -/

/-- Nearest-integer rounding in `ℚ`: for every `u : ℚ`, `⌊u + 1/2⌋` lies within `1/2` of `u`,
so `(u - ⌊u + 1/2⌋) ^ 2 ≤ 1 / 4`. -/
private lemma sub_floor_add_half_sq_le (u : ℚ) :
    (u - (⌊u + 1 / 2⌋ : ℚ)) ^ 2 ≤ 1 / 4 := by
  set p : ℤ := ⌊u + 1 / 2⌋
  have h1 : (p : ℚ) ≤ u + 1 / 2 := Int.floor_le (u + 1 / 2)
  have h2 : u + 1 / 2 < (p : ℚ) + 1 := Int.lt_floor_add_one (u + 1 / 2)
  nlinarith

/-- Parity constraint from `4 ∣ A ^ 2 + m * B ^ 2` for squarefree `m`. -/
private lemma parity_of_four_dvd_sq_add_mul_sq {m : ℕ} (hsqf : Squarefree m) {A B : ℤ}
    (hdvd : (4 : ℤ) ∣ A ^ 2 + (m : ℤ) * B ^ 2) :
    (m % 4 ≠ 3 → (2 : ℤ) ∣ A ∧ (2 : ℤ) ∣ B) ∧
      (m % 4 = 3 → (2 : ℤ) ∣ (A - B)) := by
  have hnot4 : ¬ (4 ∣ m) := by
    intro h4
    have h22 : 2 * 2 ∣ m := h4
    exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) (dvd_refl 2) (dvd_refl 2)
      (Nat.isUnit_iff.mp (hsqf 2 h22) |> fun h => by omega)
  have hsq_mod : ∀ X : ℤ, X ^ 2 % 4 = (X % 2) ^ 2 := by
    intro X
    have hdecomp : X = 2 * (X / 2) + X % 2 := (Int.mul_ediv_add_emod X 2).symm
    have hrem : X % 2 = 0 ∨ X % 2 = 1 := by omega
    rcases hrem with hr | hr
    · have : X ^ 2 = 4 * (X / 2) ^ 2 := by
        calc X ^ 2 = (2 * (X / 2) + X % 2) ^ 2 := by rw [← hdecomp]
        _ = 4 * (X / 2) ^ 2 := by rw [hr]; ring
      rw [this, hr]; omega
    · have : X ^ 2 = 4 * ((X / 2) ^ 2 + X / 2) + 1 := by
        calc X ^ 2 = (2 * (X / 2) + X % 2) ^ 2 := by rw [← hdecomp]
        _ = 4 * ((X / 2) ^ 2 + X / 2) + 1 := by rw [hr]; ring
      rw [this, hr]; omega
  have hA4 := hsq_mod A
  have hB4 := hsq_mod B
  have hm4 : m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  have hmod0 : (A ^ 2 + (m : ℤ) * B ^ 2) % 4 = 0 := Int.emod_eq_zero_of_dvd hdvd
  have hsum_mod : (A ^ 2 % 4 + ((m : ℤ) % 4) * (B ^ 2 % 4)) % 4 = 0 := by
    calc
      (A ^ 2 % 4 + ((m : ℤ) % 4) * (B ^ 2 % 4)) % 4
        = (A ^ 2 % 4 % 4 + ((m : ℤ) % 4) * (B ^ 2 % 4) % 4) % 4 := by rw [← Int.add_emod]
      _ = (A ^ 2 + (m : ℤ) * B ^ 2) % 4 := by
          rw [Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]
      _ = 0 := hmod0
  rw [hA4, hB4] at hsum_mod
  have hA2 : A % 2 = 0 ∨ A % 2 = 1 := by omega
  have hB2 : B % 2 = 0 ∨ B % 2 = 1 := by omega
  constructor
  · intro hne3
    rcases hm4 with hm | hm | hm
    · have hmZ : (m : ℤ) % 4 = 1 := by omega
      rw [hmZ] at hsum_mod
      rcases hA2 with hA | hA <;> rcases hB2 with hB | hB <;> simp [hA, hB] at hsum_mod
      exact ⟨Int.dvd_of_emod_eq_zero hA, Int.dvd_of_emod_eq_zero hB⟩
    · have hmZ : (m : ℤ) % 4 = 2 := by omega
      rw [hmZ] at hsum_mod
      rcases hA2 with hA | hA <;> rcases hB2 with hB | hB <;> simp [hA, hB] at hsum_mod
      exact ⟨Int.dvd_of_emod_eq_zero hA, Int.dvd_of_emod_eq_zero hB⟩
    · exact False.elim (hne3 hm)
  · intro heq3
    have hmZ : (m : ℤ) % 4 = 3 := by omega
    rw [hmZ] at hsum_mod
    rcases hA2 with hA | hA <;> rcases hB2 with hB | hB <;> simp [hA, hB] at hsum_mod
    · omega
    · omega

/-- The `ℚ`-basis `![1, ω]` of `K` when `Module.finrank ℚ K = 2` and `ω ^ 2 = -m` (`0 < m`). -/
private noncomputable def imagQuadQBasis {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) {m : ℕ} {ω : K} (hm_pos : 0 < m)
    (hω_sq : ω ^ 2 = -(m : K)) :
    Basis (Fin 2) ℚ K := by
  have hli : LinearIndependent ℚ ![(1 : K), ω] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    have hc1 : c 1 = 0 := by
      by_contra hne
      have hω_rat : ω = algebraMap ℚ K (-c 0 / c 1) := by
        have h1 : (c 1 : K) * ω = -(c 0 : K) := by
          have hc' : (c 0 : K) + (c 1 : K) * ω = 0 := by
            simpa [Algebra.smul_def] using hc
          linear_combination hc'
        have hc1K : (c 1 : K) ≠ 0 := by exact_mod_cast hne
        calc
          ω = (-(c 0 : K)) / (c 1 : K) := (eq_div_iff hc1K).mpr (by linear_combination h1)
          _ = algebraMap ℚ K (-c 0 / c 1) := by
            simp [map_div₀, map_neg]
      have hsq : algebraMap ℚ K ((-c 0 / c 1) ^ 2) = algebraMap ℚ K (-(m : ℚ)) := by
        calc
          algebraMap ℚ K ((-c 0 / c 1) ^ 2) = ω ^ 2 := by rw [map_pow, ← hω_rat]
          _ = -(m : K) := hω_sq
          _ = algebraMap ℚ K (-(m : ℚ)) := by simp
      have hsq_rat : (-c 0 / c 1) ^ 2 = -(m : ℚ) := (algebraMap ℚ K).injective hsq
      have hnn : (0 : ℚ) ≤ (-c 0 / c 1) ^ 2 := sq_nonneg _
      have hneg : -(m : ℚ) < 0 := neg_lt_zero.mpr (by exact_mod_cast hm_pos)
      linarith
    have hc0 : c 0 = 0 := by
      rw [hc1, zero_smul, add_zero, Algebra.smul_def, mul_one] at hc
      exact (algebraMap ℚ K).injective (by simpa using hc)
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
  exact basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdeg])

private lemma imagQuadQBasis_zero {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) {m : ℕ} {ω : K} (hm_pos : 0 < m)
    (hω_sq : ω ^ 2 = -(m : K)) :
    imagQuadQBasis hdeg hm_pos hω_sq 0 = 1 := by
  simp [imagQuadQBasis]

private lemma imagQuadQBasis_one {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) {m : ℕ} {ω : K} (hm_pos : 0 < m)
    (hω_sq : ω ^ 2 = -(m : K)) :
    imagQuadQBasis hdeg hm_pos hω_sq 1 = ω := by
  simp [imagQuadQBasis]

/-- Trace and norm formulas on `K = ℚ(√-m)` for `x = u + v * ω` (`u, v ∈ ℚ`). -/
private lemma imag_quad_trace_and_norm {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) {m : ℕ} {ω : K} (hm_pos : 0 < m)
    (hω_sq : ω ^ 2 = -(m : K)) (u v : ℚ) :
    Algebra.trace ℚ K ((u : K) + (v : K) * ω) = 2 * u ∧
      Algebra.norm ℚ ((u : K) + (v : K) * ω) = u ^ 2 + (m : ℚ) * v ^ 2 := by
  let b := imagQuadQBasis hdeg hm_pos hω_sq
  have hb0 : b 0 = 1 := imagQuadQBasis_zero hdeg hm_pos hω_sq
  have hb1 : b 1 = ω := imagQuadQBasis_one hdeg hm_pos hω_sq
  set x : K := (u : K) + (v : K) * ω
  have hx0 : x * b 0 = u • b 0 + v • b 1 := by
    rw [hb0, hb1]
    simp [x, Algebra.smul_def]
  have hx1 : x * b 1 = (-(m : ℚ) * v) • b 0 + u • b 1 := by
    rw [hb0, hb1]
    simp only [x, Algebra.smul_def, mul_one]
    push_cast
    calc
      ((u : K) + (v : K) * ω) * ω = (u : K) * ω + (v : K) * ω ^ 2 := by ring
      _ = -(m : K) * (v : K) + (u : K) * ω := by rw [hω_sq]; ring
  have hM00 : Algebra.leftMulMatrix b x 0 0 = u := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hx0]
    simp
  have hM10 : Algebra.leftMulMatrix b x 1 0 = v := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hx0]
    simp
  have hM01 : Algebra.leftMulMatrix b x 0 1 = -(m : ℚ) * v := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hx1]
    simp
  have hM11 : Algebra.leftMulMatrix b x 1 1 = u := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hx1]
    simp
  constructor
  · rw [Algebra.trace_eq_matrix_trace b, Matrix.trace_fin_two, hM00, hM11]
    ring
  · rw [Algebra.norm_eq_matrix_det b, Matrix.det_fin_two, hM00, hM01, hM10, hM11]
    ring

/-- Integrality criterion in `ℚ(√-m)` (`Squarefree m`). -/
private lemma isIntegral_imag_quad_iff {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) {m : ℕ} {ω : K} (hm_pos : 0 < m) (hsqf : Squarefree m)
    (hω_sq : ω ^ 2 = -(m : K)) (u v : ℚ) :
    IsIntegral ℤ ((u : K) + (v : K) * ω) ↔
      ∃ A B : ℤ, u = (A : ℚ) / 2 ∧ v = (B : ℚ) / 2 ∧ (4 : ℤ) ∣ (A ^ 2 + (m : ℤ) * B ^ 2) := by
  set x : K := (u : K) + (v : K) * ω
  obtain ⟨htr, hnm⟩ := imag_quad_trace_and_norm hdeg hm_pos hω_sq u v
  constructor
  · intro hx
    let x_int : 𝓞 K := ⟨x, hx⟩
    let A : ℤ := Algebra.trace ℤ (𝓞 K) x_int
    let C : ℤ := Algebra.norm ℤ x_int
    have hA : (A : ℚ) = 2 * u := by
      have h := Algebra.coe_trace_int x_int
      exact h.trans htr
    have hu : u = (A : ℚ) / 2 := by linarith
    have hC : (C : ℚ) = u ^ 2 + (m : ℚ) * v ^ 2 := by
      have h := Algebra.coe_norm_int x_int
      exact h.trans hnm
    let r : ℚ := 2 * v
    have hr_sq : r ^ 2 * (m : ℚ) = ((4 * C - A ^ 2 : ℤ) : ℚ) := by
      dsimp [r]
      push_cast
      rw [hC, hu]
      ring
    have hden_one : r.den = 1 := by
      have hrat : (r : ℚ) = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
      have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
      have hclear_Q : ((r.num ^ 2 * (m : ℤ) : ℤ) : ℚ) =
          (((4 * C - A ^ 2) * (r.den : ℤ) ^ 2 : ℤ) : ℚ) := by
        push_cast
        have h1 := hr_sq
        rw [hrat, div_pow] at h1
        field_simp [hden_ne] at h1
        push_cast at h1
        linear_combination h1
      have hclear_Z : r.num ^ 2 * (m : ℤ) = (4 * C - A ^ 2) * (r.den : ℤ) ^ 2 :=
        Int.cast_injective hclear_Q
      have hdvd_Z : ((r.den : ℤ) ^ 2) ∣ r.num ^ 2 * (m : ℤ) :=
        ⟨4 * C - A ^ 2, by linarith⟩
      have hdvd_N : r.den ^ 2 ∣ r.num.natAbs ^ 2 * m := by
        have habs := Int.natAbs_dvd_natAbs.mpr hdvd_Z
        simpa [Int.natAbs_mul, Int.natAbs_pow] using habs
      have hcop : (r.den ^ 2).Coprime (r.num.natAbs ^ 2) :=
        (r.reduced.symm.pow_left 2).pow_right 2
      have hdvd_m : r.den * r.den ∣ m := by
        rw [← sq]
        exact hcop.dvd_of_dvd_mul_left hdvd_N
      exact Nat.isUnit_iff.mp (hsqf r.den hdvd_m)
    have hr_int : r = (r.num : ℚ) := by
      have hrat : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
      nth_rw 1 [hrat]
      rw [hden_one, Nat.cast_one, div_one]
    refine ⟨A, r.num, hu, by dsimp [r] at hr_int; linarith, ?_⟩
    refine ⟨C, ?_⟩
    have hZ : ((A ^ 2 + (m : ℤ) * r.num ^ 2 : ℤ) : ℚ) = ((4 * C : ℤ) : ℚ) := by
      push_cast
      rw [← hr_int]
      push_cast at hr_sq
      linear_combination hr_sq
    exact Int.cast_injective hZ
  · rintro ⟨A, B, rfl, rfl, C, hC⟩
    refine ⟨X ^ 2 - Polynomial.C A * X + Polynomial.C C, ?_, ?_⟩
    · have hdeg1 : (Polynomial.C A * X : ℤ[X]).degree < (X ^ 2 : ℤ[X]).degree := by
        calc
          (Polynomial.C A * X : ℤ[X]).degree ≤ (1 : WithBot ℕ) := Polynomial.degree_C_mul_X_le A
          _ < (2 : WithBot ℕ) := by decide
          _ = (X ^ 2 : ℤ[X]).degree := (Polynomial.degree_X_pow 2).symm
      have hmon1 : (X ^ 2 - Polynomial.C A * X : ℤ[X]).Monic :=
        (Polynomial.monic_X_pow 2).sub_of_left hdeg1
      have hdeg_sub : (X ^ 2 - Polynomial.C A * X : ℤ[X]).degree = (2 : WithBot ℕ) :=
        (Polynomial.degree_sub_eq_left_of_degree_lt hdeg1).trans (Polynomial.degree_X_pow 2)
      have hdeg2 : (Polynomial.C C : ℤ[X]).degree < (X ^ 2 - Polynomial.C A * X : ℤ[X]).degree := by
        rw [hdeg_sub]
        exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
      exact hmon1.add_of_left hdeg2
    · simp only [eval₂_add, eval₂_sub, eval₂_pow, eval₂_mul, eval₂_X, eval₂_C]
      change x ^ 2 - (Int.castRingHom K A) * x + (Int.castRingHom K C) = 0
      simp only [eq_intCast]
      have hC_K : (4 : K) * (C : K) = (A : K) ^ 2 + (m : K) * (B : K) ^ 2 := by
        have h := congrArg (Int.cast : ℤ → K) hC.symm
        push_cast at h
        linear_combination h
      dsimp [x]
      push_cast
      have hcalc :
          4 * ((((A : K) / 2 + (B : K) / 2 * ω) ^ 2 -
            (A : K) * ((A : K) / 2 + (B : K) / 2 * ω) + (C : K))) =
          (B : K) ^ 2 * (ω ^ 2 + (m : K)) + (4 * (C : K) - ((A : K) ^ 2 + (m : K) * (B : K) ^ 2)) := by
        ring
      have hzero : 4 * ((((A : K) / 2 + (B : K) / 2 * ω) ^ 2 -
          (A : K) * ((A : K) / 2 + (B : K) / 2 * ω) + (C : K))) = 0 := by
        rw [hcalc, hω_sq, hC_K]
        ring
      have h4 : (4 : K) ≠ 0 := by norm_num
      exact mul_left_cancel₀ h4 (hzero.trans (mul_zero 4).symm)

/-! ## Section 4: Complete Finite-Unit-Group Euclidean Classification -/

private lemma coe_zsmul_one_add_zsmul {K : Type*} [Field K] (p q : ℤ) (η : 𝓞 K) :
    (((p • (1 : 𝓞 K) + q • η : 𝓞 K)) : K) = (p : K) + (q : K) * (η : K) := by
  simp [RingOfIntegers.coe_eq_algebraMap]

/-- Norm-Euclidean division from a `ℚ`-approximation `γ ∈ 𝓞 K` of `(a : K) / (b : K)` with
`Algebra.norm ℚ ((a : K) / (b : K) - (γ : K)) < 1`. -/
private lemma norm_euclidean_step_of_approx {K : Type*} [Field K] [NumberField K]
    (hnorm_nonneg : ∀ z : 𝓞 K, 0 ≤ Algebra.norm ℤ z)
    (hnorm_pos : ∀ z : 𝓞 K, z ≠ 0 → 0 < Algebra.norm ℤ z)
    {a b γ : 𝓞 K} (hb : b ≠ 0)
    (happrox : Algebra.norm ℚ ((a : K) / (b : K) - (γ : K)) < 1) :
    ∃ q r : 𝓞 K, a = b * q + r ∧
      (r = 0 ∨ (Algebra.norm ℤ r).natAbs < (Algebra.norm ℤ b).natAbs) := by
  let r : 𝓞 K := a - b * γ
  refine ⟨γ, r, by dsimp [r]; ring, ?_⟩
  by_cases hr : r = 0
  · exact Or.inl hr
  · right
    have hbK : (b : K) ≠ 0 :=
      (map_ne_zero_iff (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective).mpr hb
    have hquo : (r : K) / (b : K) = (a : K) / (b : K) - (γ : K) := by
      have hr_coe : (r : K) = (a : K) - (b : K) * (γ : K) := by
        simp [r, RingOfIntegers.coe_eq_algebraMap]
      rw [hr_coe]
      field_simp [hbK]
    have hnorm_b_pos : (0 : ℚ) < (Algebra.norm ℤ b : ℚ) := by
      exact_mod_cast hnorm_pos b hb
    have hmul_norm :
        (Algebra.norm ℤ r : ℚ) =
          Algebra.norm ℚ ((a : K) / (b : K) - (γ : K)) * (Algebra.norm ℤ b : ℚ) := by
      have hrQ : (Algebra.norm ℤ r : ℚ) = Algebra.norm ℚ (r : K) := Algebra.coe_norm_int r
      have hbQ : (Algebra.norm ℤ b : ℚ) = Algebra.norm ℚ (b : K) := Algebra.coe_norm_int b
      rw [hrQ, hbQ, ← hquo, ← map_mul]
      congr 1
      field_simp [hbK]
    have hlt_Q : (Algebra.norm ℤ r : ℚ) < (Algebra.norm ℤ b : ℚ) := by
      rw [hmul_norm]
      nlinarith
    have hlt_Z : Algebra.norm ℤ r < Algebra.norm ℤ b := by exact_mod_cast hlt_Q
    have hr_nn : 0 ≤ Algebra.norm ℤ r := hnorm_nonneg r
    have hb_nn : 0 ≤ Algebra.norm ℤ b := hnorm_nonneg b
    have hcast : (((Algebra.norm ℤ r).natAbs : ℕ) : ℤ) < (((Algebra.norm ℤ b).natAbs : ℕ) : ℤ) := by
      rw [Int.natAbs_of_nonneg hr_nn, Int.natAbs_of_nonneg hb_nn]
      exact hlt_Z
    exact Int.ofNat_lt.mp hcast

/-- Classification in the imaginary quadratic case `Module.finrank ℚ K = 2 ∧ nrRealPlaces K = 0`. -/
lemma isEuclideanDomain_iff_discr_le_eleven_of_imag_quad (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) (hreal : nrRealPlaces K = 0) :
    IsEuclideanDomain (𝓞 K) ↔ (NumberField.discr K).natAbs ≤ 11 := by
  obtain ⟨m, ω, hm_pos, hsqf, hω_sq⟩ := exists_imag_quad_gen K hdeg hreal
  let bℚ := imagQuadQBasis hdeg hm_pos hω_sq
  have hbℚ0 : bℚ 0 = 1 := imagQuadQBasis_zero hdeg hm_pos hω_sq
  have hbℚ1 : bℚ 1 = ω := imagQuadQBasis_one hdeg hm_pos hω_sq
  have hexpand : ∀ x : K, x = ((bℚ.repr x 0 : ℚ) : K) + ((bℚ.repr x 1 : ℚ) : K) * ω := by
    intro x
    have h := (bℚ.sum_repr x).symm
    rw [Fin.sum_univ_two, hbℚ0, hbℚ1] at h
    simpa [Algebra.smul_def] using h
  have hω_int : IsIntegral ℤ ω := by
    have h := (isIntegral_imag_quad_iff hdeg hm_pos hsqf hω_sq 0 1).mpr
      ⟨0, 2, by norm_num, by norm_num, ⟨m, by ring⟩⟩
    simpa using h
  have hnorm_nonneg : ∀ z : 𝓞 K, 0 ≤ Algebra.norm ℤ z := by
    intro z
    let u : ℚ := bℚ.repr (z : K) 0
    let v : ℚ := bℚ.repr (z : K) 1
    have hz_eq : (z : K) = (u : K) + (v : K) * ω := hexpand (z : K)
    have hQ : (Algebra.norm ℤ z : ℚ) = u ^ 2 + (m : ℚ) * v ^ 2 := by
      rw [Algebra.coe_norm_int, hz_eq, (imag_quad_trace_and_norm hdeg hm_pos hω_sq u v).2]
    have hnnQ : (0 : ℚ) ≤ (Algebra.norm ℤ z : ℚ) := by
      rw [hQ]; positivity
    exact_mod_cast hnnQ
  have hnorm_pos : ∀ z : 𝓞 K, z ≠ 0 → 0 < Algebra.norm ℤ z := by
    intro z hz
    have hnn := hnorm_nonneg z
    have hne : Algebra.norm ℤ z ≠ 0 := by
      intro h0
      have hQ : Algebra.norm ℚ (z : K) = 0 := by
        rw [← Algebra.coe_norm_int, h0, Int.cast_zero]
      have hzK : (z : K) = 0 := Algebra.norm_eq_zero_iff.mp hQ
      exact hz (RingOfIntegers.coe_injective hzK)
    omega
  by_cases hm3 : m % 4 = 3
  · -- Subcase `m % 4 = 3`: `ℤ`-basis `{1, τ}` with `τ = (1 + ω) / 2`, `discr K = -m`.
    have h4dvd : (4 : ℤ) ∣ (1 + (m : ℤ)) := by omega
    have hτ_int : IsIntegral ℤ ((1 + ω) / 2) := by
      have h := (isIntegral_imag_quad_iff hdeg hm_pos hsqf hω_sq (1 / 2) (1 / 2)).mpr
        ⟨1, 1, by norm_num, by norm_num, by simpa using h4dvd⟩
      convert h using 1
      push_cast
      ring
    let τ : 𝓞 K := ⟨(1 + ω) / 2, hτ_int⟩
    have hmem_basis : ∀ z : 𝓞 K, ∃ p q : ℤ, z = p • (1 : 𝓞 K) + q • τ := by
      intro z
      let u : ℚ := bℚ.repr (z : K) 0
      let v : ℚ := bℚ.repr (z : K) 1
      have hz_eq : (z : K) = (u : K) + (v : K) * ω := hexpand (z : K)
      have hint : IsIntegral ℤ ((u : K) + (v : K) * ω) := hz_eq ▸ RingOfIntegers.isIntegral_coe z
      obtain ⟨A, B, hu, hv, hdvd⟩ := (isIntegral_imag_quad_iff hdeg hm_pos hsqf hω_sq u v).mp hint
      obtain ⟨p, hp⟩ := (parity_of_four_dvd_sq_add_mul_sq hsqf hdvd).2 hm3
      refine ⟨p, B, RingOfIntegers.coe_injective ?_⟩
      change (z : K) = (((p • (1 : 𝓞 K) + B • τ : 𝓞 K)) : K)
      rw [coe_zsmul_one_add_zsmul, hz_eq, hu, hv]
      change (((A : ℚ) / 2 : ℚ) : K) + (((B : ℚ) / 2 : ℚ) : K) * ω =
        (p : K) + (B : K) * ((1 + ω) / 2)
      have hA : (A : K) = (B : K) + 2 * (p : K) := by
        have h := congrArg (Int.cast : ℤ → K) hp
        push_cast at h
        linear_combination h
      push_cast
      rw [hA]
      ring
    have hli_Z : LinearIndependent ℤ ![(1 : 𝓞 K), τ] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_two] at hc
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
      have hcK : ((c 0 : ℚ) + (c 1 : ℚ) / 2 : ℚ) • bℚ 0 + ((c 1 : ℚ) / 2 : ℚ) • bℚ 1 = 0 := by
        rw [hbℚ0, hbℚ1]
        simp only [Algebra.smul_def, eq_ratCast, mul_one]
        have h : (((c 0 • (1 : 𝓞 K) + c 1 • τ : 𝓞 K)) : K) = 0 := by rw [hc]; rfl
        rw [coe_zsmul_one_add_zsmul] at h
        change (c 0 : K) + (c 1 : K) * ((1 + ω) / 2) = 0 at h
        push_cast
        linear_combination h
      have h1_zero := Fintype.linearIndependent_iff.mp bℚ.linearIndependent
        ![(c 0 : ℚ) + (c 1 : ℚ) / 2, (c 1 : ℚ) / 2] (by rw [Fin.sum_univ_two]; exact hcK)
      have hc1Q : ((c 1 : ℚ) / 2) = 0 := h1_zero 1
      have hc0Q : (c 0 : ℚ) + (c 1 : ℚ) / 2 = 0 := h1_zero 0
      have hc1 : c 1 = 0 := by exact_mod_cast (by linarith : (c 1 : ℚ) = 0)
      have hc0 : c 0 = 0 := by exact_mod_cast (by linarith : (c 0 : ℚ) = 0)
      intro i; fin_cases i
      · exact hc0
      · exact hc1
    have hspan_Z : ⊤ ≤ Submodule.span ℤ (Set.range ![(1 : 𝓞 K), τ]) := by
      intro z _
      obtain ⟨p, q, rfl⟩ := hmem_basis z
      refine Submodule.add_mem _ (Submodule.smul_mem _ p ?_) (Submodule.smul_mem _ q ?_)
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
    let bℤ : Basis (Fin 2) ℤ (𝓞 K) := Basis.mk hli_Z hspan_Z
    have hbℤ0 : bℤ 0 = 1 := by simp [bℤ]
    have hbℤ1 : bℤ 1 = τ := by simp [bℤ]
    have hdiscr : NumberField.discr K = -(m : ℤ) := by
      rw [← NumberField.discr_eq_discr K bℤ, Algebra.discr_def, Matrix.det_fin_two]
      apply Int.cast_injective (α := ℚ)
      push_cast
      simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, hbℤ0, hbℤ1, one_mul, mul_one,
        Algebra.coe_trace_int]
      have h11 : ((1 : 𝓞 K) : K) = ((1 : ℚ) : K) + ((0 : ℚ) : K) * ω := by simp
      have h1τ : (τ : K) = ((1 / 2 : ℚ) : K) + ((1 / 2 : ℚ) : K) * ω := by
        change (1 + ω) / 2 = _
        push_cast; ring
      have hττ : ((τ * τ : 𝓞 K) : K) = (((1 - (m : ℚ)) / 4 : ℚ) : K) + ((1 / 2 : ℚ) : K) * ω := by
        change ((1 + ω) / 2) * ((1 + ω) / 2) = _
        push_cast
        calc
          ((1 + ω) / 2) * ((1 + ω) / 2) = (1 + 2 * ω + ω ^ 2) / 4 := by ring
          _ = (1 - (m : K)) / 4 + 1 / 2 * ω := by rw [hω_sq]; ring
      rw [h11, (imag_quad_trace_and_norm hdeg hm_pos hω_sq 1 0).1,
        h1τ, (imag_quad_trace_and_norm hdeg hm_pos hω_sq (1 / 2) (1 / 2)).1,
        hττ, (imag_quad_trace_and_norm hdeg hm_pos hω_sq ((1 - (m : ℚ)) / 4) (1 / 2)).1]
      ring
    have hdiscr_abs : (NumberField.discr K).natAbs = m := by simp [hdiscr]
    rw [hdiscr_abs]
    constructor
    · intro hE
      by_contra hgt
      push Not at hgt
      have hm15 : 15 ≤ m := by omega
      have h4norm : ∀ p q : ℤ, 4 * Algebra.norm ℤ (p • (1 : 𝓞 K) + q • τ) =
          (2 * p + q) ^ 2 + (m : ℤ) * q ^ 2 := by
        intro p q
        apply Int.cast_injective (α := ℚ)
        push_cast
        rw [Algebra.coe_norm_int]
        have hval : (((p • (1 : 𝓞 K) + q • τ : 𝓞 K)) : K) =
            (((p : ℚ) + (q : ℚ) / 2 : ℚ) : K) + (((q : ℚ) / 2 : ℚ) : K) * ω := by
          rw [coe_zsmul_one_add_zsmul]
          change (p : K) + (q : K) * ((1 + ω) / 2) = _
          push_cast; ring
        rw [hval, (imag_quad_trace_and_norm hdeg hm_pos hω_sq
          ((p : ℚ) + (q : ℚ) / 2) ((q : ℚ) / 2)).2]
        ring
      have hunits : ∀ u : 𝓞 K, IsUnit u → u = 1 ∨ u = -1 := by
        intro u hu
        obtain ⟨p, q, rfl⟩ := hmem_basis u
        have hnorm1 : Algebra.norm ℤ (p • (1 : 𝓞 K) + q • τ) = 1 := by
          have habs : |(RingOfIntegers.norm ℚ (p • (1 : 𝓞 K) + q • τ) : ℚ)| = 1 :=
            NumberField.isUnit_iff_norm.mp hu
          have hcoe : (RingOfIntegers.norm ℚ (p • (1 : 𝓞 K) + q • τ) : ℚ) =
              (Algebra.norm ℤ (p • (1 : 𝓞 K) + q • τ) : ℚ) := by
            rw [Algebra.coe_norm_int]; rfl
          rw [hcoe] at habs
          have hnn := hnorm_nonneg (p • (1 : 𝓞 K) + q • τ)
          have hnnQ : (0 : ℚ) ≤ (Algebra.norm ℤ (p • (1 : 𝓞 K) + q • τ) : ℚ) := by exact_mod_cast hnn
          rw [abs_of_nonneg hnnQ] at habs
          exact_mod_cast habs
        have h4 := h4norm p q
        rw [hnorm1] at h4
        have hq0 : q = 0 := by
          by_contra hq_ne
          have hq2 : 1 ≤ q ^ 2 := by
            have : 1 ≤ |q| := Int.one_le_abs hq_ne
            nlinarith [sq_abs q]
          have hsq : 0 ≤ (2 * p + q) ^ 2 := sq_nonneg _
          have hmZ : (15 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm15
          nlinarith
        rw [hq0] at h4 ⊢
        simp only [zero_smul, add_zero]
        have hp2 : p ^ 2 = 1 := by linarith
        rcases sq_eq_one_iff.mp hp2 with rfl | rfl
        · left; simp
        · right; simp
      have hge4 : ∀ b : 𝓞 K, b ≠ 0 → ¬ IsUnit b →
          4 ≤ Ideal.absNorm (Ideal.span ({b} : Set (𝓞 K))) := by
        intro b hb_ne hbu
        rw [Ideal.absNorm_span_singleton]
        obtain ⟨p, q, rfl⟩ := hmem_basis b
        have h4 := h4norm p q
        have hnn := hnorm_nonneg (p • (1 : 𝓞 K) + q • τ)
        suffices hZ4 : 4 ≤ Algebra.norm ℤ (p • (1 : 𝓞 K) + q • τ) by
          have : (4 : ℤ) ≤ (((Algebra.norm ℤ (p • (1 : 𝓞 K) + q • τ)).natAbs : ℕ) : ℤ) := by
            rwa [Int.natAbs_of_nonneg hnn]
          exact_mod_cast this
        by_cases hq : q = 0
        · rw [hq] at h4 hb_ne hbu ⊢
          simp only [zero_smul, add_zero] at h4 hb_ne hbu ⊢
          have hp_ne : p ≠ 0 := by
            intro hp0; apply hb_ne; simp [hp0]
          have hp_not1 : p ≠ 1 ∧ p ≠ -1 := by
            refine ⟨fun hp1 => hbu ?_, fun hpm1 => hbu ?_⟩
            · rw [hp1, one_smul]; exact isUnit_one
            · rw [hpm1, neg_one_smul]; exact isUnit_one.neg
          have hp_sq : 4 ≤ p ^ 2 := by
            have hp2 : p ≤ -2 ∨ 2 ≤ p := by omega
            rcases hp2 with h | h <;> nlinarith
          linarith
        · have hq2 : 1 ≤ q ^ 2 := by
            have : 1 ≤ |q| := Int.one_le_abs hq
            nlinarith [sq_abs q]
          have hmZ : (15 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm15
          have hsq : 0 ≤ (2 * p + q) ^ 2 := sq_nonneg _
          nlinarith
      exact not_isEuclideanDomain_of_units_pm_one_of_absNorm_ge_four hunits hge4 hE
    · intro hm_le
      refine ⟨inferInstance, fun z => (Algebra.norm ℤ z).natAbs, fun a b hb => ?_⟩
      let u : ℚ := bℚ.repr ((a : K) / (b : K)) 0
      let v : ℚ := bℚ.repr ((a : K) / (b : K)) 1
      have hdiv_eq : (a : K) / (b : K) = (u : K) + (v : K) * ω := hexpand _
      let q : ℤ := ⌊2 * v + 1 / 2⌋
      let p : ℤ := ⌊(u - (q : ℚ) / 2) + 1 / 2⌋
      let γ : 𝓞 K := p • (1 : 𝓞 K) + q • τ
      refine norm_euclidean_step_of_approx hnorm_nonneg hnorm_pos hb (γ := γ) ?_
      have hdiff : (a : K) / (b : K) - (γ : K) =
          ((u - (q : ℚ) / 2 - (p : ℚ) : ℚ) : K) + ((v - (q : ℚ) / 2 : ℚ) : K) * ω := by
        have hγ : (γ : K) = (p : K) + (q : K) * ((1 + ω) / 2) := coe_zsmul_one_add_zsmul p q τ
        rw [hdiv_eq, hγ]
        push_cast; ring
      rw [hdiff, (imag_quad_trace_and_norm hdeg hm_pos hω_sq
        (u - (q : ℚ) / 2 - (p : ℚ)) (v - (q : ℚ) / 2)).2]
      have hp_bound : (u - (q : ℚ) / 2 - (p : ℚ)) ^ 2 ≤ 1 / 4 :=
        sub_floor_add_half_sq_le (u - (q : ℚ) / 2)
      have hq_bound : (v - (q : ℚ) / 2) ^ 2 ≤ 1 / 16 := by
        have h2v := sub_floor_add_half_sq_le (2 * v)
        dsimp [q]
        nlinarith
      have hmQ : (m : ℚ) ≤ 11 := by exact_mod_cast hm_le
      nlinarith [sq_nonneg (v - (q : ℚ) / 2)]
  · -- Subcase `m % 4 ≠ 3`: `ℤ`-basis `{1, ω}`, `discr K = -4 * m`.
    let θ : 𝓞 K := ⟨ω, hω_int⟩
    have hmem_basis : ∀ z : 𝓞 K, ∃ p q : ℤ, z = p • (1 : 𝓞 K) + q • θ := by
      intro z
      let u : ℚ := bℚ.repr (z : K) 0
      let v : ℚ := bℚ.repr (z : K) 1
      have hz_eq : (z : K) = (u : K) + (v : K) * ω := hexpand (z : K)
      have hint : IsIntegral ℤ ((u : K) + (v : K) * ω) := hz_eq ▸ RingOfIntegers.isIntegral_coe z
      obtain ⟨A, B, hu, hv, hdvd⟩ := (isIntegral_imag_quad_iff hdeg hm_pos hsqf hω_sq u v).mp hint
      obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := (parity_of_four_dvd_sq_add_mul_sq hsqf hdvd).1 hm3
      refine ⟨p, q, RingOfIntegers.coe_injective ?_⟩
      change (z : K) = (((p • (1 : 𝓞 K) + q • θ : 𝓞 K)) : K)
      have hθ_coe : (θ : K) = ω := rfl
      rw [coe_zsmul_one_add_zsmul, hθ_coe, hz_eq, hu, hv, hp, hq]
      push_cast; ring
    have hli_Z : LinearIndependent ℤ ![(1 : 𝓞 K), θ] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_two] at hc
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
      have hcK : (c 0 : ℚ) • bℚ 0 + (c 1 : ℚ) • bℚ 1 = 0 := by
        rw [hbℚ0, hbℚ1]
        simp only [Algebra.smul_def, eq_ratCast, mul_one]
        have h : (((c 0 • (1 : 𝓞 K) + c 1 • θ : 𝓞 K)) : K) = 0 := by rw [hc]; rfl
        rw [coe_zsmul_one_add_zsmul] at h
        change (c 0 : K) + (c 1 : K) * ω = 0 at h
        push_cast
        linear_combination h
      have h_zero := Fintype.linearIndependent_iff.mp bℚ.linearIndependent
        ![(c 0 : ℚ), (c 1 : ℚ)] (by rw [Fin.sum_univ_two]; exact hcK)
      have hc0Q : (c 0 : ℚ) = 0 := h_zero 0
      have hc1Q : (c 1 : ℚ) = 0 := h_zero 1
      have hc0 : c 0 = 0 := by exact_mod_cast hc0Q
      have hc1 : c 1 = 0 := by exact_mod_cast hc1Q
      intro i; fin_cases i
      · exact hc0
      · exact hc1
    have hspan_Z : ⊤ ≤ Submodule.span ℤ (Set.range ![(1 : 𝓞 K), θ]) := by
      intro z _
      obtain ⟨p, q, rfl⟩ := hmem_basis z
      refine Submodule.add_mem _ (Submodule.smul_mem _ p ?_) (Submodule.smul_mem _ q ?_)
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
    let bℤ : Basis (Fin 2) ℤ (𝓞 K) := Basis.mk hli_Z hspan_Z
    have hbℤ0 : bℤ 0 = 1 := by simp [bℤ]
    have hbℤ1 : bℤ 1 = θ := by simp [bℤ]
    have hdiscr : NumberField.discr K = -4 * (m : ℤ) := by
      rw [← NumberField.discr_eq_discr K bℤ, Algebra.discr_def, Matrix.det_fin_two]
      apply Int.cast_injective (α := ℚ)
      push_cast
      simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, hbℤ0, hbℤ1, one_mul, mul_one,
        Algebra.coe_trace_int]
      have h11 : ((1 : 𝓞 K) : K) = ((1 : ℚ) : K) + ((0 : ℚ) : K) * ω := by simp
      have h1θ : (θ : K) = ((0 : ℚ) : K) + ((1 : ℚ) : K) * ω := by
        change ω = _; simp
      have hθθ : ((θ * θ : 𝓞 K) : K) = ((-(m : ℚ) : ℚ) : K) + ((0 : ℚ) : K) * ω := by
        change ω * ω = _
        rw [← sq, hω_sq]; simp
      rw [h11, (imag_quad_trace_and_norm hdeg hm_pos hω_sq 1 0).1,
        h1θ, (imag_quad_trace_and_norm hdeg hm_pos hω_sq 0 1).1,
        hθθ, (imag_quad_trace_and_norm hdeg hm_pos hω_sq (-(m : ℚ)) 0).1]
      ring
    have hdiscr_abs : (NumberField.discr K).natAbs = 4 * m := by
      rw [hdiscr]
      have : (-4 * (m : ℤ)).natAbs = (4 : ℤ).natAbs * ((m : ℤ)).natAbs := by
        rw [neg_mul, Int.natAbs_neg, Int.natAbs_mul]
      simpa using this
    rw [hdiscr_abs]
    constructor
    · intro hE
      by_contra hgt
      push Not at hgt
      have hm4 : 4 ≤ m := by omega
      have hnorm_pq : ∀ p q : ℤ, Algebra.norm ℤ (p • (1 : 𝓞 K) + q • θ) =
          p ^ 2 + (m : ℤ) * q ^ 2 := by
        intro p q
        apply Int.cast_injective (α := ℚ)
        push_cast
        rw [Algebra.coe_norm_int]
        have hval : (((p • (1 : 𝓞 K) + q • θ : 𝓞 K)) : K) =
            ((p : ℚ) : K) + ((q : ℚ) : K) * ω := by
          rw [coe_zsmul_one_add_zsmul]
          change (p : K) + (q : K) * ω = _
          push_cast; ring
        rw [hval, (imag_quad_trace_and_norm hdeg hm_pos hω_sq (p : ℚ) (q : ℚ)).2]
      have hunits : ∀ u : 𝓞 K, IsUnit u → u = 1 ∨ u = -1 := by
        intro u hu
        obtain ⟨p, q, rfl⟩ := hmem_basis u
        have hnorm1 : Algebra.norm ℤ (p • (1 : 𝓞 K) + q • θ) = 1 := by
          have habs : |(RingOfIntegers.norm ℚ (p • (1 : 𝓞 K) + q • θ) : ℚ)| = 1 :=
            NumberField.isUnit_iff_norm.mp hu
          have hcoe : (RingOfIntegers.norm ℚ (p • (1 : 𝓞 K) + q • θ) : ℚ) =
              (Algebra.norm ℤ (p • (1 : 𝓞 K) + q • θ) : ℚ) := by
            rw [Algebra.coe_norm_int]; rfl
          rw [hcoe] at habs
          have hnn := hnorm_nonneg (p • (1 : 𝓞 K) + q • θ)
          have hnnQ : (0 : ℚ) ≤ (Algebra.norm ℤ (p • (1 : 𝓞 K) + q • θ) : ℚ) := by exact_mod_cast hnn
          rw [abs_of_nonneg hnnQ] at habs
          exact_mod_cast habs
        rw [hnorm_pq] at hnorm1
        have hq0 : q = 0 := by
          by_contra hq_ne
          have hq2 : 1 ≤ q ^ 2 := by
            have : 1 ≤ |q| := Int.one_le_abs hq_ne
            nlinarith [sq_abs q]
          have hmZ : (4 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm4
          nlinarith [sq_nonneg p]
        rw [hq0] at hnorm1 ⊢
        simp only [zero_smul, add_zero]
        have hp2 : p ^ 2 = 1 := by linarith
        rcases sq_eq_one_iff.mp hp2 with rfl | rfl
        · left; simp
        · right; simp
      have hge4 : ∀ b : 𝓞 K, b ≠ 0 → ¬ IsUnit b →
          4 ≤ Ideal.absNorm (Ideal.span ({b} : Set (𝓞 K))) := by
        intro b hb_ne hbu
        rw [Ideal.absNorm_span_singleton]
        obtain ⟨p, q, rfl⟩ := hmem_basis b
        have hnm := hnorm_pq p q
        have hnn := hnorm_nonneg (p • (1 : 𝓞 K) + q • θ)
        suffices hZ4 : 4 ≤ Algebra.norm ℤ (p • (1 : 𝓞 K) + q • θ) by
          have : (4 : ℤ) ≤ (((Algebra.norm ℤ (p • (1 : 𝓞 K) + q • θ)).natAbs : ℕ) : ℤ) := by
            rwa [Int.natAbs_of_nonneg hnn]
          exact_mod_cast this
        rw [hnm]
        by_cases hq : q = 0
        · rw [hq] at hb_ne hbu ⊢
          simp only [zero_smul, add_zero] at hb_ne hbu ⊢
          have hp_ne : p ≠ 0 := by
            intro hp0; apply hb_ne; simp [hp0]
          have hp_not1 : p ≠ 1 ∧ p ≠ -1 := by
            refine ⟨fun hp1 => hbu ?_, fun hpm1 => hbu ?_⟩
            · rw [hp1, one_smul]; exact isUnit_one
            · rw [hpm1, neg_one_smul]; exact isUnit_one.neg
          have hp2 : p ≤ -2 ∨ 2 ≤ p := by omega
          rcases hp2 with h | h <;> nlinarith
        · have hq2 : 1 ≤ q ^ 2 := by
            have : 1 ≤ |q| := Int.one_le_abs hq
            nlinarith [sq_abs q]
          have hmZ : (4 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm4
          nlinarith [sq_nonneg p]
      exact not_isEuclideanDomain_of_units_pm_one_of_absNorm_ge_four hunits hge4 hE
    · intro h4m_le
      have hm_le2 : m ≤ 2 := by omega
      refine ⟨inferInstance, fun z => (Algebra.norm ℤ z).natAbs, fun a b hb => ?_⟩
      let u : ℚ := bℚ.repr ((a : K) / (b : K)) 0
      let v : ℚ := bℚ.repr ((a : K) / (b : K)) 1
      have hdiv_eq : (a : K) / (b : K) = (u : K) + (v : K) * ω := hexpand _
      let p : ℤ := ⌊u + 1 / 2⌋
      let q : ℤ := ⌊v + 1 / 2⌋
      let γ : 𝓞 K := p • (1 : 𝓞 K) + q • θ
      refine norm_euclidean_step_of_approx hnorm_nonneg hnorm_pos hb (γ := γ) ?_
      have hdiff : (a : K) / (b : K) - (γ : K) =
          ((u - (p : ℚ) : ℚ) : K) + ((v - (q : ℚ) : ℚ) : K) * ω := by
        have hγ : (γ : K) = (p : K) + (q : K) * ω := coe_zsmul_one_add_zsmul p q θ
        rw [hdiv_eq, hγ]
        push_cast; ring
      rw [hdiff, (imag_quad_trace_and_norm hdeg hm_pos hω_sq (u - (p : ℚ)) (v - (q : ℚ))).2]
      have hp_bound : (u - (p : ℚ)) ^ 2 ≤ 1 / 4 := sub_floor_add_half_sq_le u
      have hq_bound : (v - (q : ℚ)) ^ 2 ≤ 1 / 4 := sub_floor_add_half_sq_le v
      have hmQ : (m : ℚ) ≤ 2 := by exact_mod_cast hm_le2
      nlinarith [sq_nonneg (v - (q : ℚ))]

/-- Complete classification of Euclidean rings of algebraic integers in the finite-unit-group
regime (`¬ Infinite (𝓞 K)ˣ`): `𝓞 K` admits a compatible `EuclideanDomain` structure if and only if
`(NumberField.discr K).natAbs ≤ 11`. -/
theorem exists_euclideanDomain_of_not_infinite_units_iff_proved
    (K : Type*) [Field K] [NumberField K] (hfin : ¬ Infinite (𝓞 K)ˣ) :
    (∃ E : EuclideanDomain (𝓞 K), E.toCommRing = (inferInstance : CommRing (𝓞 K))) ↔
      (NumberField.discr K).natAbs ≤ 11 := by
  rw [← isEuclideanDomain_ringOfIntegers_iff_exists_euclideanDomain K]
  rcases finrank_one_or_imag_quad_of_not_infinite_units K hfin with hdeg1 | ⟨hdeg2, hreal0⟩
  · obtain ⟨hE, hd⟩ := degree_one_euclidean_and_discr K hdeg1
    exact ⟨fun _ => hd, fun _ => hE⟩
  · exact isEuclideanDomain_iff_discr_le_eleven_of_imag_quad K hdeg2 hreal0

end TruthMines.Core.NumberTheory.EuclideanNumberFields
