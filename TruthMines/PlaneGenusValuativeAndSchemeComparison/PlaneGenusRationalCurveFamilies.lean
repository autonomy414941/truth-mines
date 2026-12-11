/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TruthMines.PlaneGenusValuativeAndSchemeComparison.ProperCurveValuativeCenterAndUnicursalForms

/-!
# Unconditional `EffectiveMordell.PlaneGenus` Across Five Infinite Plane-Curve Families

Combining Module 1's Ostrowski–Riemann–Roch valuation genus theorem (`Genus (RatFunc AlgebraicNumbers) 0`)
and Gauss–Lüroth function-field uniqueness with Module 2's proper-scheme valuative center theorem
and unicursal Kähler differential vanishing (`C.forms = ⊥`, `C.genus = 0`), this module proves the
verbatim `EffectiveMordell.PlaneGenus` comparison (`PlaneGenusAt G : HasLargeHeight G ↔ HasModel G`)
unconditionally across five infinite families of plane curves over `AlgebraicNumbers`:

1. **`Y`-Linear and `X`-Linear Rational-Graph Curves of Arbitrary Degree
   (`planeGenusAt_of_degreeOf_Y_le_one`, `planeGenusAt_of_degreeOf_X_le_one`)**:
   Settles `PlaneGenusAt G` for every bivariate polynomial `G` with `G.degreeOf 1 ≤ 1` or
   `G.degreeOf 0 ≤ 1` (i.e., `A(X) Y + B(X) = 0` or `A(Y) X + B(Y) = 0` of arbitrary total degree).
2. **Weighted-Binomial and Cuspidal Plane Curves (`planeGenusAt_of_weighted_binomial`)**:
   Settles `PlaneGenusAt (C c₁ * X 1 ^ p + C c₂ * X 0 ^ q)` for all `c₁, c₂ : AlgebraicNumbers`
   and all exponents `p, q : ℕ`, including every cuspidal curve `Y^p - c X^q = 0` of arbitrary
   multiplicity and degree.
3. **Monoid Plane Curves of Arbitrary Degree `d ≥ 1` (`planeGenusAt_of_monoid_at_point`)**:
   Settles `PlaneGenusAt G` for every degree-`d` plane curve possessing a point `(x₀, y₀)` of
   multiplicity `≥ d - 1` via affine Taylor shift and homogeneous secant parametrization
   `u₀ = -G_{d-1}(1, T) / G_d(1, T)`.
4. **All Plane Curves of Total Degree `≤ 2` (`planeGenusAt_of_totalDegree_le_two`)**:
   Settles `PlaneGenusAt G` unconditionally for **every** polynomial `G` of total degree at most `2`
   (constants, lines, reducible quadrics, and smooth plane conics over `AlgebraicNumbers`).
5. **All Singular Cubic Plane Curves (`planeGenusAt_of_singular_cubic`)**:
   Settles `PlaneGenusAt G` unconditionally for **every** cubic polynomial `G` (`G.totalDegree ≤ 3`)
   possessing a singular point `(x₀, y₀)` where `G = ∂₀G = ∂₁G = 0` (nodal cubics, cuspidal cubics,
   and reducible cubics).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace TruthMines.PlaneGenusValuativeAndSchemeComparison

open scoped BigOperators Classical
open EffectiveMordellReleased
open EffectiveMordellReleased.Arithmetic
open EffectiveMordellReleased.Arithmetic.PlaneModel
open MvPolynomial Polynomial

/-! ## 1. Transcendence / non-constancy of `X^p` in `RatFunc AlgebraicNumbers` -/

theorem ratFunc_X_pow_notMem_range_algebraMap {p : ℕ} (hp : 0 < p) :
    (RatFunc.X : RatFunc AlgebraicNumbers) ^ p ∉
      Set.range (algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers)) := by
  rintro ⟨c, hc⟩
  by_cases hc0 : c = 0
  · subst hc0
    rw [map_zero] at hc
    exact pow_ne_zero p RatFunc.X_ne_zero hc.symm
  · have hv := congrArg infinitePlace.1 hc
    have hlhs : infinitePlace.1 (algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers) c) = 1 :=
      infinitePlace.2.2 c hc0
    have hrhs : infinitePlace.1 ((RatFunc.X : RatFunc AlgebraicNumbers) ^ p) =
        WithZero.exp (p : ℤ) := by
      rw [← zpow_natCast]
      exact RatFunc.inftyValuation.X_zpow AlgebraicNumbers (p : ℤ)
    rw [hlhs, hrhs, ← WithZero.exp_zero, WithZero.exp_inj] at hv
    omega

theorem ratFunc_X_notMem_range_algebraMap :
    (RatFunc.X : RatFunc AlgebraicNumbers) ∉
      Set.range (algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers)) := by
  simpa using ratFunc_X_pow_notMem_range_algebraMap Nat.one_pos

/-! ## 2. Family 1: `Y`-linear and `X`-linear rational-graph plane curves -/

/-- **Family 1A (`Y`-Linear Rational-Graph Curves of Arbitrary Total Degree)**:
for every `G : MvPolynomial (Fin 2) AlgebraicNumbers` with
`(bivarToPolyPoly AlgebraicNumbers G).natDegree ≤ 1`, `PlaneGenusAt G` holds unconditionally. -/
theorem planeGenusAt_of_bivarNatDegree_le_one {G : MvPolynomial (Fin 2) AlgebraicNumbers}
    (hdeg : (bivarToPolyPoly AlgebraicNumbers G).natDegree ≤ 1) :
    PlaneGenusAt G := by
  by_cases hIrr : Irreducible G
  · let G₁ := bivarToPolyPoly AlgebraicNumbers G
    have hdeg₁ : G₁.natDegree ≤ 1 := hdeg
    let A : Polynomial AlgebraicNumbers := G₁.coeff 1
    let B : Polynomial AlgebraicNumbers := G₁.coeff 0
    have hG₁_eq : G₁ = Polynomial.C A * Polynomial.X + Polynomial.C B := by
      ext n
      rcases n with _ | _ | n
      · simp [A, B]
      · simp [A, B]
      · have hgt : G₁.natDegree < n + 2 := by omega
        simp [A, B, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    by_cases hA : A = 0
    · have hG₁_B : G₁ = Polynomial.C B := by simp [hG₁_eq, hA]
      have hIrr₁ : Irreducible G₁ :=
        Irreducible.map (bivarToPolyPoly AlgebraicNumbers).toRingEquiv hIrr
      have hB_not_unit : ¬ IsUnit B := fun hu =>
        hIrr₁.not_isUnit (hG₁_B ▸ hu.map Polynomial.C)
      have hB_deg : B.degree ≠ 0 := fun hd0 =>
        hB_not_unit (Polynomial.isUnit_iff_degree_eq_zero.mpr hd0)
      obtain ⟨α, hα⟩ := IsAlgClosed.exists_root B hB_deg
      let f₀ : RatFunc AlgebraicNumbers := algebraMap AlgebraicNumbers _ α
      let g₀ : RatFunc AlgebraicNumbers := RatFunc.X
      have hev : MvPolynomial.aeval ![f₀, g₀] G = 0 := by
        rw [← bivarToPolyPoly_eval, show bivarToPolyPoly AlgebraicNumbers G = G₁ from rfl,
          hG₁_B, Polynomial.eval₂_C]
        change Polynomial.aeval (algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers) α) B = 0
        have hcomm : Polynomial.aeval (algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers) α) B =
            algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers) (Polynomial.eval α B) := by
          have hhom : Polynomial.aeval (algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers) α) =
              (IsScalarTower.toAlgHom AlgebraicNumbers AlgebraicNumbers
                (RatFunc AlgebraicNumbers)).comp (Polynomial.aeval α) := by
            apply Polynomial.algHom_ext
            simp
          simpa only [AlgHom.coe_comp, Function.comp_apply, IsScalarTower.coe_toAlgHom',
            Polynomial.coe_aeval_eq_eval] using AlgHom.congr_fun hhom B
        rw [hcomm, hα.eq_zero, map_zero]
      exact planeGenusAt_of_exists_nonconst_ratFunc_point
        (.inr ratFunc_X_notMem_range_algebraMap) hev
    · let f₀ : RatFunc AlgebraicNumbers := RatFunc.X
      let g₀ : RatFunc AlgebraicNumbers :=
        -(algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) B) /
          algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) A
      have hA_rat : algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) A ≠ 0 :=
        (FaithfulSMul.algebraMap_eq_zero_iff _ _).not.mpr hA
      have hev : MvPolynomial.aeval ![f₀, g₀] G = 0 := by
        rw [← bivarToPolyPoly_eval, show bivarToPolyPoly AlgebraicNumbers G = G₁ from rfl, hG₁_eq]
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
          Polynomial.eval₂_X]
        have haeval_id : ∀ P : Polynomial AlgebraicNumbers,
            Polynomial.aeval (RatFunc.X : RatFunc AlgebraicNumbers) P =
              algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) P := by
          intro P
          have hhom : Polynomial.aeval (RatFunc.X : RatFunc AlgebraicNumbers) =
              IsScalarTower.toAlgHom AlgebraicNumbers (Polynomial AlgebraicNumbers)
                (RatFunc AlgebraicNumbers) := by
            apply Polynomial.algHom_ext
            simp
          exact AlgHom.congr_fun hhom P
        change Polynomial.aeval f₀ A * g₀ + Polynomial.aeval f₀ B = 0
        rw [haeval_id A, haeval_id B]
        dsimp [g₀]
        field_simp [hA_rat]
        ring
      exact planeGenusAt_of_exists_nonconst_ratFunc_point
        (.inl ratFunc_X_notMem_range_algebraMap) hev
  · exact planeGenusAt_of_not_irreducible hIrr

theorem bivarNatDegree_le_degreeOf_one (G : MvPolynomial (Fin 2) AlgebraicNumbers) :
    (bivarToPolyPoly AlgebraicNumbers G).natDegree ≤ G.degreeOf 1 := by
  have hmon_deg : ∀ (m : Fin 2 →₀ ℕ) (a : AlgebraicNumbers),
      (bivarToPolyPoly AlgebraicNumbers (MvPolynomial.monomial m a)).natDegree ≤ m 1 := by
    intro m a
    have hmon : MvPolynomial.monomial m a =
        MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ m 0 *
          MvPolynomial.X (1 : Fin 2) ^ m 1 := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_of_support_subset _
        (Finset.subset_univ m.support) _ (fun _ _ => pow_zero _)]
      simp [Fin.prod_univ_two, mul_assoc]
    have hmap : bivarToPolyPoly AlgebraicNumbers (MvPolynomial.monomial m a) =
        Polynomial.C (Polynomial.C a * Polynomial.X ^ m 0) * Polynomial.X ^ m 1 := by
      have hCa : bivarToPolyPoly AlgebraicNumbers (MvPolynomial.C a) =
          Polynomial.C (Polynomial.C a) := by
        change bivarToPolyPoly AlgebraicNumbers
            (algebraMap AlgebraicNumbers (MvPolynomial (Fin 2) AlgebraicNumbers) a) = _
        rw [AlgEquiv.commutes]
        rfl
      rw [hmon, map_mul, map_mul, hCa, map_pow, map_pow,
        bivarToPolyPoly_X_zero, bivarToPolyPoly_X_one, ← map_pow, ← map_mul]
    rw [hmap]
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (Polynomial.natDegree_X_pow_le (m 1))
  conv_lhs => rw [G.as_sum]
  rw [map_sum]
  refine le_trans (Polynomial.natDegree_sum_le G.support _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun m hm => ?_⟩
  exact le_trans (hmon_deg m (G.coeff m)) (MvPolynomial.monomial_le_degreeOf 1 hm)

/-- **Family 1 (`Y`-Linear and `X`-Linear Rational-Graph Curves of Arbitrary Degree)**:
`PlaneGenusAt G` holds unconditionally whenever `G.degreeOf 1 ≤ 1` or `G.degreeOf 0 ≤ 1`. -/
theorem planeGenusAt_of_degreeOf_Y_le_one {G : MvPolynomial (Fin 2) AlgebraicNumbers}
    (hY : G.degreeOf 1 ≤ 1) :
    PlaneGenusAt G :=
  planeGenusAt_of_bivarNatDegree_le_one (le_trans (bivarNatDegree_le_degreeOf_one G) hY)

theorem planeGenusAt_of_degreeOf_X_le_one {G : MvPolynomial (Fin 2) AlgebraicNumbers}
    (hX : G.degreeOf 0 ≤ 1) :
    PlaneGenusAt G := by
  let G' : MvPolynomial (Fin 2) AlgebraicNumbers := swapBivar AlgebraicNumbers G
  have hY' : G'.degreeOf 1 ≤ 1 := by
    rw [MvPolynomial.degreeOf_eq_sup]
    apply Finset.sup_le
    intro m hm
    have hG_inv : G = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) G' := by
      change G = (swapBivar AlgebraicNumbers) ((swapBivar AlgebraicNumbers) G)
      have hcomp : (swapBivar AlgebraicNumbers).trans (swapBivar AlgebraicNumbers) =
          AlgEquiv.refl := by
        apply AlgEquiv.coe_toAlgHom_injective
        apply MvPolynomial.algHom_ext
        intro i
        fin_cases i <;> simp [swapBivar]
      exact (AlgEquiv.congr_fun hcomp G).symm
    have hm_supp : m.mapDomain (Equiv.swap (0 : Fin 2) 1) ∈ G.support := by
      apply MvPolynomial.mem_support_iff.mpr
      have hne : G'.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
      have heq : G.coeff (m.mapDomain (Equiv.swap (0 : Fin 2) 1)) = G'.coeff m := by
        conv_lhs => rw [hG_inv]
        exact MvPolynomial.coeff_rename_mapDomain (Equiv.swap (0 : Fin 2) 1)
          (Equiv.injective _) G' m
      rwa [heq]
    have hle := MvPolynomial.monomial_le_degreeOf 0 hm_supp
    have hm0 : (m.mapDomain (Equiv.swap (0 : Fin 2) 1)) 0 = m 1 := by
      rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum,
        Finset.sum_subset (Finset.subset_univ m.support)
          (fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi]),
        Fin.sum_univ_two]
      simp
    omega
  by_cases hIrr : Irreducible G
  · have hIrr' : Irreducible G' :=
      Irreducible.map (swapBivar AlgebraicNumbers).toRingEquiv hIrr
    let G₁' := bivarToPolyPoly AlgebraicNumbers G'
    have hdeg₁' : G₁'.natDegree ≤ 1 :=
      le_trans (bivarNatDegree_le_degreeOf_one G') hY'
    let A : Polynomial AlgebraicNumbers := G₁'.coeff 1
    let B : Polynomial AlgebraicNumbers := G₁'.coeff 0
    have hG₁'_eq : G₁' = Polynomial.C A * Polynomial.X + Polynomial.C B := by
      ext n
      rcases n with _ | _ | n
      · simp [A, B]
      · simp [A, B]
      · have hgt : G₁'.natDegree < n + 2 := by omega
        simp [A, B, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    by_cases hA : A = 0
    · have hG₁'_B : G₁' = Polynomial.C B := by simp [hG₁'_eq, hA]
      have hIrr₁' : Irreducible G₁' :=
        Irreducible.map (bivarToPolyPoly AlgebraicNumbers).toRingEquiv hIrr'
      have hB_not_unit : ¬ IsUnit B := fun hu =>
        hIrr₁'.not_isUnit (hG₁'_B ▸ hu.map Polynomial.C)
      have hB_deg : B.degree ≠ 0 := fun hd0 =>
        hB_not_unit (Polynomial.isUnit_iff_degree_eq_zero.mpr hd0)
      obtain ⟨α, hα⟩ := IsAlgClosed.exists_root B hB_deg
      let f₀ : RatFunc AlgebraicNumbers := RatFunc.X
      let g₀ : RatFunc AlgebraicNumbers := algebraMap AlgebraicNumbers _ α
      have hev' : MvPolynomial.aeval ![g₀, f₀] G' = 0 := by
        rw [← bivarToPolyPoly_eval, show bivarToPolyPoly AlgebraicNumbers G' = G₁' from rfl,
          hG₁'_B, Polynomial.eval₂_C]
        change Polynomial.aeval (algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers) α) B = 0
        have hcomm : Polynomial.aeval (algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers) α) B =
            algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers) (Polynomial.eval α B) := by
          have hhom : Polynomial.aeval (algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers) α) =
              (IsScalarTower.toAlgHom AlgebraicNumbers AlgebraicNumbers
                (RatFunc AlgebraicNumbers)).comp (Polynomial.aeval α) := by
            apply Polynomial.algHom_ext
            simp
          simpa only [AlgHom.coe_comp, Function.comp_apply, IsScalarTower.coe_toAlgHom',
            Polynomial.coe_aeval_eq_eval] using AlgHom.congr_fun hhom B
        rw [hcomm, hα.eq_zero, map_zero]
      have hev : MvPolynomial.aeval ![f₀, g₀] G = 0 := by
        rw [← swapBivar_eval]; exact hev'
      exact planeGenusAt_of_exists_nonconst_ratFunc_point
        (.inl ratFunc_X_notMem_range_algebraMap) hev
    · let g₀ : RatFunc AlgebraicNumbers := RatFunc.X
      let f₀ : RatFunc AlgebraicNumbers :=
        -(algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) B) /
          algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) A
      have hA_rat : algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) A ≠ 0 :=
        (FaithfulSMul.algebraMap_eq_zero_iff _ _).not.mpr hA
      have hev' : MvPolynomial.aeval ![g₀, f₀] G' = 0 := by
        rw [← bivarToPolyPoly_eval, show bivarToPolyPoly AlgebraicNumbers G' = G₁' from rfl,
          hG₁'_eq]
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
          Polynomial.eval₂_X]
        have haeval_id : ∀ P : Polynomial AlgebraicNumbers,
            Polynomial.aeval (RatFunc.X : RatFunc AlgebraicNumbers) P =
              algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) P := by
          intro P
          have hhom : Polynomial.aeval (RatFunc.X : RatFunc AlgebraicNumbers) =
              IsScalarTower.toAlgHom AlgebraicNumbers (Polynomial AlgebraicNumbers)
                (RatFunc AlgebraicNumbers) := by
            apply Polynomial.algHom_ext
            simp
          exact AlgHom.congr_fun hhom P
        change Polynomial.aeval g₀ A * f₀ + Polynomial.aeval g₀ B = 0
        rw [haeval_id A, haeval_id B]
        dsimp [f₀]
        field_simp [hA_rat]
        ring
      have hev : MvPolynomial.aeval ![f₀, g₀] G = 0 := by
        rw [← swapBivar_eval]; exact hev'
      exact planeGenusAt_of_exists_nonconst_ratFunc_point
        (.inr ratFunc_X_notMem_range_algebraMap) hev
  · exact planeGenusAt_of_not_irreducible hIrr

/-! ## 3. Family 2: Weighted-binomial and cuspidal plane curves `c₁ Y^p + c₂ X^q` -/

/-- **Family 2 (All Weighted-Binomial & Cuspidal Plane Curves `c₁ Y^p + c₂ X^q`)**:
for all `c₁, c₂ : AlgebraicNumbers` and all exponents `p, q : ℕ` (including every cuspidal curve
`Y^p - c X^q = 0` of arbitrary degree), `PlaneGenusAt (C c₁ * X 1 ^ p + C c₂ * X 0 ^ q)` holds
unconditionally. -/
theorem planeGenusAt_of_weighted_binomial (c₁ c₂ : AlgebraicNumbers) (p q : ℕ) :
    PlaneGenusAt (MvPolynomial.C c₁ * MvPolynomial.X (1 : Fin 2) ^ p +
      MvPolynomial.C c₂ * MvPolynomial.X (0 : Fin 2) ^ q) := by
  let G : MvPolynomial (Fin 2) AlgebraicNumbers :=
    MvPolynomial.C c₁ * MvPolynomial.X (1 : Fin 2) ^ p +
      MvPolynomial.C c₂ * MvPolynomial.X (0 : Fin 2) ^ q
  by_cases hp0 : p = 0
  · subst hp0
    apply planeGenusAt_of_degreeOf_Y_le_one
    rw [MvPolynomial.degreeOf_eq_sup]
    apply Finset.sup_le
    intro m hm
    change m ∈ (MvPolynomial.C c₁ * MvPolynomial.X (1 : Fin 2) ^ 0 +
      MvPolynomial.C c₂ * MvPolynomial.X (0 : Fin 2) ^ q).support at hm
    have hG_eq : MvPolynomial.C c₁ * MvPolynomial.X (1 : Fin 2) ^ 0 +
        MvPolynomial.C c₂ * MvPolynomial.X (0 : Fin 2) ^ q =
        MvPolynomial.C c₁ + MvPolynomial.C c₂ * MvPolynomial.X (0 : Fin 2) ^ q := by
      simp
    rw [hG_eq] at hm
    have hm_union := MvPolynomial.support_add hm
    rcases Finset.mem_union.mp hm_union with hm1 | hm2
    · have hcoeff1 : (MvPolynomial.C c₁ : MvPolynomial (Fin 2) AlgebraicNumbers).coeff m ≠ 0 :=
        MvPolynomial.mem_support_iff.mp hm1
      rw [MvPolynomial.coeff_C] at hcoeff1
      split_ifs at hcoeff1 with h0m
      · subst h0m; simp
      · exact absurd rfl hcoeff1
    · have hcoeff : (MvPolynomial.C c₂ * MvPolynomial.X (0 : Fin 2) ^ q).coeff m ≠ 0 :=
        MvPolynomial.mem_support_iff.mp hm2
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
        MvPolynomial.coeff_monomial] at hcoeff
      split_ifs at hcoeff with hmeq
      · subst hmeq; simp
      · exact absurd rfl hcoeff
  · by_cases hc₁ : c₁ = 0
    · subst hc₁
      apply planeGenusAt_of_degreeOf_Y_le_one
      rw [MvPolynomial.degreeOf_eq_sup]
      apply Finset.sup_le
      intro m hm
      change m ∈ (MvPolynomial.C (0 : AlgebraicNumbers) * MvPolynomial.X (1 : Fin 2) ^ p +
        MvPolynomial.C c₂ * MvPolynomial.X (0 : Fin 2) ^ q).support at hm
      have hG_eq : MvPolynomial.C (0 : AlgebraicNumbers) * MvPolynomial.X (1 : Fin 2) ^ p +
          MvPolynomial.C c₂ * MvPolynomial.X (0 : Fin 2) ^ q =
          MvPolynomial.C c₂ * MvPolynomial.X (0 : Fin 2) ^ q := by simp
      rw [hG_eq] at hm
      have hcoeff := MvPolynomial.mem_support_iff.mp hm
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
        MvPolynomial.coeff_monomial] at hcoeff
      split_ifs at hcoeff with hmeq
      · subst hmeq; simp
      · exact absurd rfl hcoeff
    · have hp_pos : 0 < p := Nat.pos_of_ne_zero hp0
      let P_root : Polynomial AlgebraicNumbers :=
        Polynomial.X ^ p - Polynomial.C (-c₂ / c₁)
      have hdeg_P : P_root.degree ≠ 0 := by
        rw [Polynomial.degree_X_pow_sub_C hp_pos]
        exact Nat.cast_ne_zero.mpr hp0
      obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_root P_root hdeg_P
      have hγ_pow : γ ^ p = -c₂ / c₁ := by
        rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hγ
        exact hγ
      have hc₁γ : c₁ * γ ^ p + c₂ = 0 := by
        rw [hγ_pow]
        field_simp [hc₁]
        ring
      let f₀ : RatFunc AlgebraicNumbers := (RatFunc.X : RatFunc AlgebraicNumbers) ^ p
      let g₀ : RatFunc AlgebraicNumbers :=
        algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers) γ *
          (RatFunc.X : RatFunc AlgebraicNumbers) ^ q
      have hev : MvPolynomial.aeval ![f₀, g₀] G = 0 := by
        simp only [G, map_add, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        dsimp [f₀, g₀]
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm q p]
        calc algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers) c₁ *
              (algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers) γ ^ p * RatFunc.X ^ (p * q)) +
              algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers) c₂ * RatFunc.X ^ (p * q)
            = algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers) (c₁ * γ ^ p + c₂) *
                RatFunc.X ^ (p * q) := by
              simp only [map_add, map_mul, map_pow]
              ring
          _ = 0 := by rw [hc₁γ, map_zero, zero_mul]
      exact planeGenusAt_of_exists_nonconst_ratFunc_point
        (.inl (ratFunc_X_pow_notMem_range_algebraMap hp_pos)) hev

/-! ## 4. Family 3: Monoid plane curves of arbitrary degree `d ≥ 1` -/

/-- Scaling law for homogeneous bivariate polynomials under `aeval`. -/
theorem isHomogeneous_aeval_scale {k R : Type} [CommSemiring k] [CommSemiring R] [Algebra k R]
    {n : ℕ} {P : MvPolynomial (Fin 2) k} (hP : P.IsHomogeneous n)
    (u : R) (v : Fin 2 → R) :
    MvPolynomial.aeval (fun i => u * v i) P = u ^ n * MvPolynomial.aeval v P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_deg : m 0 + m 1 = n := by
    have hd := hP (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hd
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ m.support) _ (fun _ _ => pow_zero _),
    Finsupp.prod_of_support_subset _ (Finset.subset_univ m.support) _ (fun _ _ => pow_zero _),
    Fin.prod_univ_two, Fin.prod_univ_two, mul_pow, mul_pow]
  calc algebraMap k R (P.coeff m) * ((u ^ m 0 * v 0 ^ m 0) * (u ^ m 1 * v 1 ^ m 1))
      = (u ^ m 0 * u ^ m 1) * (algebraMap k R (P.coeff m) * (v 0 ^ m 0 * v 1 ^ m 1)) := by ring
    _ = u ^ n * (algebraMap k R (P.coeff m) * (v 0 ^ m 0 * v 1 ^ m 1)) := by
      rw [← pow_add, hm_deg]

/-- If a homogeneous bivariate polynomial over `AlgebraicNumbers` vanishes at `![1, RatFunc.X]`,
it is identically zero. -/
theorem eq_zero_of_isHomogeneous_aeval_one_X_eq_zero {n : ℕ}
    {P : MvPolynomial (Fin 2) AlgebraicNumbers} (hP : P.IsHomogeneous n)
    (hev : MvPolynomial.aeval (![(1 : RatFunc AlgebraicNumbers), RatFunc.X]) P = 0) :
    P = 0 := by
  by_contra hne
  have hsupp_ne : P.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    apply hne
    ext m
    change P.coeff m = 0
    by_contra hcm
    have hm : m ∈ P.support := MvPolynomial.mem_support_iff.mpr hcm
    rw [hemp] at hm
    exact Finset.notMem_empty m hm
  obtain ⟨m₀, hm₀⟩ := hsupp_ne
  have hexp_eq : ∀ m ∈ P.support, m 1 = m₀ 1 → m = m₀ := by
    intro m hm hm1
    have hd1 : m 0 + m 1 = n := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
        hP (MvPolynomial.mem_support_iff.mp hm)
    have hd0 : m₀ 0 + m₀ 1 = n := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
        hP (MvPolynomial.mem_support_iff.mp hm₀)
    have hm0 : m 0 = m₀ 0 := by omega
    ext i
    fin_cases i
    · exact hm0
    · exact hm1
  have hpoly_eval : MvPolynomial.aeval (![(1 : RatFunc AlgebraicNumbers), RatFunc.X]) P =
      algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
        (∑ m ∈ P.support, Polynomial.C (P.coeff m) * Polynomial.X ^ (m 1)) := by
    conv_lhs => rw [P.as_sum]
    simp only [map_sum, MvPolynomial.aeval_monomial, Finsupp.prod_of_support_subset _
      (Finset.subset_univ _) _ (fun _ _ => pow_zero _), Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul, map_mul, map_pow]
    refine Finset.sum_congr rfl fun m _ => rfl
  rw [hpoly_eval] at hev
  have hpoly0 : (∑ m ∈ P.support, Polynomial.C (P.coeff m) * Polynomial.X ^ (m 1)) = 0 :=
    FaithfulSMul.algebraMap_injective (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
      (hev.trans (map_zero _).symm)
  have hc := congrArg (fun q : Polynomial AlgebraicNumbers => q.coeff (m₀ 1)) hpoly0
  simp only [Polynomial.coeff_zero, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow] at hc
  have hsingle : (∑ m ∈ P.support, P.coeff m * if m₀ 1 = m 1 then (1 : AlgebraicNumbers) else 0) =
      P.coeff m₀ := by
    rw [Finset.sum_eq_single m₀]
    · simp
    · intro m hm hne_m
      have hne1 : m₀ 1 ≠ m 1 := fun h1 => hne_m (hexp_eq m hm h1.symm)
      simp [hne1]
    · exact fun hnot => absurd hm₀ hnot
  rw [hsingle] at hc
  exact MvPolynomial.mem_support_iff.mp hm₀ hc

/-- Every nonzero homogeneous bivariate polynomial over `AlgebraicNumbers` either depends only on
`X₀` (`P.degreeOf 1 = 0`) or vanishes along a non-constant line `(T, μ T)` in `RatFunc`. -/
theorem exists_nonconst_ratFunc_of_isHomogeneous {k : ℕ}
    {P : MvPolynomial (Fin 2) AlgebraicNumbers} (hP : P.IsHomogeneous k)
    (_hne : P ≠ 0) :
    P.degreeOf 1 = 0 ∨
      ∃ f₀ g₀ : RatFunc AlgebraicNumbers,
        (f₀ ∉ Set.range (algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers)) ∨
          g₀ ∉ Set.range (algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers))) ∧
        MvPolynomial.aeval ![f₀, g₀] P = 0 := by
  by_cases hdegY : P.degreeOf 1 = 0
  · exact .inl hdegY
  · right
    let q : Polynomial AlgebraicNumbers :=
      MvPolynomial.aeval (![(1 : Polynomial AlgebraicNumbers), Polynomial.X]) P
    have hq_deg_ne0 : q.degree ≠ 0 := by
      intro hd0
      have hq_nat0 : q.natDegree = 0 := Polynomial.natDegree_eq_of_degree_eq_some hd0
      obtain ⟨m₁, hm₁_supp, hm₁_pos⟩ : ∃ m ∈ P.support, 0 < m 1 := by
        by_contra hno
        push Not at hno
        apply hdegY
        apply Nat.eq_zero_of_le_zero
        rw [MvPolynomial.degreeOf_eq_sup]
        apply Finset.sup_le
        intro m hm
        exact hno m hm
      have hexp_eq : ∀ m ∈ P.support, m 1 = m₁ 1 → m = m₁ := by
        intro m hm hm1
        have hd1 : m 0 + m 1 = k := by
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
            hP (MvPolynomial.mem_support_iff.mp hm)
        have hd0' : m₁ 0 + m₁ 1 = k := by
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
            hP (MvPolynomial.mem_support_iff.mp hm₁_supp)
        have hm0 : m 0 = m₁ 0 := by omega
        ext i
        fin_cases i
        · exact hm0
        · exact hm1
      have hq_sum : q = ∑ m ∈ P.support, Polynomial.C (P.coeff m) * Polynomial.X ^ (m 1) := by
        dsimp [q]
        conv_lhs => rw [P.as_sum]
        simp only [map_sum, MvPolynomial.aeval_monomial, Finsupp.prod_of_support_subset _
          (Finset.subset_univ _) _ (fun _ _ => pow_zero _), Fin.prod_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        rfl
      have hcm₁ : q.coeff (m₁ 1) = P.coeff m₁ := by
        rw [hq_sum, Polynomial.finsetSum_coeff]
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [Finset.sum_eq_single m₁]
        · simp
        · intro m hm hne_m
          have hne1 : m₁ 1 ≠ m 1 := fun h1 => hne_m (hexp_eq m hm h1.symm)
          simp [hne1]
        · exact fun hnot => absurd hm₁_supp hnot
      have hzero : q.coeff (m₁ 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hcm₁] at hzero
      exact MvPolynomial.mem_support_iff.mp hm₁_supp hzero
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root q hq_deg_ne0
    have hP_one_μ : MvPolynomial.aeval (![(1 : AlgebraicNumbers), μ]) P = 0 := by
      have hev_μ : Polynomial.aeval μ q = 0 := by
        rw [Polynomial.coe_aeval_eq_eval]
        exact hμ.eq_zero
      have hcomp : (Polynomial.aeval μ).comp
          (MvPolynomial.aeval (![(1 : Polynomial AlgebraicNumbers), Polynomial.X])) =
          MvPolynomial.aeval (![(1 : AlgebraicNumbers), μ]) := by
        apply MvPolynomial.algHom_ext
        intro i
        fin_cases i <;> simp
      exact (AlgHom.congr_fun hcomp P).symm.trans hev_μ
    refine ⟨RatFunc.X, algebraMap AlgebraicNumbers _ μ * RatFunc.X,
      .inl ratFunc_X_notMem_range_algebraMap, ?_⟩
    have hvec : (![(RatFunc.X : RatFunc AlgebraicNumbers),
        algebraMap AlgebraicNumbers _ μ * RatFunc.X]) =
        fun i => (RatFunc.X : RatFunc AlgebraicNumbers) *
          algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers) (![1, μ] i) := by
      ext i
      fin_cases i
      · simp
      · simp [mul_comm]
    rw [hvec, isHomogeneous_aeval_scale hP]
    have hmap0 : MvPolynomial.aeval
        (fun i => algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers) (![1, μ] i)) P =
        algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers)
          (MvPolynomial.aeval (![1, μ]) P) := by
      have hhom : MvPolynomial.aeval
          (fun i => algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers) (![1, μ] i)) =
          (IsScalarTower.toAlgHom AlgebraicNumbers AlgebraicNumbers
            (RatFunc AlgebraicNumbers)).comp (MvPolynomial.aeval (![1, μ])) := by
        apply MvPolynomial.algHom_ext
        intro i
        fin_cases i <;> simp
      exact AlgHom.congr_fun hhom P
    rw [hmap0, hP_one_μ, map_zero, mul_zero]

private theorem degreeOf_one_aeval_X0_shift_zero (x₀ : AlgebraicNumbers)
    (P : MvPolynomial (Fin 2) AlgebraicNumbers) :
    (MvPolynomial.aeval
      ![MvPolynomial.C (-x₀) + MvPolynomial.X (0 : Fin 2),
        (0 : MvPolynomial (Fin 2) AlgebraicNumbers)] P).degreeOf 1 = 0 := by
  let ψ : MvPolynomial (Fin 2) AlgebraicNumbers →ₐ[AlgebraicNumbers]
      MvPolynomial (Fin 2) AlgebraicNumbers :=
    MvPolynomial.aeval
      ![MvPolynomial.C (-x₀) + MvPolynomial.X (0 : Fin 2),
        (0 : MvPolynomial (Fin 2) AlgebraicNumbers)]
  have hvan : ∀ (Q : MvPolynomial (Fin 2) AlgebraicNumbers) (r : Fin 2 →₀ ℕ),
      r 1 ≠ 0 → (ψ Q).coeff r = 0 := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c =>
        intro r hr
        have hCc : ψ (MvPolynomial.C c) = MvPolynomial.C c := by simp [ψ]
        rw [hCc, MvPolynomial.coeff_C]
        have hne0 : (0 : Fin 2 →₀ ℕ) ≠ r := fun h0 => hr (h0 ▸ rfl)
        simp [hne0]
    | add Q₁ Q₂ ih₁ ih₂ =>
        intro r hr
        rw [map_add]
        change (ψ Q₁).coeff r + (ψ Q₂).coeff r = 0
        rw [ih₁ r hr, ih₂ r hr, add_zero]
    | mul_X Q₁ i ih =>
        intro r hr
        rw [map_mul]
        rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
        · have hX0 : ψ (MvPolynomial.X (0 : Fin 2)) =
              MvPolynomial.C (-x₀) + MvPolynomial.X (0 : Fin 2) := by simp [ψ]
          rw [hX0, mul_add]
          change (ψ Q₁ * MvPolynomial.C (-x₀)).coeff r +
              (ψ Q₁ * MvPolynomial.X (0 : Fin 2)).coeff r = 0
          rw [mul_comm (ψ Q₁) (MvPolynomial.C (-x₀)), MvPolynomial.coeff_C_mul, ih r hr,
            mul_zero, zero_add, MvPolynomial.coeff_mul_X']
          split_ifs
          · exact ih _ (by simp [hr])
          · rfl
        · have hX1 : ψ (MvPolynomial.X (1 : Fin 2)) = 0 := by simp [ψ]
          rw [hX1, mul_zero]
          rfl
  apply Nat.eq_zero_of_le_zero
  rw [MvPolynomial.degreeOf_eq_sup]
  apply Finset.sup_le
  intro m hm
  by_contra hm_gt
  have hm_ne : m 1 ≠ 0 := by omega
  exact MvPolynomial.mem_support_iff.mp hm (hvan P m hm_ne)

/-- **Family 3 (Monoid Plane Curves of Arbitrary Degree `d ≥ 1` with a Multiplicity-`(d - 1)`
Point `(x₀, y₀)`)**:
if the Taylor shift `G' = G(x₀ + X₀, y₀ + X₁)` is supported strictly on monomials of total degree
`d - 1` and `d`, then `PlaneGenusAt G` holds unconditionally. -/
private noncomputable def shiftBivarHom (x₀ y₀ : AlgebraicNumbers) :
    MvPolynomial (Fin 2) AlgebraicNumbers →ₐ[AlgebraicNumbers]
      MvPolynomial (Fin 2) AlgebraicNumbers :=
  MvPolynomial.aeval
    ![MvPolynomial.C x₀ + MvPolynomial.X (0 : Fin 2),
      MvPolynomial.C y₀ + MvPolynomial.X (1 : Fin 2)]

private theorem shiftBivarHom_comp (x₁ y₁ x₂ y₂ : AlgebraicNumbers) :
    (shiftBivarHom x₁ y₁).comp (shiftBivarHom x₂ y₂) =
      shiftBivarHom (x₂ + x₁) (y₂ + y₁) := by
  apply MvPolynomial.algHom_ext
  intro i
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · simp [shiftBivarHom]
    ring
  · simp [shiftBivarHom]
    ring

private theorem shiftBivarHom_zero_zero :
    shiftBivarHom 0 0 = AlgHom.id AlgebraicNumbers (MvPolynomial (Fin 2) AlgebraicNumbers) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [shiftBivarHom]

private noncomputable def shiftBivarEquiv (x₀ y₀ : AlgebraicNumbers) :
    MvPolynomial (Fin 2) AlgebraicNumbers ≃ₐ[AlgebraicNumbers]
      MvPolynomial (Fin 2) AlgebraicNumbers :=
  AlgEquiv.ofAlgHom (shiftBivarHom x₀ y₀) (shiftBivarHom (-x₀) (-y₀))
    (by rw [shiftBivarHom_comp, neg_add_cancel, neg_add_cancel, shiftBivarHom_zero_zero])
    (by rw [shiftBivarHom_comp, add_neg_cancel, add_neg_cancel, shiftBivarHom_zero_zero])

set_option maxHeartbeats 600000 in
theorem planeGenusAt_of_monoid_at_point {d : ℕ} (hd : 1 ≤ d)
    (x₀ y₀ : AlgebraicNumbers) (G : MvPolynomial (Fin 2) AlgebraicNumbers)
    (hsupp : ∀ m ∈ (MvPolynomial.aeval
        ![MvPolynomial.C x₀ + MvPolynomial.X (0 : Fin 2),
          MvPolynomial.C y₀ + MvPolynomial.X (1 : Fin 2)] G).support,
      d - 1 ≤ m 0 + m 1 ∧ m 0 + m 1 ≤ d) :
    PlaneGenusAt G := by
  by_cases hIrr : Irreducible G
  · let shiftEquiv := shiftBivarEquiv x₀ y₀
    let G' : MvPolynomial (Fin 2) AlgebraicNumbers := shiftEquiv G
    have hIrr' : Irreducible G' := Irreducible.map shiftEquiv.toRingEquiv hIrr
    have hG_from_G' : ∀ u v : RatFunc AlgebraicNumbers,
        MvPolynomial.aeval ![u, v] G' = 0 →
          MvPolynomial.aeval
            ![algebraMap AlgebraicNumbers _ x₀ + u, algebraMap AlgebraicNumbers _ y₀ + v] G = 0 := by
      intro u v huv
      have hcomp : (MvPolynomial.aeval ![u, v]).comp shiftEquiv.toAlgHom =
          MvPolynomial.aeval
            ![algebraMap AlgebraicNumbers _ x₀ + u, algebraMap AlgebraicNumbers _ y₀ + v] := by
        apply MvPolynomial.algHom_ext
        intro i
        fin_cases i <;> simp [shiftEquiv, shiftBivarEquiv, shiftBivarHom]
      exact (AlgHom.congr_fun hcomp G).symm.trans huv
    have hshift_nonconst : ∀ u v : RatFunc AlgebraicNumbers,
        (u ∉ Set.range (algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers)) ∨
          v ∉ Set.range (algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers))) →
        (algebraMap AlgebraicNumbers _ x₀ + u ∉
            Set.range (algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers)) ∨
          algebraMap AlgebraicNumbers _ y₀ + v ∉
            Set.range (algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers))) := by
      intro u v h
      rcases h with hu | hv
      · left
        rintro ⟨c, hc⟩
        exact hu ⟨c - x₀, by rw [map_sub, hc]; ring⟩
      · right
        rintro ⟨c, hc⟩
        exact hv ⟨c - y₀, by rw [map_sub, hc]; ring⟩
    let G_lo := MvPolynomial.homogeneousComponent (d - 1) G'
    let G_hi := MvPolynomial.homogeneousComponent d G'
    have hG'_split : G' = G_lo + G_hi := by
      ext m
      change G'.coeff m = G_lo.coeff m + G_hi.coeff m
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
      by_cases hm : m ∈ G'.support
      · obtain ⟨hlo, hhi⟩ := hsupp m hm
        have hdeg_m : m.degree = m 0 + m 1 := by
          rw [Finsupp.degree_apply,
            Finset.sum_subset (Finset.subset_univ m.support)
              (fun x _ hx => Finsupp.notMem_support_iff.mp hx),
            Fin.sum_univ_two]
        rw [hdeg_m]
        have hor : m 0 + m 1 = d - 1 ∨ m 0 + m 1 = d := by omega
        rcases hor with h1 | h2
        · have hne : d - 1 ≠ d := by omega
          simp [h1, hne]
        · have hne : d ≠ d - 1 := by omega
          simp [h2, hne]
      · have hc0 : G'.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
        simp [hc0]
    let g_lo : RatFunc AlgebraicNumbers :=
      MvPolynomial.aeval (![(1 : RatFunc AlgebraicNumbers), RatFunc.X]) G_lo
    let g_hi : RatFunc AlgebraicNumbers :=
      MvPolynomial.aeval (![(1 : RatFunc AlgebraicNumbers), RatFunc.X]) G_hi
    have hreduce_degY0 : G'.degreeOf 1 = 0 → PlaneGenusAt G := by
      intro hdegY0
      have hG_eq : G = shiftEquiv.symm G' := (shiftEquiv.symm_apply_apply G).symm
      have hnoY : shiftEquiv.symm G' =
          MvPolynomial.aeval
            ![MvPolynomial.C (-x₀) + MvPolynomial.X (0 : Fin 2),
              (0 : MvPolynomial (Fin 2) AlgebraicNumbers)] G' := by
        change MvPolynomial.aeval
            ![MvPolynomial.C (-x₀) + MvPolynomial.X (0 : Fin 2),
              MvPolynomial.C (-y₀) + MvPolynomial.X (1 : Fin 2)] G' = _
        conv_lhs => rw [G'.as_sum]
        conv_rhs => rw [G'.as_sum]
        simp only [map_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm1 : m 1 = 0 :=
          Nat.eq_zero_of_le_zero (hdegY0 ▸ MvPolynomial.monomial_le_degreeOf 1 hm)
        simp only [MvPolynomial.aeval_monomial, Finsupp.prod_of_support_subset _
          (Finset.subset_univ _) _ (fun _ _ => pow_zero _), Fin.prod_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, hm1, pow_zero]
      apply planeGenusAt_of_degreeOf_Y_le_one
      rw [hG_eq, hnoY, degreeOf_one_aeval_X0_shift_zero]
      exact Nat.zero_le 1
    by_cases hghi : g_hi = 0
    · have hG_hi0 : G_hi = 0 :=
        eq_zero_of_isHomogeneous_aeval_one_X_eq_zero
          (MvPolynomial.homogeneousComponent_isHomogeneous d G') hghi
      have hG'_lo : G' = G_lo := by rw [hG'_split, hG_hi0, add_zero]
      have hhom_G' : G'.IsHomogeneous (d - 1) := by
        rw [hG'_lo]
        exact MvPolynomial.homogeneousComponent_isHomogeneous (d - 1) G'
      rcases exists_nonconst_ratFunc_of_isHomogeneous hhom_G' hIrr'.ne_zero
          with hdegY0 | ⟨u, v, hnc, huv⟩
      · exact hreduce_degY0 hdegY0
      · exact planeGenusAt_of_exists_nonconst_ratFunc_point
          (hshift_nonconst u v hnc) (hG_from_G' u v huv)
    · by_cases hglo : g_lo = 0
      · have hG_lo0 : G_lo = 0 :=
          eq_zero_of_isHomogeneous_aeval_one_X_eq_zero
            (MvPolynomial.homogeneousComponent_isHomogeneous (d - 1) G') hglo
        have hG'_hi : G' = G_hi := by rw [hG'_split, hG_lo0, zero_add]
        have hhom_G' : G'.IsHomogeneous d := by
          rw [hG'_hi]
          exact MvPolynomial.homogeneousComponent_isHomogeneous d G'
        rcases exists_nonconst_ratFunc_of_isHomogeneous hhom_G' hIrr'.ne_zero
            with hdegY0 | ⟨u, v, hnc, huv⟩
        · exact hreduce_degY0 hdegY0
        · exact planeGenusAt_of_exists_nonconst_ratFunc_point
            (hshift_nonconst u v hnc) (hG_from_G' u v huv)
      · let u₀ : RatFunc AlgebraicNumbers := -g_lo / g_hi
        have hu₀_ne : u₀ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hglo) hghi
        let v₀ : RatFunc AlgebraicNumbers := RatFunc.X * u₀
        have hnc_uv : u₀ ∉ Set.range (algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers)) ∨
            v₀ ∉ Set.range (algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers)) := by
          by_contra hboth
          push Not at hboth
          obtain ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩ := hboth
          have hc₁_ne : c₁ ≠ 0 := fun h0 => hu₀_ne (by rw [← hc₁, h0, map_zero])
          have hX_const : (RatFunc.X : RatFunc AlgebraicNumbers) =
              algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers) (c₂ / c₁) := by
            rw [map_div₀, hc₁, hc₂]
            dsimp [v₀]
            field_simp [hu₀_ne]
          exact ratFunc_X_notMem_range_algebraMap ⟨c₂ / c₁, hX_const.symm⟩
        have hev_G' : MvPolynomial.aeval ![u₀, v₀] G' = 0 := by
          have hvec : (![u₀, v₀]) =
              fun i => u₀ * (![(1 : RatFunc AlgebraicNumbers), RatFunc.X] i) := by
            ext i
            fin_cases i
            · simp
            · simp [v₀, mul_comm]
          rw [hG'_split, map_add, hvec,
            isHomogeneous_aeval_scale (MvPolynomial.homogeneousComponent_isHomogeneous (d - 1) G'),
            isHomogeneous_aeval_scale (MvPolynomial.homogeneousComponent_isHomogeneous d G')]
          change u₀ ^ (d - 1) * g_lo + u₀ ^ d * g_hi = 0
          have hd_pow : u₀ ^ d = u₀ ^ (d - 1) * u₀ := by
            conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
          rw [hd_pow]
          have hlin : g_lo + u₀ * g_hi = 0 := by
            dsimp [u₀]
            field_simp [hghi]
            ring
          calc u₀ ^ (d - 1) * g_lo + u₀ ^ (d - 1) * u₀ * g_hi
              = u₀ ^ (d - 1) * (g_lo + u₀ * g_hi) := by ring
            _ = 0 := by rw [hlin, mul_zero]
        exact planeGenusAt_of_exists_nonconst_ratFunc_point
          (hshift_nonconst u₀ v₀ hnc_uv) (hG_from_G' u₀ v₀ hev_G')
  · exact planeGenusAt_of_not_irreducible hIrr

/-! ## 5. Families 4 & 5: All degree-`≤ 2` curves (conics) and all singular cubics -/

private theorem totalDegree_aeval_linear_shift_le (x₀ y₀ : AlgebraicNumbers)
    (G : MvPolynomial (Fin 2) AlgebraicNumbers) :
    (MvPolynomial.aeval
      ![MvPolynomial.C x₀ + MvPolynomial.X (0 : Fin 2),
        MvPolynomial.C y₀ + MvPolynomial.X (1 : Fin 2)] G).totalDegree ≤ G.totalDegree := by
  have h1 : (MvPolynomial.C x₀ + MvPolynomial.X (0 : Fin 2)).totalDegree ≤ 1 := by
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · simp
    · simp
  have h2 : (MvPolynomial.C y₀ + MvPolynomial.X (1 : Fin 2)).totalDegree ≤ 1 := by
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · simp
    · simp
  conv_lhs => rw [G.as_sum]
  rw [map_sum]
  refine le_trans (MvPolynomial.totalDegree_finsetSum G.support _) ?_
  apply Finset.sup_le
  intro m hm
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
    Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
  have hmul1 := MvPolynomial.totalDegree_mul (MvPolynomial.C (G.coeff m))
    ((MvPolynomial.C x₀ + MvPolynomial.X (0 : Fin 2)) ^ m 0 *
      (MvPolynomial.C y₀ + MvPolynomial.X (1 : Fin 2)) ^ m 1)
  have hmul2 := MvPolynomial.totalDegree_mul
    ((MvPolynomial.C x₀ + MvPolynomial.X (0 : Fin 2)) ^ m 0)
    ((MvPolynomial.C y₀ + MvPolynomial.X (1 : Fin 2)) ^ m 1)
  have hpow1 := le_trans (MvPolynomial.totalDegree_pow _ (m 0)) (Nat.mul_le_mul_left (m 0) h1)
  have hpow2 := le_trans (MvPolynomial.totalDegree_pow _ (m 1)) (Nat.mul_le_mul_left (m 1) h2)
  have hc0 : (MvPolynomial.C (G.coeff m) : MvPolynomial (Fin 2) AlgebraicNumbers).totalDegree = 0 :=
    MvPolynomial.totalDegree_C _
  have hm_le : m 0 + m 1 ≤ G.totalDegree := by
    have hd : m.sum (fun _ e => e) ≤ G.totalDegree := MvPolynomial.le_totalDegree hm
    simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using hd
  omega

/-- **Family 4 (All Plane Curves of Total Degree `≤ 2` — Constants, Lines, and All Conics)**:
for **every** `G : MvPolynomial (Fin 2) AlgebraicNumbers` with `G.totalDegree ≤ 2`,
`PlaneGenusAt G` holds unconditionally. -/
theorem planeGenusAt_of_totalDegree_le_two {G : MvPolynomial (Fin 2) AlgebraicNumbers}
    (hdeg : G.totalDegree ≤ 2) :
    PlaneGenusAt G := by
  by_cases hY1 : G.degreeOf 1 ≤ 1
  · exact planeGenusAt_of_degreeOf_Y_le_one hY1
  · have hY2 : G.degreeOf 1 = 2 := by
      have hle : G.degreeOf 1 ≤ G.totalDegree := MvPolynomial.degreeOf_le_totalDegree G 1
      omega
    obtain ⟨m₂, hm₂_supp, hm₂_1⟩ : ∃ m ∈ G.support, m 1 = 2 := by
      by_contra hno
      push Not at hno
      have hle1 : G.degreeOf 1 ≤ 1 := by
        rw [MvPolynomial.degreeOf_eq_sup]
        apply Finset.sup_le
        intro m hm
        have hm_tot : m 0 + m 1 ≤ 2 := by
          have hd := MvPolynomial.le_totalDegree hm
          have hds : m.sum (fun _ e => e) = m 0 + m 1 := by
            simp [Finsupp.sum_fintype, Fin.sum_univ_two]
          omega
        have hne2 := hno m hm
        omega
      omega
    have hm₂_0 : m₂ 0 = 0 := by
      have hm_tot : m₂ 0 + m₂ 1 ≤ 2 := by
        have hd := MvPolynomial.le_totalDegree hm₂_supp
        have hds : m₂.sum (fun _ e => e) = m₂ 0 + m₂ 1 := by
          simp [Finsupp.sum_fintype, Fin.sum_univ_two]
        omega
      omega
    let pY : Polynomial AlgebraicNumbers :=
      MvPolynomial.aeval (![(0 : Polynomial AlgebraicNumbers), Polynomial.X]) G
    have hpY_coeff2 : pY.coeff 2 = G.coeff m₂ := by
      dsimp [pY]
      conv_lhs => rw [G.as_sum]
      rw [map_sum, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single m₂]
      · simp only [MvPolynomial.aeval_monomial, Finsupp.prod_of_support_subset _
          (Finset.subset_univ _) _ (fun _ _ => pow_zero _), Fin.prod_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, hm₂_0, hm₂_1, pow_zero, one_mul]
        change (Polynomial.C (G.coeff m₂) * Polynomial.X ^ 2).coeff 2 = G.coeff m₂
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro m hm hne_m
        simp only [MvPolynomial.aeval_monomial, Finsupp.prod_of_support_subset _
          (Finset.subset_univ _) _ (fun _ _ => pow_zero _), Fin.prod_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        change (Polynomial.C (G.coeff m) *
          ((0 : Polynomial AlgebraicNumbers) ^ m 0 * Polynomial.X ^ m 1)).coeff 2 = 0
        by_cases hm0 : m 0 = 0
        · have hm1_ne2 : m 1 ≠ 2 := by
            intro hm1_2
            apply hne_m
            ext i
            fin_cases i <;> simp [hm0, hm1_2, hm₂_0, hm₂_1]
          simp [hm0, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hm1_ne2]
        · rw [zero_pow hm0, zero_mul, mul_zero, Polynomial.coeff_zero]
      · exact fun hnot => absurd hm₂_supp hnot
    have hpY_deg_ne0 : pY.degree ≠ 0 := by
      intro hd0
      have hnat0 : pY.natDegree = 0 := Polynomial.natDegree_eq_of_degree_eq_some hd0
      have hc0 : pY.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hpY_coeff2] at hc0
      exact MvPolynomial.mem_support_iff.mp hm₂_supp hc0
    obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_root pY hpY_deg_ne0
    have hG_0_y₀ : MvPolynomial.aeval (![(0 : AlgebraicNumbers), y₀]) G = 0 := by
      have hev_y₀ : Polynomial.aeval y₀ pY = 0 := by
        rw [Polynomial.coe_aeval_eq_eval]
        exact hy₀.eq_zero
      have hcomp : (Polynomial.aeval y₀).comp
          (MvPolynomial.aeval (![(0 : Polynomial AlgebraicNumbers), Polynomial.X])) =
          MvPolynomial.aeval (![(0 : AlgebraicNumbers), y₀]) := by
        apply MvPolynomial.algHom_ext
        intro i
        fin_cases i <;> simp
      exact (AlgHom.congr_fun hcomp G).symm.trans hev_y₀
    apply planeGenusAt_of_monoid_at_point (d := 2) (by omega) 0 y₀ G
    intro m hm
    let G' : MvPolynomial (Fin 2) AlgebraicNumbers := MvPolynomial.aeval
      ![MvPolynomial.C (0 : AlgebraicNumbers) + MvPolynomial.X (0 : Fin 2),
        MvPolynomial.C y₀ + MvPolynomial.X (1 : Fin 2)] G
    have hm_G' : m ∈ G'.support := hm
    have htot' : G'.totalDegree ≤ 2 :=
      le_trans (totalDegree_aeval_linear_shift_le 0 y₀ G) hdeg
    have hm_le2 : m 0 + m 1 ≤ 2 := by
      have hd := MvPolynomial.le_totalDegree hm_G'
      have hds : m.sum (fun _ e => e) = m 0 + m 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      omega
    have hm_ge1 : 1 ≤ m 0 + m 1 := by
      by_contra hlt1
      have hm_eq0 : m = 0 := by
        ext i
        fin_cases i <;> simp <;> omega
      have hconst0 : G'.coeff 0 = 0 := by
        rw [← MvPolynomial.constantCoeff_eq]
        change algebraMap AlgebraicNumbers AlgebraicNumbers (MvPolynomial.constantCoeff G') = 0
        rw [← MvPolynomial.aeval_zero]
        have hcomp0 : (MvPolynomial.aeval (0 : Fin 2 → AlgebraicNumbers)).comp
            (MvPolynomial.aeval
              ![MvPolynomial.C (0 : AlgebraicNumbers) + MvPolynomial.X (0 : Fin 2),
                MvPolynomial.C y₀ + MvPolynomial.X (1 : Fin 2)]) =
            MvPolynomial.aeval (![(0 : AlgebraicNumbers), y₀]) := by
          apply MvPolynomial.algHom_ext
          intro i
          fin_cases i <;> simp
        exact (AlgHom.congr_fun hcomp0 G).trans hG_0_y₀
      rw [hm_eq0] at hm_G'
      exact MvPolynomial.mem_support_iff.mp hm_G' hconst0
    exact ⟨hm_ge1, hm_le2⟩

/-- **Family 5 (All Singular Cubic Plane Curves `G.totalDegree ≤ 3` with a Singular Point
`(x₀, y₀)` Where `G = ∂₀G = ∂₁G = 0`)**:
`PlaneGenusAt G` holds unconditionally. -/
theorem planeGenusAt_of_singular_cubic {G : MvPolynomial (Fin 2) AlgebraicNumbers}
    (hdeg : G.totalDegree ≤ 3) (x₀ y₀ : AlgebraicNumbers)
    (hval : MvPolynomial.aeval ![x₀, y₀] G = 0)
    (hdx : MvPolynomial.aeval ![x₀, y₀] (MvPolynomial.pderiv (0 : Fin 2) G) = 0)
    (hdy : MvPolynomial.aeval ![x₀, y₀] (MvPolynomial.pderiv (1 : Fin 2) G) = 0) :
    PlaneGenusAt G := by
  apply planeGenusAt_of_monoid_at_point (d := 3) (by omega) x₀ y₀ G
  intro m hm
  let shift : MvPolynomial (Fin 2) AlgebraicNumbers →ₐ[AlgebraicNumbers]
      MvPolynomial (Fin 2) AlgebraicNumbers :=
    MvPolynomial.aeval
      ![MvPolynomial.C x₀ + MvPolynomial.X (0 : Fin 2),
        MvPolynomial.C y₀ + MvPolynomial.X (1 : Fin 2)]
  let G' : MvPolynomial (Fin 2) AlgebraicNumbers := shift G
  have hm_G' : m ∈ G'.support := hm
  have htot' : G'.totalDegree ≤ 3 :=
    le_trans (totalDegree_aeval_linear_shift_le x₀ y₀ G) hdeg
  have hm_le3 : m 0 + m 1 ≤ 3 := by
    have hd := MvPolynomial.le_totalDegree hm_G'
    have hds : m.sum (fun _ e => e) = m 0 + m 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    omega
  have hev0 : ∀ P : MvPolynomial (Fin 2) AlgebraicNumbers,
      (shift P).coeff 0 = MvPolynomial.aeval ![x₀, y₀] P := by
    intro P
    rw [← MvPolynomial.constantCoeff_eq]
    change algebraMap AlgebraicNumbers AlgebraicNumbers (MvPolynomial.constantCoeff (shift P)) = _
    rw [← MvPolynomial.aeval_zero]
    have hcomp0 : (MvPolynomial.aeval (0 : Fin 2 → AlgebraicNumbers)).comp shift =
        MvPolynomial.aeval ![x₀, y₀] := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [shift]
    exact AlgHom.congr_fun hcomp0 P
  have hpderiv_comm : ∀ (i : Fin 2) (P : MvPolynomial (Fin 2) AlgebraicNumbers),
      MvPolynomial.pderiv i (shift P) = shift (MvPolynomial.pderiv i P) := by
    intro i P
    induction P using MvPolynomial.induction_on with
    | C c => simp [shift]
    | add P₁ P₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | mul_X P₁ j ih =>
        rw [map_mul, Derivation.leibniz, Derivation.leibniz]
        simp only [smul_eq_mul, map_add, map_mul, ih]
        congr 2
        fin_cases i <;> fin_cases j <;> simp [shift]
  have hm_ge2 : 2 ≤ m 0 + m 1 := by
    by_contra hlt2
    have hcases : (m 0 = 0 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1) := by omega
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have hm0 : m = 0 := by ext i; fin_cases i <;> simp [h0, h1]
      have hc0 : G'.coeff 0 = 0 := (hev0 G).trans hval
      rw [hm0] at hm_G'
      exact MvPolynomial.mem_support_iff.mp hm_G' hc0
    · have hm_e0 : m = Finsupp.single 0 1 := by
        ext i; fin_cases i <;> simp [h0, h1]
      have hc1 : (MvPolynomial.pderiv (0 : Fin 2) G').coeff 0 = G'.coeff (Finsupp.single 0 1) := by
        rw [MvPolynomial.coeff_pderiv, zero_add]
        simp
      have hp0 : (MvPolynomial.pderiv (0 : Fin 2) G').coeff 0 = 0 := by
        rw [hpderiv_comm 0 G, hev0]
        exact hdx
      rw [hm_e0] at hm_G'
      exact MvPolynomial.mem_support_iff.mp hm_G' (hc1.symm.trans hp0)
    · have hm_e1 : m = Finsupp.single 1 1 := by
        ext i; fin_cases i <;> simp [h0, h1]
      have hc1 : (MvPolynomial.pderiv (1 : Fin 2) G').coeff 0 = G'.coeff (Finsupp.single 1 1) := by
        rw [MvPolynomial.coeff_pderiv, zero_add]
        simp
      have hp0 : (MvPolynomial.pderiv (1 : Fin 2) G').coeff 0 = 0 := by
        rw [hpderiv_comm 1 G, hev0]
        exact hdy
      rw [hm_e1] at hm_G'
      exact MvPolynomial.mem_support_iff.mp hm_G' (hc1.symm.trans hp0)
  exact ⟨hm_ge2, hm_le3⟩

/-- Unified package of all five unconditional infinite plane-curve families satisfying
`EffectiveMordell.PlaneGenus`. -/
theorem planeGenusAt_five_infinite_families :
    (∀ G : MvPolynomial (Fin 2) AlgebraicNumbers, G.degreeOf 1 ≤ 1 → PlaneGenusAt G) ∧
    (∀ G : MvPolynomial (Fin 2) AlgebraicNumbers, G.degreeOf 0 ≤ 1 → PlaneGenusAt G) ∧
    (∀ (c₁ c₂ : AlgebraicNumbers) (p q : ℕ),
      PlaneGenusAt (MvPolynomial.C c₁ * MvPolynomial.X (1 : Fin 2) ^ p +
        MvPolynomial.C c₂ * MvPolynomial.X (0 : Fin 2) ^ q)) ∧
    (∀ {d : ℕ}, 1 ≤ d → ∀ (x₀ y₀ : AlgebraicNumbers) (G : MvPolynomial (Fin 2) AlgebraicNumbers),
      (∀ m ∈ (MvPolynomial.aeval
          ![MvPolynomial.C x₀ + MvPolynomial.X (0 : Fin 2),
            MvPolynomial.C y₀ + MvPolynomial.X (1 : Fin 2)] G).support,
        d - 1 ≤ m 0 + m 1 ∧ m 0 + m 1 ≤ d) →
      PlaneGenusAt G) ∧
    (∀ G : MvPolynomial (Fin 2) AlgebraicNumbers, G.totalDegree ≤ 2 → PlaneGenusAt G) ∧
    (∀ (G : MvPolynomial (Fin 2) AlgebraicNumbers) (x₀ y₀ : AlgebraicNumbers),
      G.totalDegree ≤ 3 →
      MvPolynomial.aeval ![x₀, y₀] G = 0 →
      MvPolynomial.aeval ![x₀, y₀] (MvPolynomial.pderiv (0 : Fin 2) G) = 0 →
      MvPolynomial.aeval ![x₀, y₀] (MvPolynomial.pderiv (1 : Fin 2) G) = 0 →
      PlaneGenusAt G) :=
  ⟨fun _ h => planeGenusAt_of_degreeOf_Y_le_one h,
   fun _ h => planeGenusAt_of_degreeOf_X_le_one h,
   planeGenusAt_of_weighted_binomial,
   fun hd x₀ y₀ G h => planeGenusAt_of_monoid_at_point hd x₀ y₀ G h,
   fun _ h => planeGenusAt_of_totalDegree_le_two h,
   fun _ x₀ y₀ hd hv hx hy => planeGenusAt_of_singular_cubic hd x₀ y₀ hv hx hy⟩

end TruthMines.PlaneGenusValuativeAndSchemeComparison
