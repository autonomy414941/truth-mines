/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.Trace.Basic
import TruthMines.UniformAbcAndHyperbolicSiegelSubexponential.HyperellipticAndSuperellipticSiegelSubexponential

/-!
# Local-Étale Discriminant Bounds and Kummer Infrastructure for Trinomial Curve Descent

This module provides internal local-different, discriminant, and Kummer-extension infrastructure
used by `NewtonTrinomialCurveSiegel` to bound `S`-integral points on Newton-polygon trinomial
curves via point-dependent Kummer–Belyi extensions:

1. **Local-Étale Unramifiedness and Discriminant Bound (`locally_etale_unramified_and_discr_bound`)**:
   Every extension `L / K` of degree `[L : K] ≤ m` satisfying the local Jacobian étale criterion
   `IsLocallyEtaleOutside K L T₀` for a fixed finite set `T₀ : Finset (FinitePlace K)` is unramified
   at all primes of `𝓞 L` outside `liftFinitePlaceSet L T₀` and satisfies the `S`-independent
   discriminant bound `|discr L| ≤ |discr K|^m * (∏_{v ∈ T₀} N(v))^{(m [K : ℚ])³}`.
   Note that an arbitrary finite étale cover of an open affine curve need **not** produce residue
   fields unramified outside a fixed `T₀` independent of `S` (for instance, lifting `P = p` along
   the squaring map on `ℙ¹ \ {0, 1, ∞}` produces `ℚ(√p)`, which ramifies at the variable prime
   `p ∈ S`); `IsLocallyEtaleOutside K L T₀` applies specifically when local étaleness holds at
   every place outside a fixed `T₀` (including places in `S \ T₀`).
2. **Uniform Multipunctured `ℙ¹` Bound Across Extensions Unramified Outside `T₀`
   (`chevalley_weil_etale_cover_multipunctured_siegel_subexponential`)**:
   Combines `locally_etale_unramified_and_discr_bound` with
   `multipunctured_p1_split_field_uniform_subexponential` to bound `h_L(u)` sub-exponentially in
   `siegelLogConductor S` across all finite place sets `S` of `K` and extensions `L / K` with
   `[L : K] ≤ m` and `IsLocallyEtaleOutside K L T₀` whenever `u ∈ 𝓞_{L, S_L}` evaluates at a
   separable polynomial `P_pun ∈ K[X]` (`3 ≤ P_pun.natDegree`) to an `S_L`-unit.
3. **Kummer-Root Local Étale Certification (`isLocallyEtaleOutside_of_nth_root_divisible`)**:
   Whenever `1 ≤ N`, `T₀` contains all finite places dividing `N` (`∀ v ∉ T₀, v (N : K) = 1`),
   `γ ∈ K` satisfies `IsDivisibleOutside N T₀ γ` (`γ ≠ 0` and `N ∣ ord_v(γ)` for all `v ∉ T₀`),
   and `L / K` is generated (`Algebra.adjoin K {η} = ⊤`) by an `N`-th root `η ∈ L` with
   `η ^ N = algebraMap K L γ`, the extension `L / K` satisfies `IsLocallyEtaleOutside K L T₀`.
   Both the unit condition `v (N : K) = 1` outside `T₀` (without which e.g. `ℚ(i) / ℚ` for
   `N = 2, γ = -1, T₀ = ∅` ramifies at `2`) and the generator condition are essential.
-/

set_option autoImplicit false

namespace TruthMines.EtaleCoverAndTrinomialCurveSiegel

open scoped Classical Finset BigOperators NumberField nonZeroDivisors Polynomial
open NumberField Polynomial
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.UniformAbcAndHyperbolicSiegelSubexponential

/-! ## Section 1: Jacobian Local Étale Criterion & Unramifiedness Outside `T₀` -/

/-- **Jacobian Local Étale Criterion Outside `T₀`**:
An extension of number fields `L / K` is locally étale outside `T₀ : Finset (FinitePlace K)` if at
every finite place `v ∉ T₀` of `K`, `L` is generated over `K` by a root `θ_v ∈ L` of a monic
`v`-integral polynomial `G_v ∈ K[X]` whose derivative `G_v'(θ_v)` is a `w`-adic unit at every
finite place `w` of `L` lying above `v`. -/
def IsLocallyEtaleOutside (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (T₀ : Finset (FinitePlace K)) : Prop :=
  ∀ v : FinitePlace K, v ∉ T₀ →
    ∃ (G_v : K[X]) (θ_v : L),
      G_v.Monic ∧
      (∀ i : ℕ, v (G_v.coeff i) ≤ 1) ∧
      Polynomial.aeval θ_v G_v = 0 ∧
      Algebra.adjoin K ({θ_v} : Set L) = ⊤ ∧
      ∀ w : FinitePlace L, restrictFinitePlace K w = v →
        w (Polynomial.aeval θ_v G_v.derivative) = 1

private lemma exists_ringOfIntegers_of_forall_le_one {K : Type*} [Field K] [NumberField K]
    {y : K} (hy_le : ∀ u : FinitePlace K, u y ≤ 1) :
    ∃ a : 𝓞 K, (a : K) = y := by
  by_cases hy : y = 0
  · exact ⟨0, by simp [hy]⟩
  · have hord_nn : ∀ u : FinitePlace K, 0 ≤ ordPlace u y := by
      intro u
      have hle := hy_le u
      rw [finitePlace_eq_absNorm_zpow_neg_ordPlace u hy] at hle
      have hgt : (1 : ℝ) < (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ) := by
        exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm u.maximalIdeal
      by_contra hlt
      push Not at hlt
      linarith [one_lt_zpow₀ hgt (by omega : (0 : ℤ) < -ordPlace u y)]
    have hle : FractionalIdeal.spanSingleton (𝓞 K)⁰ y ≤ 1 := by
      rw [spanSingleton_eq_prod_primeUnitIdeal hy (Finset.Subset.refl _), Units.coe_prod]
      have hprod :
          ∀ A : Finset (FinitePlace K),
            (∏ u ∈ A,
              (((primeUnitIdeal u) ^ (ordPlace u y) :
                (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)) ≤ 1 := by
        intro A
        induction A using Finset.cons_induction with
        | empty => simp
        | cons u B hu ih =>
          rw [Finset.prod_cons]
          have heq : ordPlace u y = ((ordPlace u y).toNat : ℤ) :=
            (Int.toNat_of_nonneg (hord_nn u)).symm
          have hu_le :
              (((primeUnitIdeal u) ^ (ordPlace u y) :
                (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 := by
            rw [heq, zpow_natCast, Units.val_pow_eq_pow_val, primeUnitIdeal_coe]
            have h1 : ((u.maximalIdeal.asIdeal : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 :=
              FractionalIdeal.coeIdeal_le_one
            exact pow_le_one' h1 _
          exact Left.mul_le_one hu_le ih
      exact hprod _
    have hmem1 : y ∈ FractionalIdeal.spanSingleton (𝓞 K)⁰ (1 : K) := by
      rw [map_one]
      exact hle (FractionalIdeal.mem_spanSingleton_self (𝓞 K)⁰ y)
    obtain ⟨a, ha⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 K)⁰).mp hmem1
    exact ⟨a, by simpa [Algebra.smul_def, NumberField.RingOfIntegers.coe_eq_algebraMap] using ha⟩

private lemma finiteMultiplicity_heightOne_ideal {M : Type*} [Field M] [NumberField M]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 M)) {I : Ideal (𝓞 M)} (hI : I ≠ ⊥) :
    FiniteMultiplicity v.asIdeal I := by
  rw [← emultiplicity_lt_top]
  rw [UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors v.irreducible hI]
  exact WithTop.coe_lt_top _

private lemma finitePlace_ringOfIntegers_eq_one_iff {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) (b : 𝓞 K) :
    v (b : K) = 1 ↔ b ∉ v.maximalIdeal.asIdeal := by
  by_cases hb : b = 0
  · subst hb; simp [v.maximalIdeal.asIdeal.zero_mem]
  · have hmul := FinitePlace.apply_mul_absNorm_pow_eq_one v hb
    have hgt : 1 < Ideal.absNorm v.maximalIdeal.asIdeal :=
      NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    have hfin : FiniteMultiplicity v.maximalIdeal.asIdeal (Ideal.span {b}) :=
      finiteMultiplicity_heightOne_ideal v.maximalIdeal (mt Submodule.span_singleton_eq_bot.mp hb)
    constructor
    · intro hv1 hmem
      rw [hv1, one_mul] at hmul
      have hdvd : v.maximalIdeal.asIdeal ^ 1 ∣ Ideal.span {b} := by
        rw [pow_one, Ideal.dvd_iff_le, Submodule.span_singleton_le_iff_mem]; exact hmem
      have hm_ge : 1 ≤ multiplicity v.maximalIdeal.asIdeal (Ideal.span {b}) :=
        hfin.le_multiplicity_of_pow_dvd hdvd
      have hpow_gt : (1 : ℝ) < ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
          (multiplicity v.maximalIdeal.asIdeal (Ideal.span {b})) := by
        exact_mod_cast Nat.one_lt_pow (by omega) hgt
      linarith
    · intro hnot
      have hm0 : multiplicity v.maximalIdeal.asIdeal (Ideal.span {b}) = 0 :=
        multiplicity_eq_zero_of_not_dvd fun hdvd =>
          hnot ((Ideal.dvd_iff_le.mp hdvd) (Ideal.subset_span rfl))
      rw [hm0, pow_zero, mul_one] at hmul
      exact hmul

private lemma exists_nonPrime_denominator_clearer {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) {x : K} (hvx : v x ≤ 1) :
    ∃ (c a : 𝓞 K), v (c : K) = 1 ∧ (c : K) * x = (a : K) := by
  by_cases hx : x = 0
  · exact ⟨1, 0, by simp, by simp [hx]⟩
  · let T_x : Finset (FinitePlace K) := (sUnitSupport x hx).filter fun u => 1 < u x
    have hnot_sub :
        ∀ u ∈ T_x, ∃ b : 𝓞 K, b ∈ u.maximalIdeal.asIdeal ∧ b ∉ v.maximalIdeal.asIdeal := by
      intro u hu
      have huv : u ≠ v := by
        rintro rfl; linarith [(Finset.mem_filter.mp hu).2]
      have hne_id : u.maximalIdeal.asIdeal ≠ v.maximalIdeal.asIdeal := fun h =>
        huv (FinitePlace.equivHeightOneSpectrum.injective (IsDedekindDomain.HeightOneSpectrum.ext h))
      have hnot_le : ¬ (u.maximalIdeal.asIdeal ≤ v.maximalIdeal.asIdeal) := fun hle =>
        hne_id (u.maximalIdeal.isMaximal.eq_of_le v.maximalIdeal.isMaximal.ne_top hle)
      obtain ⟨b, hbu, hbv⟩ := Set.not_subset.mp hnot_le
      exact ⟨b, hbu, hbv⟩
    choose b hb_mem hb_not using hnot_sub
    let c : 𝓞 K := ∏ u ∈ T_x.attach, (b u.1 u.2) ^ ((-ordPlace u.1 x).toNat)
    have hvc : v (c : K) = 1 := by
      dsimp only [c]; push_cast; rw [map_prod]
      refine Finset.prod_eq_one fun u _ => ?_
      rw [map_pow, (finitePlace_ringOfIntegers_eq_one_iff v _).mpr (hb_not u.1 u.2), one_pow]
    have hall_le : ∀ u' : FinitePlace K, u' ((c : K) * x) ≤ 1 := by
      intro u'
      rw [map_mul]
      by_cases hu'_gt : 1 < u' x
      · have hu'_supp : u' ∈ sUnitSupport x hx :=
          (mem_sUnitSupport_iff hx u').mpr (by linarith)
        let u0 : {u // u ∈ T_x} := ⟨u', Finset.mem_filter.mpr ⟨hu'_supp, hu'_gt⟩⟩
        have hc_split :
            u' (c : K) ≤ u' (((b u0.1 u0.2 : 𝓞 K) : K) ^ ((-ordPlace u' x).toNat)) := by
          dsimp only [c]; push_cast
          rw [map_prod, ← Finset.mul_prod_erase T_x.attach _ (Finset.mem_attach T_x u0)]
          have hrest :
              (∏ w ∈ T_x.attach.erase u0,
                  u' (((b w.1 w.2 : 𝓞 K) : K) ^ ((-ordPlace w.1 x).toNat))) ≤ 1 := by
            have hprod_le : ∀ A : Finset {u // u ∈ T_x},
                (∏ w ∈ A, u' (((b w.1 w.2 : 𝓞 K) : K) ^ ((-ordPlace w.1 x).toNat))) ≤ 1 := by
              intro A
              induction A using Finset.cons_induction with
              | empty => simp
              | cons w B _ ih =>
                rw [Finset.prod_cons]
                have hw_le1 :
                    u' (((b w.1 w.2 : 𝓞 K) : K) ^ ((-ordPlace w.1 x).toNat)) ≤ 1 := by
                  rw [map_pow]
                  exact pow_le_one₀ (apply_nonneg u' _)
                    (IsSIntegral.ringOfIntegers_coe ∅ (b w.1 w.2) u' (Finset.notMem_empty u'))
                have hB_nn :
                    0 ≤ ∏ v' ∈ B, u' (((b v'.1 v'.2 : 𝓞 K) : K) ^ ((-ordPlace v'.1 x).toNat)) :=
                  Finset.prod_nonneg fun _ _ => apply_nonneg u' _
                have hw_nn : 0 ≤ u' (((b w.1 w.2 : 𝓞 K) : K) ^ ((-ordPlace w.1 x).toNat)) :=
                  apply_nonneg u' _
                nlinarith
            exact hprod_le _
          have hnn0 : 0 ≤ u' (((b u0.1 u0.2 : 𝓞 K) : K) ^ ((-ordPlace u0.1 x).toNat)) :=
            apply_nonneg u' _
          simpa [u0] using mul_le_of_le_one_right hnn0 hrest
        have hb_ne : b u0.1 u0.2 ≠ 0 := fun h0 => by
          have hv1 := (finitePlace_ringOfIntegers_eq_one_iff v _).mpr (hb_not u0.1 u0.2)
          rw [h0] at hv1; simp at hv1
        have hmul_b := FinitePlace.apply_mul_absNorm_pow_eq_one u' hb_ne
        have hfin_b : FiniteMultiplicity u'.maximalIdeal.asIdeal (Ideal.span {b u0.1 u0.2}) :=
          finiteMultiplicity_heightOne_ideal u'.maximalIdeal
            (mt Submodule.span_singleton_eq_bot.mp hb_ne)
        have hm_ge1 : 1 ≤ multiplicity u'.maximalIdeal.asIdeal (Ideal.span {b u0.1 u0.2}) :=
          hfin_b.le_multiplicity_of_pow_dvd
            (by rw [pow_one, Ideal.dvd_iff_le, Submodule.span_singleton_le_iff_mem]; exact hb_mem u0.1 u0.2)
        have hN_gt : (1 : ℝ) < (Ideal.absNorm u'.maximalIdeal.asIdeal : ℝ) := by
          exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm u'.maximalIdeal
        have hpow_ge :
            (Ideal.absNorm u'.maximalIdeal.asIdeal : ℝ) ≤
              ((Ideal.absNorm u'.maximalIdeal.asIdeal : ℝ)) ^
                (multiplicity u'.maximalIdeal.asIdeal (Ideal.span {b u0.1 u0.2})) := by
          simpa using pow_le_pow_right₀ hN_gt.le hm_ge1
        have hub_le : u' ((b u0.1 u0.2 : 𝓞 K) : K) * (Ideal.absNorm u'.maximalIdeal.asIdeal : ℝ) ≤ 1 := by
          calc
            u' ((b u0.1 u0.2 : 𝓞 K) : K) * (Ideal.absNorm u'.maximalIdeal.asIdeal : ℝ)
              ≤ u' ((b u0.1 u0.2 : 𝓞 K) : K) *
                  ((Ideal.absNorm u'.maximalIdeal.asIdeal : ℝ)) ^
                    (multiplicity u'.maximalIdeal.asIdeal (Ideal.span {b u0.1 u0.2})) :=
                mul_le_mul_of_nonneg_left hpow_ge (apply_nonneg _ _)
            _ = 1 := hmul_b
        have hord_neg : ordPlace u' x < 0 := by
          have heq := finitePlace_eq_absNorm_zpow_neg_ordPlace u' hx
          by_contra hnn; push Not at hnn
          have hle1 : (Ideal.absNorm u'.maximalIdeal.asIdeal : ℝ) ^ (-ordPlace u' x) ≤ 1 :=
            zpow_le_one_of_nonpos₀ hN_gt.le (by omega)
          linarith
        let m : ℕ := (-ordPlace u' x).toNat
        have hm_eq : -ordPlace u' x = (m : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
        have hux_eq : u' x = (Ideal.absNorm u'.maximalIdeal.asIdeal : ℝ) ^ m := by
          rw [finitePlace_eq_absNorm_zpow_neg_ordPlace u' hx, hm_eq, zpow_natCast]
        calc
          u' (c : K) * u' x
            ≤ u' (((b u0.1 u0.2 : 𝓞 K) : K) ^ m) *
                (Ideal.absNorm u'.maximalIdeal.asIdeal : ℝ) ^ m := by
                rw [← hux_eq]
                exact mul_le_mul_of_nonneg_right hc_split (apply_nonneg _ _)
          _ = (u' ((b u0.1 u0.2 : 𝓞 K) : K) *
                (Ideal.absNorm u'.maximalIdeal.asIdeal : ℝ)) ^ m := by
                rw [map_pow, mul_pow]
          _ ≤ 1 := pow_le_one₀ (by positivity) hub_le
      · push Not at hu'_gt
        have hc_le1 : u' (c : K) ≤ 1 :=
          IsSIntegral.ringOfIntegers_coe ∅ c u' (Finset.notMem_empty u')
        calc
          u' (c : K) * u' x ≤ 1 * u' x := mul_le_mul_of_nonneg_right hc_le1 (apply_nonneg u' x)
          _ ≤ 1 := by linarith
    obtain ⟨a, ha⟩ := exists_ringOfIntegers_of_forall_le_one hall_le
    exact ⟨c, a, hvc, ha.symm⟩

/-- Every finite place `w` of `L` whose restriction to `K` lies outside `T₀` does not divide
`differentIdeal (𝓞 K) (𝓞 L)` whenever `IsLocallyEtaleOutside K L T₀` holds. -/
private lemma not_dvd_differentIdeal_of_isLocallyEtaleOutside
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {T₀ : Finset (FinitePlace K)} (het : IsLocallyEtaleOutside K L T₀)
    (w : FinitePlace L) (hw : restrictFinitePlace K w ∉ T₀) :
    ¬ (w.maximalIdeal.asIdeal ∣ differentIdeal (𝓞 K) (𝓞 L)) := by
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  let v := restrictFinitePlace K w
  obtain ⟨G_v, θ_v, hmon, hv_coeff, hroot, hgen, hw_deriv⟩ := het v hw
  let d : ℕ := G_v.natDegree
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have hd_eq : G_v.natDegree = 0 := by omega
    rw [Polynomial.eq_one_of_monic_natDegree_zero hmon hd_eq, map_one] at hroot
    exact one_ne_zero hroot
  have hclear_all :
      ∀ i : Fin d, ∃ (c_i a_i : 𝓞 K), v (c_i : K) = 1 ∧ (c_i : K) * G_v.coeff i = (a_i : K) :=
    fun i => exists_nonPrime_denominator_clearer v (hv_coeff i)
  choose c_f a_f hvc_f hca_f using hclear_all
  let c : 𝓞 K := ∏ i : Fin d, c_f i
  have hvc : v (c : K) = 1 := by
    dsimp only [c]; push_cast; rw [map_prod]
    exact Finset.prod_eq_one fun i _ => hvc_f i
  have hc_ne : (c : K) ≠ 0 := fun h0 => by rw [h0, map_zero] at hvc; norm_num at hvc
  let coeffInt : Fin d → 𝓞 K := fun i =>
    c ^ (d - 1 - (i : ℕ)) * a_f i * ∏ j ∈ Finset.univ.erase i, c_f j
  have hcoeffInt_coe :
      ∀ i : Fin d, ((coeffInt i : 𝓞 K) : K) = (c : K) ^ (d - (i : ℕ)) * G_v.coeff i := by
    intro i
    have hsplit_c : c = c_f i * ∏ j ∈ Finset.univ.erase i, c_f j :=
      (Finset.mul_prod_erase Finset.univ c_f (Finset.mem_univ i)).symm
    have hsub : d - (i : ℕ) = (d - 1 - (i : ℕ)) + 1 := by have := i.2; omega
    have hca : ((a_f i : 𝓞 K) : K) = ((c_f i : 𝓞 K) : K) * G_v.coeff i := (hca_f i).symm
    have hcs : ((c : 𝓞 K) : K) =
        ((c_f i : 𝓞 K) : K) * ∏ j ∈ Finset.univ.erase i, ((c_f j : 𝓞 K) : K) := by
      have := congrArg (fun x : 𝓞 K => (x : K)) hsplit_c
      simpa using this
    have hlhs : ((coeffInt i : 𝓞 K) : K) =
        ((c : 𝓞 K) : K) ^ (d - 1 - (i : ℕ)) * ((a_f i : 𝓞 K) : K) *
          ∏ j ∈ Finset.univ.erase i, ((c_f j : 𝓞 K) : K) := by
      dsimp only [coeffInt]; simp
    rw [hlhs, hsub, pow_succ, hca, hcs]; ring
  let H_v : (𝓞 K)[X] := X ^ d + ∑ i : Fin d, Polynomial.C (coeffInt i) * X ^ (i : ℕ)
  have hHv_monic : H_v.Monic := by
    refine Polynomial.monic_X_pow_add ?_
    refine (Polynomial.degree_lt_iff_coeff_zero _ d).mpr fun m hm => ?_
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hne : m ≠ (i : ℕ) := by have := i.2; omega
    simp [hne]
  let φ_K : 𝓞 K →+* K := algebraMap (𝓞 K) K
  have hHv_map :
      H_v.map φ_K =
        X ^ d + ∑ i : Fin d, Polynomial.C ((c : K) ^ (d - (i : ℕ)) * G_v.coeff i) * X ^ (i : ℕ) := by
    dsimp only [H_v]
    rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    congr 2; simpa [φ_K, NumberField.RingOfIntegers.coe_eq_algebraMap] using hcoeffInt_coe i
  have hGv_expand : G_v = X ^ d + ∑ i : Fin d, Polynomial.C (G_v.coeff i) * X ^ (i : ℕ) := by
    conv_lhs => rw [G_v.as_sum_range_C_mul_X_pow]
    rw [Finset.sum_range_succ, add_comm]
    have hlead : Polynomial.C (G_v.coeff d) * X ^ d = X ^ d := by
      rw [hmon.coeff_natDegree, map_one, one_mul]
    rw [hlead, ← Fin.sum_univ_eq_sum_range (fun j => Polynomial.C (G_v.coeff j) * X ^ j) d]
  let c_L : L := algebraMap K L (c : K)
  have hHv_eval :
      ∀ z : L, Polynomial.aeval (c_L * z) (H_v.map φ_K) = c_L ^ d * Polynomial.aeval z G_v := by
    intro z; rw [hHv_map]; conv_rhs => rw [hGv_expand]
    simp only [map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C]
    rw [mul_add, mul_pow, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpow_c : c_L ^ (d - (i : ℕ)) * (c_L * z) ^ (i : ℕ) = c_L ^ d * z ^ (i : ℕ) := by
      rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel i.2.le]
    calc
      ((algebraMap K L) (c : K)) ^ (d - (i : ℕ)) * (algebraMap K L) (G_v.coeff (i : ℕ)) *
          ((algebraMap K L) (c : K) * z) ^ (i : ℕ)
        = (algebraMap K L) (G_v.coeff (i : ℕ)) *
            (c_L ^ (d - (i : ℕ)) * (c_L * z) ^ (i : ℕ)) := by dsimp only [c_L]; ring
      _ = c_L ^ d * ((algebraMap K L) (G_v.coeff (i : ℕ)) * z ^ (i : ℕ)) := by
            rw [hpow_c]; ring
  have hHv_deriv_eval :
      Polynomial.aeval (c_L * θ_v) (H_v.map φ_K).derivative =
        c_L ^ (d - 1) * Polynomial.aeval θ_v G_v.derivative := by
    rw [hHv_map]; conv_rhs => rw [hGv_expand]
    rw [Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_X_pow,
      Polynomial.derivative_sum, Polynomial.derivative_sum]
    simp only [Polynomial.derivative_C_mul_X_pow]
    simp only [map_add, map_sum, Polynomial.aeval_mul, Polynomial.aeval_C,
      Polynomial.aeval_X_pow]
    rw [mul_add, Finset.mul_sum]; congr 1
    · rw [mul_pow]; ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
      · simp [hi0]
      · have hpow_c :
            c_L ^ (d - (i : ℕ)) * (c_L * θ_v) ^ ((i : ℕ) - 1) =
              c_L ^ (d - 1) * θ_v ^ ((i : ℕ) - 1) := by
          have heq : (d - (i : ℕ)) + ((i : ℕ) - 1) = d - 1 := by have := i.2; omega
          rw [mul_pow, ← mul_assoc, ← pow_add, heq]
        have hlhs_i :
            (algebraMap K L) (((c : K) ^ (d - (i : ℕ)) * G_v.coeff (i : ℕ)) * ((i : ℕ) : K)) *
                (c_L * θ_v) ^ ((i : ℕ) - 1) =
              ((algebraMap K L) (G_v.coeff (i : ℕ) * ((i : ℕ) : K))) *
                (c_L ^ (d - (i : ℕ)) * (c_L * θ_v) ^ ((i : ℕ) - 1)) := by
          dsimp only [c_L]; simp only [map_mul, map_pow]; ring
        rw [hlhs_i, hpow_c]; ring
  have hα_root_K : Polynomial.aeval (c_L * θ_v) (H_v.map φ_K) = 0 := by
    rw [hHv_eval θ_v, hroot, mul_zero]
  have hα_int_OK : IsIntegral (𝓞 K) (c_L * θ_v) := by
    refine ⟨H_v, hHv_monic, ?_⟩
    have hcomp : algebraMap (𝓞 K) L = (algebraMap K L).comp φ_K :=
      IsScalarTower.algebraMap_eq (𝓞 K) K L
    rw [hcomp, ← Polynomial.eval₂_map, ← Polynomial.aeval_def]
    exact hα_root_K
  let α : 𝓞 L := ⟨c_L * θ_v, isIntegral_trans (R := ℤ) _ hα_int_OK⟩
  have hα_coe : algebraMap (𝓞 L) L α = c_L * θ_v := rfl
  have hgen_α : Algebra.adjoin K {algebraMap (𝓞 L) L α} = ⊤ := by
    rw [eq_top_iff, ← hgen]
    refine Algebra.adjoin_le (Set.singleton_subset_iff.mpr ?_)
    have hθ_eq : θ_v = algebraMap K L ((c : K)⁻¹) * algebraMap (𝓞 L) L α := by
      rw [hα_coe]; dsimp only [c_L]
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul]
    rw [hθ_eq]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Algebra.self_mem_adjoin_singleton K _)
  let M_α : (𝓞 K)[X] := minpoly (𝓞 K) α
  have hα_OK_int : IsIntegral (𝓞 K) α := IsIntegralClosure.isIntegral (𝓞 K) L α
  have hM_monic : M_α.Monic := minpoly.monic hα_OK_int
  have hM_dvd_K : (M_α.map φ_K) ∣ (H_v.map φ_K) := by
    have hM_eq : M_α.map φ_K = minpoly K (algebraMap (𝓞 L) L α) :=
      (minpoly.isIntegrallyClosed_eq_field_fractions K L hα_OK_int).symm
    rw [hM_eq]
    exact minpoly.dvd K (algebraMap (𝓞 L) L α) (by rwa [hα_coe])
  have hmod_zero : H_v %ₘ M_α = 0 := by
    have hmap_mod : (H_v %ₘ M_α).map φ_K = (H_v.map φ_K) %ₘ (M_α.map φ_K) :=
      Polynomial.map_modByMonic φ_K hM_monic
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd (hM_monic.map φ_K)).mpr hM_dvd_K] at hmap_mod
    exact Polynomial.map_injective φ_K (IsFractionRing.injective (𝓞 K) K) (by simpa using hmap_mod)
  let Q_v : (𝓞 K)[X] := H_v /ₘ M_α
  have hHv_fac : H_v = M_α * Q_v := by
    have hdiv := (Polynomial.modByMonic_add_div H_v (q := M_α)).symm
    rwa [hmod_zero, zero_add] at hdiv
  let β : 𝓞 L := Polynomial.aeval α H_v.derivative
  have hβ_mem_diff : β ∈ differentIdeal (𝓞 K) (𝓞 L) := by
    dsimp only [β]
    rw [hHv_fac, Polynomial.derivative_mul, map_add, map_mul, map_mul,
      minpoly.aeval (𝓞 K) α, zero_mul, add_zero]
    exact Ideal.mul_mem_right _ _ (aeval_derivative_mem_differentIdeal (𝓞 K) K L α hgen_α)
  have hβ_coe : (β : L) = Polynomial.aeval (c_L * θ_v) (H_v.map φ_K).derivative := by
    have haev : ∀ P : (𝓞 K)[X],
        algebraMap (𝓞 L) L (Polynomial.aeval α P) = Polynomial.aeval (c_L * θ_v) (P.map φ_K) := by
      intro P
      refine Polynomial.induction_on' P
        (fun P₁ P₂ h₁ h₂ => by simp [h₁, h₂])
        (fun n a_c => ?_)
      rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
        map_mul, map_pow, hα_coe]
      congr 1
    dsimp only [β]
    change algebraMap (𝓞 L) L (Polynomial.aeval α H_v.derivative) = _
    rw [haev H_v.derivative, Polynomial.derivative_map]
  have hw_β : w (β : L) = 1 := by
    rw [hβ_coe, hHv_deriv_eval, map_mul, map_pow, hw_deriv w rfl, mul_one,
      (finitePlace_algebraMap_eq_one_iff w (c : K)).mpr hvc, one_pow]
  intro hdvd
  exact ((finitePlace_ringOfIntegers_eq_one_iff w β).mp hw_β)
    ((Ideal.dvd_iff_le.mp hdvd) hβ_mem_diff)

/-! ## Section 2: Dedekind–Frobenius Local Different Exponent Bound & Quantitative Chevalley–Weil -/

private lemma exists_normalClosureRat (L : Type*) [Field L] [NumberField L] :
    ∃ (N : Type) (_ : Field N) (_ : NumberField N),
      Fintype.card (L →ₐ[ℚ] N) = Module.finrank ℚ L ∧
      ∀ x : L, algebraMap ℚ N (Algebra.trace ℚ L x) = ∑ σ : (L →ₐ[ℚ] N), σ x := by
  let N₀ : Type := ↥(IntermediateField.normalClosure ℚ L (AlgebraicClosure ℚ))
  have : FiniteDimensional ℚ N₀ :=
    normalClosure.is_finiteDimensional ℚ L (AlgebraicClosure ℚ)
  let instNF : NumberField N₀ := {}
  let eqv : (L →ₐ[ℚ] N₀) ≃ (L →ₐ[ℚ] AlgebraicClosure ℚ) :=
    { toFun := fun g => (IntermediateField.val _).comp g
      invFun := fun f =>
        f.codRestrict (IntermediateField.normalClosure ℚ L (AlgebraicClosure ℚ)).toSubalgebra
          (fun x => AlgHom.fieldRange_le_normalClosure f ⟨x, rfl⟩)
      left_inv := fun g => by ext x; rfl
      right_inv := fun f => by ext x; rfl }
  have hcard : Fintype.card (L →ₐ[ℚ] N₀) = Module.finrank ℚ L := by
    rw [Fintype.card_congr eqv]
    exact AlgHom.card ℚ L (AlgebraicClosure ℚ)
  have htrace : ∀ x : L, algebraMap ℚ N₀ (Algebra.trace ℚ L x) = ∑ σ : (L →ₐ[ℚ] N₀), σ x := by
    intro x
    let ι : N₀ →+* AlgebraicClosure ℚ := (IntermediateField.val _).toRingHom
    apply ι.injective
    have hcomp : ι.comp (algebraMap ℚ N₀) = algebraMap ℚ (AlgebraicClosure ℚ) :=
      RingHom.ext_rat _ _
    have hlhs :
        ι (algebraMap ℚ N₀ (Algebra.trace ℚ L x)) =
          algebraMap ℚ (AlgebraicClosure ℚ) (Algebra.trace ℚ L x) := by
      rw [← RingHom.comp_apply, hcomp]
    rw [hlhs, trace_eq_sum_embeddings (K := ℚ) (L := L) (E := AlgebraicClosure ℚ), map_sum]
    symm
    exact Fintype.sum_equiv eqv (fun σ => ι (σ x)) (fun τ => τ x) (fun _ => rfl)
  exact ⟨N₀, inferInstance, instNF, hcard, htrace⟩

private lemma pow_prime_sub_mem_pow_succ {R : Type*} [CommRing R] {M : Ideal R}
    {p₀ : ℕ} (hp₀ : Nat.Prime p₀) (hpM : (p₀ : R) ∈ M)
    {t : ℕ} (ht : 1 ≤ t) {x y : R} (hxy : x - y ∈ M ^ t) :
    x ^ p₀ - y ^ p₀ ∈ M ^ (t + 1) := by
  let z : R := x - y
  have hz : z ∈ M ^ t := hxy
  have hx_eq : x = y + z := by dsimp only [z]; ring
  have hp_ge2 : 2 ≤ p₀ := hp₀.two_le
  have hp_sub : p₀ = (p₀ - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ p₀)).symm
  have hexpand :
      (y + z) ^ p₀ - y ^ p₀ =
        (∑ k ∈ Finset.range (p₀ - 1),
            y ^ (k + 1) * z ^ (p₀ - (k + 1)) * (Nat.choose p₀ (k + 1) : R)) + z ^ p₀ := by
    have h1 : (y + z) ^ p₀ = ∑ m ∈ Finset.range (p₀ + 1),
        y ^ m * z ^ (p₀ - m) * (Nat.choose p₀ m : R) := add_pow y z p₀
    rw [h1, Finset.sum_range_succ, hp_sub, Finset.sum_range_succ']
    simp only [← hp_sub, Nat.sub_self, Nat.sub_zero, pow_zero, one_mul, mul_one,
      Nat.choose_self, Nat.choose_zero_right, Nat.cast_one]
    ring
  rw [hx_eq, hexpand]
  refine Ideal.add_mem _ (Ideal.sum_mem _ fun k hk => ?_) ?_
  · have hk_lt : k + 1 < p₀ := by
      have := Finset.mem_range.mp hk; omega
    obtain ⟨c, hc⟩ := hp₀.dvd_choose_self (by omega : k + 1 ≠ 0) hk_lt
    have hc_mem : (Nat.choose p₀ (k + 1) : R) ∈ M := by
      rw [hc, Nat.cast_mul]; exact Ideal.mul_mem_right _ _ hpM
    have hrem_pos : p₀ - (k + 1) = (p₀ - (k + 2)) + 1 := by omega
    have hz_mem : y ^ (k + 1) * z ^ (p₀ - (k + 1)) ∈ M ^ t := by
      rw [hrem_pos, pow_succ' z (p₀ - (k + 2))]
      have : y ^ (k + 1) * (z * z ^ (p₀ - (k + 2))) =
          z * (y ^ (k + 1) * z ^ (p₀ - (k + 2))) := by ring
      rw [this]
      exact Ideal.mul_mem_right _ _ hz
    have hmul :
        y ^ (k + 1) * z ^ (p₀ - (k + 1)) * (Nat.choose p₀ (k + 1) : R) ∈ M ^ t * M :=
      Ideal.mul_mem_mul hz_mem hc_mem
    rwa [← pow_succ] at hmul
  · have hpow : z ^ p₀ ∈ (M ^ t) ^ p₀ := Ideal.pow_mem_pow hz p₀
    rw [← pow_mul] at hpow
    have hge : t + 1 ≤ t * p₀ := by nlinarith
    exact (Ideal.pow_le_pow_right hge) hpow

private lemma pow_prime_pow_sub_mem_pow {R : Type*} [CommRing R] {M : Ideal R}
    {p₀ : ℕ} (hp₀ : Nat.Prime p₀) (hpM : (p₀ : R) ∈ M)
    (k : ℕ) {x y : R} (hxy : x - y ∈ M) :
    x ^ (p₀ ^ k) - y ^ (p₀ ^ k) ∈ M ^ (k + 1) := by
  induction k with
  | zero => simpa using hxy
  | succ k ih =>
    rw [pow_succ p₀ k, pow_mul, pow_mul]
    exact pow_prime_sub_mem_pow_succ hp₀ hpM (Nat.succ_pos k) ih

private lemma quotient_pow_absNorm_pow_eq_self {M : Type*} [Field M] [NumberField M]
    (P : Ideal (𝓞 M)) [hP_max : P.IsMaximal] (hP_ne : P ≠ ⊥)
    (m : ℕ) (z : (𝓞 M) ⧸ P) :
    z ^ ((Ideal.absNorm P) ^ m) = z := by
  let _ : Field ((𝓞 M) ⧸ P) := Ideal.Quotient.field P
  let v_spec : IsDedekindDomain.HeightOneSpectrum (𝓞 M) := ⟨P, hP_max.isPrime, hP_ne⟩
  have hcard_pos : 0 < Ideal.absNorm P :=
    Nat.zero_lt_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm v_spec)
  have hnat_card : Nat.card ((𝓞 M) ⧸ P) = Ideal.absNorm P := rfl
  have hfin : Finite ((𝓞 M) ⧸ P) := Nat.finite_of_card_ne_zero (by
    rw [hnat_card]; exact hcard_pos.ne')
  let _ : Fintype ((𝓞 M) ⧸ P) := Fintype.ofFinite ((𝓞 M) ⧸ P)
  have hcard_eq : Fintype.card ((𝓞 M) ⧸ P) = Ideal.absNorm P := by
    rw [← Nat.card_eq_fintype_card, hnat_card]
  have hone : ∀ w : (𝓞 M) ⧸ P, w ^ (Ideal.absNorm P) = w := by
    intro w
    by_cases hw : w = 0
    · subst hw; exact zero_pow hcard_pos.ne'
    · let u : ((𝓞 M) ⧸ P)ˣ := Units.mk0 w hw
      have hu_card : Fintype.card ((𝓞 M) ⧸ P)ˣ = Ideal.absNorm P - 1 := by
        rw [Fintype.card_units, hcard_eq]
      have hpow_u : u ^ (Ideal.absNorm P - 1) = 1 := by
        rw [← hu_card]; exact pow_card_eq_one
      have hval : (w : (𝓞 M) ⧸ P) ^ (Ideal.absNorm P - 1) = 1 := by
        have h1 := congrArg Units.val hpow_u
        simpa [u] using h1
      have hsub : Ideal.absNorm P = (Ideal.absNorm P - 1) + 1 :=
        (Nat.sub_add_cancel hcard_pos).symm
      rw [hsub, pow_succ, hval, one_mul]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_mul, ih, hone z]

private lemma ideal_span_prime_split {M : Type*} [Field M] [NumberField M]
    {p₀ : ℕ} (hp₀ : Nat.Prime p₀)
    (P : Ideal (𝓞 M)) [hP_max : P.IsMaximal] (hP_ne : P ≠ ⊥) (hp_mem : (p₀ : 𝓞 M) ∈ P) :
    ∃ (e : ℕ) (J : Ideal (𝓞 M)),
      1 ≤ e ∧ e ≤ Module.finrank ℚ M ∧
      Ideal.span {(p₀ : 𝓞 M)} = P ^ e * J ∧
      ¬ (J ≤ P) ∧
      Ideal.absNorm P = p₀ ^ (P.inertiaDeg ℤ) := by
  let c_p : 𝓞 M := (p₀ : 𝓞 M)
  have hcp_ne : c_p ≠ 0 := Nat.cast_ne_zero.mpr hp₀.ne_zero
  let I_p : Ideal (𝓞 M) := Ideal.span {c_p}
  have hIp_ne : I_p ≠ ⊥ := mt Submodule.span_singleton_eq_bot.mp hcp_ne
  let v₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 M) := ⟨P, hP_max.isPrime, hP_ne⟩
  let w₀ : FinitePlace M := FinitePlace.equivHeightOneSpectrum.symm v₀
  have hw₀_id : w₀.maximalIdeal.asIdeal = P := by
    dsimp only [w₀, v₀]
    exact congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal
      (FinitePlace.equivHeightOneSpectrum.apply_symm_apply _)
  have hfin_supp : (Function.mulSupport fun w : FinitePlace M => w (c_p : M)).Finite :=
    FinitePlace.hasFiniteMulSupport_int hcp_ne
  let S_p : Finset (FinitePlace M) := insert w₀ hfin_supp.toFinset
  have hfact := FinitePlace.finprod_finitePlace_pow_multiplicity (K := M) hIp_ne
  have hsupp :
      Function.mulSupport
          (fun w : FinitePlace M => w.maximalIdeal.asIdeal ^ multiplicity w.maximalIdeal.asIdeal I_p) ⊆
        (S_p : Set (FinitePlace M)) := by
    intro w hw
    rw [Function.mem_mulSupport] at hw
    have hm_ne : multiplicity w.maximalIdeal.asIdeal I_p ≠ 0 := fun h0 => by
      rw [h0, pow_zero] at hw; exact hw rfl
    refine Finset.mem_coe.mpr (Finset.mem_insert_of_mem ?_)
    rw [Set.Finite.mem_toFinset, Function.mem_mulSupport]
    intro hw1
    have hmul := FinitePlace.apply_mul_absNorm_pow_eq_one w hcp_ne
    rw [hw1, one_mul] at hmul
    have hgt : (1 : ℝ) < ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)) ^
        (multiplicity w.maximalIdeal.asIdeal I_p) := by
      exact_mod_cast Nat.one_lt_pow hm_ne
        (NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
    linarith
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp,
    ← Finset.mul_prod_erase S_p _ (Finset.mem_insert_self w₀ _), hw₀_id] at hfact
  let e : ℕ := multiplicity P I_p
  let J : Ideal (𝓞 M) :=
    ∏ w ∈ S_p.erase w₀, w.maximalIdeal.asIdeal ^ multiplicity w.maximalIdeal.asIdeal I_p
  have he_ge1 : 1 ≤ e :=
    (finiteMultiplicity_heightOne_ideal v₀ hIp_ne).le_multiplicity_of_pow_dvd
      (by change P ^ 1 ∣ I_p; rw [pow_one, Ideal.dvd_iff_le, Submodule.span_singleton_le_iff_mem]; exact hp_mem)
  have hJ_not_le : ¬ (J ≤ P) := by
    have hnot_each : ∀ w ∈ S_p.erase w₀,
        ¬ (w.maximalIdeal.asIdeal ^ multiplicity w.maximalIdeal.asIdeal I_p ≤ P) := by
      intro w hw hle
      have hw_ne : w ≠ w₀ := (Finset.mem_erase.mp hw).1
      have hid_ne : w.maximalIdeal.asIdeal ≠ P := by
        rw [← hw₀_id]
        exact fun h => hw_ne (FinitePlace.equivHeightOneSpectrum.injective
          (IsDedekindDomain.HeightOneSpectrum.ext h))
      exact hid_ne (w.maximalIdeal.isMaximal.eq_of_le hP_max.ne_top (hP_max.isPrime.le_of_pow_le hle))
    have hprod_not :
        ∀ A : Finset (FinitePlace M),
          (∀ w ∈ A, ¬ (w.maximalIdeal.asIdeal ^ multiplicity w.maximalIdeal.asIdeal I_p ≤ P)) →
          ¬ ((∏ w ∈ A, w.maximalIdeal.asIdeal ^ multiplicity w.maximalIdeal.asIdeal I_p) ≤ P) := by
      intro A
      induction A using Finset.cons_induction with
      | empty =>
        intro _ h1
        rw [Finset.prod_empty, Ideal.one_eq_top] at h1
        exact hP_max.ne_top (top_unique h1)
      | cons u B hu ih =>
        intro hAB hle
        rw [Finset.prod_cons] at hle
        rcases hP_max.isPrime.mul_le.mp hle with hu_le | hB_le
        · exact hAB u (Finset.mem_cons_self u B) hu_le
        · exact ih (fun w hw => hAB w (Finset.mem_cons_of_mem hw)) hB_le
    exact hprod_not _ hnot_each
  let p_Z : Ideal ℤ := P.under ℤ
  have hpZ_prime : p_Z.IsPrime := Ideal.comap_isPrime (algebraMap ℤ (𝓞 M)) P
  have hpZ_lies : P.LiesOver p_Z := ⟨rfl⟩
  have hp0_in_pZ : (p₀ : ℤ) ∈ p_Z := by
    change algebraMap ℤ (𝓞 M) (p₀ : ℤ) ∈ P
    simpa using hp_mem
  have hp0_max : (Ideal.span {(p₀ : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible
      (Int.prime_iff_natAbs_prime.mpr (by simpa using hp₀)).irreducible
  have hpZ_eq : Ideal.span {(p₀ : ℤ)} = p_Z :=
    hp0_max.eq_of_le hpZ_prime.ne_top (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp0_in_pZ))
  have hpZ_norm : Ideal.absNorm p_Z = p₀ := by
    rw [← hpZ_eq, Ideal.absNorm_span_singleton]
    simp
  have hP_norm : Ideal.absNorm P = p₀ ^ (P.inertiaDeg ℤ) := by
    rw [← Ideal.absNorm_pow_inertiaDeg p_Z P, hpZ_norm]
  have hIp_norm : Ideal.absNorm I_p = p₀ ^ (Module.finrank ℚ M) := by
    dsimp only [I_p, c_p]
    rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast, NumberField.RingOfIntegers.rank M]
    simp
  have he_le : e ≤ Module.finrank ℚ M := by
    have hnorm_eq := congrArg Ideal.absNorm hfact.symm
    rw [hIp_norm, map_mul, map_pow, hP_norm] at hnorm_eq
    have hf_pos : 1 ≤ P.inertiaDeg ℤ := P.inertiaDeg_pos ℤ
    have hpow_pos : 0 < p₀ ^ (Module.finrank ℚ M) := pow_pos hp₀.pos _
    have hJ_pos : 1 ≤ Ideal.absNorm J := by
      by_contra h0
      have hJz : Ideal.absNorm J = 0 := by omega
      rw [hJz, mul_zero] at hnorm_eq
      omega
    have hpe_le : p₀ ^ e ≤ p₀ ^ (Module.finrank ℚ M) := by
      calc
        p₀ ^ e = (p₀ ^ 1) ^ e := by simp
        _ ≤ (p₀ ^ (P.inertiaDeg ℤ)) ^ e :=
            Nat.pow_le_pow_left (Nat.pow_le_pow_right hp₀.pos hf_pos) e
        _ ≤ (p₀ ^ (P.inertiaDeg ℤ)) ^ e * Ideal.absNorm J :=
            Nat.le_mul_of_pos_right _ hJ_pos
        _ = p₀ ^ (Module.finrank ℚ M) := hnorm_eq.symm
    exact (Nat.pow_le_pow_iff_right hp₀.one_lt).mp hpe_le
  exact ⟨e, J, he_ge1, he_le, hfact.symm, hJ_not_le, hP_norm⟩

private def ringOfIntegers_map_algHom {L N : Type*} [Field L] [NumberField L]
    [Field N] [NumberField N] (σ : L →ₐ[ℚ] N) :
    𝓞 L →+* 𝓞 N where
  toFun x := ⟨σ (x : L), IsIntegral.map σ x.2⟩
  map_one' := by
    apply Subtype.ext
    change σ 1 = 1
    exact map_one σ
  map_mul' x y := by
    apply Subtype.ext
    change σ ((x : L) * (y : L)) = σ (x : L) * σ (y : L)
    exact map_mul σ (x : L) (y : L)
  map_zero' := by
    apply Subtype.ext
    change σ 0 = 0
    exact map_zero σ
  map_add' x y := by
    apply Subtype.ext
    change σ ((x : L) + (y : L)) = σ (x : L) + σ (y : L)
    exact map_add σ (x : L) (y : L)

private lemma intTrace_dvd_of_differentIdeal_le_pow {L : Type*} [Field L] [NumberField L]
    {p₀ e s : ℕ} (hp₀ : Nat.Prime p₀) (he : 1 ≤ e)
    {P J : Ideal (𝓞 L)} (hP_ne : P ≠ ⊥)
    (hsplit : Ideal.span {(p₀ : 𝓞 L)} = P ^ e * J)
    (hdiff_le : differentIdeal ℤ (𝓞 L) ≤ P ^ (e * s))
    {u : 𝓞 L} (hu : u ∈ J ^ s) :
    ((p₀ ^ s : ℕ) : ℤ) ∣ Algebra.intTrace ℤ (𝓞 L) u := by
  by_cases hs0 : s = 0
  · subst hs0; simp
  · have hes_ne : e * s ≠ 0 := mul_ne_zero (by omega) hs0
    have hPes_ne : P ^ (e * s) ≠ ⊥ := pow_ne_zero _ hP_ne
    have hiff := (differentialIdeal_le_iff (A := ℤ) (K := ℚ) (B := 𝓞 L) (L := L) hPes_ne).mp hdiff_le
    rw [Submodule.map_le_iff_le_comap] at hiff
    have hps_L_ne : ((p₀ ^ s : ℕ) : L) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero s hp₀.ne_zero)
    let y : L := (u : L) / ((p₀ ^ s : ℕ) : L)
    have hy_mem :
        y ∈ ((((P ^ (e * s) : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L)⁻¹ :
          FractionalIdeal (𝓞 L)⁰ L) : Submodule (𝓞 L) L).restrictScalars ℤ := by
      rw [Submodule.restrictScalars_mem, FractionalIdeal.mem_coe,
        FractionalIdeal.mem_inv_iff (FractionalIdeal.coeIdeal_ne_zero.mpr hPes_ne)]
      intro z hz
      obtain ⟨b, hb, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hz
      have hub : u * b ∈ Ideal.span {((p₀ ^ s : ℕ) : 𝓞 L)} := by
        have hpow_sp : Ideal.span {((p₀ ^ s : ℕ) : 𝓞 L)} = P ^ (e * s) * J ^ s := by
          have h1 : Ideal.span {((p₀ ^ s : ℕ) : 𝓞 L)} = (Ideal.span {(p₀ : 𝓞 L)}) ^ s := by
            rw [Ideal.span_singleton_pow]; congr 1; push_cast; rfl
          rw [h1, hsplit, mul_pow, ← pow_mul]
        rw [hpow_sp, mul_comm]
        exact Ideal.mul_mem_mul hu hb
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hub
      have h1_eq : (1 : FractionalIdeal (𝓞 L)⁰ L) = FractionalIdeal.spanSingleton (𝓞 L)⁰ (1 : L) :=
        (map_one (FractionalIdeal.spanSingleton (𝓞 L)⁰)).symm
      rw [h1_eq]
      refine (FractionalIdeal.mem_spanSingleton (𝓞 L)⁰).mpr ⟨c, ?_⟩
      rw [Algebra.smul_def, mul_one]
      change algebraMap (𝓞 L) L c = ((u : L) / ((p₀ ^ s : ℕ) : L)) * algebraMap (𝓞 L) L b
      rw [div_mul_eq_mul_div, eq_div_iff hps_L_ne]
      have hcoe := congrArg (algebraMap (𝓞 L) L) hc
      rw [map_mul, map_mul, map_natCast] at hcoe
      have hu_coe : (u : L) = algebraMap (𝓞 L) L u := rfl
      rw [hu_coe, hcoe]; ring
    have htr_mem := hiff hy_mem
    rw [Submodule.mem_comap, LinearMap.coe_restrictScalars] at htr_mem
    obtain ⟨m_int, hm_int⟩ := Submodule.mem_one.mp htr_mem
    have htr_eq :
        Algebra.trace ℚ L y =
          (Algebra.intTrace ℤ (𝓞 L) u : ℚ) / ((p₀ ^ s : ℕ) : ℚ) := by
      dsimp only [y]
      have hy_smul : (u : L) / ((p₀ ^ s : ℕ) : L) = (((p₀ ^ s : ℕ) : ℚ)⁻¹) • (algebraMap (𝓞 L) L u) := by
        rw [Algebra.smul_def, map_inv₀, map_natCast, div_eq_inv_mul]
      rw [hy_smul, map_smul, ← Algebra.algebraMap_intTrace (A := ℤ), smul_eq_mul]
      simp [div_eq_inv_mul]
    rw [htr_eq] at hm_int
    have hps_Q_ne : ((p₀ ^ s : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero s hp₀.ne_zero)
    have hq_eq : (m_int : ℚ) * ((p₀ ^ s : ℕ) : ℚ) = (Algebra.intTrace ℤ (𝓞 L) u : ℚ) := by
      change (algebraMap ℤ ℚ m_int) * _ = _
      rwa [eq_div_iff hps_Q_ne] at hm_int
    refine ⟨m_int, ?_⟩
    exact_mod_cast (by linarith : (Algebra.intTrace ℤ (𝓞 L) u : ℚ) = ((p₀ ^ s : ℕ) : ℚ) * (m_int : ℚ))

private lemma ideal_cancel_left_dedekind {M : Type*} [Field M] [NumberField M]
    {A B C : Ideal (𝓞 M)} (hA : A ≠ ⊥) (hle : A * B ≤ A * C) : B ≤ C := by
  have hA_coe : (A : FractionalIdeal (𝓞 M)⁰ M) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr hA
  have hfrac :
      (B : FractionalIdeal (𝓞 M)⁰ M) * (A : FractionalIdeal (𝓞 M)⁰ M) ≤
        (C : FractionalIdeal (𝓞 M)⁰ M) * (A : FractionalIdeal (𝓞 M)⁰ M) := by
    rw [mul_comm (B : FractionalIdeal (𝓞 M)⁰ M), mul_comm (C : FractionalIdeal (𝓞 M)⁰ M),
      ← FractionalIdeal.coeIdeal_mul, ← FractionalIdeal.coeIdeal_mul]
    exact (FractionalIdeal.coeIdeal_le_coeIdeal M).mpr hle
  have hmul := mul_le_mul_left hfrac (A : FractionalIdeal (𝓞 M)⁰ M)⁻¹
  rw [mul_assoc, mul_inv_cancel₀ hA_coe, mul_one,
    mul_assoc, mul_inv_cancel₀ hA_coe, mul_one] at hmul
  exact (FractionalIdeal.coeIdeal_le_coeIdeal M).mp hmul

/-- **Dedekind–Frobenius Wild-and-Tame Local Different Exponent Bound**:
For any algebraic number field `L` of degree `n = [L : ℚ]` and any maximal ideal `P` of `𝓞 L`
(`P ≠ ⊥`), `P ^ (n ^ 2)` never divides `differentIdeal ℤ (𝓞 L)`. -/
private lemma not_pow_finrank_sq_dvd_differentIdeal_int
    {L : Type*} [Field L] [NumberField L]
    (P : Ideal (𝓞 L)) [hP_max : P.IsMaximal] (hP_ne : P ≠ ⊥) :
    ¬ (P ^ ((Module.finrank ℚ L) ^ 2) ∣ differentIdeal ℤ (𝓞 L)) := by
  let n : ℕ := Module.finrank ℚ L
  have hn_pos : 1 ≤ n := Module.finrank_pos
  let p_Z : Ideal ℤ := P.under ℤ
  have hpZ_prime : p_Z.IsPrime := Ideal.comap_isPrime (algebraMap ℤ (𝓞 L)) P
  have hpZ_ne : p_Z ≠ ⊥ := Ideal.under_ne_bot ℤ hP_ne
  let p₀ : ℕ := Ideal.absNorm p_Z
  have hpZ_span : Ideal.span {(p₀ : ℤ)} = p_Z := Int.ideal_span_absNorm_eq_self p_Z
  have hp0_int_ne : (p₀ : ℤ) ≠ 0 := fun h0 => hpZ_ne (by rw [← hpZ_span, h0, Ideal.span_singleton_eq_bot])
  have hp0_int_prime : Prime (p₀ : ℤ) := by
    rw [← Ideal.span_singleton_prime hp0_int_ne, hpZ_span]
    exact hpZ_prime
  have hp₀ : Nat.Prime p₀ := by
    simpa using Int.prime_iff_natAbs_prime.mp hp0_int_prime
  have hp0_in_P : (p₀ : 𝓞 L) ∈ P := by
    have hmem : (p₀ : ℤ) ∈ p_Z := by rw [← hpZ_span]; exact Ideal.mem_span_singleton_self _
    have hmem' : algebraMap ℤ (𝓞 L) (p₀ : ℤ) ∈ P := hmem
    simpa using hmem'
  obtain ⟨e, J, he_ge1, he_le, hsplit_L, hJ_not_le, _⟩ :=
    ideal_span_prime_split hp₀ P hP_ne hp0_in_P
  obtain ⟨N, _, _, hcard_emb, htr_sum⟩ := exists_normalClosureRat L
  have huniv_ne : (Finset.univ : Finset (L →ₐ[ℚ] N)).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ, hcard_emb]; omega)
  let ι₀ : L →ₐ[ℚ] N := huniv_ne.choose
  let P_alg : Algebra (𝓞 L) (𝓞 N) := (ringOfIntegers_map_algHom ι₀).toAlgebra
  have h_int_ON : @Algebra.IsIntegral (𝓞 L) (𝓞 N) _ _ P_alg := by
    refine ⟨fun y => ?_⟩
    obtain ⟨Q_pol, hQ_mon, hQ_ev⟩ := IsIntegralClosure.isIntegral ℤ N y
    refine ⟨Q_pol.map (algebraMap ℤ (𝓞 L)), hQ_mon.map _, ?_⟩
    have hcomp : (@algebraMap (𝓞 L) (𝓞 N) _ _ P_alg).comp (algebraMap ℤ (𝓞 L)) =
        algebraMap ℤ (𝓞 N) := RingHom.ext_int _ _
    rw [Polynomial.eval₂_map, hcomp]
    exact hQ_ev
  have h_faith_ON : @FaithfulSMul (𝓞 L) (𝓞 N) P_alg.toSMul := by
    refine ⟨fun {x y} hxy => ?_⟩
    have h1 := hxy (1 : 𝓞 N)
    have h2 : ringOfIntegers_map_algHom ι₀ x * 1 = ringOfIntegers_map_algHom ι₀ y * 1 := h1
    rw [mul_one, mul_one] at h2
    apply Subtype.ext
    exact ι₀.injective (congrArg Subtype.val h2)
  obtain ⟨P_N, hPN_max, hPN_lies⟩ :=
    @Ideal.exists_maximal_ideal_liesOver_of_isIntegral (𝓞 L) _ (𝓞 N) _ P_alg h_int_ON h_faith_ON P hP_max
  have hPN_comap_ι₀ : P_N.comap (ringOfIntegers_map_algHom ι₀) = P :=
    hPN_lies.over.symm
  have hp0_in_PN : (p₀ : 𝓞 N) ∈ P_N := by
    have h1 : ringOfIntegers_map_algHom ι₀ (p₀ : 𝓞 L) ∈ P_N := by
      rw [← Ideal.mem_comap, hPN_comap_ι₀]; exact hp0_in_P
    have hmap_nat : ringOfIntegers_map_algHom ι₀ (p₀ : 𝓞 L) = (p₀ : 𝓞 N) := map_natCast _ p₀
    rwa [hmap_nat] at h1
  have hPN_ne : P_N ≠ ⊥ := fun h0 => by
    rw [h0, Ideal.mem_bot] at hp0_in_PN
    exact (Nat.cast_ne_zero.mpr hp₀.ne_zero) hp0_in_PN
  obtain ⟨e_N, J_N, heN_ge1, _, hsplit_N, hJN_not_le, hPN_norm⟩ :=
    @ideal_span_prime_split N _ _ p₀ hp₀ P_N hPN_max hPN_ne hp0_in_PN
  let E₁ : Finset (L →ₐ[ℚ] N) :=
    Finset.univ.filter fun σ => P_N.comap (ringOfIntegers_map_algHom σ) = P
  let E₂ : Finset (L →ₐ[ℚ] N) :=
    Finset.univ.filter fun σ => P_N.comap (ringOfIntegers_map_algHom σ) ≠ P
  have hι₀_mem : ι₀ ∈ E₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ ι₀, hPN_comap_ι₀⟩
  let φ_of : {σ // σ ∈ E₁} → (((𝓞 L) ⧸ P) →+* ((𝓞 N) ⧸ P_N)) := fun σ =>
    Ideal.Quotient.lift P
      ((Ideal.Quotient.mk P_N).comp (ringOfIntegers_map_algHom σ.1))
      (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr
        (by
          change a ∈ P_N.comap (ringOfIntegers_map_algHom σ.1)
          rwa [(Finset.mem_filter.mp σ.2).2]))
  let Ψ : Finset (((𝓞 L) ⧸ P) →+* ((𝓞 N) ⧸ P_N)) := E₁.attach.image φ_of
  have hΨ_ne : Ψ.Nonempty := ⟨φ_of ⟨ι₀, hι₀_mem⟩, Finset.mem_image_of_mem φ_of (Finset.mem_attach _ _)⟩
  let c_of : (((𝓞 L) ⧸ P) →+* ((𝓞 N) ⧸ P_N)) → ℕ := fun ψ =>
    (E₁.attach.filter fun σ => φ_of σ = ψ).card
  have hc_pos : ∀ ψ ∈ Ψ, 1 ≤ c_of ψ := by
    intro ψ hψ
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hψ
    exact Finset.card_pos.mpr ⟨σ, Finset.mem_filter.mpr ⟨hσ, rfl⟩⟩
  have hc_le : ∀ ψ ∈ Ψ, c_of ψ ≤ n := by
    intro ψ _
    calc
      c_of ψ ≤ E₁.attach.card := Finset.card_filter_le _ _
      _ = E₁.card := Finset.card_attach
      _ ≤ (Finset.univ : Finset (L →ₐ[ℚ] N)).card := Finset.card_filter_le _ _
      _ = n := by rw [Finset.card_univ, hcard_emb]
  let r_min : ℕ := (Ψ.image fun ψ => padicValNat p₀ (c_of ψ)).min' (hΨ_ne.image _)
  obtain ⟨ψ₁, hψ₁_mem, hr_eq⟩ := Finset.mem_image.mp
    (Finset.min'_mem (Ψ.image fun ψ => padicValNat p₀ (c_of ψ)) (hΨ_ne.image _))
  have : Fact p₀.Prime := ⟨hp₀⟩
  have hr_dvd : ∀ ψ ∈ Ψ, p₀ ^ r_min ∣ c_of ψ := by
    intro ψ hψ
    have hle : r_min ≤ padicValNat p₀ (c_of ψ) :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ hψ)
    exact (Nat.pow_dvd_pow p₀ hle).trans pow_padicValNat_dvd
  let d_of : (((𝓞 L) ⧸ P) →+* ((𝓞 N) ⧸ P_N)) → ℕ := fun ψ => c_of ψ / (p₀ ^ r_min)
  have hc_eq_mul : ∀ ψ ∈ Ψ, c_of ψ = p₀ ^ r_min * d_of ψ := fun ψ hψ =>
    (Nat.mul_div_cancel' (hr_dvd ψ hψ)).symm
  have hd_ψ₁_not_dvd : ¬ (p₀ ∣ d_of ψ₁) := by
    intro hdvd
    obtain ⟨k, hk⟩ := hdvd
    have hc1_ne : c_of ψ₁ ≠ 0 := Nat.pos_iff_ne_zero.mp (hc_pos ψ₁ hψ₁_mem)
    have hmul : p₀ ^ (r_min + 1) ∣ c_of ψ₁ := by
      refine ⟨k, ?_⟩
      rw [hc_eq_mul ψ₁ hψ₁_mem, hk, pow_succ]; ring
    have hval_ge : r_min + 1 ≤ padicValNat p₀ (c_of ψ₁) :=
      (padicValNat_dvd_iff_le hc1_ne).mp hmul
    omega
  let s₀ : ℕ := r_min + 1
  have hs₀_le : s₀ ≤ n := by
    have hpow_le : p₀ ^ r_min ≤ n :=
      (Nat.le_of_dvd (hc_pos ψ₁ hψ₁_mem) (hr_dvd ψ₁ hψ₁_mem)).trans (hc_le ψ₁ hψ₁_mem)
    have hr_lt : r_min < p₀ ^ r_min := Nat.lt_pow_self hp₀.one_lt
    omega
  have hes_le : e * s₀ ≤ n ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul he_le hs₀_le
  intro hdvd_n2
  have hdiff_le : differentIdeal ℤ (𝓞 L) ≤ P ^ (e * s₀) :=
    (Ideal.dvd_iff_le.mp hdvd_n2).trans (Ideal.pow_le_pow_right hes_le)
  have : P_N.IsMaximal := hPN_max
  let f_N : ℕ := P_N.inertiaDeg ℤ
  have hfN_pos : 1 ≤ f_N := P_N.inertiaDeg_pos ℤ
  let m_exp : ℕ := e_N * s₀
  let K_big : ℕ := f_N * m_exp
  have hK_ge : m_exp ≤ K_big + 1 := by
    have : 1 * m_exp ≤ f_N * m_exp := Nat.mul_le_mul_right m_exp hfN_pos
    dsimp only [K_big]; omega
  let A_id : Ideal (𝓞 L) :=
    J ^ s₀ * ∏ σ ∈ E₂, P_N.comap (ringOfIntegers_map_algHom σ)
  have hA_not_le : ¬ (A_id ≤ P) := by
    intro hle
    rcases hP_max.isPrime.mul_le.mp hle with hJs_le | hprod_le
    · exact hJ_not_le (hP_max.isPrime.le_of_pow_le hJs_le)
    · have hnot_each : ∀ σ ∈ E₂, ¬ (P_N.comap (ringOfIntegers_map_algHom σ) ≤ P) := by
        intro σ hσ hQ_le
        let Q_σ : Ideal (𝓞 L) := P_N.comap (ringOfIntegers_map_algHom σ)
        have hQ_prime : Q_σ.IsPrime := Ideal.comap_isPrime _ P_N
        have hp0_Q : (p₀ : 𝓞 L) ∈ Q_σ := by
          change ringOfIntegers_map_algHom σ (p₀ : 𝓞 L) ∈ P_N
          rwa [map_natCast]
        have hQ_ne : Q_σ ≠ ⊥ := fun h0 => by
          rw [h0, Ideal.mem_bot] at hp0_Q
          exact (Nat.cast_ne_zero.mpr hp₀.ne_zero) hp0_Q
        have hQ_max : Q_σ.IsMaximal := hQ_prime.isMaximal hQ_ne
        exact (Finset.mem_filter.mp hσ).2 (hQ_max.eq_of_le hP_max.ne_top hQ_le)
      have hrec : ∀ B : Finset (L →ₐ[ℚ] N),
          (∀ σ ∈ B, ¬ (P_N.comap (ringOfIntegers_map_algHom σ) ≤ P)) →
          ¬ ((∏ σ ∈ B, P_N.comap (ringOfIntegers_map_algHom σ)) ≤ P) := by
        intro B
        induction B using Finset.cons_induction with
        | empty =>
          intro _ h1
          rw [Finset.prod_empty, Ideal.one_eq_top] at h1
          exact hP_max.ne_top (top_unique h1)
        | cons b C hb ih =>
          intro hBC hleC
          rw [Finset.prod_cons] at hleC
          rcases hP_max.isPrime.mul_le.mp hleC with hb_le | hC_le
          · exact hBC b (Finset.mem_cons_self b C) hb_le
          · exact ih (fun σ hσ => hBC σ (Finset.mem_cons_of_mem hσ)) hC_le
      exact hrec E₂ hnot_each hprod_le
  obtain ⟨a, ha_A, ha_not_P⟩ := Set.not_subset.mp hA_not_le
  have ha_Js : a ∈ J ^ s₀ := by
    have hle : A_id ≤ J ^ s₀ := Ideal.mul_le_left
    exact hle ha_A
  let _ : Field ((𝓞 L) ⧸ P) := Ideal.Quotient.field P
  let _ : Field ((𝓞 N) ⧸ P_N) := Ideal.Quotient.field P_N
  have ha_bar_ne : (Ideal.Quotient.mk P a : (𝓞 L) ⧸ P) ≠ 0 :=
    fun h0 => ha_not_P (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hlin_zero :
      ∀ z_bar : (𝓞 L) ⧸ P,
        ∑ ψ ∈ Ψ, ((d_of ψ : (𝓞 N) ⧸ P_N) * ψ z_bar) = 0 := by
    intro z_bar
    obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective ((Ideal.Quotient.mk P a)⁻¹ * z_bar)
    have haw_bar : Ideal.Quotient.mk P (a * w) = z_bar := by
      rw [map_mul, hw, mul_inv_cancel_left₀ ha_bar_ne]
    let u : 𝓞 L := (a * w) ^ (p₀ ^ K_big)
    have hu_Js : u ∈ J ^ s₀ := by
      have haw_Js : a * w ∈ J ^ s₀ := Ideal.mul_mem_right _ _ ha_Js
      exact (Ideal.pow_le_self (pow_ne_zero K_big hp₀.ne_zero))
        (Ideal.pow_mem_pow haw_Js (p₀ ^ K_big))
    obtain ⟨m_tr, hm_tr⟩ :=
      intTrace_dvd_of_differentIdeal_le_pow hp₀ he_ge1 hP_ne hsplit_L hdiff_le hu_Js
    have hsum_N :
        (∑ σ : (L →ₐ[ℚ] N), ringOfIntegers_map_algHom σ u) =
          ((p₀ ^ s₀ : ℕ) : 𝓞 N) * (m_tr : 𝓞 N) := by
      apply NumberField.RingOfIntegers.coe_injective
      have htr_N := htr_sum (u : L)
      have htr_Q : Algebra.trace ℚ L (u : L) = (Algebra.intTrace ℤ (𝓞 L) u : ℚ) := by
        simpa [NumberField.RingOfIntegers.coe_eq_algebraMap] using
          (Algebra.algebraMap_intTrace (A := ℤ) (K := ℚ) (L := L) u).symm
      rw [htr_Q, hm_tr] at htr_N
      have hlhs :
          algebraMap (𝓞 N) N (∑ σ : (L →ₐ[ℚ] N), ringOfIntegers_map_algHom σ u) =
            ∑ σ : (L →ₐ[ℚ] N), σ (u : L) := by
        rw [map_sum]; rfl
      have hrhs :
          algebraMap (𝓞 N) N (((p₀ ^ s₀ : ℕ) : 𝓞 N) * (m_tr : 𝓞 N)) =
            algebraMap ℚ N ((((p₀ ^ s₀ : ℕ) : ℤ) * m_tr : ℤ) : ℚ) := by
        simp
      rw [hlhs, hrhs, htr_N]
    have hps_mem_PN : ((p₀ ^ s₀ : ℕ) : 𝓞 N) * (m_tr : 𝓞 N) ∈ P_N ^ m_exp := by
      have hpow_sp : Ideal.span {((p₀ ^ s₀ : ℕ) : 𝓞 N)} = P_N ^ m_exp * J_N ^ s₀ := by
        have h1 : Ideal.span {((p₀ ^ s₀ : ℕ) : 𝓞 N)} = (Ideal.span {(p₀ : 𝓞 N)}) ^ s₀ := by
          rw [Ideal.span_singleton_pow]; congr 1; push_cast; rfl
        rw [h1, hsplit_N, mul_pow, ← pow_mul]
      have hm1 : ((p₀ ^ s₀ : ℕ) : 𝓞 N) * (m_tr : 𝓞 N) ∈ Ideal.span {((p₀ ^ s₀ : ℕ) : 𝓞 N)} :=
        Ideal.mem_span_singleton.mpr ⟨(m_tr : 𝓞 N), rfl⟩
      rw [hpow_sp] at hm1
      have hle : P_N ^ m_exp * J_N ^ s₀ ≤ P_N ^ m_exp := Ideal.mul_le_left
      exact hle hm1
    rw [← hsum_N] at hps_mem_PN
    have huniv_split : (Finset.univ : Finset (L →ₐ[ℚ] N)) = E₁ ∪ E₂ := by
      ext σ
      simp only [E₁, E₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
      exact em _
    have hdisj : Disjoint E₁ E₂ := by
      rw [Finset.disjoint_left]
      intro σ h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [huniv_split, Finset.sum_union hdisj] at hps_mem_PN
    have hE₂_mem :
        (∑ σ ∈ E₂, ringOfIntegers_map_algHom σ u) ∈ P_N ^ m_exp := by
      refine Ideal.sum_mem _ fun σ hσ => ?_
      have ha_prod : a ∈ ∏ τ ∈ E₂, P_N.comap (ringOfIntegers_map_algHom τ) := by
        have hle : A_id ≤ ∏ τ ∈ E₂, P_N.comap (ringOfIntegers_map_algHom τ) := Ideal.mul_le_right
        exact hle ha_A
      have ha_Qσ : a ∈ P_N.comap (ringOfIntegers_map_algHom σ) :=
        (Ideal.dvd_iff_le.mp (Finset.dvd_prod_of_mem _ hσ)) ha_prod
      have hσ_aw : ringOfIntegers_map_algHom σ (a * w) ∈ P_N := by
        rw [map_mul]; exact Ideal.mul_mem_right _ _ ha_Qσ
      have hpow_u :
          ringOfIntegers_map_algHom σ u =
            (ringOfIntegers_map_algHom σ (a * w)) ^ (p₀ ^ K_big) :=
        map_pow _ _ _
      rw [hpow_u]
      have hgt : m_exp ≤ p₀ ^ K_big := hK_ge.trans (Nat.succ_le_of_lt (Nat.lt_pow_self hp₀.one_lt))
      exact (Ideal.pow_le_pow_right hgt) (Ideal.pow_mem_pow hσ_aw _)
    have hE₁_mem :
        (∑ σ ∈ E₁, ringOfIntegers_map_algHom σ u) ∈ P_N ^ m_exp := by
      have hsub := Ideal.sub_mem _ hps_mem_PN hE₂_mem
      rwa [add_sub_cancel_right] at hsub
    have hlift : ∀ ψ : ((𝓞 L) ⧸ P) →+* ((𝓞 N) ⧸ P_N),
        ∃ t : 𝓞 N, Ideal.Quotient.mk P_N t = ψ z_bar :=
      fun ψ => Ideal.Quotient.mk_surjective (ψ z_bar)
    choose τ_of hτ_of using hlift
    let T_of : (((𝓞 L) ⧸ P) →+* ((𝓞 N) ⧸ P_N)) → 𝓞 N := fun ψ => (τ_of ψ) ^ (p₀ ^ K_big)
    have hE₁_attach :
        (∑ σ ∈ E₁, ringOfIntegers_map_algHom σ u) =
          ∑ σ ∈ E₁.attach, ringOfIntegers_map_algHom σ.1 u :=
      (Finset.sum_attach E₁ (fun σ => ringOfIntegers_map_algHom σ u)).symm
    rw [hE₁_attach] at hE₁_mem
    have hcong_E₁ :
        (∑ σ ∈ E₁.attach, (ringOfIntegers_map_algHom σ.1 u - T_of (φ_of σ))) ∈
          P_N ^ m_exp := by
      refine Ideal.sum_mem _ fun σ _ => ?_
      have hdiff_PN :
          ringOfIntegers_map_algHom σ.1 (a * w) - τ_of (φ_of σ) ∈ P_N := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hτ_of (φ_of σ)]
        have hmk :
            Ideal.Quotient.mk P_N (ringOfIntegers_map_algHom σ.1 (a * w)) =
              φ_of σ (Ideal.Quotient.mk P (a * w)) := rfl
        rw [hmk, haw_bar, sub_self]
      have hpow_diff := pow_prime_pow_sub_mem_pow hp₀ hp0_in_PN K_big hdiff_PN
      have hpow_u :
          ringOfIntegers_map_algHom σ.1 u =
            (ringOfIntegers_map_algHom σ.1 (a * w)) ^ (p₀ ^ K_big) :=
        map_pow _ _ _
      rw [hpow_u]
      exact (Ideal.pow_le_pow_right hK_ge) hpow_diff
    have hT_sum_mem : (∑ σ ∈ E₁.attach, T_of (φ_of σ)) ∈ P_N ^ m_exp := by
      have hsub := Ideal.sub_mem _ hE₁_mem hcong_E₁
      rw [Finset.sum_sub_distrib] at hsub
      simpa using hsub
    have hfib :
        (∑ σ ∈ E₁.attach, T_of (φ_of σ)) =
          ∑ ψ ∈ Ψ, (c_of ψ : 𝓞 N) * T_of ψ := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := φ_of) (t := Ψ)
        (fun σ hσ => Finset.mem_image_of_mem φ_of hσ)]
      refine Finset.sum_congr rfl fun ψ _ => ?_
      have hconst :
          (∑ i ∈ E₁.attach.filter (fun σ => φ_of σ = ψ), T_of (φ_of i)) =
            ∑ _i ∈ E₁.attach.filter (fun σ => φ_of σ = ψ), T_of ψ :=
        Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
    rw [hfib] at hT_sum_mem
    let S_z : 𝓞 N := ∑ ψ ∈ Ψ, (d_of ψ : 𝓞 N) * T_of ψ
    have hmul_S : ((p₀ ^ r_min : ℕ) : 𝓞 N) * S_z ∈ P_N ^ m_exp := by
      have heq :
          (∑ ψ ∈ Ψ, (c_of ψ : 𝓞 N) * T_of ψ) = ((p₀ ^ r_min : ℕ) : 𝓞 N) * S_z := by
        dsimp only [S_z]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ψ hψ => ?_
        rw [hc_eq_mul ψ hψ, Nat.cast_mul, mul_assoc]
      rwa [← heq]
    have hId_le :
        P_N ^ (e_N * r_min) * (J_N ^ r_min * Ideal.span {S_z}) ≤
          P_N ^ (e_N * r_min) * P_N ^ e_N := by
      have hpr_sp : Ideal.span {((p₀ ^ r_min : ℕ) : 𝓞 N)} = P_N ^ (e_N * r_min) * J_N ^ r_min := by
        have h1 : Ideal.span {((p₀ ^ r_min : ℕ) : 𝓞 N)} = (Ideal.span {(p₀ : 𝓞 N)}) ^ r_min := by
          rw [Ideal.span_singleton_pow]; congr 1; push_cast; rfl
        rw [h1, hsplit_N, mul_pow, ← pow_mul]
      have hmul_sp :
          Ideal.span {((p₀ ^ r_min : ℕ) : 𝓞 N)} * Ideal.span {S_z} ≤ P_N ^ m_exp := by
        rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]
        exact hmul_S
      have hm_eq : m_exp = e_N * r_min + e_N := by
        dsimp only [m_exp, s₀]; ring
      rw [hpr_sp, mul_assoc] at hmul_sp
      rwa [← pow_add, ← hm_eq]
    have hJ_Sz : J_N ^ r_min * Ideal.span {S_z} ≤ P_N := by
      have h1 := ideal_cancel_left_dedekind (pow_ne_zero _ hPN_ne) hId_le
      exact h1.trans (Ideal.pow_le_self (by omega : e_N ≠ 0))
    have hSz_in_PN : S_z ∈ P_N := by
      rcases hPN_max.isPrime.mul_le.mp hJ_Sz with hJr_le | hSz_le
      · exact False.elim (hJN_not_le (hPN_max.isPrime.le_of_pow_le hJr_le))
      · exact hSz_le (Ideal.subset_span rfl)
    have hquot_zero : Ideal.Quotient.mk P_N S_z = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hSz_in_PN
    dsimp only [S_z] at hquot_zero
    rw [map_sum] at hquot_zero
    rw [← hquot_zero]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [map_mul, map_natCast]
    congr 1
    dsimp only [T_of]
    have hnorm_pow : p₀ ^ K_big = (Ideal.absNorm P_N) ^ m_exp := by
      rw [hPN_norm, ← pow_mul]
    rw [map_pow, hτ_of ψ, hnorm_pow]
    exact (quotient_pow_absNorm_pow_eq_self P_N hPN_ne m_exp (ψ z_bar)).symm
  have hli := linearIndependent_monoidHom ((𝓞 L) ⧸ P) ((𝓞 N) ⧸ P_N)
  let Ψ_mon : Finset (((𝓞 L) ⧸ P) →* ((𝓞 N) ⧸ P_N)) := Ψ.image RingHom.toMonoidHom
  have hinj_mon : Function.Injective
      (RingHom.toMonoidHom : (((𝓞 L) ⧸ P) →+* ((𝓞 N) ⧸ P_N)) → (((𝓞 L) ⧸ P) →* ((𝓞 N) ⧸ P_N))) := by
    intro f₁ f₂ h; ext x; exact congrArg (fun g : ((𝓞 L) ⧸ P) →* ((𝓞 N) ⧸ P_N) => g x) h
  let g_coeff : (((𝓞 L) ⧸ P) →* ((𝓞 N) ⧸ P_N)) → ((𝓞 N) ⧸ P_N) := fun m =>
    if h : ∃ ψ ∈ Ψ, ψ.toMonoidHom = m then (d_of h.choose : (𝓞 N) ⧸ P_N) else 0
  have hg_apply : ∀ ψ ∈ Ψ, g_coeff ψ.toMonoidHom = (d_of ψ : (𝓞 N) ⧸ P_N) := by
    intro ψ hψ
    have hex : ∃ ψ' ∈ Ψ, ψ'.toMonoidHom = ψ.toMonoidHom := ⟨ψ, hψ, rfl⟩
    dsimp only [g_coeff]
    simp only [hex, ↓reduceDIte]
    have hch := hex.choose_spec
    rw [hinj_mon hch.2]
  have hfun_zero : (∑ m ∈ Ψ_mon, g_coeff m • (m : ((𝓞 L) ⧸ P) → ((𝓞 N) ⧸ P_N))) = 0 := by
    ext z_bar
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [Finset.sum_image (fun f₁ _ f₂ _ h => hinj_mon h)]
    calc
      (∑ ψ ∈ Ψ, g_coeff ψ.toMonoidHom * ψ z_bar)
        = ∑ ψ ∈ Ψ, ((d_of ψ : (𝓞 N) ⧸ P_N) * ψ z_bar) :=
          Finset.sum_congr rfl fun ψ hψ => by rw [hg_apply ψ hψ]
      _ = 0 := hlin_zero z_bar
  have hcoeff_zero := (linearIndependent_iff'.mp hli) Ψ_mon g_coeff hfun_zero
    ψ₁.toMonoidHom (Finset.mem_image_of_mem _ hψ₁_mem)
  rw [hg_apply ψ₁ hψ₁_mem] at hcoeff_zero
  have hd_in_PN : (d_of ψ₁ : 𝓞 N) ∈ P_N :=
    Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using hcoeff_zero)
  have hd_in_P : (d_of ψ₁ : 𝓞 L) ∈ P := by
    rw [← hPN_comap_ι₀, Ideal.mem_comap, map_natCast]
    exact hd_in_PN
  have hd_in_pZ : (d_of ψ₁ : ℤ) ∈ p_Z := by
    change algebraMap ℤ (𝓞 L) (d_of ψ₁ : ℤ) ∈ P
    simpa using hd_in_P
  rw [← hpZ_span, Ideal.mem_span_singleton] at hd_in_pZ
  exact hd_ψ₁_not_dvd (Int.natCast_dvd_natCast.mp hd_in_pZ)

/-- **Local-Étale Unramifiedness and Discriminant Bound**:
For any algebraic number field `K`, any degree bound `m ≥ 1`, any fixed finite set of bad places
`T₀ : Finset (FinitePlace K)`, and any number-field extension `L / K` with `[L : K] ≤ m` satisfying
`IsLocallyEtaleOutside K L T₀`:
1. Every finite place `w` of `L` with `restrictFinitePlace K w ∉ T₀` is unramified over `𝓞 K`
   (`Algebra.IsUnramifiedAt (𝓞 K) w.maximalIdeal.asIdeal` and
   `¬ (w.maximalIdeal.asIdeal ∣ differentIdeal (𝓞 K) (𝓞 L))`);
2. The absolute discriminant `|discr L|` satisfies the explicit `S`-independent upper bound
   `|discr L| ≤ |discr K|^m * (∏_{v ∈ T₀} N(v))^{(m [K : ℚ])³}`. -/
theorem locally_etale_unramified_and_discr_bound
    {K : Type*} [Field K] [NumberField K]
    {m : ℕ} (_hm : 1 ≤ m) (T₀ : Finset (FinitePlace K))
    {L : Type*} [Field L] [NumberField L] [Algebra K L]
    (hdeg : Module.finrank K L ≤ m)
    (het : IsLocallyEtaleOutside K L T₀) :
    (∀ w : FinitePlace L, restrictFinitePlace K w ∉ T₀ →
      Algebra.IsUnramifiedAt (𝓞 K) w.maximalIdeal.asIdeal ∧
        ¬ (w.maximalIdeal.asIdeal ∣ differentIdeal (𝓞 K) (𝓞 L))) ∧
    |(NumberField.discr L : ℝ)| ≤
      |(NumberField.discr K : ℝ)| ^ m *
        (∏ v ∈ T₀, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
          ((m * Module.finrank ℚ K) ^ 3) := by
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have hunram :
      ∀ w : FinitePlace L, restrictFinitePlace K w ∉ T₀ →
        Algebra.IsUnramifiedAt (𝓞 K) w.maximalIdeal.asIdeal ∧
          ¬ (w.maximalIdeal.asIdeal ∣ differentIdeal (𝓞 K) (𝓞 L)) := by
    intro w hw
    have hnd := not_dvd_differentIdeal_of_isLocallyEtaleOutside het w hw
    exact ⟨(not_dvd_differentIdeal_iff (A := 𝓞 K) (B := 𝓞 L)).mp hnd, hnd⟩
  refine ⟨hunram, ?_⟩
  let D_KL : Ideal (𝓞 L) := differentIdeal (𝓞 K) (𝓞 L)
  have hD_ne : D_KL ≠ ⊥ := differentIdeal_ne_bot (A := 𝓞 K) (B := 𝓞 L)
  let T_L : Finset (FinitePlace L) := liftFinitePlaceSet L T₀
  have hfact := FinitePlace.finprod_finitePlace_pow_multiplicity (K := L) hD_ne
  have hsupp :
      Function.mulSupport
          (fun w : FinitePlace L => w.maximalIdeal.asIdeal ^ multiplicity w.maximalIdeal.asIdeal D_KL) ⊆
        (T_L : Set (FinitePlace L)) := by
    intro w hw
    rw [Function.mem_mulSupport] at hw
    refine Finset.mem_coe.mpr ?_
    by_contra hnot
    have hnd := not_dvd_differentIdeal_of_isLocallyEtaleOutside het w
      (fun hv => hnot ((mem_liftFinitePlaceSet_iff T₀ w).mpr hv))
    have hm0 : multiplicity w.maximalIdeal.asIdeal D_KL = 0 :=
      multiplicity_eq_zero_of_not_dvd hnd
    rw [hm0, pow_zero] at hw
    exact hw rfl
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp] at hfact
  have hnL_le : Module.finrank ℚ L ≤ m * Module.finrank ℚ K := by
    rw [← Module.finrank_mul_finrank ℚ K L, mul_comm]
    exact Nat.mul_le_mul_right (Module.finrank ℚ K) hdeg
  have hdiff_tower :
      D_KL ∣ differentIdeal ℤ (𝓞 L) := by
    rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 K) (𝓞 L)]
    exact dvd_mul_right D_KL _
  have hmult_le :
      ∀ w : FinitePlace L, multiplicity w.maximalIdeal.asIdeal D_KL ≤ (m * Module.finrank ℚ K) ^ 2 := by
    intro w
    have hlt : multiplicity w.maximalIdeal.asIdeal D_KL < (Module.finrank ℚ L) ^ 2 := by
      by_contra hge
      push Not at hge
      have hdvd1 : w.maximalIdeal.asIdeal ^ ((Module.finrank ℚ L) ^ 2) ∣ D_KL :=
        (pow_dvd_pow _ hge).trans (pow_multiplicity_dvd _ _)
      exact not_pow_finrank_sq_dvd_differentIdeal_int w.maximalIdeal.asIdeal
        w.maximalIdeal.ne_bot (hdvd1.trans hdiff_tower)
    exact hlt.le.trans (Nat.pow_le_pow_left hnL_le 2)
  have hnorm_D_nat :
      Ideal.absNorm D_KL ≤
        (∏ w ∈ T_L, Ideal.absNorm w.maximalIdeal.asIdeal) ^ ((m * Module.finrank ℚ K) ^ 2) := by
    have h1 := congrArg Ideal.absNorm hfact.symm
    rw [map_prod] at h1
    rw [h1, ← Finset.prod_pow]
    refine Finset.prod_le_prod fun w _ => ?_
    rw [map_pow]
    exact Nat.pow_le_pow_right
      (Nat.zero_lt_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal))
      (hmult_le w)
  have hprod_TL_le :
      (∏ w ∈ T_L, (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)) ≤
        (∏ v ∈ T₀, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (m * Module.finrank ℚ K) := by
    have hcond := siegelLogConductor_liftFinitePlaceSet_le L T₀
    dsimp only [siegelLogConductor] at hcond
    have hnK_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := finrank_rat_cast_pos K
    have hnL_pos : (0 : ℝ) < (Module.finrank ℚ L : ℝ) := finrank_rat_cast_pos L
    rw [mul_div_cancel₀ _ hnK_pos.ne', div_le_iff₀ hnL_pos] at hcond
    have hsum_nn : 0 ≤ ∑ v ∈ T₀, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
      Finset.sum_nonneg fun v _ => Real.log_nonneg
        (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)
    have hlog_le :
        (∑ w ∈ T_L, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)) ≤
          ((m * Module.finrank ℚ K : ℕ) : ℝ) *
            (∑ v ∈ T₀, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) := by
      have hnL_cast : (Module.finrank ℚ L : ℝ) ≤ ((m * Module.finrank ℚ K : ℕ) : ℝ) := by
        exact_mod_cast hnL_le
      rw [mul_comm] at hcond
      exact hcond.trans (mul_le_mul_of_nonneg_right hnL_cast hsum_nn)
    have hexp := Real.exp_le_exp.mpr hlog_le
    have hexp_lhs :
        Real.exp (∑ w ∈ T_L, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)) =
          ∏ w ∈ T_L, (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun w _ => Real.exp_log ?_
      exact_mod_cast (Nat.zero_lt_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal))
    have hexp_rhs :
        Real.exp (((m * Module.finrank ℚ K : ℕ) : ℝ) *
            (∑ v ∈ T₀, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))) =
          (∏ v ∈ T₀, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (m * Module.finrank ℚ K) := by
      rw [Real.exp_nat_mul, Real.exp_sum]
      congr 1
      refine Finset.prod_congr rfl fun v _ => Real.exp_log ?_
      exact_mod_cast (Nat.zero_lt_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal))
    rwa [hexp_lhs, hexp_rhs] at hexp
  have hnorm_D_real :
      (Ideal.absNorm D_KL : ℝ) ≤
        (∏ v ∈ T₀, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ ((m * Module.finrank ℚ K) ^ 3) := by
    have h1 : (Ideal.absNorm D_KL : ℝ) ≤
        (∏ w ∈ T_L, (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)) ^ ((m * Module.finrank ℚ K) ^ 2) := by
      exact_mod_cast hnorm_D_nat
    have h2 :
        (∏ w ∈ T_L, (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)) ^ ((m * Module.finrank ℚ K) ^ 2) ≤
          ((∏ v ∈ T₀, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (m * Module.finrank ℚ K)) ^
            ((m * Module.finrank ℚ K) ^ 2) :=
      pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) hprod_TL_le _
    have h3 : (m * Module.finrank ℚ K) * ((m * Module.finrank ℚ K) ^ 2) =
        (m * Module.finrank ℚ K) ^ 3 := by ring
    exact h1.trans (by rwa [← pow_mul, h3] at h2)
  have hdiscr_nat :=
    NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L)
  have hdiscr_L_abs : |(NumberField.discr L : ℝ)| = ((NumberField.discr L).natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]
  have hdiscr_K_abs : |(NumberField.discr K : ℝ)| = ((NumberField.discr K).natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]
  have hdiscr_K_ge1 : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
    rw [hdiscr_K_abs]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K))
  rw [hdiscr_L_abs, hdiscr_nat, Nat.cast_mul, Nat.cast_pow, ← hdiscr_K_abs, mul_comm]
  exact mul_le_mul (pow_le_pow_right₀ hdiscr_K_ge1 hdeg) hnorm_D_real
    (Nat.cast_nonneg _) (pow_nonneg (by positivity) _)

/-! ## Section 3: Field-Uniform Chevalley–Weil Étale-Cover Siegel Theorem & Kummer-Étale Certification -/

private lemma restrictFinitePlace_tower (K L M : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [Field M] [NumberField M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    (w : FinitePlace M) :
    restrictFinitePlace K (restrictFinitePlace L w) = restrictFinitePlace K w := by
  apply FinitePlace.equivHeightOneSpectrum.injective
  apply IsDedekindDomain.HeightOneSpectrum.ext
  have h1 :
      (restrictFinitePlace K (restrictFinitePlace L w)).maximalIdeal.asIdeal =
        (restrictFinitePlace L w).maximalIdeal.asIdeal.under (𝓞 K) := by
    unfold restrictFinitePlace
    exact congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal
      (FinitePlace.equivHeightOneSpectrum.apply_symm_apply _)
  have h2 :
      (restrictFinitePlace L w).maximalIdeal.asIdeal = w.maximalIdeal.asIdeal.under (𝓞 L) := by
    unfold restrictFinitePlace
    exact congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal
      (FinitePlace.equivHeightOneSpectrum.apply_symm_apply _)
  have h3 :
      (restrictFinitePlace K w).maximalIdeal.asIdeal = w.maximalIdeal.asIdeal.under (𝓞 K) := by
    unfold restrictFinitePlace
    exact congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal
      (FinitePlace.equivHeightOneSpectrum.apply_symm_apply _)
  change (restrictFinitePlace K (restrictFinitePlace L w)).maximalIdeal.asIdeal =
    (restrictFinitePlace K w).maximalIdeal.asIdeal
  rw [h1, h2, h3]
  ext x
  simp only [Ideal.under_def, Ideal.mem_comap]
  have halg : algebraMap (𝓞 L) (𝓞 M) (algebraMap (𝓞 K) (𝓞 L) x) = algebraMap (𝓞 K) (𝓞 M) x := by
    apply NumberField.RingOfIntegers.coe_injective
    have ha1 : algebraMap (𝓞 M) M (algebraMap (𝓞 L) (𝓞 M) (algebraMap (𝓞 K) (𝓞 L) x)) =
        algebraMap L M (algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) x)) :=
      IsScalarTower.algebraMap_apply (𝓞 L) (𝓞 M) M _
    have ha2 : algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) x) =
        algebraMap K L (algebraMap (𝓞 K) K x) := by
      rw [← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,
        IsScalarTower.algebraMap_apply (𝓞 K) K L]
    have ha3 : algebraMap (𝓞 M) M (algebraMap (𝓞 K) (𝓞 M) x) =
        algebraMap K M (algebraMap (𝓞 K) K x) := by
      rw [← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 M) M,
        IsScalarTower.algebraMap_apply (𝓞 K) K M]
    rw [ha1, ha2, ha3, ← IsScalarTower.algebraMap_apply K L M]
  rw [halg]

private lemma exists_compositum_field.{u}
    {K K₁ L : Type u} [Field K] [NumberField K]
    [Field K₁] [NumberField K₁] [Algebra K K₁]
    [Field L] [NumberField L] [Algebra K L]
    {m : ℕ} (hdeg : Module.finrank K L ≤ m) :
    ∃ (M : Type u) (_ : Field M) (_ : NumberField M) (_ : Algebra K M) (_ : Algebra K₁ M)
      (_ : Algebra L M) (_ : IsScalarTower K K₁ M) (_ : IsScalarTower K L M),
      Module.finrank K₁ M ≤ m ∧
      Algebra.adjoin K₁ (Set.range (algebraMap L M)) = ⊤ := by
  have : IsScalarTower ℚ K K₁ := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  let Ω : Type u := AlgebraicClosure K₁
  let ι_L : L →ₐ[K] Ω := IsAlgClosed.lift
  let M_field : IntermediateField K₁ Ω := IntermediateField.adjoin K₁ (Set.range ι_L)
  let M : Type u := ↥M_field
  let instFM : Field M := inferInstance
  let instAlgK1M : Algebra K₁ M := inferInstance
  let instAlgKM : Algebra K M := inferInstance
  let instTowerKK1M : IsScalarTower K K₁ M := inferInstance
  let j_L : L →+* M :=
    { toFun := fun y => ⟨ι_L y, IntermediateField.subset_adjoin K₁ (Set.range ι_L) ⟨y, rfl⟩⟩
      map_one' := by ext; exact map_one ι_L
      map_mul' := fun x y => by ext; exact map_mul ι_L x y
      map_zero' := by ext; exact map_zero ι_L
      map_add' := fun x y => by ext; exact map_add ι_L x y }
  let instAlgLM : Algebra L M := j_L.toAlgebra
  have instTowerKLM : @IsScalarTower K L M _ instAlgLM.toSMul instAlgKM.toSMul :=
    @IsScalarTower.of_algebraMap_eq K L M _ _ _ _ instAlgLM instAlgKM fun x => by
      ext
      change (algebraMap K Ω) x = ι_L (algebraMap K L x)
      exact (ι_L.commutes x).symm
  let d_L : ℕ := Module.finrank K L
  let b : Module.Basis (Fin d_L) K L := Module.finBasis K L
  let g : Fin d_L → M := fun i => j_L (b i)
  let W_M : Submodule K₁ M := Submodule.span K₁ (Set.range g)
  have hjL_mem_W : ∀ y : L, j_L y ∈ W_M := by
    intro y
    have hy_eq : j_L y = j_L (∑ i : Fin d_L, b.repr y i • b i) :=
      congrArg j_L (b.sum_repr y).symm
    rw [hy_eq, map_sum]
    refine Submodule.sum_mem W_M fun i _ => ?_
    have hsm : j_L ((b.repr y i) • b i) = (algebraMap K K₁ (b.repr y i)) • g i := by
      dsimp only [g]
      rw [Algebra.smul_def, map_mul, Algebra.smul_def]
      congr 1
      rw [← IsScalarTower.algebraMap_apply K K₁ M]
      exact (IsScalarTower.algebraMap_apply K L M (b.repr y i)).symm
    rw [hsm]
    exact W_M.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  let S_M : Subalgebra K₁ M :=
    { W_M with
      algebraMap_mem' := fun c => by
        have h1 : (1 : M) ∈ W_M := by simpa using hjL_mem_W 1
        simpa [Algebra.smul_def] using W_M.smul_mem c h1
      mul_mem' := fun {x y} hx hy => by
        refine Submodule.span_induction (s := Set.range g)
          (p := fun x _ => ∀ y ∈ W_M, x * y ∈ W_M)
          (fun _ hmem y hy' => ?_) (fun _ _ => by simp)
          (fun x₁ x₂ _ _ ih₁ ih₂ y hy' => by rw [add_mul]; exact W_M.add_mem (ih₁ y hy') (ih₂ y hy'))
          (fun c x₁ _ ih y hy' => by rw [smul_mul_assoc]; exact W_M.smul_mem c (ih y hy')) hx y hy
        rcases hmem with ⟨i, rfl⟩
        refine Submodule.span_induction (s := Set.range g)
          (p := fun y _ => g i * y ∈ W_M)
          (fun _ hmem' => ?_) (by simp)
          (fun y₁ y₂ _ _ ih₁ ih₂ => by rw [mul_add]; exact W_M.add_mem ih₁ ih₂)
          (fun c y₁ _ ih => by rw [mul_smul_comm]; exact W_M.smul_mem c ih) hy'
        rcases hmem' with ⟨i', rfl⟩
        dsimp only [g]
        rw [← map_mul]
        exact hjL_mem_W (b i * b i') }
  have hadj_top : Algebra.adjoin K₁ (Set.range j_L) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hsub_Ω : M_field.toSubalgebra ≤ (Algebra.adjoin K₁ (Set.range j_L)).map M_field.val := by
      rw [IntermediateField.adjoin_toSubalgebra (Set.range ι_L), Algebra.adjoin_le_iff]
      rintro _ ⟨y, rfl⟩
      exact ⟨j_L y, Algebra.subset_adjoin ⟨y, rfl⟩, rfl⟩
    obtain ⟨w, hw_S, hw_eq⟩ := hsub_Ω z.2
    have hzw : w = z := M_field.val.injective hw_eq
    rwa [← hzw]
  have hWM_top : W_M = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hsub_S : Algebra.adjoin K₁ (Set.range j_L) ≤ S_M := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨y, rfl⟩
      exact hjL_mem_W y
    have hz_adj : z ∈ Algebra.adjoin K₁ (Set.range j_L) := by rw [hadj_top]; trivial
    exact hsub_S hz_adj
  let Φ : (Fin d_L → K₁) →ₗ[K₁] M :=
    { toFun := fun f => ∑ i : Fin d_L, f i • g i
      map_add' := fun f₁ f₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c f => by simp [Finset.smul_sum, mul_smul] }
  have hΦ_range : LinearMap.range Φ = ⊤ := by
    rw [eq_top_iff, ← hWM_top, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i 1, ?_⟩
    dsimp only [Φ]
    simp [Pi.single_apply]
  have hΦ_surj : Function.Surjective Φ := LinearMap.range_eq_top.mp hΦ_range
  have : FiniteDimensional K₁ M := Module.Finite.of_surjective Φ hΦ_surj
  have : IsScalarTower ℚ K₁ M := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : FiniteDimensional ℚ M := Module.Finite.trans K₁ M
  let instNFM : NumberField M := {}
  have hdeg_M : Module.finrank K₁ M ≤ m := by
    have h1 := LinearMap.finrank_range_le Φ
    rw [hΦ_range, finrank_top, Module.finrank_fin_fun] at h1
    exact h1.trans hdeg
  exact ⟨M, instFM, instNFM, instAlgKM, instAlgK1M, instAlgLM,
    instTowerKK1M, instTowerKLM, hdeg_M, hadj_top⟩

private lemma exists_splitting_compositum_locally_etale.{u}
    {K K₁ L : Type u} [Field K] [NumberField K]
    [Field K₁] [NumberField K₁] [Algebra K K₁]
    [Field L] [NumberField L] [Algebra K L]
    {m : ℕ} (hdeg : Module.finrank K L ≤ m)
    {T₀ : Finset (FinitePlace K)} (het : IsLocallyEtaleOutside K L T₀) :
    ∃ (M : Type u) (_ : Field M) (_ : NumberField M) (_ : Algebra K M) (_ : Algebra K₁ M)
      (_ : Algebra L M) (_ : IsScalarTower K K₁ M) (_ : IsScalarTower K L M),
      Module.finrank K₁ M ≤ m ∧
      IsLocallyEtaleOutside K₁ M (liftFinitePlaceSet K₁ T₀) := by
  obtain ⟨M, instFM, instNFM, instAlgKM, instAlgK1M, instAlgLM,
    instTowerKK1M, instTowerKLM, hdeg_M, hadj_top⟩ :=
    exists_compositum_field (K₁ := K₁) hdeg
  refine ⟨M, instFM, instNFM, instAlgKM, instAlgK1M, instAlgLM,
    instTowerKK1M, instTowerKLM, hdeg_M, ?_⟩
  intro w₁ hw₁
  have hv : restrictFinitePlace K w₁ ∉ T₀ :=
    fun h => hw₁ ((mem_liftFinitePlaceSet_iff T₀ w₁).mpr h)
  obtain ⟨G_v, θ_v, hmon, hv_coeff, hroot, hgen, hw_deriv⟩ := het (restrictFinitePlace K w₁) hv
  let ψ_LM : L →ₐ[K] M := IsScalarTower.toAlgHom K L M
  let G₁ : K₁[X] := G_v.map (algebraMap K K₁)
  let θ₁ : M := ψ_LM θ_v
  refine ⟨G₁, θ₁, hmon.map _, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [Polynomial.coeff_map]
    exact (finitePlace_algebraMap_le_one_iff w₁ _).mpr (hv_coeff i)
  · dsimp only [G₁, θ₁]
    rw [Polynomial.aeval_map_algebraMap K₁ (ψ_LM θ_v) G_v,
      Polynomial.aeval_algHom_apply ψ_LM θ_v G_v, hroot, map_zero]
  · rw [eq_top_iff, ← hadj_top, Algebra.adjoin_le_iff]
    rintro _ ⟨y, rfl⟩
    have hy_mem : y ∈ Algebra.adjoin K ({θ_v} : Set L) := by rw [hgen]; trivial
    exact Algebra.adjoin_induction (s := ({θ_v} : Set L))
      (p := fun y _ => algebraMap L M y ∈ Algebra.adjoin K₁ ({θ₁} : Set M))
      (fun _ hx => by
        rcases Set.mem_singleton_iff.mp hx with rfl
        exact Algebra.self_mem_adjoin_singleton K₁ θ₁)
      (fun c => by
        rw [← IsScalarTower.algebraMap_apply K L M c,
          IsScalarTower.algebraMap_apply K K₁ M c]
        exact Subalgebra.algebraMap_mem _ _)
      (fun _ _ _ _ hx hy => by rw [map_add]; exact Subalgebra.add_mem _ hx hy)
      (fun _ _ _ _ hx hy => by rw [map_mul]; exact Subalgebra.mul_mem _ hx hy)
      hy_mem
  · intro w_M hw_M
    have hderiv_eq :
        Polynomial.aeval θ₁ G₁.derivative =
          algebraMap L M (Polynomial.aeval θ_v G_v.derivative) := by
      dsimp only [G₁, θ₁]
      rw [Polynomial.derivative_map,
        Polynomial.aeval_map_algebraMap K₁ (ψ_LM θ_v) G_v.derivative,
        Polynomial.aeval_algHom_apply ψ_LM θ_v G_v.derivative]
      rfl
    rw [hderiv_eq, finitePlace_algebraMap_eq_one_iff]
    refine hw_deriv (restrictFinitePlace L w_M) ?_
    rw [restrictFinitePlace_tower K L M w_M, ← restrictFinitePlace_tower K K₁ M w_M, hw_M]

private lemma exists_splitting_three_roots.{u}
    {K : Type u} [Field K] [NumberField K]
    (P_pun : K[X]) (hsep : P_pun.Separable) (hdeg3 : 3 ≤ P_pun.natDegree) :
    ∃ (K₁ : Type u) (_ : Field K₁) (_ : NumberField K₁) (_ : Algebra K K₁)
      (R : Finset K₁) (c_lead α₁ α₂ α₃ : K₁),
      α₁ ≠ α₂ ∧ α₂ ≠ α₃ ∧ α₃ ≠ α₁ ∧
      α₁ ∈ R ∧ α₂ ∈ R ∧ α₃ ∈ R ∧
      IsSUnit (liftFinitePlaceSet K₁ (polyCoeffBadPlaces P_pun)) c_lead ∧
      (∀ a ∈ R, IsSIntegral (liftFinitePlaceSet K₁ (polyCoeffBadPlaces P_pun)) a) ∧
      (∀ (M : Type u) [Field M] [NumberField M] [Algebra K M] [Algebra K₁ M]
          [IsScalarTower K K₁ M] (x : M),
        (P_pun.map (algebraMap K M)).eval x =
          algebraMap K₁ M c_lead * ∏ a ∈ R, (x - algebraMap K₁ M a)) := by
  let K₁ : Type u := P_pun.SplittingField
  have : CharZero K₁ := charZero_of_ringHom (algebraMap K K₁)
  have : IsScalarTower ℚ K K₁ := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : FiniteDimensional ℚ K₁ := Module.Finite.trans K K₁
  let instNFK₁ : NumberField K₁ := {}
  have hP0 : P_pun ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hdeg3; omega
  let φ₁ : K →+* K₁ := algebraMap K K₁
  let P_K₁ : K₁[X] := P_pun.map φ₁
  have hdeg_K₁ : P_K₁.natDegree = P_pun.natDegree := P_pun.natDegree_map_eq_of_injective φ₁.injective
  have hPK₁_0 : P_K₁ ≠ 0 := fun h => by
    have := congrArg Polynomial.natDegree h
    rw [hdeg_K₁, Polynomial.natDegree_zero] at this; omega
  have hsp_K₁ : P_K₁.Splits := Polynomial.SplittingField.splits P_pun
  have hnodup_K₁ : P_K₁.roots.Nodup := Polynomial.nodup_roots hsep.map
  let R : Finset K₁ := P_K₁.roots.toFinset
  have hcard_R : R.card = P_pun.natDegree := by
    rw [multiset_toFinset_card_of_nodup hnodup_K₁, ← hsp_K₁.natDegree_eq_card_roots, hdeg_K₁]
  obtain ⟨T_sub, hTR, hT_card⟩ :=
    Finset.le_card_iff_exists_subset_card.mp (by omega : 3 ≤ R.card)
  obtain ⟨α₁, α₂, α₃, h12, h13, h23, hT_eq⟩ := Finset.card_eq_three.mp hT_card
  have hα₁_R : α₁ ∈ R := hTR (by rw [hT_eq]; simp)
  have hα₂_R : α₂ ∈ R := hTR (by rw [hT_eq]; simp)
  have hα₃_R : α₃ ∈ R := hTR (by rw [hT_eq]; simp)
  let S_P : Finset (FinitePlace K) := polyCoeffBadPlaces P_pun
  let c_lead : K₁ := P_K₁.leadingCoeff
  have hlc_K₁ : IsSUnit (liftFinitePlaceSet K₁ S_P) c_lead := by
    dsimp only [c_lead, P_K₁]
    rw [Polynomial.leadingCoeff_map_of_injective φ₁.injective P_pun]
    exact (isSUnit_leadingCoeff_polyCoeffBadPlaces hP0).baseChange K₁
  have hcoeff_K₁ : ∀ i < P_K₁.natDegree, IsSIntegral (liftFinitePlaceSet K₁ S_P) (P_K₁.coeff i) := by
    intro i _
    rw [Polynomial.coeff_map]
    exact (isSIntegral_coeff_polyCoeffBadPlaces P_pun i).baseChange K₁
  have hroot_int : ∀ a ∈ R, IsSIntegral (liftFinitePlaceSet K₁ S_P) a := by
    intro a ha
    have ha_root : P_K₁.eval a = 0 :=
      (Polynomial.mem_roots hPK₁_0).mp (Multiset.mem_toFinset.mp ha)
    exact isSIntegral_root_of_leadingCoeff_unit (by omega) hlc_K₁ hcoeff_K₁ ha_root
  have hPK₁_fac : P_K₁ = Polynomial.C c_lead * ∏ a ∈ R, (X - Polynomial.C a) := by
    apply Polynomial.funext
    intro x
    rw [hsp_K₁.eval_eq_prod_roots x, multiset_map_prod_eq_finset_prod hnodup_K₁]
    dsimp only [c_lead, R]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    congr 1
    refine Finset.prod_congr rfl fun a _ => ?_
    simp
  refine ⟨K₁, inferInstance, instNFK₁, inferInstance, R, c_lead, α₁, α₂, α₃,
    h12, h23, h13.symm, hα₁_R, hα₂_R, hα₃_R, hlc_K₁, hroot_int, ?_⟩
  intro M _ _ _ _ _ x
  have hmap_eq : P_pun.map (algebraMap K M) = P_K₁.map (algebraMap K₁ M) := by
    dsimp only [P_K₁, φ₁]
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq K K₁ M]
  rw [hmap_eq, hPK₁_fac, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  simp

private lemma chevalley_weil_etale_cover_compositum_step.{u}
    {K K₁ L : Type u} [Field K] [NumberField K]
    [Field K₁] [NumberField K₁] [Algebra K K₁]
    [Field L] [NumberField L] [Algebra K L]
    {m : ℕ} (hm : 1 ≤ m) (T₀ S S_P : Finset (FinitePlace K))
    (P_pun : K[X]) (R : Finset K₁) (c_lead α₁ α₂ α₃ : K₁)
    (h12 : α₁ ≠ α₂) (h23 : α₂ ≠ α₃) (h31 : α₃ ≠ α₁)
    (hα₁_R : α₁ ∈ R) (hα₂_R : α₂ ∈ R) (hα₃_R : α₃ ∈ R)
    (hlc_SP : IsSUnit (liftFinitePlaceSet K₁ S_P) c_lead)
    (hroot_SP : ∀ a ∈ R, IsSIntegral (liftFinitePlaceSet K₁ S_P) a)
    (heval_fac : ∀ (M : Type u) [Field M] [NumberField M] [Algebra K M] [Algebra K₁ M]
        [IsScalarTower K K₁ M] (x : M),
      (P_pun.map (algebraMap K M)).eval x =
        algebraMap K₁ M c_lead * ∏ a ∈ R, (x - algebraMap K₁ M a))
    (hdeg_L : Module.finrank K L ≤ m)
    (het_L : IsLocallyEtaleOutside K L T₀)
    {u : L} (hu_int : IsSIntegral (liftFinitePlaceSet L S) u)
    (hPu_unit : IsSUnit (liftFinitePlaceSet L S) ((P_pun.map (algebraMap K L)).eval u)) :
    ∃ (M : Type u) (_ : Field M) (_ : NumberField M) (_ : Algebra K M)
      (_ : Algebra K₁ M) (_ : Algebra L M),
      Module.finrank ℚ M ≤ m * Module.finrank ℚ K₁ ∧
      |(NumberField.discr M : ℝ)| ≤
        |(NumberField.discr K₁ : ℝ)| ^ m *
          (∏ w₁ ∈ liftFinitePlaceSet K₁ T₀, (Ideal.absNorm w₁.maximalIdeal.asIdeal : ℝ)) ^
            ((m * Module.finrank ℚ K₁) ^ 3) ∧
      siegelLogConductor (liftFinitePlaceSet M (S ∪ S_P)) ≤
        (Module.finrank ℚ K : ℝ) * siegelLogConductor S +
          (Module.finrank ℚ K : ℝ) * siegelLogConductor S_P ∧
      let C_abc := uniformAbcConst (m * Module.finrank ℚ K₁)
      let H_α_M :=
        absoluteLogHeight (algebraMap K₁ M α₁) +
          absoluteLogHeight (algebraMap K₁ M α₂) +
          absoluteLogHeight (algebraMap K₁ M α₃)
      let S_M := liftFinitePlaceSet M (S ∪ S_P)
      absoluteLogHeight (algebraMap L M u) ≤
        5 + 4 * H_α_M +
          |(NumberField.discr M : ℝ)| ^ (C_abc / (Module.finrank ℚ M : ℝ)) *
            Real.exp (C_abc * ((20 + 16 * H_α_M) * (2 * (20 + 16 * H_α_M) + 1)) *
              subexpPsi (max (siegelLogConductor S_M) 16)) := by
  obtain ⟨M, instFM, instNFM, instAlgKM, instAlgK1M, instAlgLM,
    instTowerKK1M, instTowerKLM, hdeg_K1M, het_K1M⟩ :=
    exists_splitting_compositum_locally_etale (K₁ := K₁) hdeg_L het_L
  have : IsScalarTower ℚ K₁ M := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have hd_M_le : Module.finrank ℚ M ≤ m * Module.finrank ℚ K₁ := by
    rw [← Module.finrank_mul_finrank ℚ K₁ M, mul_comm]
    exact Nat.mul_le_mul_right _ hdeg_K1M
  have hdiscr_M_le :=
    (locally_etale_unramified_and_discr_bound hm (liftFinitePlaceSet K₁ T₀) hdeg_K1M het_K1M).2
  let S' : Finset (FinitePlace K) := S ∪ S_P
  let S_M : Finset (FinitePlace M) := liftFinitePlaceSet M S'
  have hlift_SP_SM : liftFinitePlaceSet M (liftFinitePlaceSet K₁ S_P) ⊆ S_M := by
    intro w_M hw_M
    rw [mem_liftFinitePlaceSet_iff, mem_liftFinitePlaceSet_iff,
      restrictFinitePlace_tower K K₁ M w_M] at hw_M
    exact (mem_liftFinitePlaceSet_iff S' w_M).mpr (Finset.mem_union_right S hw_M)
  have hlift_L_M : liftFinitePlaceSet M (liftFinitePlaceSet L S) ⊆ S_M := by
    intro w_M hw_M
    rw [mem_liftFinitePlaceSet_iff, mem_liftFinitePlaceSet_iff,
      restrictFinitePlace_tower K L M w_M] at hw_M
    exact (mem_liftFinitePlaceSet_iff S' w_M).mpr (Finset.mem_union_left S_P hw_M)
  let φ_M : K₁ →+* M := algebraMap K₁ M
  have hroot_int_M : ∀ a ∈ R, IsSIntegral S_M (φ_M a) :=
    fun a ha => ((hroot_SP a ha).baseChange M).mono hlift_SP_SM
  have hlc_M : IsSUnit S_M (φ_M c_lead) := (hlc_SP.baseChange M).mono hlift_SP_SM
  let u_M : M := algebraMap L M u
  have huM_int : IsSIntegral S_M u_M := (hu_int.baseChange M).mono hlift_L_M
  have hPuM_unit : IsSUnit S_M (algebraMap L M ((P_pun.map (algebraMap K L)).eval u)) :=
    (hPu_unit.baseChange M).mono hlift_L_M
  have heval_M :
      algebraMap L M ((P_pun.map (algebraMap K L)).eval u) =
        φ_M c_lead * ∏ a ∈ R, (u_M - φ_M a) := by
    have h1 :
        algebraMap L M ((P_pun.map (algebraMap K L)).eval u) =
          (P_pun.map (algebraMap K M)).eval u_M := by
      dsimp only [u_M]
      rw [IsScalarTower.algebraMap_eq K L M, ← Polynomial.map_map,
        Polynomial.eval_eq_sum_range, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [map_mul, map_pow]
    rw [h1, heval_fac M u_M]
  have hprod_R_unit : IsSUnit S_M (∏ a ∈ R, (u_M - φ_M a)) := by
    rw [heval_M] at hPuM_unit
    have hdiv := hPuM_unit.div hlc_M
    have hrw : φ_M c_lead * (∏ a ∈ R, (u_M - φ_M a)) / φ_M c_lead =
        ∏ a ∈ R, (u_M - φ_M a) := mul_div_cancel_left₀ _ hlc_M.1
    rwa [hrw] at hdiv
  have hfac_unit : ∀ a ∈ R, IsSUnit S_M (u_M - φ_M a) :=
    IsSUnit.of_finset_prod_isSUnit (fun a ha => huM_int.sub (hroot_int_M a ha)) hprod_R_unit
  have h12_M : φ_M α₁ ≠ φ_M α₂ := fun h => h12 (φ_M.injective h)
  have h23_M : φ_M α₂ ≠ φ_M α₃ := fun h => h23 (φ_M.injective h)
  have h31_M : φ_M α₃ ≠ φ_M α₁ := fun h => h31 (φ_M.injective h)
  have h3_unit : IsSUnit S_M ((u_M - φ_M α₁) * (u_M - φ_M α₂) * (u_M - φ_M α₃)) :=
    ((hfac_unit α₁ hα₁_R).mul (hfac_unit α₂ hα₂_R)).mul (hfac_unit α₃ hα₃_R)
  have hbound_M :=
    multipunctured_p1_split_field_uniform_subexponential (m * Module.finrank ℚ K₁) hd_M_le
      h12_M h23_M h31_M S_M
      (hroot_int_M α₁ hα₁_R) (hroot_int_M α₂ hα₂_R) (hroot_int_M α₃ hα₃_R) huM_int h3_unit
  have hcond_SM :
      siegelLogConductor S_M ≤
        (Module.finrank ℚ K : ℝ) * siegelLogConductor S +
          (Module.finrank ℚ K : ℝ) * siegelLogConductor S_P := by
    have h1 := siegelLogConductor_liftFinitePlaceSet_le M S'
    have h2 := siegelLogConductor_union_le S S_P
    have hnK_pos : 0 < (Module.finrank ℚ K : ℝ) := finrank_rat_cast_pos K
    nlinarith
  exact ⟨M, instFM, instNFM, instAlgKM, instAlgK1M, instAlgLM,
    hd_M_le, hdiscr_M_le, hcond_SM, hbound_M⟩

/-- **Uniform Multipunctured `ℙ¹` Bound Across Extensions Unramified Outside `T₀`**:
For every algebraic number field `K`, degree bound `m ≥ 1`, fixed finite set of bad places
`T₀ : Finset (FinitePlace K)`, and separable polynomial `P_pun : K[X]` with
`3 ≤ P_pun.natDegree`, there exist positive constants `C₀, C₁ > 0` (depending on `K`, `m`, `T₀`,
and `P_pun`, and independent of `S`, `L`, and `u`) such that for every finite place set
`S : Finset (FinitePlace K)`, every extension `L / K` with `[L : K] ≤ m` satisfying
`IsLocallyEtaleOutside K L T₀`, and every `S_L`-integral element `u ∈ L` whose evaluation
`(P_pun.map (algebraMap K L)).eval u` is an `S_L`-unit,
`absoluteLogHeight u ≤ C₀ * exp (C₁ * subexpPsi (max (siegelLogConductor S) 16))`. -/
theorem chevalley_weil_etale_cover_multipunctured_siegel_subexponential.{u}
    {K : Type u} [Field K] [NumberField K]
    {m : ℕ} (hm : 1 ≤ m) (T₀ : Finset (FinitePlace K))
    (P_pun : K[X]) (hsep : P_pun.Separable) (hdeg3 : 3 ≤ P_pun.natDegree) :
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S : Finset (FinitePlace K))
        (L : Type u) [Field L] [NumberField L] [Algebra K L],
        Module.finrank K L ≤ m →
        IsLocallyEtaleOutside K L T₀ →
        ∀ u : L,
          IsSIntegral (liftFinitePlaceSet L S) u →
          IsSUnit (liftFinitePlaceSet L S) ((P_pun.map (algebraMap K L)).eval u) →
          let W₀ := max (siegelLogConductor S) 16
          absoluteLogHeight u ≤ C₀ * Real.exp (C₁ * subexpPsi W₀) := by
  obtain ⟨K₁, _, _, _, R, c_lead, α₁, α₂, α₃, h12, h23, h31,
    hα₁_R, hα₂_R, hα₃_R, hlc_SP, hroot_SP, heval_fac⟩ :=
    exists_splitting_three_roots P_pun hsep hdeg3
  obtain ⟨S_P, hSP_eq⟩ : ∃ S₀ : Finset (FinitePlace K), S₀ = polyCoeffBadPlaces P_pun := ⟨_, rfl⟩
  rw [← hSP_eq] at hlc_SP hroot_SP
  let n_K : ℝ := (Module.finrank ℚ K : ℝ)
  let n_K₁ : ℝ := (Module.finrank ℚ K₁ : ℝ)
  have hnK_pos : 0 < n_K := finrank_rat_cast_pos K
  have hnK₁_pos : 0 < n_K₁ := finrank_rat_cast_pos K₁
  let d_max : ℕ := m * Module.finrank ℚ K₁
  have hd_max_pos : 0 < (d_max : ℝ) := by
    dsimp only [d_max]; push_cast
    exact mul_pos (by exact_mod_cast hm) hnK₁_pos
  obtain ⟨C_abc, hCabc_eq, hCabc_pos⟩ :
      ∃ c : ℝ, c = uniformAbcConst d_max ∧ 0 < c :=
    ⟨_, rfl, uniformAbcConst_pos d_max⟩
  obtain ⟨H_α_max, hHα_max_eq, hHα_max_nn⟩ :
      ∃ h : ℝ,
        h = 2 * n_K₁ * (absoluteLogHeight α₁ + absoluteLogHeight α₂ + absoluteLogHeight α₃) ∧
          0 ≤ h := by
    refine ⟨_, rfl, ?_⟩
    have hsum : 0 ≤ absoluteLogHeight α₁ + absoluteLogHeight α₂ + absoluteLogHeight α₃ := by
      linarith [absoluteLogHeight_nonneg α₁, absoluteLogHeight_nonneg α₂,
        absoluteLogHeight_nonneg α₃]
    positivity
  obtain ⟨D_max, hD_max_eq, hD_max_ge1⟩ :
      ∃ D : ℝ,
        D = |(NumberField.discr K₁ : ℝ)| ^ m *
          (∏ w₁ ∈ liftFinitePlaceSet K₁ T₀, (Ideal.absNorm w₁.maximalIdeal.asIdeal : ℝ)) ^
            ((m * Module.finrank ℚ K₁) ^ 3) ∧
          1 ≤ D := by
    refine ⟨_, rfl, ?_⟩
    have hd1 : (1 : ℝ) ≤ |(NumberField.discr K₁ : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |NumberField.discr K₁| :=
        Int.one_le_abs (NumberField.discr_ne_zero K₁)
      rw [← Int.cast_abs]; exact_mod_cast h1
    have hp1 : (1 : ℝ) ≤
        ∏ w₁ ∈ liftFinitePlaceSet K₁ T₀, (Ideal.absNorm w₁.maximalIdeal.asIdeal : ℝ) := by
      have hp_nat : 1 ≤ ∏ w₁ ∈ liftFinitePlaceSet K₁ T₀, Ideal.absNorm w₁.maximalIdeal.asIdeal :=
        Finset.one_le_prod fun w₁ _ =>
          (NumberField.HeightOneSpectrum.one_lt_absNorm w₁.maximalIdeal).le
      exact_mod_cast hp_nat
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd1) (one_le_pow₀ hp1)
  let B_P : ℝ := n_K * siegelLogConductor S_P
  have hBP_nn : 0 ≤ B_P := mul_nonneg hnK_pos.le (siegelLogConductor_nonneg S_P)
  let M_aff : ℝ := (n_K + B_P + 1) * (2 * (n_K + B_P + 1) + 1)
  have hMaff_pos : 0 < M_aff := by dsimp only [M_aff]; nlinarith only [hnK_pos, hBP_nn]
  let E_α : ℝ := (20 + 16 * H_α_max) * (2 * (20 + 16 * H_α_max) + 1)
  have hEα_pos : 0 < E_α := by dsimp only [E_α]; nlinarith only [hHα_max_nn]
  let C₀ : ℝ := 2 * (d_max : ℝ) * (5 + 4 * H_α_max + D_max ^ C_abc)
  let C₁ : ℝ := C_abc * E_α * M_aff
  have hC₀_pos : 0 < C₀ := by
    have hDpow : 0 < D_max ^ C_abc := Real.rpow_pos_of_pos (zero_lt_one.trans_le hD_max_ge1) _
    dsimp only [C₀]
    exact mul_pos (by linarith) (by linarith)
  have hC₁_pos : 0 < C₁ := mul_pos (mul_pos hCabc_pos hEα_pos) hMaff_pos
  refine ⟨C₀, C₁, hC₀_pos, hC₁_pos, ?_⟩
  intro S L _ _ _ hdeg_L het_L u hu_int hPu_unit W₀
  obtain ⟨M, _, _, _, _, _, hd_M_le, hdiscr_M_le, hcond_SM, hbound_M⟩ :=
    chevalley_weil_etale_cover_compositum_step hm T₀ S S_P P_pun R c_lead α₁ α₂ α₃
      h12 h23 h31 hα₁_R hα₂_R hα₃_R hlc_SP hroot_SP heval_fac
      hdeg_L het_L hu_int hPu_unit
  rw [← hD_max_eq] at hdiscr_M_le
  dsimp only at hbound_M
  change _ ≤ _ + _ + |(NumberField.discr M : ℝ)| ^ (uniformAbcConst d_max / _) *
    Real.exp (uniformAbcConst d_max * _ * _) at hbound_M
  rw [← hCabc_eq] at hbound_M
  let S_M : Finset (FinitePlace M) := liftFinitePlaceSet M (S ∪ S_P)
  let u_M : M := algebraMap L M u
  let H_α_M : ℝ :=
    absoluteLogHeight (algebraMap K₁ M α₁) +
      absoluteLogHeight (algebraMap K₁ M α₂) +
      absoluteLogHeight (algebraMap K₁ M α₃)
  have hHα_M_le : H_α_M ≤ H_α_max := by
    rw [hHα_max_eq]
    dsimp only [H_α_M]
    have h1 := absoluteLogHeight_baseChange_le (L := M) α₁
    have h2 := absoluteLogHeight_baseChange_le (L := M) α₂
    have h3 := absoluteLogHeight_baseChange_le (L := M) α₃
    linarith
  have hHα_M_nn : 0 ≤ H_α_M := by
    dsimp only [H_α_M]
    linarith [absoluteLogHeight_nonneg (algebraMap K₁ M α₁),
      absoluteLogHeight_nonneg (algebraMap K₁ M α₂),
      absoluteLogHeight_nonneg (algebraMap K₁ M α₃)]
  have hpsi_SM : subexpPsi (max (siegelLogConductor S_M) 16) ≤ M_aff * subexpPsi W₀ :=
    subexpPsi_affine_le hnK_pos.le hBP_nn hcond_SM
  have hpsi_SM_pos : 0 < subexpPsi (max (siegelLogConductor S_M) 16) := by
    linarith [subexpPsi_ge_2 (le_max_right (siegelLogConductor S_M) 16)]
  have hE_M_le : (20 + 16 * H_α_M) * (2 * (20 + 16 * H_α_M) + 1) ≤ E_α := by
    dsimp only [E_α]
    nlinarith
  have hexp_M_le :
      Real.exp (C_abc * ((20 + 16 * H_α_M) * (2 * (20 + 16 * H_α_M) + 1)) *
          subexpPsi (max (siegelLogConductor S_M) 16)) ≤
        Real.exp (C₁ * subexpPsi W₀) := by
    refine Real.exp_le_exp.mpr ?_
    calc
      C_abc * ((20 + 16 * H_α_M) * (2 * (20 + 16 * H_α_M) + 1)) *
          subexpPsi (max (siegelLogConductor S_M) 16)
        ≤ C_abc * E_α * subexpPsi (max (siegelLogConductor S_M) 16) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hE_M_le hCabc_pos.le) hpsi_SM_pos.le
      _ ≤ C_abc * E_α * (M_aff * subexpPsi W₀) :=
            mul_le_mul_of_nonneg_left hpsi_SM (mul_nonneg hCabc_pos.le hEα_pos.le)
      _ = C₁ * subexpPsi W₀ := by dsimp only [C₁]; ring
  have hdiscr_M_ge1 : (1 : ℝ) ≤ |(NumberField.discr M : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr M| := Int.one_le_abs (NumberField.discr_ne_zero M)
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hnM_ge1 : (1 : ℝ) ≤ (Module.finrank ℚ M : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := M))
  have hD_pow_le :
      |(NumberField.discr M : ℝ)| ^ (C_abc / (Module.finrank ℚ M : ℝ)) ≤ D_max ^ C_abc := by
    calc
      |(NumberField.discr M : ℝ)| ^ (C_abc / (Module.finrank ℚ M : ℝ))
        ≤ |(NumberField.discr M : ℝ)| ^ C_abc :=
          Real.rpow_le_rpow_of_exponent_le hdiscr_M_ge1 (div_le_self hCabc_pos.le hnM_ge1)
      _ ≤ D_max ^ C_abc :=
          Real.rpow_le_rpow (by positivity) hdiscr_M_le hCabc_pos.le
  have hexp_ge1 : 1 ≤ Real.exp (C₁ * subexpPsi W₀) := by
    have hpsi2 := subexpPsi_ge_2 (le_max_right (siegelLogConductor S) 16)
    exact Real.one_le_exp (mul_nonneg hC₁_pos.le (by linarith))
  have huM_le :
      absoluteLogHeight u_M ≤ (5 + 4 * H_α_max + D_max ^ C_abc) * Real.exp (C₁ * subexpPsi W₀) := by
    have h1 :
        absoluteLogHeight u_M ≤
          5 + 4 * H_α_M +
            |(NumberField.discr M : ℝ)| ^ (C_abc / (Module.finrank ℚ M : ℝ)) *
              Real.exp (C_abc * ((20 + 16 * H_α_M) * (2 * (20 + 16 * H_α_M) + 1)) *
                subexpPsi (max (siegelLogConductor S_M) 16)) := hbound_M
    have hmul_le :
        |(NumberField.discr M : ℝ)| ^ (C_abc / (Module.finrank ℚ M : ℝ)) *
            Real.exp (C_abc * ((20 + 16 * H_α_M) * (2 * (20 + 16 * H_α_M) + 1)) *
              subexpPsi (max (siegelLogConductor S_M) 16)) ≤
          D_max ^ C_abc * Real.exp (C₁ * subexpPsi W₀) :=
      mul_le_mul hD_pow_le hexp_M_le (Real.exp_nonneg _)
        (Real.rpow_nonneg (zero_le_one.trans hD_max_ge1) _)
    calc
      absoluteLogHeight u_M
        ≤ 5 + 4 * H_α_max + D_max ^ C_abc * Real.exp (C₁ * subexpPsi W₀) := by linarith
      _ ≤ (5 + 4 * H_α_max) * Real.exp (C₁ * subexpPsi W₀) +
            D_max ^ C_abc * Real.exp (C₁ * subexpPsi W₀) := by
          nlinarith [hHα_max_nn, hexp_ge1]
      _ = (5 + 4 * H_α_max + D_max ^ C_abc) * Real.exp (C₁ * subexpPsi W₀) := by ring
  have hdM_cast : (Module.finrank ℚ M : ℝ) ≤ (d_max : ℝ) := by exact_mod_cast hd_M_le
  calc
    absoluteLogHeight u
      ≤ 2 * (Module.finrank ℚ M : ℝ) * absoluteLogHeight u_M :=
        absoluteLogHeight_le_baseChange u
    _ ≤ 2 * (d_max : ℝ) * absoluteLogHeight u_M := by
        nlinarith [absoluteLogHeight_nonneg u_M, hdM_cast]
    _ ≤ 2 * (d_max : ℝ) * ((5 + 4 * H_α_max + D_max ^ C_abc) * Real.exp (C₁ * subexpPsi W₀)) :=
        mul_le_mul_of_nonneg_left huM_le (by positivity)
    _ = C₀ * Real.exp (C₁ * subexpPsi W₀) := by dsimp only [C₀]; ring

/-- **Kummer-Root Local Étale Certification**:
Whenever `1 ≤ N`, `T₀` contains all finite places dividing `N` (`∀ v ∉ T₀, v (N : K) = 1`), and
`γ ∈ K` satisfies `IsDivisibleOutside N T₀ γ` (`γ ≠ 0` and `N ∣ ord_v(γ)` for all `v ∉ T₀`), any
number-field extension `L / K` generated over `K` by an `N`-th root `η ∈ L` of `γ`
(`η ^ N = algebraMap K L γ` and `Algebra.adjoin K {η} = ⊤`) satisfies
`IsLocallyEtaleOutside K L T₀`. -/
theorem isLocallyEtaleOutside_of_nth_root_divisible
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {N : ℕ} (hN : 1 ≤ N) {T₀ : Finset (FinitePlace K)}
    (hT_N : ∀ v : FinitePlace K, v ∉ T₀ → v (N : K) = 1)
    {γ : K} (hdiv : IsDivisibleOutside N T₀ γ)
    {η : L} (hη_pow : η ^ N = algebraMap K L γ)
    (hη_gen : Algebra.adjoin K ({η} : Set L) = ⊤) :
    IsLocallyEtaleOutside K L T₀ := by
  intro v hv
  obtain ⟨k, hk⟩ := hdiv.2 v hv
  have hnot_sq : ¬ (v.maximalIdeal.asIdeal ≤ v.maximalIdeal.asIdeal ^ 2) := by
    intro hle
    have hmul : v.maximalIdeal.asIdeal * ⊤ ≤ v.maximalIdeal.asIdeal * v.maximalIdeal.asIdeal := by
      simpa [Ideal.mul_top, sq] using hle
    exact v.maximalIdeal.isMaximal.ne_top
      (top_unique (ideal_cancel_left_dedekind v.maximalIdeal.ne_bot hmul))
  obtain ⟨π₀, hπ_mem, hπ_not_sq⟩ := Set.not_subset.mp hnot_sq
  have hπ_ne : π₀ ≠ 0 := fun h0 => hπ_not_sq (by rw [h0]; exact (v.maximalIdeal.asIdeal ^ 2).zero_mem)
  have hπ_K_ne : (π₀ : K) ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hπ_ne
  have hm_π : multiplicity v.maximalIdeal.asIdeal (Ideal.span {π₀}) = 1 := by
    have hfin_π := finiteMultiplicity_heightOne_ideal v.maximalIdeal
      (mt Submodule.span_singleton_eq_bot.mp hπ_ne)
    have hge1 : 1 ≤ multiplicity v.maximalIdeal.asIdeal (Ideal.span {π₀}) :=
      hfin_π.le_multiplicity_of_pow_dvd
        (by rw [pow_one, Ideal.dvd_iff_le, Submodule.span_singleton_le_iff_mem]; exact hπ_mem)
    have hlt2 : ¬ (2 ≤ multiplicity v.maximalIdeal.asIdeal (Ideal.span {π₀})) := by
      intro hge2
      have hdvd2 := (pow_dvd_pow _ hge2).trans (pow_multiplicity_dvd _ _)
      exact hπ_not_sq ((Ideal.dvd_iff_le.mp hdvd2) (Ideal.subset_span rfl))
    omega
  have hv_π : v (π₀ : K) = ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))⁻¹ := by
    have hmul := FinitePlace.apply_mul_absNorm_pow_eq_one v hπ_ne
    rw [hm_π, pow_one] at hmul
    have hN_ne : (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.zero_lt_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)).ne'
    exact eq_inv_of_mul_eq_one_left hmul
  let s_v : K := (π₀ : K) ^ (-k)
  have hsv_ne : s_v ≠ 0 := zpow_ne_zero (-k) hπ_K_ne
  let γ_v : K := γ * s_v ^ N
  have hv_γv : v γ_v = 1 := by
    have hN_ne : (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.zero_lt_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)).ne'
    dsimp only [γ_v, s_v]
    rw [map_mul, map_pow, map_zpow₀, hv_π, inv_zpow, zpow_neg, inv_inv,
      ← zpow_natCast _ N, ← zpow_mul, mul_comm k (N : ℤ),
      finitePlace_eq_absNorm_zpow_neg_ordPlace v hdiv.1, hk, ← zpow_add₀ hN_ne,
      neg_add_cancel, zpow_zero]
  let G_v : K[X] := X ^ N - Polynomial.C γ_v
  let θ_v : L := η * algebraMap K L s_v
  have hθ_pow : θ_v ^ N = algebraMap K L γ_v := by
    dsimp only [θ_v, γ_v]
    rw [mul_pow, hη_pow, map_mul, map_pow]
  refine ⟨G_v, θ_v, Polynomial.monic_X_pow_sub_C γ_v (by omega), ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only [G_v]
    rw [sub_eq_add_neg, Polynomial.coeff_add, Polynomial.coeff_neg]
    refine (FinitePlace.add_le v _ _).trans (max_le ?_ ?_)
    · rw [Polynomial.coeff_X_pow]
      split_ifs <;> simp
    · rw [map_neg_eq_map, Polynomial.coeff_C]
      split_ifs
      · exact hv_γv.le
      · simp
  · dsimp only [G_v]
    simp [hθ_pow]
  · rw [eq_top_iff, ← hη_gen]
    refine Algebra.adjoin_le (Set.singleton_subset_iff.mpr ?_)
    have hη_eq : η = algebraMap K L (s_v⁻¹) * θ_v := by
      have h1 : algebraMap K L (s_v⁻¹) * algebraMap K L s_v = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hsv_ne, map_one]
      calc
        η = η * (algebraMap K L (s_v⁻¹) * algebraMap K L s_v) := by rw [h1, mul_one]
        _ = algebraMap K L (s_v⁻¹) * θ_v := by dsimp only [θ_v]; ring
    rw [hη_eq]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Algebra.self_mem_adjoin_singleton K θ_v)
  · intro w hw
    have hderiv : G_v.derivative = Polynomial.C (N : K) * X ^ (N - 1) := by
      dsimp only [G_v]
      rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero]
    rw [hderiv]
    simp only [map_mul, map_natCast, map_pow, Polynomial.aeval_X]
    have hw_N : w (N : L) = 1 := by
      have : (N : L) = algebraMap K L (N : K) := by simp
      rw [this, finitePlace_algebraMap_eq_one_iff, hw]
      exact hT_N v hv
    have hw_θ : w θ_v = 1 := by
      have hw_θN : (w θ_v) ^ N = 1 := by
        rw [← map_pow, hθ_pow, finitePlace_algebraMap_eq_one_iff, hw]
        exact hv_γv
      exact (pow_eq_one_iff_of_nonneg (apply_nonneg w θ_v) (by omega : N ≠ 0)).mp hw_θN
    rw [hw_N, hw_θ, one_pow, mul_one]

end TruthMines.EtaleCoverAndTrinomialCurveSiegel
