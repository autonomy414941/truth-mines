/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Finsupp.Weight
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.RatFunc.Luroth
import Mathlib.NumberTheory.RatFunc.Ostrowski
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Valuative Riemann–Roch on `RatFunc AlgebraicNumbers`, Ostrowski Place Classification, and Gauss–Lüroth Unicursal Function-Field Uniqueness

This module formalizes the valuative Riemann–Roch side of `EffectiveMordell.PlaneGenus`
(`EffectiveMordell.lean`, lines 21–38 and 100–115):

1. **Valuative Genus Uniqueness & `AlgebraicNumbers`-Isomorphism Invariance
   (`genus_unique_of_nonempty_place`, `placeEquivOfAlgEquiv`, `genus_iff_of_algEquiv`)**:
   Whenever `Nonempty (Place Ω)` holds, `Genus Ω g₁` and `Genus Ω g₂` force `g₁ = g₂`, and `Place`
   and `Genus` transport across arbitrary `AlgebraicNumbers`-algebra equivalences.
2. **Surjective Discrete-Valuation Rigidity & Complete Ostrowski Classification of
   `Place (RatFunc AlgebraicNumbers)` (`eq_of_isEquiv_of_surjective_zpow`, `ratFuncPlaceEquiv`)**:
   Upgrades `RatFunc.valuation_isEquiv_infty_or_adic` on surjective `ℤᵐ⁰`-valued valuations over
   `AlgebraicNumbers = AlgebraicClosure ℚ` to an explicit bijection
   `AlgebraicNumbers ⊕ Unit ≃ Place (RatFunc AlgebraicNumbers)`.
3. **Unconditional Pure-Kernel Proof of Valuative Riemann–Roch `Genus (RatFunc AlgebraicNumbers) 0`
   (`genus_ratFunc_zero`, `genus_ratFunc_iff`)**:
   For every divisor `D : Place (RatFunc AlgebraicNumbers) →₀ ℤ` with `0 ≤ D.degree`, constructs the
   pole-clearing rational function `clearingRatFunc D` and a linear equivalence between the
   Riemann–Roch space `L(D)` and `Polynomial.degreeLT AlgebraicNumbers (D.degree.toNat + 1)`,
   proving `(finrank AlgebraicNumbers L(D) : ℤ) + 0 = D.degree + 1`.
4. **Gauss–Lüroth Function-Field Uniqueness for Plane Curves
   (`aeval_eq_zero_iff_dvd_of_transcendental`,
   `realization_algEquiv_ratFunc_of_nonconst_ratFunc_point`,
   `not_hasLargeHeight_of_exists_nonconst_ratFunc_point`)**:
   Proves via Gauss's lemma and `RatFunc.Luroth.algEquiv` that if an irreducible plane curve
   `G : MvPolynomial (Fin 2) AlgebraicNumbers` admits any non-constant point in
   `(RatFunc AlgebraicNumbers)²`, then **every** transcendental plane-curve realization `(Ω, x, y)`
   of `G` satisfies `Nonempty (Ω ≃ₐ[AlgebraicNumbers] RatFunc AlgebraicNumbers)`, hence has unique
   valuative genus `0` and refutes `HasLargeHeight G`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace TruthMines.PlaneGenusValuativeAndSchemeComparison

open scoped BigOperators Classical WithZero
open IntermediateField IsDedekindDomain Module MvPolynomial Polynomial

/-! ## 1. Verbatim `EffectiveMordell.Arithmetic.PlaneModel` declarations & invariance -/

namespace EffectiveMordellReleased.Arithmetic.PlaneModel

/-- Verbatim `AlgebraicNumbers` (`EffectiveMordell.lean` line 23). -/
abbrev AlgebraicNumbers : Type := AlgebraicClosure ℚ

section
variable (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω]

/-- Verbatim `PlaneModel.Place` (`EffectiveMordell.lean` line 28). -/
def Place : Type :=
  {v : Valuation Ω ℤᵐ⁰ //
    Function.Surjective v ∧
      ∀ a : AlgebraicNumbers, a ≠ 0 → v (algebraMap AlgebraicNumbers Ω a) = 1}

/-- Verbatim `PlaneModel.Genus` (`EffectiveMordell.lean` line 30). -/
def Genus (g : ℕ) : Prop :=
  ∃ N : ℤ, ∀ D : Place Ω →₀ ℤ, N ≤ D.degree →
    (finrank AlgebraicNumbers
      (Submodule.span AlgebraicNumbers {f : Ω | ∀ v : Place Ω, v.1 f ≤ WithZero.exp (D v)}) : ℤ) +
        g = D.degree + 1

end

/-- Verbatim `PlaneModel.HasLargeHeight` (`EffectiveMordell.lean` line 34). -/
def HasLargeHeight (G : MvPolynomial (Fin 2) AlgebraicNumbers) : Prop :=
  Irreducible G ∧
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra AlgebraicNumbers Ω) (x y : Ω) (g : ℕ),
      Transcendental AlgebraicNumbers x ∧ AlgebraicNumbers⟮x, y⟯ = ⊤ ∧
        MvPolynomial.aeval ![x, y] G = 0 ∧ 2 ≤ g ∧ Genus Ω g

end EffectiveMordellReleased.Arithmetic.PlaneModel

open EffectiveMordellReleased.Arithmetic.PlaneModel

/-- **Uniqueness of Valuative Riemann–Roch Genus**: whenever `Place Ω` is nonempty, `Genus Ω g₁`
and `Genus Ω g₂` force `g₁ = g₂`. -/
theorem genus_unique_of_nonempty_place {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]
    (hne : Nonempty (Place Ω)) {g₁ g₂ : ℕ} (h₁ : Genus Ω g₁) (h₂ : Genus Ω g₂) :
    g₁ = g₂ := by
  obtain ⟨v₀⟩ := hne
  obtain ⟨N₁, hN₁⟩ := h₁
  obtain ⟨N₂, hN₂⟩ := h₂
  let M : ℤ := max 0 (max N₁ N₂)
  let D : Place Ω →₀ ℤ := Finsupp.single v₀ M
  have hdeg : D.degree = M := by
    rw [Finsupp.degree_apply]
    by_cases hM : M = 0
    · simp [D, hM]
    · have hsupp : D.support = {v₀} := by
        ext v
        simp [D, hM, eq_comm]
      rw [hsupp, Finset.sum_singleton, Finsupp.single_eq_same]
  have hle₁ : N₁ ≤ D.degree := by
    rw [hdeg]
    exact le_trans (le_max_left N₁ N₂) (le_max_right 0 _)
  have hle₂ : N₂ ≤ D.degree := by
    rw [hdeg]
    exact le_trans (le_max_right N₁ N₂) (le_max_right 0 _)
  have eq₁ := hN₁ D hle₁
  have eq₂ := hN₂ D hle₂
  omega

/-- The Riemann–Roch locus `{f : Ω | ∀ v : Place Ω, v.1 f ≤ exp (D v)}` is already an
`AlgebraicNumbers`-submodule of `Ω`. -/
noncomputable def riemannRochSubmodule {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]
    (D : Place Ω →₀ ℤ) : Submodule AlgebraicNumbers Ω where
  carrier := {f : Ω | ∀ v : Place Ω, v.1 f ≤ WithZero.exp (D v)}
  zero_mem' := fun v => by simp
  add_mem' := fun {a b} ha hb v =>
    le_trans (v.1.map_add a b) (max_le (ha v) (hb v))
  smul_mem' := fun c a ha v => by
    rw [Algebra.smul_def, v.1.map_mul]
    by_cases hc : c = 0
    · simp [hc]
    · rw [v.2.2 c hc, one_mul]
      exact ha v

@[simp]
theorem span_riemannRoch_eq {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]
    (D : Place Ω →₀ ℤ) :
    Submodule.span AlgebraicNumbers {f : Ω | ∀ v : Place Ω, v.1 f ≤ WithZero.exp (D v)} =
      riemannRochSubmodule D :=
  Submodule.span_eq (riemannRochSubmodule D)

/-- Transport of `Place` across an `AlgebraicNumbers`-algebra equivalence `e : Ω ≃ₐ Ω'`. -/
noncomputable def placeEquivOfAlgEquiv {Ω Ω' : Type} [Field Ω] [Field Ω']
    [Algebra AlgebraicNumbers Ω] [Algebra AlgebraicNumbers Ω']
    (e : Ω ≃ₐ[AlgebraicNumbers] Ω') : Place Ω ≃ Place Ω' where
  toFun v :=
    ⟨v.1.comap e.symm.toRingHom,
      ⟨fun γ => by
        obtain ⟨x, hx⟩ := v.2.1 γ
        exact ⟨e x, by simpa using hx⟩,
       fun a ha => by
        change v.1 (e.symm (algebraMap AlgebraicNumbers Ω' a)) = 1
        rw [AlgEquiv.commutes]
        exact v.2.2 a ha⟩⟩
  invFun w :=
    ⟨w.1.comap e.toRingHom,
      ⟨fun γ => by
        obtain ⟨y, hy⟩ := w.2.1 γ
        exact ⟨e.symm y, by simpa using hy⟩,
       fun a ha => by
        change w.1 (e (algebraMap AlgebraicNumbers Ω a)) = 1
        rw [AlgEquiv.commutes]
        exact w.2.2 a ha⟩⟩
  left_inv v := by
    apply Subtype.ext
    ext x
    change v.1 (e.symm (e x)) = v.1 x
    simp
  right_inv w := by
    apply Subtype.ext
    ext y
    change w.1 (e (e.symm y)) = w.1 y
    simp

/-- Transport of `Genus` across an `AlgebraicNumbers`-algebra equivalence `e : Ω ≃ₐ Ω'`. -/
theorem genus_of_algEquiv {Ω Ω' : Type} [Field Ω] [Field Ω']
    [Algebra AlgebraicNumbers Ω] [Algebra AlgebraicNumbers Ω']
    (e : Ω ≃ₐ[AlgebraicNumbers] Ω') {g : ℕ} (h : Genus Ω g) : Genus Ω' g := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun D' hD' => ?_⟩
  let pe := placeEquivOfAlgEquiv e
  let D : Place Ω →₀ ℤ := D'.equivMapDomain pe.symm
  have hdeg : D.degree = D'.degree := by
    rw [Finsupp.degree_apply, Finsupp.degree_apply]
    have hsupp : D.support = D'.support.map pe.symm.toEmbedding := by
      ext v
      simp only [D, Finsupp.mem_support_iff, Finset.mem_map_equiv, Equiv.symm_symm,
        Finsupp.equivMapDomain_apply]
    rw [hsupp, Finset.sum_map]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp [D]
  have hlin : riemannRochSubmodule D ≃ₗ[AlgebraicNumbers] riemannRochSubmodule D' :=
    { toFun := fun f => ⟨e f.1, fun w => by
        have hv := f.2 (pe.symm w)
        have hDw : D (pe.symm w) = D' w := by simp [D]
        rw [hDw] at hv
        exact hv⟩
      invFun := fun f' => ⟨e.symm f'.1, fun v => by
        have hw := f'.2 (pe v)
        have hDv : D' (pe v) = D v := by simp [D]
        rw [hDv] at hw
        exact hw⟩
      map_add' := fun f₁ f₂ => by ext; exact map_add e f₁.1 f₂.1
      map_smul' := fun c f => by ext; exact map_smul e c f.1
      left_inv := fun f => by ext; simp
      right_inv := fun f' => by ext; simp }
  have hfin : finrank AlgebraicNumbers (riemannRochSubmodule D) =
      finrank AlgebraicNumbers (riemannRochSubmodule D') :=
    LinearEquiv.finrank_eq hlin
  have hRR := hN D (hdeg ▸ hD')
  rw [span_riemannRoch_eq] at hRR
  rw [span_riemannRoch_eq, ← hfin, ← hdeg]
  exact hRR

theorem genus_iff_of_algEquiv {Ω Ω' : Type} [Field Ω] [Field Ω']
    [Algebra AlgebraicNumbers Ω] [Algebra AlgebraicNumbers Ω']
    (e : Ω ≃ₐ[AlgebraicNumbers] Ω') (g : ℕ) : Genus Ω g ↔ Genus Ω' g :=
  ⟨genus_of_algEquiv e, genus_of_algEquiv e.symm⟩

/-! ## 2. Surjective `ℤᵐ⁰` valuation rigidity -/

private theorem exp_zpow_eq (a n : ℤ) :
    (WithZero.exp a) ^ n = WithZero.exp (n * a) := by
  have h := WithZero.exp_zsmul n a
  rw [zsmul_eq_mul] at h
  exact h.symm

/-- Any two surjective `ℤᵐ⁰`-valued valuations on a field `K` that are `Valuation.IsEquiv` are
identically equal. -/
theorem eq_of_isEquiv_of_surjective_zpow {K : Type} [Field K]
    {v w : Valuation K ℤᵐ⁰} (hv : Function.Surjective v) (hw : Function.Surjective w)
    (heq : v.IsEquiv w) : v = w := by
  obtain ⟨π, hπ⟩ := hw (WithZero.exp (-1 : ℤ))
  have hπ_ne : π ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero] at hπ
    exact @WithZero.exp_ne_zero ℤ (-1) hπ.symm
  have hw_lt : w π < 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega
  have hv_lt : v π < 1 := (Valuation.isEquiv_iff_val_lt_one.mp heq).mpr hw_lt
  have hv_ne : v π ≠ 0 := (Valuation.ne_zero_iff v).mpr hπ_ne
  let e : ℤ := -(WithZero.log (v π))
  have hvπ_exp : v π = WithZero.exp (-e) := by
    dsimp [e]
    rw [neg_neg, WithZero.exp_log hv_ne]
  have he_pos : 0 < e := by
    rw [hvπ_exp, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hv_lt
    omega
  have hpow : ∀ x : K, x ≠ 0 → ∃ k : ℤ, w x = WithZero.exp k ∧ v x = WithZero.exp (e * k) := by
    intro x hx
    have hwx_ne : w x ≠ 0 := (Valuation.ne_zero_iff w).mpr hx
    let k : ℤ := WithZero.log (w x)
    have hwx : w x = WithZero.exp k := (WithZero.exp_log hwx_ne).symm
    have hw_unit : w (x * π ^ k) = 1 := by
      rw [Valuation.map_mul, map_zpow₀, hwx, hπ, exp_zpow_eq, mul_neg_one, ← WithZero.exp_add,
        add_neg_cancel, WithZero.exp_zero]
    have hv_unit : v (x * π ^ k) = 1 :=
      (Valuation.isEquiv_iff_val_eq_one.mp heq).mpr hw_unit
    rw [Valuation.map_mul, map_zpow₀, hvπ_exp, exp_zpow_eq] at hv_unit
    have hvx : v x = WithZero.exp (e * k) := by
      have hmul : v x * WithZero.exp (k * -e) * WithZero.exp (e * k) =
          1 * WithZero.exp (e * k) := by
        rw [hv_unit]
      rw [mul_assoc, ← WithZero.exp_add, show k * -e + e * k = 0 by ring,
        WithZero.exp_zero, mul_one, one_mul] at hmul
      exact hmul
    exact ⟨k, hwx, hvx⟩
  obtain ⟨u, hu⟩ := hv (WithZero.exp (1 : ℤ))
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero] at hu
    exact @WithZero.exp_ne_zero ℤ 1 hu.symm
  obtain ⟨k₀, _, hvu⟩ := hpow u hu_ne
  rw [hu, WithZero.exp_inj] at hvu
  have he1 : e = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hvu.symm with ⟨h1, _⟩ | ⟨hneg1, _⟩
    · exact h1
    · omega
  ext x
  by_cases hx : x = 0
  · simp [hx]
  · obtain ⟨k, hwx, hvx⟩ := hpow x hx
    rw [he1, one_mul, ← hwx] at hvx
    exact hvx

/-! ## 3. Ostrowski classification of `Place (RatFunc AlgebraicNumbers)` -/

/-- The height-one prime ideal `(X - C α)` of `AlgebraicNumbers[X]`. -/
noncomputable def linearSpectrum (α : AlgebraicNumbers) :
    HeightOneSpectrum (Polynomial AlgebraicNumbers) where
  asIdeal := Ideal.span {Polynomial.X - Polynomial.C α}
  isPrime := Ideal.IsMaximal.isPrime
    (PrincipalIdealRing.isMaximal_of_irreducible (Polynomial.irreducible_X_sub_C α))
  ne_bot := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact Polynomial.X_sub_C_ne_zero α

theorem linearSpectrum_valuation_X_sub_C (α : AlgebraicNumbers) :
    (linearSpectrum α).valuation (RatFunc AlgebraicNumbers)
      (algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
        (Polynomial.X - Polynomial.C α)) = WithZero.exp (-1 : ℤ) := by
  rw [HeightOneSpectrum.valuation_of_algebraMap]
  exact HeightOneSpectrum.intValuation_singleton (linearSpectrum α)
    (Polynomial.X_sub_C_ne_zero α) rfl

theorem linearSpectrum_valuation_X_sub_C_ne (α β : AlgebraicNumbers) (hne : β ≠ α) :
    (linearSpectrum α).valuation (RatFunc AlgebraicNumbers)
      (algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
        (Polynomial.X - Polynomial.C β)) = 1 := by
  rw [HeightOneSpectrum.valuation_of_algebraMap]
  apply HeightOneSpectrum.intValuation_eq_one_iff.mpr
  rw [linearSpectrum, Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
  simp [sub_eq_zero, hne.symm]

/-- The finite place `v_α : Place (RatFunc AlgebraicNumbers)` attached to `α : AlgebraicNumbers`. -/
noncomputable def finitePlace (α : AlgebraicNumbers) :
    Place (RatFunc AlgebraicNumbers) :=
  ⟨(linearSpectrum α).valuation (RatFunc AlgebraicNumbers),
    ⟨fun γ => by
      by_cases hγ : γ = 0
      · exact ⟨0, by simp [hγ]⟩
      · let z : ℤ := WithZero.log γ
        refine ⟨(algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
          (Polynomial.X - Polynomial.C α)) ^ (-z), ?_⟩
        rw [map_zpow₀, linearSpectrum_valuation_X_sub_C, exp_zpow_eq, neg_mul_neg, mul_one,
          WithZero.exp_log hγ],
     fun a ha => by
      have hmap : algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers) a =
          algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) (Polynomial.C a) :=
        rfl
      rw [hmap, HeightOneSpectrum.valuation_of_algebraMap]
      apply HeightOneSpectrum.intValuation_eq_one_iff.mpr
      rw [linearSpectrum, Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot,
        Polynomial.IsRoot.def]
      simp [ha]⟩⟩

/-- The place at infinity `v_∞ : Place (RatFunc AlgebraicNumbers)`. -/
noncomputable def infinitePlace : Place (RatFunc AlgebraicNumbers) :=
  ⟨RatFunc.inftyValuation AlgebraicNumbers,
    ⟨fun γ => by
      by_cases hγ : γ = 0
      · exact ⟨0, by simp [hγ]⟩
      · let z : ℤ := WithZero.log γ
        refine ⟨RatFunc.X ^ z, ?_⟩
        rw [RatFunc.inftyValuation.X_zpow, WithZero.exp_log hγ],
     fun a ha => by
      have hC : algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers) a = RatFunc.C a := rfl
      rw [hC, RatFunc.inftyValuation.C AlgebraicNumbers ha]⟩⟩

theorem finitePlace_injective : Function.Injective finitePlace := by
  intro α β h
  by_contra hne
  have hv : (finitePlace α).1
      (algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
        (Polynomial.X - Polynomial.C β)) =
      (finitePlace β).1
        (algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
          (Polynomial.X - Polynomial.C β)) := by
    rw [h]
  rw [show (finitePlace α).1 = (linearSpectrum α).valuation _ from rfl,
      show (finitePlace β).1 = (linearSpectrum β).valuation _ from rfl,
      linearSpectrum_valuation_X_sub_C_ne α β (Ne.symm hne),
      linearSpectrum_valuation_X_sub_C β] at hv
  have h0 : (0 : ℤ) = -1 := by
    rw [← WithZero.exp_zero, WithZero.exp_inj] at hv
    exact hv
  omega

theorem finitePlace_ne_infinitePlace (α : AlgebraicNumbers) :
    finitePlace α ≠ infinitePlace := by
  intro h
  have hv : (finitePlace α).1 RatFunc.X = infinitePlace.1 RatFunc.X := by rw [h]
  have hle : (finitePlace α).1 RatFunc.X ≤ 1 := by
    change (linearSpectrum α).valuation (RatFunc AlgebraicNumbers)
      (algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) Polynomial.X) ≤ 1
    exact HeightOneSpectrum.valuation_le_one (linearSpectrum α) Polynomial.X
  rw [hv, show infinitePlace.1 = RatFunc.inftyValuation AlgebraicNumbers from rfl,
      RatFunc.inftyValuation.X, ← WithZero.exp_zero, WithZero.exp_le_exp] at hle
  omega

/-- Over algebraically closed `AlgebraicNumbers`, every height-one prime ideal of
`AlgebraicNumbers[X]` is `linearSpectrum α` for some `α : AlgebraicNumbers`. -/
theorem heightOneSpectrum_eq_linearSpectrum
    (u : HeightOneSpectrum (Polynomial AlgebraicNumbers)) :
    ∃ α : AlgebraicNumbers, u = linearSpectrum α := by
  obtain ⟨π, hπ_span⟩ := (IsPrincipalIdealRing.principal u.asIdeal).principal
  have hspan_eq : u.asIdeal = Ideal.span {π} := hπ_span
  have hπ_ne : π ≠ 0 := by
    intro h0
    apply u.ne_bot
    rw [hspan_eq, h0, Ideal.span_singleton_eq_bot.mpr rfl]
  have hπ_prime : Prime π := by
    rw [← Ideal.span_singleton_prime hπ_ne, ← hspan_eq]
    exact u.isPrime
  have hdeg1 : π.degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible AlgebraicNumbers hπ_prime.irreducible
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root π (by rw [hdeg1]; exact one_ne_zero)
  have hdvd : Polynomial.X - Polynomial.C α ∣ π := Polynomial.dvd_iff_isRoot.mpr hα
  obtain ⟨c_poly, hc_eq⟩ := hdvd
  have hc_deg : c_poly.degree = 0 := by
    have hmul_deg : ((Polynomial.X - Polynomial.C α) * c_poly).degree =
        (Polynomial.X - Polynomial.C α).degree + c_poly.degree := Polynomial.degree_mul
    rw [← hc_eq, hdeg1, Polynomial.degree_X_sub_C] at hmul_deg
    have hc_ne : c_poly ≠ 0 := fun h0 => by simp [h0] at hc_eq; exact hπ_ne hc_eq
    cases hcd : c_poly.degree with
    | bot => exact absurd (Polynomial.degree_eq_bot.mp hcd) hc_ne
    | coe n =>
        rw [hcd] at hmul_deg
        have hmul_nat : 1 = 1 + n := Option.some.inj hmul_deg
        have hn : n = 0 := by omega
        simp [hn]
  have hc_unit : IsUnit c_poly :=
    Polynomial.isUnit_iff_degree_eq_zero.mpr hc_deg
  refine ⟨α, ?_⟩
  ext1
  change u.asIdeal = Ideal.span {Polynomial.X - Polynomial.C α}
  rw [hspan_eq, hc_eq]
  exact Ideal.span_singleton_mul_right_unit hc_unit (Polynomial.X - Polynomial.C α)

/-- **Complete Ostrowski Classification of `Place (RatFunc AlgebraicNumbers)`**:
every surjective `AlgebraicNumbers`-trivial `ℤᵐ⁰` valuation on `RatFunc AlgebraicNumbers` is
either `infinitePlace` or `finitePlace α` for some `α : AlgebraicNumbers`. -/
theorem place_ratFunc_eq_infinite_or_finite (v : Place (RatFunc AlgebraicNumbers)) :
    v = infinitePlace ∨ ∃ α : AlgebraicNumbers, v = finitePlace α := by
  have htriv : v.1.IsTrivialOn AlgebraicNumbers := ⟨fun a ha => v.2.2 a ha⟩
  have hnt : v.1.IsNontrivial := by
    obtain ⟨x, hx⟩ := v.2.1 (WithZero.exp (1 : ℤ))
    refine ⟨x, ?_, ?_⟩
    · intro h0
      rw [h0] at hx
      exact @WithZero.exp_ne_zero ℤ 1 hx.symm
    · rw [hx, ← WithZero.exp_zero, ne_eq, WithZero.exp_inj]
      omega
  let _ : v.1.IsTrivialOn AlgebraicNumbers := htriv
  let _ : v.1.IsNontrivial := hnt
  have host := (RatFunc.valuation_isEquiv_infty_or_adic (K := AlgebraicNumbers) (v := v.1)).or
  rcases host with hinf | ⟨u, hu, _⟩
  · left
    apply Subtype.ext
    exact eq_of_isEquiv_of_surjective_zpow v.2.1 infinitePlace.2.1 hinf
  · right
    obtain ⟨α, rfl⟩ := heightOneSpectrum_eq_linearSpectrum u
    refine ⟨α, Subtype.ext ?_⟩
    exact eq_of_isEquiv_of_surjective_zpow v.2.1 (finitePlace α).2.1 hu

/-- Explicit bijection `AlgebraicNumbers ⊕ Unit ≃ Place (RatFunc AlgebraicNumbers)`. -/
noncomputable def ratFuncPlaceEquiv :
    AlgebraicNumbers ⊕ Unit ≃ Place (RatFunc AlgebraicNumbers) :=
  Equiv.ofBijective
    (fun s => Sum.elim finitePlace (fun _ => infinitePlace) s)
    ⟨by
      rintro (α | ⟨⟩) (β | ⟨⟩) h
      · exact congrArg Sum.inl (finitePlace_injective h)
      · exact absurd h (finitePlace_ne_infinitePlace α)
      · exact absurd h.symm (finitePlace_ne_infinitePlace β)
      · rfl,
     fun v => by
      rcases place_ratFunc_eq_infinite_or_finite v with rfl | ⟨α, rfl⟩
      · exact ⟨Sum.inr (), rfl⟩
      · exact ⟨Sum.inl α, rfl⟩⟩

/-! ## 4. Unconditional proof of valuative Riemann–Roch `Genus (RatFunc AlgebraicNumbers) 0` -/

/-- Extracts the center `α : AlgebraicNumbers` of a finite place `v ≠ infinitePlace`. -/
noncomputable def centerOfFinitePlace (v : Place (RatFunc AlgebraicNumbers))
    (hv : v ≠ infinitePlace) : AlgebraicNumbers :=
  Classical.choose ((place_ratFunc_eq_infinite_or_finite v).resolve_left hv)

theorem finitePlace_centerOfFinitePlace (v : Place (RatFunc AlgebraicNumbers))
    (hv : v ≠ infinitePlace) :
    finitePlace (centerOfFinitePlace v hv) = v :=
  (Classical.choose_spec ((place_ratFunc_eq_infinite_or_finite v).resolve_left hv)).symm

/-- Linear factor `(X - C α)` attached to a place `v` (or `1` at `infinitePlace`). -/
noncomputable def placeFactor (v : Place (RatFunc AlgebraicNumbers)) :
    RatFunc AlgebraicNumbers :=
  if hv : v = infinitePlace then 1
  else algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
    (Polynomial.X - Polynomial.C (centerOfFinitePlace v hv))

theorem placeFactor_of_ne_infinitePlace {v : Place (RatFunc AlgebraicNumbers)}
    (hv : v ≠ infinitePlace) :
    placeFactor v = algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
      (Polynomial.X - Polynomial.C (centerOfFinitePlace v hv)) := by
  unfold placeFactor
  simp [hv]

theorem placeFactor_ne_zero (v : Place (RatFunc AlgebraicNumbers)) :
    placeFactor v ≠ 0 := by
  by_cases hv : v = infinitePlace
  · unfold placeFactor
    simp [hv]
  · rw [placeFactor_of_ne_infinitePlace hv, ne_eq, FaithfulSMul.algebraMap_eq_zero_iff]
    exact Polynomial.X_sub_C_ne_zero _

/-- Pole-clearing rational function `∏_{v ≠ v_∞} (X - α_v)^{D(v)}` for a divisor `D`. -/
noncomputable def clearingRatFunc (D : Place (RatFunc AlgebraicNumbers) →₀ ℤ) :
    RatFunc AlgebraicNumbers :=
  ∏ v ∈ D.support.erase infinitePlace, placeFactor v ^ (D v)

theorem clearingRatFunc_ne_zero (D : Place (RatFunc AlgebraicNumbers) →₀ ℤ) :
    clearingRatFunc D ≠ 0 := by
  unfold clearingRatFunc
  rw [Finset.prod_ne_zero_iff]
  intro v _
  exact zpow_ne_zero (D v) (placeFactor_ne_zero v)

theorem finitePlace_clearingRatFunc (D : Place (RatFunc AlgebraicNumbers) →₀ ℤ)
    (α : AlgebraicNumbers) :
    (finitePlace α).1 (clearingRatFunc D) = WithZero.exp (-D (finitePlace α)) := by
  unfold clearingRatFunc
  rw [map_prod]
  by_cases hmem : finitePlace α ∈ D.support.erase infinitePlace
  · rw [← Finset.mul_prod_erase _ _ hmem]
    have hrest : ∏ v ∈ (D.support.erase infinitePlace).erase (finitePlace α),
        (finitePlace α).1 (placeFactor v ^ D v) = 1 := by
      apply Finset.prod_eq_one
      intro v hv
      have hv_ne_α : v ≠ finitePlace α := (Finset.mem_erase.mp hv).1
      have hv_ne_inf : v ≠ infinitePlace :=
        (Finset.mem_erase.mp (Finset.mem_of_mem_erase hv)).1
      rw [map_zpow₀, placeFactor_of_ne_infinitePlace hv_ne_inf]
      have hβ_ne : centerOfFinitePlace v hv_ne_inf ≠ α := by
        intro heq
        apply hv_ne_α
        rw [← finitePlace_centerOfFinitePlace v hv_ne_inf, heq]
      change ((linearSpectrum α).valuation _ _) ^ D v = 1
      rw [linearSpectrum_valuation_X_sub_C_ne α _ hβ_ne, one_zpow]
    rw [hrest, mul_one, map_zpow₀, placeFactor_of_ne_infinitePlace (finitePlace_ne_infinitePlace α)]
    have hcenter : centerOfFinitePlace (finitePlace α) (finitePlace_ne_infinitePlace α) = α :=
      finitePlace_injective
        (finitePlace_centerOfFinitePlace (finitePlace α) (finitePlace_ne_infinitePlace α))
    rw [hcenter]
    change ((linearSpectrum α).valuation _ _) ^ D (finitePlace α) = _
    rw [linearSpectrum_valuation_X_sub_C α, exp_zpow_eq, mul_neg_one]
  · have hD0 : D (finitePlace α) = 0 := by
      by_contra hne0
      apply hmem
      exact Finset.mem_erase.mpr
        ⟨finitePlace_ne_infinitePlace α, Finsupp.mem_support_iff.mpr hne0⟩
    rw [hD0, neg_zero, WithZero.exp_zero]
    apply Finset.prod_eq_one
    intro v hv
    have hv_ne_inf : v ≠ infinitePlace := (Finset.mem_erase.mp hv).1
    have hv_ne_α : v ≠ finitePlace α := fun heq => hmem (heq ▸ hv)
    rw [map_zpow₀, placeFactor_of_ne_infinitePlace hv_ne_inf]
    have hβ_ne : centerOfFinitePlace v hv_ne_inf ≠ α := by
      intro heq
      apply hv_ne_α
      rw [← finitePlace_centerOfFinitePlace v hv_ne_inf, heq]
    change ((linearSpectrum α).valuation _ _) ^ D v = 1
    rw [linearSpectrum_valuation_X_sub_C_ne α _ hβ_ne, one_zpow]

theorem infinitePlace_clearingRatFunc (D : Place (RatFunc AlgebraicNumbers) →₀ ℤ) :
    infinitePlace.1 (clearingRatFunc D) = WithZero.exp (D.degree - D infinitePlace) := by
  unfold clearingRatFunc
  rw [map_prod]
  have hterm : ∀ v ∈ D.support.erase infinitePlace,
      infinitePlace.1 (placeFactor v ^ D v) = WithZero.exp (D v) := by
    intro v hv
    have hv_ne_inf : v ≠ infinitePlace := (Finset.mem_erase.mp hv).1
    rw [map_zpow₀, placeFactor_of_ne_infinitePlace hv_ne_inf]
    have hlin : infinitePlace.1
        (algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
          (Polynomial.X - Polynomial.C (centerOfFinitePlace v hv_ne_inf))) =
        WithZero.exp (1 : ℤ) := by
      change RatFunc.inftyValuationDef AlgebraicNumbers _ = _
      rw [RatFunc.inftyValuation.polynomial _ (Polynomial.X_sub_C_ne_zero _),
        Polynomial.natDegree_X_sub_C]
      rfl
    rw [hlin, exp_zpow_eq, mul_one]
  rw [Finset.prod_congr rfl hterm]
  have hexp_prod : ∀ S : Finset (Place (RatFunc AlgebraicNumbers)),
      (∏ v ∈ S, WithZero.exp (D v)) = WithZero.exp (∑ v ∈ S, D v) := by
    intro S
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, ih, WithZero.exp_add]
  rw [hexp_prod]
  congr 1
  rw [Finsupp.degree_apply]
  by_cases hmem : infinitePlace ∈ D.support
  · rw [Finset.sum_erase_eq_sub hmem]
  · have hD0 : D infinitePlace = 0 := Finsupp.notMem_support_iff.mp hmem
    rw [Finset.erase_eq_of_notMem hmem, hD0, sub_zero]

/-- A rational function over `AlgebraicNumbers` is integral at every finite place `finitePlace α`
if and only if it is a polynomial. -/
theorem mem_polynomial_range_iff_forall_finitePlace_le_one (g : RatFunc AlgebraicNumbers) :
    (∀ α : AlgebraicNumbers, (finitePlace α).1 g ≤ 1) ↔
      ∃ P : Polynomial AlgebraicNumbers,
        algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) P = g := by
  constructor
  · intro hall
    have hden_deg : g.denom.degree = 0 := by
      by_contra hne0
      obtain ⟨α, hα⟩ := IsAlgClosed.exists_root g.denom hne0
      have hdvd_den : Polynomial.X - Polynomial.C α ∣ g.denom :=
        Polynomial.dvd_iff_isRoot.mpr hα
      have hnot_dvd_num : ¬ (Polynomial.X - Polynomial.C α ∣ g.num) := by
        intro hdvd_num
        have hunit : IsUnit (Polynomial.X - Polynomial.C α) :=
          g.isCoprime_num_denom.isUnit_of_dvd' hdvd_num hdvd_den
        exact Polynomial.not_isUnit_X_sub_C α hunit
      have hnum_eq_one : (linearSpectrum α).valuation (RatFunc AlgebraicNumbers)
          (algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) g.num) = 1 := by
        rw [HeightOneSpectrum.valuation_of_algebraMap]
        apply HeightOneSpectrum.intValuation_eq_one_iff.mpr
        rwa [linearSpectrum, Ideal.mem_span_singleton]
      have hden_lt_one : (linearSpectrum α).valuation (RatFunc AlgebraicNumbers)
          (algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) g.denom) < 1 := by
        rw [HeightOneSpectrum.valuation_of_algebraMap]
        apply (HeightOneSpectrum.intValuation_lt_one_iff_dvd (linearSpectrum α) g.denom).mpr
        rw [linearSpectrum, Ideal.dvd_span_singleton, Ideal.mem_span_singleton]
        exact hdvd_den
      have hden_ne0 : (linearSpectrum α).valuation (RatFunc AlgebraicNumbers)
          (algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) g.denom) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr
          ((FaithfulSMul.algebraMap_eq_zero_iff _ _).not.mpr g.denom_ne_zero)
      have hval_g : (finitePlace α).1 g =
          ((linearSpectrum α).valuation (RatFunc AlgebraicNumbers)
            (algebraMap _ _ g.denom))⁻¹ := by
        conv_lhs => rw [← g.num_div_denom]
        change (linearSpectrum α).valuation _ (_ / _) = _
        rw [Valuation.map_div, hnum_eq_one, one_div]
      have hle1 := hall α
      rw [hval_g] at hle1
      have hgt1 : (1 : ℤᵐ⁰) < ((linearSpectrum α).valuation (RatFunc AlgebraicNumbers)
          (algebraMap _ _ g.denom))⁻¹ :=
        one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr hden_ne0, hden_lt_one⟩
      exact not_lt_of_ge hle1 hgt1
    have hden_eq_one : g.denom = 1 :=
      Polynomial.eq_one_of_monic_natDegree_zero g.monic_denom
        (Polynomial.natDegree_eq_of_degree_eq_some hden_deg)
    refine ⟨g.num, ?_⟩
    conv_rhs => rw [← g.num_div_denom, hden_eq_one, map_one, div_one]
  · rintro ⟨P, rfl⟩ α
    exact HeightOneSpectrum.valuation_le_one (linearSpectrum α) P

theorem infinitePlace_polynomial_le_exp_iff (P : Polynomial AlgebraicNumbers) (d : ℕ) :
    infinitePlace.1 (algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) P) ≤
      WithZero.exp (d : ℤ) ↔ P ∈ Polynomial.degreeLT AlgebraicNumbers (d + 1) := by
  by_cases hP : P = 0
  · subst hP
    simp
  · change RatFunc.inftyValuationDef AlgebraicNumbers _ ≤ _ ↔ _
    rw [RatFunc.inftyValuation.polynomial AlgebraicNumbers hP, WithZero.exp_le_exp,
      Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hP]
    norm_cast
    omega

/-- **Unconditional Pure-Kernel Proof of Valuative Riemann–Roch on `RatFunc AlgebraicNumbers`**:
`Genus (RatFunc AlgebraicNumbers) 0` holds unconditionally (`N = 0`). -/
theorem genus_ratFunc_zero : Genus (RatFunc AlgebraicNumbers) 0 := by
  refine ⟨0, fun D hD => ?_⟩
  rw [span_riemannRoch_eq]
  let d : ℕ := D.degree.toNat
  have hd_eq : (d : ℤ) = D.degree := Int.toNat_of_nonneg hD
  let Q : RatFunc AlgebraicNumbers := clearingRatFunc D
  have hQ_ne : Q ≠ 0 := clearingRatFunc_ne_zero D
  have hmem_iff : ∀ f : RatFunc AlgebraicNumbers,
      f ∈ riemannRochSubmodule D ↔
        ∃ P ∈ Polynomial.degreeLT AlgebraicNumbers (d + 1),
          f = Q⁻¹ * algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) P := by
    intro f
    constructor
    · intro hf
      have hfin : ∀ α : AlgebraicNumbers, (finitePlace α).1 (f * Q) ≤ 1 := by
        intro α
        rw [Valuation.map_mul, finitePlace_clearingRatFunc D α]
        have hle := hf (finitePlace α)
        calc (finitePlace α).1 f * WithZero.exp (-D (finitePlace α))
            ≤ WithZero.exp (D (finitePlace α)) * WithZero.exp (-D (finitePlace α)) :=
              mul_le_mul_of_nonneg_right hle zero_le
          _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
      obtain ⟨P, hP_eq⟩ := (mem_polynomial_range_iff_forall_finitePlace_le_one (f * Q)).mp hfin
      have hinf : infinitePlace.1 (f * Q) ≤ WithZero.exp (d : ℤ) := by
        rw [Valuation.map_mul, infinitePlace_clearingRatFunc D, hd_eq]
        have hle := hf infinitePlace
        calc infinitePlace.1 f * WithZero.exp (D.degree - D infinitePlace)
            ≤ WithZero.exp (D infinitePlace) * WithZero.exp (D.degree - D infinitePlace) :=
              mul_le_mul_of_nonneg_right hle zero_le
          _ = WithZero.exp D.degree := by rw [← WithZero.exp_add, add_sub_cancel]
      rw [← hP_eq] at hinf
      have hP_deg : P ∈ Polynomial.degreeLT AlgebraicNumbers (d + 1) :=
        (infinitePlace_polynomial_le_exp_iff P d).mp hinf
      refine ⟨P, hP_deg, ?_⟩
      rw [hP_eq]
      field_simp [hQ_ne]
    · rintro ⟨P, hP_deg, rfl⟩ v
      rcases place_ratFunc_eq_infinite_or_finite v with rfl | ⟨α, rfl⟩
      · rw [Valuation.map_mul, map_inv₀, infinitePlace_clearingRatFunc D]
        have hP_le : infinitePlace.1 (algebraMap _ _ P) ≤ WithZero.exp (d : ℤ) :=
          (infinitePlace_polynomial_le_exp_iff P d).mpr hP_deg
        rw [hd_eq] at hP_le
        rw [← WithZero.exp_neg, neg_sub]
        calc WithZero.exp (D infinitePlace - D.degree) * infinitePlace.1 (algebraMap _ _ P)
            ≤ WithZero.exp (D infinitePlace - D.degree) * WithZero.exp D.degree :=
              mul_le_mul_of_nonneg_left hP_le zero_le
          _ = WithZero.exp (D infinitePlace) := by rw [← WithZero.exp_add, sub_add_cancel]
      · rw [Valuation.map_mul, map_inv₀, finitePlace_clearingRatFunc D α, ← WithZero.exp_neg,
          neg_neg]
        have hP_le : (finitePlace α).1 (algebraMap _ _ P) ≤ 1 :=
          HeightOneSpectrum.valuation_le_one (linearSpectrum α) P
        calc WithZero.exp (D (finitePlace α)) * (finitePlace α).1 (algebraMap _ _ P)
            ≤ WithZero.exp (D (finitePlace α)) * 1 :=
              mul_le_mul_of_nonneg_left hP_le zero_le
          _ = WithZero.exp (D (finitePlace α)) := mul_one _
  let equivPoly : Polynomial.degreeLT AlgebraicNumbers (d + 1) ≃ₗ[AlgebraicNumbers]
      riemannRochSubmodule D :=
    LinearEquiv.ofBijective
      { toFun := fun P =>
          ⟨Q⁻¹ * algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) P.1,
            (hmem_iff _).mpr ⟨P.1, P.2, rfl⟩⟩
        map_add' := fun P₁ P₂ => by ext; simp [mul_add]
        map_smul' := fun c P => by
          ext
          simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, Algebra.smul_def]
          have hcomm : algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers) c =
              algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
                (algebraMap AlgebraicNumbers (Polynomial AlgebraicNumbers) c) := rfl
          rw [map_mul, ← hcomm]
          ring }
      ⟨fun P₁ P₂ h => by
        have hval : Q⁻¹ * algebraMap _ _ P₁.1 = Q⁻¹ * algebraMap _ _ P₂.1 :=
          congrArg Subtype.val h
        have halg : algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) P₁.1 =
            algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) P₂.1 :=
          mul_left_cancel₀ (inv_ne_zero hQ_ne) hval
        exact Subtype.ext (FaithfulSMul.algebraMap_injective _ _ halg),
       fun f => by
        obtain ⟨P, hP, hfP⟩ := (hmem_iff f.1).mp f.2
        exact ⟨⟨P, hP⟩, Subtype.ext hfP.symm⟩⟩
  have hfin : finrank AlgebraicNumbers (riemannRochSubmodule D) = d + 1 := by
    rw [← LinearEquiv.finrank_eq equivPoly,
      Module.finrank_eq_card_basis (Polynomial.degreeLT.basis AlgebraicNumbers (d + 1)),
      Fintype.card_fin]
  rw [hfin]
  push_cast
  omega

/-- Exact characterization `Genus (RatFunc AlgebraicNumbers) g ↔ g = 0`. -/
theorem genus_ratFunc_iff (g : ℕ) : Genus (RatFunc AlgebraicNumbers) g ↔ g = 0 :=
  ⟨fun hg => genus_unique_of_nonempty_place ⟨infinitePlace⟩ hg genus_ratFunc_zero,
   fun h0 => h0 ▸ genus_ratFunc_zero⟩

/-! ## 5. Gauss–Lüroth function-field uniqueness for plane curves -/

/-- Coordinate-swap `k`-algebra automorphism of `MvPolynomial (Fin 2) k`. -/
noncomputable def swapBivar (k : Type) [CommSemiring k] :
    MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2) k :=
  MvPolynomial.renameEquiv k (Equiv.swap (0 : Fin 2) 1)

theorem swapBivar_eval {k Ω : Type} [CommSemiring k] [CommSemiring Ω] [Algebra k Ω]
    (x y : Ω) (P : MvPolynomial (Fin 2) k) :
    MvPolynomial.aeval ![y, x] (swapBivar k P) = MvPolynomial.aeval ![x, y] P := by
  unfold swapBivar
  rw [MvPolynomial.renameEquiv_apply, MvPolynomial.aeval_rename]
  congr 1
  ext i
  fin_cases i <;> simp

/-- Built-in `k`-algebra isomorphism `MvPolynomial (Fin 2) k ≃ₐ[k] (k[X])[X]` sending
`X 0 ↦ C X` and `X 1 ↦ X` (built from `swapBivar`, `MvPolynomial.finSuccEquiv`, and
`MvPolynomial.isEmptyAlgEquiv`). -/
noncomputable def bivarToPolyPoly (k : Type) [CommSemiring k] :
    MvPolynomial (Fin 2) k ≃ₐ[k] Polynomial (Polynomial k) :=
  (swapBivar k).trans <|
    (MvPolynomial.finSuccEquiv k 1).trans <|
      Polynomial.mapAlgEquiv <|
        (MvPolynomial.finSuccEquiv k 0).trans <|
          Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv k (Fin 0))

theorem bivarToPolyPoly_X_zero (k : Type) [CommSemiring k] :
    bivarToPolyPoly k (MvPolynomial.X 0) = Polynomial.C (Polynomial.X : k[X]) := by
  have hswap : swapBivar k (MvPolynomial.X 0) = MvPolynomial.X (Fin.succ 0) := by
    simp [swapBivar]
  simp only [bivarToPolyPoly, AlgEquiv.trans_apply, hswap, MvPolynomial.finSuccEquiv_X_succ]
  change Polynomial.map _ (Polynomial.C (MvPolynomial.X 0)) = Polynomial.C Polynomial.X
  rw [Polynomial.map_C]
  congr 1
  change Polynomial.map _ ((MvPolynomial.finSuccEquiv k 0) (MvPolynomial.X 0)) = Polynomial.X
  rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X]

theorem bivarToPolyPoly_X_one (k : Type) [CommSemiring k] :
    bivarToPolyPoly k (MvPolynomial.X 1) = (Polynomial.X : k[X][X]) := by
  have hswap : swapBivar k (MvPolynomial.X 1) = MvPolynomial.X 0 := by
    simp [swapBivar]
  simp only [bivarToPolyPoly, AlgEquiv.trans_apply, hswap, MvPolynomial.finSuccEquiv_X_zero]
  change Polynomial.map _ Polynomial.X = Polynomial.X
  simp

theorem bivarToPolyPoly_eval {k Ω : Type} [CommSemiring k] [CommSemiring Ω] [Algebra k Ω]
    (x y : Ω) (P : MvPolynomial (Fin 2) k) :
    Polynomial.eval₂ (Polynomial.aeval x).toRingHom y (bivarToPolyPoly k P) =
      MvPolynomial.aeval ![x, y] P := by
  let ψ : Polynomial (Polynomial k) →ₐ[k] Ω :=
    { toFun := Polynomial.eval₂ (Polynomial.aeval x).toRingHom y
      map_one' := Polynomial.eval₂_one _ _
      map_mul' := fun p q => Polynomial.eval₂_mul _ _
      map_zero' := Polynomial.eval₂_zero _ _
      map_add' := fun p q => Polynomial.eval₂_add _ _
      commutes' := fun c => by
        change Polynomial.eval₂ _ _ (Polynomial.C (Polynomial.C c)) = _
        rw [Polynomial.eval₂_C]
        exact AlgHom.commutes _ c }
  have hcomp : ψ.comp (bivarToPolyPoly k).toAlgHom = MvPolynomial.aeval ![x, y] := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change ψ (bivarToPolyPoly k (MvPolynomial.X 0)) = MvPolynomial.aeval ![x, y] (MvPolynomial.X 0)
      rw [bivarToPolyPoly_X_zero]
      change Polynomial.eval₂ (Polynomial.aeval x).toRingHom y (Polynomial.C Polynomial.X) = _
      simp [Polynomial.eval₂_C]
    · change ψ (bivarToPolyPoly k (MvPolynomial.X 1)) = MvPolynomial.aeval ![x, y] (MvPolynomial.X 1)
      rw [bivarToPolyPoly_X_one]
      change Polynomial.eval₂ (Polynomial.aeval x).toRingHom y Polynomial.X = _
      simp [Polynomial.eval₂_X]
  exact AlgHom.congr_fun hcomp P

/-- Gauss's lemma kernel characterization: if `G : MvPolynomial (Fin 2) k` is irreducible and
`aeval ![x, y] G = 0` in a field `Ω / k` with `Transcendental k x`, then for every
`H : MvPolynomial (Fin 2) k`, `aeval ![x, y] H = 0 ↔ G ∣ H`. -/
theorem aeval_eq_zero_iff_dvd_of_transcendental_left {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {G : MvPolynomial (Fin 2) k} (hIrr : Irreducible G) {x y : Ω}
    (hx : Transcendental k x) (hG : MvPolynomial.aeval ![x, y] G = 0)
    (H : MvPolynomial (Fin 2) k) :
    MvPolynomial.aeval ![x, y] H = 0 ↔ G ∣ H := by
  refine ⟨fun hH => ?_, fun ⟨Q, hQ⟩ => by rw [hQ, map_mul, hG, zero_mul]⟩
  let G₁ : Polynomial k[X] := bivarToPolyPoly k G
  let H₁ : Polynomial k[X] := bivarToPolyPoly k H
  have hIrr₁ : Irreducible G₁ := Irreducible.map (bivarToPolyPoly k).toRingEquiv hIrr
  have hG₁_eval : Polynomial.eval₂ (Polynomial.aeval x).toRingHom y G₁ = 0 := by
    rw [bivarToPolyPoly_eval]; exact hG
  have hH₁_eval : Polynomial.eval₂ (Polynomial.aeval x).toRingHom y H₁ = 0 := by
    rw [bivarToPolyPoly_eval]; exact hH
  have hdeg_pos : 0 < G₁.natDegree := by
    by_contra hle0
    have h0 : G₁.natDegree = 0 := Nat.eq_zero_of_not_pos hle0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval₂_C] at hG₁_eval
    have hc0 : G₁.coeff 0 = 0 := by
      by_contra hne
      exact hx ⟨G₁.coeff 0, hne, hG₁_eval⟩
    have hG₁0 : G₁ = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc0, map_zero]
    exact hIrr₁.ne_zero hG₁0
  have hPrim : G₁.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    obtain ⟨Q₁, hQ₁⟩ := hr
    rcases hIrr₁.isUnit_or_isUnit hQ₁ with huC | huQ
    · exact Polynomial.isUnit_C.mp huC
    · have hQd : Q₁.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit huQ
      have hGd : G₁.natDegree = 0 := by
        rw [hQ₁, Polynomial.natDegree_C_mul]
        · exact hQd
        · intro hr0
          simp [hr0] at hQ₁
          exact hIrr₁.ne_zero hQ₁
      omega
  have hIrr_rat : Irreducible (G₁.map (algebraMap k[X] (RatFunc k))) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K := RatFunc k) hPrim).mp
      hIrr₁
  have haeval_inj : Function.Injective (Polynomial.aeval x : k[X] →ₐ[k] Ω) := by
    intro p₁ p₂ hp
    by_contra hne
    have hsub : Polynomial.aeval x (p₁ - p₂) = 0 := by rw [map_sub, hp, sub_self]
    exact hx ⟨p₁ - p₂, sub_ne_zero.mpr hne, hsub⟩
  let ι_x : RatFunc k →ₐ[k] Ω := IsFractionRing.liftAlgHom haeval_inj
  have hι_comp : ι_x.toRingHom.comp (algebraMap k[X] (RatFunc k)) = (Polynomial.aeval x).toRingHom :=
    RingHom.ext fun p => IsLocalization.lift_eq (M := nonZeroDivisors k[X]) (S := RatFunc k) _ p
  have hG_rat_eval : Polynomial.eval₂ ι_x.toRingHom y (G₁.map (algebraMap k[X] (RatFunc k))) = 0 := by
    rw [Polynomial.eval₂_map, hι_comp]
    exact hG₁_eval
  have hH_rat_eval : Polynomial.eval₂ ι_x.toRingHom y (H₁.map (algebraMap k[X] (RatFunc k))) = 0 := by
    rw [Polynomial.eval₂_map, hι_comp]
    exact hH₁_eval
  have hdvd_rat : G₁.map (algebraMap k[X] (RatFunc k)) ∣ H₁.map (algebraMap k[X] (RatFunc k)) := by
    by_contra hndvd
    have hcop : IsCoprime (G₁.map (algebraMap k[X] (RatFunc k)))
        (H₁.map (algebraMap k[X] (RatFunc k))) :=
      hIrr_rat.coprime_iff_not_dvd.mpr hndvd
    obtain ⟨A, B, hAB⟩ := hcop
    have h1 := congrArg (Polynomial.eval₂ ι_x.toRingHom y) hAB
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_one,
      hG_rat_eval, hH_rat_eval, mul_zero, add_zero] at h1
    exact zero_ne_one h1
  have hdvd₁ : G₁ ∣ H₁ :=
    (Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map (K := RatFunc k) hPrim).mpr
      hdvd_rat
  obtain ⟨Q₁, hQ₁⟩ := hdvd₁
  refine ⟨(bivarToPolyPoly k).symm Q₁, ?_⟩
  apply (bivarToPolyPoly k).injective
  rw [map_mul, AlgEquiv.apply_symm_apply]
  exact hQ₁

/-- Symmetric Gauss's lemma kernel characterization under `Transcendental k x ∨ Transcendental k y`. -/
theorem aeval_eq_zero_iff_dvd_of_transcendental {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {G : MvPolynomial (Fin 2) k} (hIrr : Irreducible G) {x y : Ω}
    (htr : Transcendental k x ∨ Transcendental k y) (hG : MvPolynomial.aeval ![x, y] G = 0)
    (H : MvPolynomial (Fin 2) k) :
    MvPolynomial.aeval ![x, y] H = 0 ↔ G ∣ H := by
  rcases htr with hx | hy
  · exact aeval_eq_zero_iff_dvd_of_transcendental_left hIrr hx hG H
  · have hIrr' : Irreducible (swapBivar k G) :=
      Irreducible.map (swapBivar k).toRingEquiv hIrr
    have hG' : MvPolynomial.aeval ![y, x] (swapBivar k G) = 0 := by
      rw [swapBivar_eval]; exact hG
    rw [← swapBivar_eval x y H,
      aeval_eq_zero_iff_dvd_of_transcendental_left hIrr' hy hG' (swapBivar k H)]
    exact ⟨fun ⟨Q, hQ⟩ => ⟨(swapBivar k).symm Q,
        (swapBivar k).injective (by rw [map_mul, AlgEquiv.apply_symm_apply]; exact hQ)⟩,
      fun ⟨Q, hQ⟩ => ⟨swapBivar k Q, by rw [hQ, map_mul]⟩⟩

/-- Canonical `k`-algebra isomorphism of `FractionRing (MvPolynomial (Fin 2) k ⧸ Ideal.span {G})`
onto the subfield `k⟮x, y⟯ ≤ Ω` for any non-algebraic solution `(x, y)` of irreducible `G = 0`. -/
noncomputable def fractionQuotToSubfield {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {G : MvPolynomial (Fin 2) k} (hIrr : Irreducible G) {x y : Ω}
    (htr : Transcendental k x ∨ Transcendental k y) (hG : MvPolynomial.aeval ![x, y] G = 0) :
    haveI : (Ideal.span {G}).IsPrime :=
      (Ideal.span_singleton_prime hIrr.ne_zero).mpr hIrr.prime
    FractionRing (MvPolynomial (Fin 2) k ⧸ Ideal.span {G}) ≃ₐ[k] k⟮x, y⟯ := by
  haveI hprime : (Ideal.span {G}).IsPrime :=
    (Ideal.span_singleton_prime hIrr.ne_zero).mpr hIrr.prime
  let Q := MvPolynomial (Fin 2) k ⧸ Ideal.span {G}
  let φ : Q →ₐ[k] Ω :=
    Ideal.Quotient.liftₐ (Ideal.span {G}) (MvPolynomial.aeval ![x, y]) fun p hp => by
      rw [Ideal.mem_span_singleton] at hp
      exact (aeval_eq_zero_iff_dvd_of_transcendental hIrr htr hG p).mpr hp
  have hφ_inj : Function.Injective φ := by
    intro q₁ q₂ hq
    obtain ⟨p₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
    obtain ⟨p₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
    have hsub : MvPolynomial.aeval ![x, y] (p₁ - p₂) = 0 := by
      rw [map_sub]
      change φ (Ideal.Quotient.mk _ p₁) - φ (Ideal.Quotient.mk _ p₂) = 0
      rw [hq, sub_self]
    have hdvd := (aeval_eq_zero_iff_dvd_of_transcendental hIrr htr hG (p₁ - p₂)).mp hsub
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hdvd)
  let ψ : FractionRing Q →ₐ[k] Ω :=
    IsFractionRing.liftAlgHom hφ_inj
  have hψ_alg : ∀ q : Q, ψ (algebraMap Q (FractionRing Q) q) = φ q := fun q =>
    IsLocalization.lift_eq (M := nonZeroDivisors Q) (S := FractionRing Q) _ q
  have hrange : ψ.fieldRange = k⟮x, y⟯ := by
    apply le_antisymm
    · rintro _ ⟨u, rfl⟩
      change ψ u ∈ k⟮x, y⟯
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors Q) u
      dsimp at hab
      have hψb_ne : ψ (algebraMap Q (FractionRing Q) b.1) ≠ 0 := by
        have hb0 : (b.1 : Q) ≠ 0 := nonZeroDivisors.ne_zero b.2
        rw [hψ_alg]
        exact fun h0 => hb0 (hφ_inj (h0.trans (map_zero φ).symm))
      have hψu : ψ u = ψ (algebraMap Q (FractionRing Q) a) /
          ψ (algebraMap Q (FractionRing Q) b.1) := by
        apply eq_div_of_mul_eq hψb_ne
        rw [← map_mul, hab]
      rw [hψu, hψ_alg, hψ_alg]
      have hmemQ : ∀ q : Q, φ q ∈ k⟮x, y⟯ := by
        intro q
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
        change MvPolynomial.aeval ![x, y] p ∈ k⟮x, y⟯
        induction p using MvPolynomial.induction_on with
        | C c => rw [MvPolynomial.aeval_C]; exact IntermediateField.algebraMap_mem _ c
        | add p₁ p₂ ih₁ ih₂ => rw [map_add]; exact add_mem ih₁ ih₂
        | mul_X p₁ i ih =>
            rw [map_mul, MvPolynomial.aeval_X]
            refine mul_mem ih ?_
            fin_cases i
            · exact IntermediateField.subset_adjoin k {x, y} (by simp)
            · exact IntermediateField.subset_adjoin k {x, y} (by simp)
      exact div_mem (hmemQ a) (hmemQ b.1)
    · rw [IntermediateField.adjoin_le_iff]
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with hzx | hzy
      · rw [hzx]
        refine ⟨algebraMap Q (FractionRing Q) (Ideal.Quotient.mk _ (MvPolynomial.X 0)), ?_⟩
        change ψ _ = x
        rw [hψ_alg]
        change MvPolynomial.aeval ![x, y] (MvPolynomial.X 0) = x
        simp
      · rw [hzy]
        refine ⟨algebraMap Q (FractionRing Q) (Ideal.Quotient.mk _ (MvPolynomial.X 1)), ?_⟩
        change ψ _ = y
        rw [hψ_alg]
        change MvPolynomial.aeval ![x, y] (MvPolynomial.X 1) = y
        simp
  exact (AlgEquiv.ofInjectiveField ψ).trans (IntermediateField.equivOfEq hrange)

/-- Over algebraically closed `AlgebraicNumbers`, every element of an `AlgebraicNumbers`-extension
field `L` not in `Set.range (algebraMap AlgebraicNumbers L)` is transcendental over
`AlgebraicNumbers`. -/
theorem transcendental_of_notMem_range_algebraMap {L : Type} [Field L]
    [Algebra AlgebraicNumbers L] {u : L}
    (hu : u ∉ Set.range (algebraMap AlgebraicNumbers L)) :
    Transcendental AlgebraicNumbers u := by
  intro halg
  apply hu
  have hdeg1 : (minpoly AlgebraicNumbers u).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible AlgebraicNumbers (minpoly.irreducible halg.isIntegral)
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (minpoly AlgebraicNumbers u)
    (by rw [hdeg1]; exact one_ne_zero)
  have hdvd : Polynomial.X - Polynomial.C α ∣ minpoly AlgebraicNumbers u :=
    Polynomial.dvd_iff_isRoot.mpr hα
  have hmonic : (minpoly AlgebraicNumbers u).Monic := minpoly.monic halg.isIntegral
  obtain ⟨c, hc⟩ := hdvd
  have hc_deg : c.degree = 0 := by
    have hm : ((Polynomial.X - Polynomial.C α) * c).degree =
        (Polynomial.X - Polynomial.C α).degree + c.degree := Polynomial.degree_mul
    rw [← hc, hdeg1, Polynomial.degree_X_sub_C] at hm
    have hc_ne : c ≠ 0 := fun h0 => by
      simp [h0] at hc
      exact minpoly.ne_zero halg.isIntegral hc
    cases hcd : c.degree with
    | bot => exact absurd (Polynomial.degree_eq_bot.mp hcd) hc_ne
    | coe n =>
        rw [hcd] at hm
        have hm_nat : 1 = 1 + n := Option.some.inj hm
        have hn : n = 0 := by omega
        simp [hn]
  have hc1 : c = 1 := by
    have hcm : c.Monic := by
      have hm1 : ((Polynomial.X - Polynomial.C α) * c).Monic := hc ▸ hmonic
      have hlead : ((Polynomial.X - Polynomial.C α) * c).leadingCoeff = 1 := hm1.leadingCoeff
      rw [Polynomial.leadingCoeff_mul, (Polynomial.monic_X_sub_C α).leadingCoeff, one_mul] at hlead
      exact hlead
    exact Polynomial.eq_one_of_monic_natDegree_zero hcm
      (Polynomial.natDegree_eq_of_degree_eq_some hc_deg)
  rw [hc1, mul_one] at hc
  have hev := minpoly.aeval AlgebraicNumbers u
  rw [hc, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at hev
  exact ⟨α, hev.symm⟩

/-- **Master Gauss–Lüroth Function-Field Theorem**:
if an irreducible `G : MvPolynomial (Fin 2) AlgebraicNumbers` admits a non-constant rational point
`(f₀, g₀) ∈ (RatFunc AlgebraicNumbers)²`, then **every** transcendental realization `(Ω, x, y)` of
`G` with `AlgebraicNumbers⟮x, y⟯ = ⊤` is `AlgebraicNumbers`-algebra isomorphic to
`RatFunc AlgebraicNumbers`. -/
theorem realization_algEquiv_ratFunc_of_nonconst_ratFunc_point
    {G : MvPolynomial (Fin 2) AlgebraicNumbers} (hIrr : Irreducible G)
    {f₀ g₀ : RatFunc AlgebraicNumbers}
    (hnonconst : f₀ ∉ Set.range (algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers)) ∨
      g₀ ∉ Set.range (algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers)))
    (hG₀ : MvPolynomial.aeval ![f₀, g₀] G = 0)
    {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω] {x y : Ω}
    (hx : Transcendental AlgebraicNumbers x)
    (hgen : AlgebraicNumbers⟮x, y⟯ = ⊤)
    (hG : MvPolynomial.aeval ![x, y] G = 0) :
    Nonempty (Ω ≃ₐ[AlgebraicNumbers] RatFunc AlgebraicNumbers) := by
  have htr₀ : Transcendental AlgebraicNumbers f₀ ∨ Transcendental AlgebraicNumbers g₀ :=
    hnonconst.imp transcendental_of_notMem_range_algebraMap
      transcendental_of_notMem_range_algebraMap
  let e_Ω := (fractionQuotToSubfield hIrr (.inl hx) hG).trans
    ((IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv)
  let e_E := fractionQuotToSubfield hIrr htr₀ hG₀
  have hE_ne_bot : (AlgebraicNumbers⟮f₀, g₀⟯ :
      IntermediateField AlgebraicNumbers (RatFunc AlgebraicNumbers)) ≠ ⊥ := by
    intro hbot
    rcases hnonconst with hf₀ | hg₀
    · apply hf₀
      have hmem : f₀ ∈ (AlgebraicNumbers⟮f₀, g₀⟯ :
          IntermediateField AlgebraicNumbers (RatFunc AlgebraicNumbers)) :=
        IntermediateField.subset_adjoin _ _ (by simp)
      rw [hbot, IntermediateField.mem_bot] at hmem
      exact hmem
    · apply hg₀
      have hmem : g₀ ∈ (AlgebraicNumbers⟮f₀, g₀⟯ :
          IntermediateField AlgebraicNumbers (RatFunc AlgebraicNumbers)) :=
        IntermediateField.subset_adjoin _ _ (by simp)
      rw [hbot, IntermediateField.mem_bot] at hmem
      exact hmem
  let e_luroth := (RatFunc.Luroth.algEquiv hE_ne_bot).symm
  exact ⟨e_Ω.symm.trans (e_E.trans e_luroth)⟩

/-- Any plane curve `G : MvPolynomial (Fin 2) AlgebraicNumbers` admitting a non-constant
`RatFunc AlgebraicNumbers` solution satisfies `¬ HasLargeHeight G`. -/
theorem not_hasLargeHeight_of_exists_nonconst_ratFunc_point
    {G : MvPolynomial (Fin 2) AlgebraicNumbers}
    {f₀ g₀ : RatFunc AlgebraicNumbers}
    (hnonconst : f₀ ∉ Set.range (algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers)) ∨
      g₀ ∉ Set.range (algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers)))
    (hG₀ : MvPolynomial.aeval ![f₀, g₀] G = 0) :
    ¬ HasLargeHeight G := by
  rintro ⟨hIrr, Ω, hField, hAlg, x, y, g, hx, hgen, hG, hg2, hGenus⟩
  obtain ⟨e⟩ := @realization_algEquiv_ratFunc_of_nonconst_ratFunc_point
    G hIrr f₀ g₀ hnonconst hG₀ Ω hField hAlg x y hx hgen hG
  have hGenusRat : Genus (RatFunc AlgebraicNumbers) g :=
    @genus_of_algEquiv Ω (RatFunc AlgebraicNumbers) hField _ hAlg _ e g hGenus
  have hg0 : g = 0 := (genus_ratFunc_iff g).mp hGenusRat
  omega

end TruthMines.PlaneGenusValuativeAndSchemeComparison
