/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Finsupp.Weight
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.NumberTheory.RatFunc.Ostrowski
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.DegreeLT

/-!
# Quadratic Hyperelliptic Function Fields, Polynomial Newton–Hensel Square Roots, and Complete Ostrowski–Hensel Classification of `Place`

This module builds the function-field and valuation-theoretic foundation for settling
`EffectiveMordell.PlaneGenus` (`EffectiveMordell.lean` lines 21–38, 100–115) and
`EffectiveMordellSharp.Arithmetic.IntegralPoints.Type'` (`EffectiveMordellSharp.lean` lines 53–58)
across positive-genus elliptic and hyperelliptic plane curves:

1. **Verbatim `EffectiveMordell` & `EffectiveMordellSharp` Plane-Model Definitions
   (`Place`, `Genus`, `HasLargeHeight`, `Type'`, `genus_unique_of_nonempty_place`,
   `placeEquivOfAlgEquiv`, `genus_iff_of_algEquiv`)**:
   Embeds the verbatim valuation-theoretic definitions and proves `AlgebraicNumbers`-isomorphism
   invariance and genus uniqueness.
2. **Ostrowski Place Classification & Positive-Power Equivalence Rigidity on
   `RatFunc AlgebraicNumbers` (`exists_pos_pow_of_isEquiv_surjective`,
   `place_ratFunc_eq_infinite_or_finite`)**:
   Proves that any `ℤᵐ⁰`-valued valuation equivalent to a surjective `ℤᵐ⁰`-valuation is an exact
   positive integer power `w ^ e` (`1 ≤ e`), yielding the full Ostrowski classification of
   valuations on `RatFunc AlgebraicNumbers` trivial on `AlgebraicNumbersˣ`.
3. **Odd-Degree Squarefree Hyperelliptic Function Fields `HyperField H`
   (`OddHyperPoly g`, `irreducible_quadPoly`, `coordA`, `coordB`, `hyperNorm`)**:
   For every monic squarefree polynomial `H.poly : Polynomial AlgebraicNumbers` of odd degree
   `2 * g + 1`, proves irreducibility of `Y^2 - H.poly(X)` over `RatFunc AlgebraicNumbers` by
   infinite-valuation parity, equips `HyperField H := AdjoinRoot (quadPoly H.poly)` with its
   `Field` and `Algebra AlgebraicNumbers` instances, and establishes unique `{1, y}`-coordinates
   and non-vanishing norm `a^2 - b^2 f`.
4. **Polynomial Newton–Hensel Square-Root Lifting & Complete Classification of
   `Place (HyperField H)` (`henselSqrtPoly`, `hyperInfPlace`, `hyperRamPlace`, `hyperSplitPlace`,
   `hyperPlace_classification`, `mem_poly_coords_iff_forall_finite_le_one`)**:
   Constructs all places of `HyperField H` — the unique ramified place at infinity `hyperInfPlace`,
   the ramified Weierstrass places `hyperRamPlace` at roots of `H.poly`, and the split place pairs
   `hyperSplitPlace` at non-roots via stabilizing polynomial Newton–Hensel lifts — proves that
   every `w : Place (HyperField H)` equals one of these, and characterizes the integral closure of
   `AlgebraicNumbers[X]` in `HyperField H` as `AlgebraicNumbers[X] ⊕ AlgebraicNumbers[X] y`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace TruthMines.HyperellipticRiemannRochAndPlaneGenus

open scoped BigOperators Classical WithZero
open IntermediateField IsDedekindDomain Module MvPolynomial Polynomial

/-! ## 1. Verbatim `EffectiveMordell` & `EffectiveMordellSharp` plane-model declarations -/

namespace EffectiveMordellReleased.Arithmetic.PlaneModel

/-- Verbatim `AlgebraicNumbers` (`EffectiveMordell.lean` line 24). -/
abbrev AlgebraicNumbers : Type := AlgebraicClosure ℚ

section
variable (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω]

/-- Verbatim `PlaneModel.Place` (`EffectiveMordell.lean` line 29). -/
def Place : Type :=
  {v : Valuation Ω ℤᵐ⁰ //
    Function.Surjective v ∧
      ∀ a : AlgebraicNumbers, a ≠ 0 → v (algebraMap AlgebraicNumbers Ω a) = 1}

/-- Verbatim `PlaneModel.Genus` (`EffectiveMordell.lean` line 31). -/
def Genus (g : ℕ) : Prop :=
  ∃ N : ℤ, ∀ D : Place Ω →₀ ℤ, N ≤ D.degree →
    (finrank AlgebraicNumbers
      (Submodule.span AlgebraicNumbers {f : Ω | ∀ v : Place Ω, v.1 f ≤ WithZero.exp (D v)}) : ℤ) +
        g = D.degree + 1

end

/-- Verbatim `PlaneModel.HasLargeHeight` (`EffectiveMordell.lean` line 35). -/
def HasLargeHeight (G : MvPolynomial (Fin 2) AlgebraicNumbers) : Prop :=
  Irreducible G ∧
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra AlgebraicNumbers Ω) (x y : Ω) (g : ℕ),
      Transcendental AlgebraicNumbers x ∧ AlgebraicNumbers⟮x, y⟯ = ⊤ ∧
        MvPolynomial.aeval ![x, y] G = 0 ∧ 2 ≤ g ∧ Genus Ω g

end EffectiveMordellReleased.Arithmetic.PlaneModel

namespace EffectiveMordellSharpReleased.Arithmetic.IntegralPoints
open EffectiveMordellReleased.Arithmetic.PlaneModel

/-- Verbatim `IntegralPoints.Type'` (`EffectiveMordellSharp.lean` line 55). -/
def Type' (G : MvPolynomial (Fin 2) AlgebraicNumbers) (g n : ℕ) : Prop :=
  Irreducible G ∧
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra AlgebraicNumbers Ω) (x y : Ω),
      Transcendental AlgebraicNumbers x ∧ AlgebraicNumbers⟮x, y⟯ = ⊤ ∧
        MvPolynomial.aeval ![x, y] G = 0 ∧ Genus Ω g ∧
        {v : Place Ω | 1 < v.1 x ∨ 1 < v.1 y}.encard = n

end EffectiveMordellSharpReleased.Arithmetic.IntegralPoints

open EffectiveMordellReleased.Arithmetic.PlaneModel
open EffectiveMordellSharpReleased.Arithmetic.IntegralPoints

/-- Uniqueness of valuative Riemann–Roch genus whenever `Place Ω` is nonempty. -/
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
  have hle₁ : N₁ ≤ D.degree := hdeg ▸ le_trans (le_max_left N₁ N₂) (le_max_right 0 _)
  have hle₂ : N₂ ≤ D.degree := hdeg ▸ le_trans (le_max_right N₁ N₂) (le_max_right 0 _)
  have eq₁ := hN₁ D hle₁
  have eq₂ := hN₂ D hle₂
  omega

/-- The Riemann–Roch locus `{f : Ω | ∀ v : Place Ω, v.1 f ≤ exp (D v)}` as a submodule. -/
noncomputable def riemannRochSubmodule {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]
    (D : Place Ω →₀ ℤ) : Submodule AlgebraicNumbers Ω where
  carrier := {f : Ω | ∀ v : Place Ω, v.1 f ≤ WithZero.exp (D v)}
  zero_mem' := fun _ => by simp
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
    apply Subtype.ext; ext x; change v.1 (e.symm (e x)) = v.1 x; simp
  right_inv w := by
    apply Subtype.ext; ext y; change w.1 (e (e.symm y)) = w.1 y; simp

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
    refine Finset.sum_congr rfl fun w _ => by simp [D]
  have hlin : riemannRochSubmodule D ≃ₗ[AlgebraicNumbers] riemannRochSubmodule D' :=
    { toFun := fun f => ⟨e f.1, fun w => by
        have hv := f.2 (pe.symm w)
        have hDw : D (pe.symm w) = D' w := by simp [D]
        rwa [hDw] at hv⟩
      invFun := fun f' => ⟨e.symm f'.1, fun v => by
        have hw := f'.2 (pe v)
        have hDv : D' (pe v) = D v := by simp [D]
        rwa [hDv] at hw⟩
      map_add' := fun f₁ f₂ => by ext; exact map_add e f₁.1 f₂.1
      map_smul' := fun c f => by ext; exact map_smul e c f.1
      left_inv := fun f => by ext; simp
      right_inv := fun f' => by ext; simp }
  have hRR := hN D (hdeg ▸ hD')
  rw [span_riemannRoch_eq] at hRR
  rw [span_riemannRoch_eq, ← LinearEquiv.finrank_eq hlin, ← hdeg]
  exact hRR

theorem genus_iff_of_algEquiv {Ω Ω' : Type} [Field Ω] [Field Ω']
    [Algebra AlgebraicNumbers Ω] [Algebra AlgebraicNumbers Ω']
    (e : Ω ≃ₐ[AlgebraicNumbers] Ω') (g : ℕ) : Genus Ω g ↔ Genus Ω' g :=
  ⟨genus_of_algEquiv e, genus_of_algEquiv e.symm⟩

/-! ## 2. Positive-power `ℤᵐ⁰` equivalence rigidity & Ostrowski on `RatFunc AlgebraicNumbers` -/

theorem exp_zpow_eq (a n : ℤ) :
    (WithZero.exp a) ^ n = WithZero.exp (n * a) := by
  have h := WithZero.exp_zsmul n a
  rw [zsmul_eq_mul] at h
  exact h.symm

theorem exp_npow_eq (a : ℤ) (n : ℕ) :
    (WithZero.exp a) ^ n = WithZero.exp ((n : ℤ) * a) := by
  rw [← zpow_natCast, exp_zpow_eq]

/-- If `v : Valuation K ℤᵐ⁰` is `Valuation.IsEquiv` to a surjective `w : Valuation K ℤᵐ⁰`, then
there exists `e : ℕ` with `0 < e` such that `v x = (w x) ^ e` for every `x : K`. -/
theorem exists_pos_pow_of_isEquiv_surjective {K : Type} [Field K]
    {v w : Valuation K ℤᵐ⁰} (hw : Function.Surjective w) (heq : v.IsEquiv w) :
    ∃ e : ℕ, 0 < e ∧ ∀ x : K, v x = (w x) ^ e := by
  obtain ⟨π, hπ⟩ := hw (WithZero.exp (-1 : ℤ))
  have hπ_ne : π ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero] at hπ
    exact @WithZero.exp_ne_zero ℤ (-1) hπ.symm
  have hw_lt : w π < 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  have hv_lt : v π < 1 := (Valuation.isEquiv_iff_val_lt_one.mp heq).mpr hw_lt
  have hv_ne : v π ≠ 0 := (Valuation.ne_zero_iff v).mpr hπ_ne
  let ez : ℤ := -(WithZero.log (v π))
  have hvπ_exp : v π = WithZero.exp (-ez) := by
    dsimp [ez]; rw [neg_neg, WithZero.exp_log hv_ne]
  have hez_pos : 0 < ez := by
    rw [hvπ_exp, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hv_lt; omega
  let e : ℕ := ez.toNat
  have he_cast : (e : ℤ) = ez := Int.toNat_of_nonneg (le_of_lt hez_pos)
  have he_pos : 0 < e := by omega
  refine ⟨e, he_pos, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx, zero_pow (Nat.ne_of_gt he_pos)]
  · have hwx_ne : w x ≠ 0 := (Valuation.ne_zero_iff w).mpr hx
    let k : ℤ := WithZero.log (w x)
    have hwx : w x = WithZero.exp k := (WithZero.exp_log hwx_ne).symm
    have hw_unit : w (x * π ^ k) = 1 := by
      rw [Valuation.map_mul, map_zpow₀, hwx, hπ, exp_zpow_eq, mul_neg_one, ← WithZero.exp_add,
        add_neg_cancel, WithZero.exp_zero]
    have hv_unit : v (x * π ^ k) = 1 :=
      (Valuation.isEquiv_iff_val_eq_one.mp heq).mpr hw_unit
    rw [Valuation.map_mul, map_zpow₀, hvπ_exp, exp_zpow_eq] at hv_unit
    have hvx : v x = WithZero.exp (ez * k) := by
      have hmul : v x * WithZero.exp (k * -ez) * WithZero.exp (ez * k) =
          1 * WithZero.exp (ez * k) := by rw [hv_unit]
      rw [mul_assoc, ← WithZero.exp_add, show k * -ez + ez * k = 0 by ring,
        WithZero.exp_zero, mul_one, one_mul] at hmul
      exact hmul
    rw [hvx, hwx, exp_npow_eq, he_cast]

/-- The height-one prime ideal `(X - C α)` of `AlgebraicNumbers[X]`. -/
noncomputable def linearSpectrum (α : AlgebraicNumbers) :
    HeightOneSpectrum (Polynomial AlgebraicNumbers) where
  asIdeal := Ideal.span {Polynomial.X - Polynomial.C α}
  isPrime := Ideal.IsMaximal.isPrime
    (PrincipalIdealRing.isMaximal_of_irreducible (Polynomial.irreducible_X_sub_C α))
  ne_bot := (Ideal.span_singleton_eq_bot.not).mpr (Polynomial.X_sub_C_ne_zero α)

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

/-- Finite place `v_α : Place (RatFunc AlgebraicNumbers)`. -/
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
          algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) (Polynomial.C a) := rfl
      rw [hmap, HeightOneSpectrum.valuation_of_algebraMap]
      apply HeightOneSpectrum.intValuation_eq_one_iff.mpr
      rw [linearSpectrum, Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      simp [ha]⟩⟩

/-- Infinite place `v_∞ : Place (RatFunc AlgebraicNumbers)`. -/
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

theorem heightOneSpectrum_eq_linearSpectrum
    (u : HeightOneSpectrum (Polynomial AlgebraicNumbers)) :
    ∃ α : AlgebraicNumbers, u = linearSpectrum α := by
  obtain ⟨π, hπ_span⟩ := (IsPrincipalIdealRing.principal u.asIdeal).principal
  have hspan_eq : u.asIdeal = Ideal.span {π} := hπ_span
  have hπ_ne : π ≠ 0 := fun h0 => u.ne_bot (by rw [hspan_eq, h0, Ideal.span_singleton_eq_bot.mpr rfl])
  have hπ_prime : Prime π := by
    rw [← Ideal.span_singleton_prime hπ_ne, ← hspan_eq]; exact u.isPrime
  have hdeg1 : π.degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible AlgebraicNumbers hπ_prime.irreducible
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root π (by rw [hdeg1]; exact one_ne_zero)
  obtain ⟨c_poly, hc_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hα
  have hc_deg : c_poly.degree = 0 := by
    have hmul_deg : ((Polynomial.X - Polynomial.C α) * c_poly).degree =
        (Polynomial.X - Polynomial.C α).degree + c_poly.degree := Polynomial.degree_mul
    rw [← hc_eq, hdeg1, Polynomial.degree_X_sub_C] at hmul_deg
    have hc_ne : c_poly ≠ 0 := fun h0 => by simp [h0] at hc_eq; exact hπ_ne hc_eq
    cases hcd : c_poly.degree with
    | bot => exact absurd (Polynomial.degree_eq_bot.mp hcd) hc_ne
    | coe n =>
        rw [hcd] at hmul_deg
        have hn : n = 0 := by
          have hm : 1 = 1 + n := Option.some.inj hmul_deg
          omega
        simp [hn]
  refine ⟨α, ?_⟩
  ext1
  change u.asIdeal = Ideal.span {Polynomial.X - Polynomial.C α}
  rw [hspan_eq, hc_eq]
  exact Ideal.span_singleton_mul_right_unit (Polynomial.isUnit_iff_degree_eq_zero.mpr hc_deg) _

/-- Any nontrivial `ℤᵐ⁰`-valuation on `RatFunc AlgebraicNumbers` trivial on `AlgebraicNumbersˣ`
is a positive power of `infinitePlace.1` or `(finitePlace α).1`. -/
theorem ratFunc_valuation_eq_pow_infinite_or_finite
    (v : Valuation (RatFunc AlgebraicNumbers) ℤᵐ⁰)
    (hconst : ∀ a : AlgebraicNumbers, a ≠ 0 →
      v (algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers) a) = 1)
    (hnontriv : ∃ r : RatFunc AlgebraicNumbers, r ≠ 0 ∧ v r ≠ 1) :
    (∃ e : ℕ, 0 < e ∧ ∀ r, v r = (infinitePlace.1 r) ^ e) ∨
      ∃ (α : AlgebraicNumbers) (e : ℕ), 0 < e ∧ ∀ r, v r = ((finitePlace α).1 r) ^ e := by
  obtain ⟨r₀, hr₀_ne, hr₀_ne1⟩ := hnontriv
  let _ : v.IsTrivialOn AlgebraicNumbers := ⟨fun a ha => hconst a ha⟩
  let _ : v.IsNontrivial := ⟨r₀, (Valuation.ne_zero_iff v).mpr hr₀_ne, hr₀_ne1⟩
  rcases (RatFunc.valuation_isEquiv_infty_or_adic (K := AlgebraicNumbers) (v := v)).or with
    hinf | ⟨u, hu, _⟩
  · left
    exact exists_pos_pow_of_isEquiv_surjective infinitePlace.2.1 hinf
  · right
    obtain ⟨α, rfl⟩ := heightOneSpectrum_eq_linearSpectrum u
    obtain ⟨e, he, hpow⟩ := exists_pos_pow_of_isEquiv_surjective (finitePlace α).2.1 hu
    exact ⟨α, e, he, hpow⟩

theorem mem_polynomial_iff_forall_finitePlace_le_one (g : RatFunc AlgebraicNumbers) :
    (∀ α : AlgebraicNumbers, (finitePlace α).1 g ≤ 1) ↔
      ∃ P : Polynomial AlgebraicNumbers,
        algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) P = g := by
  constructor
  · intro hall
    have hunit : IsUnit g.denom := by
      by_contra hnu
      obtain ⟨π, hπ_irr, hπ_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu g.denom_ne_zero
      have hdeg1 : π.degree = 1 :=
        IsAlgClosed.degree_eq_one_of_irreducible AlgebraicNumbers hπ_irr
      obtain ⟨α, hα⟩ := IsAlgClosed.exists_root π (by rw [hdeg1]; exact one_ne_zero)
      have hX_dvd_denom : Polynomial.X - Polynomial.C α ∣ g.denom :=
        dvd_trans (Polynomial.dvd_iff_isRoot.mpr hα) hπ_dvd
      have hnot_dvd_num : ¬ (Polynomial.X - Polynomial.C α ∣ g.num) := fun hdvd_num =>
        (Polynomial.irreducible_X_sub_C α).not_isUnit
          (g.isCoprime_num_denom.isUnit_of_dvd' hdvd_num hX_dvd_denom)
      have hv_num : (finitePlace α).1
          (algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) g.num) = 1 := by
        change (linearSpectrum α).valuation _ _ = 1
        rw [HeightOneSpectrum.valuation_of_algebraMap]
        apply HeightOneSpectrum.intValuation_eq_one_iff.mpr
        rwa [linearSpectrum, Ideal.mem_span_singleton]
      have hv_den_lt : (finitePlace α).1
          (algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) g.denom) < 1 := by
        change (linearSpectrum α).valuation _ _ < 1
        rw [HeightOneSpectrum.valuation_of_algebraMap]
        apply (HeightOneSpectrum.intValuation_lt_one_iff_dvd (linearSpectrum α) g.denom).mpr
        rw [linearSpectrum, Ideal.dvd_span_singleton, Ideal.mem_span_singleton]
        exact hX_dvd_denom
      have hv_den_ne0 : (finitePlace α).1
          (algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) g.denom) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr
          ((FaithfulSMul.algebraMap_eq_zero_iff _ _).not.mpr g.denom_ne_zero)
      have hvg : (finitePlace α).1 g =
          ((finitePlace α).1
            (algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) g.denom))⁻¹ := by
        conv_lhs => rw [← g.num_div_denom]
        rw [Valuation.map_div, hv_num, one_div]
      have hle1 := hall α
      rw [hvg] at hle1
      exact not_lt_of_ge hle1 (one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr hv_den_ne0, hv_den_lt⟩)
    have hden1 : g.denom = 1 :=
      Polynomial.eq_one_of_monic_natDegree_zero g.monic_denom
        (Polynomial.natDegree_eq_zero_of_isUnit hunit)
    refine ⟨g.num, ?_⟩
    conv_rhs => rw [← g.num_div_denom, hden1, map_one, div_one]
  · rintro ⟨P, rfl⟩ α
    exact HeightOneSpectrum.valuation_le_one (linearSpectrum α) P

/-! ## 3. Monic odd-degree squarefree hyperelliptic function fields `HyperField H` -/

/-- Monic squarefree polynomial of odd degree `2 * g + 1` over `AlgebraicNumbers`. -/
structure OddHyperPoly (g : ℕ) where
  poly : Polynomial AlgebraicNumbers
  monic : poly.Monic
  squarefree : Squarefree poly
  natDegree_eq : poly.natDegree = 2 * g + 1

namespace OddHyperPoly

variable {g : ℕ} (H : OddHyperPoly g)

theorem poly_ne_zero : H.poly ≠ 0 := H.monic.ne_zero

/-- Image of `H.poly` in `RatFunc AlgebraicNumbers`. -/
noncomputable def fRat : RatFunc AlgebraicNumbers :=
  algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) H.poly

theorem fRat_ne_zero : H.fRat ≠ 0 :=
  (FaithfulSMul.algebraMap_eq_zero_iff _ _).not.mpr H.poly_ne_zero

theorem infinitePlace_fRat :
    infinitePlace.1 H.fRat = WithZero.exp (2 * (g : ℤ) + 1) := by
  change RatFunc.inftyValuationDef AlgebraicNumbers
    (algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) H.poly) = _
  rw [RatFunc.inftyValuation.polynomial AlgebraicNumbers H.poly_ne_zero, H.natDegree_eq]
  push_cast
  rfl

theorem finitePlace_fRat_of_isRoot {α : AlgebraicNumbers} (hα : H.poly.IsRoot α) :
    (finitePlace α).1 H.fRat = WithZero.exp (-1 : ℤ) := by
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hα
  have hq_not_root : ¬ q.IsRoot α := by
    intro hqr
    obtain ⟨q₂, hq₂⟩ := Polynomial.dvd_iff_isRoot.mpr hqr
    have hsq : (Polynomial.X - Polynomial.C α) ^ 2 ∣ H.poly :=
      ⟨q₂, by rw [hq, hq₂]; ring⟩
    exact (Polynomial.irreducible_X_sub_C α).not_isUnit
      (H.squarefree (Polynomial.X - Polynomial.C α) (by simpa [sq] using hsq))
  have hvq : (finitePlace α).1
      (algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) q) = 1 := by
    change (linearSpectrum α).valuation _ _ = 1
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    apply HeightOneSpectrum.intValuation_eq_one_iff.mpr
    rwa [linearSpectrum, Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot]
  unfold fRat
  rw [hq, map_mul, Valuation.map_mul, hvq, mul_one]
  exact linearSpectrum_valuation_X_sub_C α

theorem finitePlace_fRat_of_not_isRoot {α : AlgebraicNumbers} (hα : ¬ H.poly.IsRoot α) :
    (finitePlace α).1 H.fRat = 1 := by
  unfold fRat
  change (linearSpectrum α).valuation _ _ = 1
  rw [HeightOneSpectrum.valuation_of_algebraMap]
  apply HeightOneSpectrum.intValuation_eq_one_iff.mpr
  rwa [linearSpectrum, Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot]

theorem not_exists_sq_eq_fRat : ¬ ∃ r : RatFunc AlgebraicNumbers, r ^ 2 = H.fRat := by
  rintro ⟨r, hr⟩
  have hr0 : r ≠ 0 := by
    intro h0; rw [h0, zero_pow (by decide)] at hr; exact H.fRat_ne_zero hr.symm
  have hv := congrArg infinitePlace.1 hr
  rw [sq, Valuation.map_mul, H.infinitePlace_fRat] at hv
  have hvr_ne : infinitePlace.1 r ≠ 0 := (Valuation.ne_zero_iff _).mpr hr0
  let k : ℤ := WithZero.log (infinitePlace.1 r)
  have hvr : infinitePlace.1 r = WithZero.exp k := (WithZero.exp_log hvr_ne).symm
  rw [hvr, ← WithZero.exp_add, WithZero.exp_inj] at hv
  omega

/-- Defining quadratic polynomial `Y^2 - f(X)` over `RatFunc AlgebraicNumbers`. -/
noncomputable def quadPoly : Polynomial (RatFunc AlgebraicNumbers) :=
  Polynomial.X ^ 2 - Polynomial.C H.fRat

theorem quadPoly_monic : H.quadPoly.Monic := by
  unfold quadPoly
  exact Polynomial.monic_X_pow_sub_C H.fRat (by decide)

theorem quadPoly_natDegree : H.quadPoly.natDegree = 2 := by
  unfold quadPoly
  exact Polynomial.natDegree_X_pow_sub_C

theorem quadPoly_irreducible : Irreducible H.quadPoly := by
  have hmon := H.quadPoly_monic
  have hdeg := H.quadPoly_natDegree
  refine ⟨fun hu => by
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega, ?_⟩
  intro p q hpq
  by_contra hnot
  push Not at hnot
  obtain ⟨hpu, hqu⟩ := hnot
  have hp0 : p ≠ 0 := fun h0 => by simp [h0] at hpq; exact hmon.ne_zero hpq
  have hq0 : q ≠ 0 := fun h0 => by simp [h0] at hpq; exact hmon.ne_zero hpq
  have hp_pos : 0 < p.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr
    (Polynomial.degree_pos_of_ne_zero_of_nonunit hp0 hpu)
  have hq_pos : 0 < q.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr
    (Polynomial.degree_pos_of_ne_zero_of_nonunit hq0 hqu)
  have hsum : p.natDegree + q.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul hp0 hq0, ← hpq, hdeg]
  have hp1 : p.natDegree = 1 := by omega
  have hp_c1 : p.coeff 1 ≠ 0 := by
    rw [← hp1]; exact Polynomial.leadingCoeff_ne_zero.mpr hp0
  let r : RatFunc AlgebraicNumbers := -p.coeff 0 / p.coeff 1
  have hp_eq : p = Polynomial.C (p.coeff 1) * Polynomial.X + Polynomial.C (p.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hp1)
  have hpr : p.eval r = 0 := by
    rw [hp_eq]
    simp only [r, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    field_simp [hp_c1]
    ring
  have hqr : H.quadPoly.eval r = 0 := by
    rw [hpq, Polynomial.eval_mul, hpr, zero_mul]
  unfold quadPoly at hqr
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    sub_eq_zero] at hqr
  exact H.not_exists_sq_eq_fRat ⟨r, hqr⟩

instance fact_quadPoly_irreducible : Fact (Irreducible H.quadPoly) :=
  ⟨H.quadPoly_irreducible⟩

end OddHyperPoly

/-- The quadratic hyperelliptic function field `Ω_H = AlgebraicNumbers(X)[Y] / (Y^2 - f(X))`. -/
abbrev HyperField {g : ℕ} (H : OddHyperPoly g) : Type :=
  AdjoinRoot H.quadPoly

namespace OddHyperPoly

variable {g : ℕ} (H : OddHyperPoly g)

/-- Canonical embedding `RatFunc AlgebraicNumbers →+* HyperField H`. -/
noncomputable abbrev ofRat : RatFunc AlgebraicNumbers →+* HyperField H :=
  algebraMap (RatFunc AlgebraicNumbers) (HyperField H)

/-- Canonical embedding `AlgebraicNumbers[X] →+* HyperField H`. -/
noncomputable def ofPoly (P : Polynomial AlgebraicNumbers) : HyperField H :=
  H.ofRat (algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) P)

/-- Generator `x ∈ HyperField H`. -/
noncomputable def hyperX : HyperField H := H.ofRat RatFunc.X

/-- Generator `y ∈ HyperField H` satisfying `y ^ 2 = f(x)`. -/
noncomputable def hyperY : HyperField H := AdjoinRoot.root H.quadPoly

theorem hyperY_sq : H.hyperY ^ 2 = H.ofRat H.fRat := by
  have hroot : Polynomial.eval₂ H.ofRat H.hyperY (Polynomial.X ^ 2 - Polynomial.C H.fRat) = 0 :=
    AdjoinRoot.eval₂_root H.quadPoly
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C, sub_eq_zero] at hroot
  exact hroot

/-- `RatFunc`-linear coordinate `a(x)` in `z = a(x) + b(x) y`. -/
noncomputable def coordA : HyperField H →ₗ[RatFunc AlgebraicNumbers] RatFunc AlgebraicNumbers :=
  (Polynomial.lcoeff (RatFunc AlgebraicNumbers) 0).comp (AdjoinRoot.modByMonicHom H.quadPoly_monic)

/-- `RatFunc`-linear coordinate `b(x)` in `z = a(x) + b(x) y`. -/
noncomputable def coordB : HyperField H →ₗ[RatFunc AlgebraicNumbers] RatFunc AlgebraicNumbers :=
  (Polynomial.lcoeff (RatFunc AlgebraicNumbers) 1).comp (AdjoinRoot.modByMonicHom H.quadPoly_monic)

theorem modByMonic_C_add_C_mul_X (a b : RatFunc AlgebraicNumbers) :
    (Polynomial.C a + Polynomial.C b * Polynomial.X) %ₘ H.quadPoly =
      Polynomial.C a + Polynomial.C b * Polynomial.X := by
  apply (Polynomial.modByMonic_eq_self_iff H.quadPoly_monic).mpr
  rw [Polynomial.degree_eq_natDegree H.quadPoly_monic.ne_zero, H.quadPoly_natDegree]
  refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
  · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  · refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_le b) (by decide)

@[simp]
theorem coordA_ofRat_add_mul_Y (a b : RatFunc AlgebraicNumbers) :
    H.coordA (H.ofRat a + H.ofRat b * H.hyperY) = a := by
  have hmk : H.ofRat a + H.ofRat b * H.hyperY =
      AdjoinRoot.mk H.quadPoly (Polynomial.C a + Polynomial.C b * Polynomial.X) := by
    simp [ofRat, hyperY, AdjoinRoot.algebraMap_eq]
  rw [hmk]
  change ((Polynomial.C a + Polynomial.C b * Polynomial.X) %ₘ H.quadPoly).coeff 0 = a
  rw [H.modByMonic_C_add_C_mul_X]
  simp

@[simp]
theorem coordB_ofRat_add_mul_Y (a b : RatFunc AlgebraicNumbers) :
    H.coordB (H.ofRat a + H.ofRat b * H.hyperY) = b := by
  have hmk : H.ofRat a + H.ofRat b * H.hyperY =
      AdjoinRoot.mk H.quadPoly (Polynomial.C a + Polynomial.C b * Polynomial.X) := by
    simp [ofRat, hyperY, AdjoinRoot.algebraMap_eq]
  rw [hmk]
  change ((Polynomial.C a + Polynomial.C b * Polynomial.X) %ₘ H.quadPoly).coeff 1 = b
  rw [H.modByMonic_C_add_C_mul_X]
  simp

@[simp]
theorem coordA_ofRat (a : RatFunc AlgebraicNumbers) : H.coordA (H.ofRat a) = a := by
  simpa using H.coordA_ofRat_add_mul_Y a 0

@[simp]
theorem coordB_ofRat (a : RatFunc AlgebraicNumbers) : H.coordB (H.ofRat a) = 0 := by
  simpa using H.coordB_ofRat_add_mul_Y a 0

@[simp]
theorem coordA_hyperY : H.coordA H.hyperY = 0 := by
  simpa using H.coordA_ofRat_add_mul_Y 0 1

@[simp]
theorem coordB_hyperY : H.coordB H.hyperY = 1 := by
  simpa using H.coordB_ofRat_add_mul_Y 0 1

theorem hyper_decomp (z : HyperField H) :
    z = H.ofRat (H.coordA z) + H.ofRat (H.coordB z) * H.hyperY := by
  let r := AdjoinRoot.modByMonicHom H.quadPoly_monic z
  have hz : AdjoinRoot.mk H.quadPoly r = z := AdjoinRoot.mk_leftInverse H.quadPoly_monic z
  have hdeg : r.degree < 2 := by
    have hlt := Polynomial.degree_modByMonic_lt (AdjoinRoot.modByMonicHom H.quadPoly_monic z)
      H.quadPoly_monic
    have hmod_idem : r %ₘ H.quadPoly = r := by
      induction z using AdjoinRoot.induction_on with
      | ih p =>
          change (p %ₘ H.quadPoly) %ₘ H.quadPoly = p %ₘ H.quadPoly
          apply (Polynomial.modByMonic_eq_self_iff H.quadPoly_monic).mpr
          exact Polynomial.degree_modByMonic_lt p H.quadPoly_monic
    rw [hmod_idem, Polynomial.degree_eq_natDegree H.quadPoly_monic.ne_zero,
      H.quadPoly_natDegree] at hlt
    exact hlt
  have hr_eq : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X := by
    ext n
    rcases n with _ | _ | n
    · simp
    · simp
    · have h0 : r.coeff (n + 2) = 0 := by
        by_cases hr0 : r = 0
        · simp [hr0]
        · have hnd : r.natDegree < 2 := by
            rw [Polynomial.degree_eq_natDegree hr0] at hdeg
            exact WithBot.coe_lt_coe.mp hdeg
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [h0]
  conv_lhs => rw [← hz, hr_eq]
  simp [coordA, coordB, r, ofRat, hyperY, AdjoinRoot.algebraMap_eq]

theorem hyper_ext {z₁ z₂ : HyperField H}
    (hA : H.coordA z₁ = H.coordA z₂) (hB : H.coordB z₁ = H.coordB z₂) :
    z₁ = z₂ := by
  rw [H.hyper_decomp z₁, H.hyper_decomp z₂, hA, hB]

theorem coordA_mul (z₁ z₂ : HyperField H) :
    H.coordA (z₁ * z₂) = H.coordA z₁ * H.coordA z₂ + H.coordB z₁ * H.coordB z₂ * H.fRat := by
  have hmul : z₁ * z₂ =
      H.ofRat (H.coordA z₁ * H.coordA z₂ + H.coordB z₁ * H.coordB z₂ * H.fRat) +
        H.ofRat (H.coordA z₁ * H.coordB z₂ + H.coordB z₁ * H.coordA z₂) * H.hyperY := by
    conv_lhs => rw [H.hyper_decomp z₁, H.hyper_decomp z₂]
    calc (H.ofRat (H.coordA z₁) + H.ofRat (H.coordB z₁) * H.hyperY) *
            (H.ofRat (H.coordA z₂) + H.ofRat (H.coordB z₂) * H.hyperY)
        = H.ofRat (H.coordA z₁) * H.ofRat (H.coordA z₂) +
            H.ofRat (H.coordB z₁) * H.ofRat (H.coordB z₂) * H.hyperY ^ 2 +
            (H.ofRat (H.coordA z₁) * H.ofRat (H.coordB z₂) +
              H.ofRat (H.coordB z₁) * H.ofRat (H.coordA z₂)) * H.hyperY := by ring
      _ = _ := by
          rw [H.hyperY_sq]
          simp only [map_add, map_mul]
  rw [hmul, H.coordA_ofRat_add_mul_Y]

theorem coordB_mul (z₁ z₂ : HyperField H) :
    H.coordB (z₁ * z₂) = H.coordA z₁ * H.coordB z₂ + H.coordB z₁ * H.coordA z₂ := by
  have hmul : z₁ * z₂ =
      H.ofRat (H.coordA z₁ * H.coordA z₂ + H.coordB z₁ * H.coordB z₂ * H.fRat) +
        H.ofRat (H.coordA z₁ * H.coordB z₂ + H.coordB z₁ * H.coordA z₂) * H.hyperY := by
    conv_lhs => rw [H.hyper_decomp z₁, H.hyper_decomp z₂]
    calc (H.ofRat (H.coordA z₁) + H.ofRat (H.coordB z₁) * H.hyperY) *
            (H.ofRat (H.coordA z₂) + H.ofRat (H.coordB z₂) * H.hyperY)
        = H.ofRat (H.coordA z₁) * H.ofRat (H.coordA z₂) +
            H.ofRat (H.coordB z₁) * H.ofRat (H.coordB z₂) * H.hyperY ^ 2 +
            (H.ofRat (H.coordA z₁) * H.ofRat (H.coordB z₂) +
              H.ofRat (H.coordB z₁) * H.ofRat (H.coordA z₂)) * H.hyperY := by ring
      _ = _ := by
          rw [H.hyperY_sq]
          simp only [map_add, map_mul]
  rw [hmul, H.coordB_ofRat_add_mul_Y]

/-- Quadratic norm `N(a + b y) = a^2 - b^2 f ∈ RatFunc AlgebraicNumbers`. -/
noncomputable def hyperNorm (z : HyperField H) : RatFunc AlgebraicNumbers :=
  (H.coordA z) ^ 2 - (H.coordB z) ^ 2 * H.fRat

theorem hyperNorm_eq_zero_iff (z : HyperField H) : H.hyperNorm z = 0 ↔ z = 0 := by
  constructor
  · intro h0
    unfold hyperNorm at h0
    by_cases hb : H.coordB z = 0
    · have hA2 : (H.coordA z) ^ 2 = 0 := by
        rw [hb] at h0
        linear_combination h0
      have hA0 : H.coordA z = 0 := sq_eq_zero_iff.mp hA2
      exact H.hyper_ext (by simp [hA0]) (by simp [hb])
    · have hA2 : (H.coordA z) ^ 2 = (H.coordB z) ^ 2 * H.fRat := sub_eq_zero.mp h0
      have hsq : (H.coordA z / H.coordB z) ^ 2 = H.fRat := by
        rw [div_pow, hA2, mul_div_cancel_left₀ _ (pow_ne_zero 2 hb)]
      exact absurd ⟨H.coordA z / H.coordB z, hsq⟩ H.not_exists_sq_eq_fRat
  · rintro rfl
    simp [hyperNorm]

/-! ## 4. Parametric ramified quadratic places (`hyperInfPlace` & `hyperRamPlace`) -/

private theorem zpow_mul_le_mul_left {a b : ℤᵐ⁰} (h : a ≤ b) (c : ℤᵐ⁰) :
    c * a ≤ c * b :=
  mul_le_mul' le_rfl h

private theorem zpow_mul_le_mul_right {a b : ℤᵐ⁰} (h : a ≤ b) (c : ℤᵐ⁰) :
    a * c ≤ b * c :=
  mul_le_mul' h le_rfl

private theorem zpow_pow_eq_zero {x : ℤᵐ⁰} {n : ℕ} (h : x ^ n = 0) : x = 0 := by
  induction n with
  | zero => rw [pow_zero] at h; exact absurd h one_ne_zero
  | succ n ih =>
      rw [pow_succ] at h
      rcases mul_eq_zero.mp h with h1 | h2
      · exact ih h1
      · exact h2

private theorem valuation_eq_zero {K : Type} [Field K] (v : Valuation K ℤᵐ⁰) {x : K}
    (h : v x = 0) : x = 0 := by
  by_contra hx
  exact (Valuation.ne_zero_iff v).mpr hx h

private theorem sq_mono_zpow {x y : ℤᵐ⁰} (h : x ≤ y) : x ^ 2 ≤ y ^ 2 := by
  rw [sq, sq]
  exact mul_le_mul' h h

private theorem zpow_mul_lt_mul {a b c d : ℤᵐ⁰} (hab : a < b) (hcd : c < d) :
    a * c < b * d := by
  have hb_pos : (0 : ℤᵐ⁰) < b := lt_of_le_of_lt zero_le hab
  have hd_pos : (0 : ℤᵐ⁰) < d := lt_of_le_of_lt zero_le hcd
  by_cases ha : a = 0
  · rw [ha, zero_mul]
    exact mul_pos hb_pos hd_pos
  · by_cases hc : c = 0
    · rw [hc, mul_zero]
      exact mul_pos hb_pos hd_pos
    · have hb_ne : b ≠ 0 := ne_of_gt hb_pos
      have hd_ne : d ≠ 0 := ne_of_gt hd_pos
      have hab' : WithZero.log a < WithZero.log b := by
        rw [← WithZero.exp_lt_exp, WithZero.exp_log ha, WithZero.exp_log hb_ne]
        exact hab
      have hcd' : WithZero.log c < WithZero.log d := by
        rw [← WithZero.exp_lt_exp, WithZero.exp_log hc, WithZero.exp_log hd_ne]
        exact hcd
      rw [← WithZero.exp_log ha, ← WithZero.exp_log hb_ne,
          ← WithZero.exp_log hc, ← WithZero.exp_log hd_ne,
          ← WithZero.exp_add, ← WithZero.exp_add, WithZero.exp_lt_exp]
      omega

private theorem parity_ne_of_nonzero {u v : ℤᵐ⁰} {m : ℤ}
    (hu : u = 0 ∨ ∃ k : ℤ, u = WithZero.exp (2 * k))
    (hv : v = 0 ∨ ∃ l : ℤ, v = WithZero.exp (2 * l + (2 * m + 1)))
    (huv : u = v) : u = 0 ∧ v = 0 := by
  rcases hu with rfl | ⟨k, rfl⟩
  · exact ⟨rfl, huv.symm⟩
  · rcases hv with rfl | ⟨l, rfl⟩
    · exact ⟨huv, rfl⟩
    · exfalso
      rw [WithZero.exp_inj] at huv
      omega

/-- General ramified quadratic valuation constructor over any surjective `u₀` on `RatFunc` with
`u₀ H.fRat = exp (2 * m + 1)`. -/
noncomputable def ramifiedQuadValuation
    (u₀ : Place (RatFunc AlgebraicNumbers)) (m : ℤ)
    (huf : u₀.1 H.fRat = WithZero.exp (2 * m + 1)) :
    Place (HyperField H) := by
  let valFun : HyperField H → ℤᵐ⁰ := fun z =>
    max ((u₀.1 (H.coordA z)) ^ 2) ((u₀.1 (H.coordB z)) ^ 2 * WithZero.exp (2 * m + 1))
  have hparity : ∀ (a b : RatFunc AlgebraicNumbers),
      (u₀.1 a) ^ 2 = (u₀.1 b) ^ 2 * WithZero.exp (2 * m + 1) →
        (u₀.1 a) ^ 2 = 0 ∧ (u₀.1 b) ^ 2 * WithZero.exp (2 * m + 1) = 0 := by
    intro a b heq
    apply parity_ne_of_nonzero (m := m) _ _ heq
    · by_cases ha : a = 0
      · left; simp [ha]
      · right
        have hne : u₀.1 a ≠ 0 := (Valuation.ne_zero_iff _).mpr ha
        refine ⟨WithZero.log (u₀.1 a), ?_⟩
        conv_lhs => rw [← WithZero.exp_log hne, exp_npow_eq]
        rfl
    · by_cases hb : b = 0
      · left; simp [hb]
      · right
        have hne : u₀.1 b ≠ 0 := (Valuation.ne_zero_iff _).mpr hb
        refine ⟨WithZero.log (u₀.1 b), ?_⟩
        conv_lhs => rw [← WithZero.exp_log hne, exp_npow_eq, ← WithZero.exp_add]
        rfl
  let V : Valuation (HyperField H) ℤᵐ⁰ :=
    { toFun := valFun
      map_zero' := by
        dsimp only [valFun]
        rw [(H.coordA).map_zero, (H.coordB).map_zero, Valuation.map_zero,
          zero_pow (by decide), zero_mul, max_self]
      map_one' := by
        dsimp only [valFun]
        have h1 : (1 : HyperField H) = H.ofRat 1 := (map_one H.ofRat).symm
        rw [h1, H.coordA_ofRat, H.coordB_ofRat, Valuation.map_one, one_pow,
          Valuation.map_zero, zero_pow (by decide), zero_mul, max_eq_left zero_le]
      map_add_le_max' := fun z₁ z₂ => by
        dsimp only [valFun]
        rw [(H.coordA).map_add, (H.coordB).map_add]
        have hA : (u₀.1 (H.coordA z₁ + H.coordA z₂)) ^ 2 ≤
            max ((u₀.1 (H.coordA z₁)) ^ 2) ((u₀.1 (H.coordA z₂)) ^ 2) := by
          rcases le_total (u₀.1 (H.coordA z₁)) (u₀.1 (H.coordA z₂)) with hle | hle
          · refine le_trans (sq_mono_zpow (le_trans (u₀.1.map_add _ _) (le_of_eq (max_eq_right hle)))) ?_
            exact le_max_right _ _
          · refine le_trans (sq_mono_zpow (le_trans (u₀.1.map_add _ _) (le_of_eq (max_eq_left hle)))) ?_
            exact le_max_left _ _
        have hB : (u₀.1 (H.coordB z₁ + H.coordB z₂)) ^ 2 * WithZero.exp (2 * m + 1) ≤
            max ((u₀.1 (H.coordB z₁)) ^ 2 * WithZero.exp (2 * m + 1))
                ((u₀.1 (H.coordB z₂)) ^ 2 * WithZero.exp (2 * m + 1)) := by
          rcases le_total (u₀.1 (H.coordB z₁)) (u₀.1 (H.coordB z₂)) with hle | hle
          · have h1 := sq_mono_zpow (le_trans (u₀.1.map_add _ _) (le_of_eq (max_eq_right hle)))
            exact le_trans (zpow_mul_le_mul_right h1 _) (le_max_right _ _)
          · have h1 := sq_mono_zpow (le_trans (u₀.1.map_add _ _) (le_of_eq (max_eq_left hle)))
            exact le_trans (zpow_mul_le_mul_right h1 _) (le_max_left _ _)
        refine max_le ?_ ?_
        · exact le_trans hA (max_le (le_max_of_le_left (le_max_left _ _))
            (le_max_of_le_right (le_max_left _ _)))
        · exact le_trans hB (max_le (le_max_of_le_left (le_max_right _ _))
            (le_max_of_le_right (le_max_right _ _)))
      map_mul' := fun z₁ z₂ => by
        have h0val : valFun 0 = 0 := by
          dsimp only [valFun]
          rw [(H.coordA).map_zero, (H.coordB).map_zero, Valuation.map_zero,
            zero_pow (by decide), zero_mul, max_self]
        by_cases hz₁ : z₁ = 0
        · rw [hz₁, zero_mul, h0val, zero_mul]
        by_cases hz₂ : z₂ = 0
        · rw [hz₂, mul_zero, h0val, mul_zero]
        dsimp only [valFun]
        rw [H.coordA_mul, H.coordB_mul]
        let A₁ := H.coordA z₁; let B₁ := H.coordB z₁
        let A₂ := H.coordA z₂; let B₂ := H.coordB z₂
        let c : ℤᵐ⁰ := WithZero.exp (2 * m + 1)
        have hc_pos : (0 : ℤᵐ⁰) < c := zero_lt_iff.mpr (@WithZero.exp_ne_zero ℤ (2 * m + 1))
        let u₁ := (u₀.1 A₁) ^ 2; let v₁ := (u₀.1 B₁) ^ 2 * c
        let u₂ := (u₀.1 A₂) ^ 2; let v₂ := (u₀.1 B₂) ^ 2 * c
        change max ((u₀.1 (A₁ * A₂ + B₁ * B₂ * H.fRat)) ^ 2)
            ((u₀.1 (A₁ * B₂ + B₁ * A₂)) ^ 2 * c) = max u₁ v₁ * max u₂ v₂
        have hne₁ : u₁ ≠ v₁ := by
          intro heq
          obtain ⟨hu0, hv0⟩ := hparity A₁ B₁ heq
          have hA0 : A₁ = 0 := valuation_eq_zero u₀.1 (zpow_pow_eq_zero hu0)
          have hB0 : B₁ = 0 := valuation_eq_zero u₀.1
            (zpow_pow_eq_zero ((mul_eq_zero.mp hv0).resolve_right (ne_of_gt hc_pos)))
          exact hz₁ (H.hyper_ext (by simpa [A₁] using hA0) (by simpa [B₁] using hB0))
        have hne₂ : u₂ ≠ v₂ := by
          intro heq
          obtain ⟨hu0, hv0⟩ := hparity A₂ B₂ heq
          have hA0 : A₂ = 0 := valuation_eq_zero u₀.1 (zpow_pow_eq_zero hu0)
          have hB0 : B₂ = 0 := valuation_eq_zero u₀.1
            (zpow_pow_eq_zero ((mul_eq_zero.mp hv0).resolve_right (ne_of_gt hc_pos)))
          exact hz₂ (H.hyper_ext (by simpa [A₂] using hA0) (by simpa [B₂] using hB0))
        have hAA_sq : (u₀.1 (A₁ * A₂)) ^ 2 = u₁ * u₂ := by
          rw [Valuation.map_mul, mul_pow]
        have hBB_sq : (u₀.1 (B₁ * B₂ * H.fRat)) ^ 2 = v₁ * v₂ := by
          rw [Valuation.map_mul, Valuation.map_mul, huf]
          change (u₀.1 B₁ * u₀.1 B₂ * c) ^ 2 = ((u₀.1 B₁) ^ 2 * c) * ((u₀.1 B₂) ^ 2 * c)
          rw [sq (u₀.1 B₁ * u₀.1 B₂ * c), sq (u₀.1 B₁), sq (u₀.1 B₂)]
          ac_rfl
        have hAB_sq : (u₀.1 (A₁ * B₂)) ^ 2 * c = u₁ * v₂ := by
          rw [Valuation.map_mul, mul_pow, mul_assoc]
        have hBA_sq : (u₀.1 (B₁ * A₂)) ^ 2 * c = v₁ * u₂ := by
          rw [Valuation.map_mul, mul_pow]
          dsimp only [v₁, u₂]
          ac_rfl
        have sq_lt_iff : ∀ x y : ℤᵐ⁰, x ^ 2 < y ^ 2 ↔ x < y := by
          intro x y
          constructor
          · intro hlt
            by_contra hge
            exact not_le_of_gt hlt (sq_mono_zpow (le_of_not_gt hge))
          · intro hlt
            rw [sq, sq]
            exact zpow_mul_lt_mul hlt hlt
        have hsecond_le : (u₀.1 (A₁ * B₂ + B₁ * A₂)) ^ 2 * c ≤ max (u₁ * v₂) (v₁ * u₂) := by
          rcases le_total (u₀.1 (A₁ * B₂)) (u₀.1 (B₁ * A₂)) with hle | hle
          · have h1 := zpow_mul_le_mul_right
              (sq_mono_zpow (le_trans (u₀.1.map_add _ _) (le_of_eq (max_eq_right hle)))) c
            rw [hBA_sq] at h1; exact le_trans h1 (le_max_right _ _)
          · have h1 := zpow_mul_le_mul_right
              (sq_mono_zpow (le_trans (u₀.1.map_add _ _) (le_of_eq (max_eq_left hle)))) c
            rw [hAB_sq] at h1; exact le_trans h1 (le_max_left _ _)
        have hfirst_le : (u₀.1 (A₁ * A₂ + B₁ * B₂ * H.fRat)) ^ 2 ≤ max (u₁ * u₂) (v₁ * v₂) := by
          rcases le_total (u₀.1 (A₁ * A₂)) (u₀.1 (B₁ * B₂ * H.fRat)) with hle | hle
          · have h1 := sq_mono_zpow (le_trans (u₀.1.map_add _ _) (le_of_eq (max_eq_right hle)))
            rw [hBB_sq] at h1; exact le_trans h1 (le_max_right _ _)
          · have h1 := sq_mono_zpow (le_trans (u₀.1.map_add _ _) (le_of_eq (max_eq_left hle)))
            rw [hAA_sq] at h1; exact le_trans h1 (le_max_left _ _)
        rcases lt_or_gt_of_ne hne₁ with h1 | h1 <;> rcases lt_or_gt_of_ne hne₂ with h2 | h2
        · -- v₁ > u₁ and v₂ > u₂
          have hdom : u₁ * u₂ < v₁ * v₂ := zpow_mul_lt_mul h1 h2
          have hlt_raw : u₀.1 (A₁ * A₂) < u₀.1 (B₁ * B₂ * H.fRat) :=
            (sq_lt_iff _ _).mp (by rwa [hAA_sq, hBB_sq])
          have heq1 : (u₀.1 (A₁ * A₂ + B₁ * B₂ * H.fRat)) ^ 2 = v₁ * v₂ := by
            rw [Valuation.map_add_eq_of_lt_right _ hlt_raw, hBB_sq]
          have hle2 : (u₀.1 (A₁ * B₂ + B₁ * A₂)) ^ 2 * c ≤ v₁ * v₂ :=
            le_trans hsecond_le (max_le (zpow_mul_le_mul_right (le_of_lt h1) v₂)
              (zpow_mul_le_mul_left (le_of_lt h2) v₁))
          rw [heq1, max_eq_left hle2, max_eq_right (le_of_lt h1), max_eq_right (le_of_lt h2)]
        · -- v₁ > u₁ and u₂ > v₂
          have hdom : u₁ * v₂ < v₁ * u₂ := zpow_mul_lt_mul h1 h2
          have hlt_c : (u₀.1 (A₁ * B₂)) ^ 2 * c < (u₀.1 (B₁ * A₂)) ^ 2 * c := by
            rwa [hAB_sq, hBA_sq]
          have hlt_sq : (u₀.1 (A₁ * B₂)) ^ 2 < (u₀.1 (B₁ * A₂)) ^ 2 := by
            by_contra hge
            exact not_le_of_gt hlt_c (zpow_mul_le_mul_right (le_of_not_gt hge) c)
          have heq2 : (u₀.1 (A₁ * B₂ + B₁ * A₂)) ^ 2 * c = v₁ * u₂ := by
            rw [Valuation.map_add_eq_of_lt_right _ ((sq_lt_iff _ _).mp hlt_sq), hBA_sq]
          have hle1 : (u₀.1 (A₁ * A₂ + B₁ * B₂ * H.fRat)) ^ 2 ≤ v₁ * u₂ :=
            le_trans hfirst_le (max_le (zpow_mul_le_mul_right (le_of_lt h1) u₂)
              (zpow_mul_le_mul_left (le_of_lt h2) v₁))
          rw [heq2, max_eq_right hle1, max_eq_right (le_of_lt h1), max_eq_left (le_of_lt h2)]
        · -- u₁ > v₁ and v₂ > u₂
          have hdom : v₁ * u₂ < u₁ * v₂ := zpow_mul_lt_mul h1 h2
          have hlt_c : (u₀.1 (B₁ * A₂)) ^ 2 * c < (u₀.1 (A₁ * B₂)) ^ 2 * c := by
            rwa [hBA_sq, hAB_sq]
          have hlt_sq : (u₀.1 (B₁ * A₂)) ^ 2 < (u₀.1 (A₁ * B₂)) ^ 2 := by
            by_contra hge
            exact not_le_of_gt hlt_c (zpow_mul_le_mul_right (le_of_not_gt hge) c)
          have heq2 : (u₀.1 (A₁ * B₂ + B₁ * A₂)) ^ 2 * c = u₁ * v₂ := by
            rw [Valuation.map_add_eq_of_lt_left _ ((sq_lt_iff _ _).mp hlt_sq), hAB_sq]
          have hle1 : (u₀.1 (A₁ * A₂ + B₁ * B₂ * H.fRat)) ^ 2 ≤ u₁ * v₂ :=
            le_trans hfirst_le (max_le (zpow_mul_le_mul_left (le_of_lt h2) u₁)
              (zpow_mul_le_mul_right (le_of_lt h1) v₂))
          rw [heq2, max_eq_right hle1, max_eq_left (le_of_lt h1), max_eq_right (le_of_lt h2)]
        · -- u₁ > v₁ and u₂ > v₂
          have hdom : v₁ * v₂ < u₁ * u₂ := zpow_mul_lt_mul h1 h2
          have hlt_raw : u₀.1 (B₁ * B₂ * H.fRat) < u₀.1 (A₁ * A₂) :=
            (sq_lt_iff _ _).mp (by rwa [hBB_sq, hAA_sq])
          have heq1 : (u₀.1 (A₁ * A₂ + B₁ * B₂ * H.fRat)) ^ 2 = u₁ * u₂ := by
            rw [Valuation.map_add_eq_of_lt_left _ hlt_raw, hAA_sq]
          have hle2 : (u₀.1 (A₁ * B₂ + B₁ * A₂)) ^ 2 * c ≤ u₁ * u₂ :=
            le_trans hsecond_le (max_le (zpow_mul_le_mul_left (le_of_lt h2) u₁)
              (zpow_mul_le_mul_right (le_of_lt h1) u₂))
          rw [heq1, max_eq_left hle2, max_eq_left (le_of_lt h1), max_eq_left (le_of_lt h2)] }
  refine ⟨V, ⟨?_, ?_⟩⟩
  · intro γ
    by_cases hγ : γ = 0
    · exact ⟨0, by simp [hγ]⟩
    · let k : ℤ := WithZero.log γ
      obtain ⟨r, hr⟩ := u₀.2.1 (WithZero.exp (-m))
      have hπ1 : V (H.ofRat r * H.hyperY) = WithZero.exp 1 := by
        have hmul_ry : H.ofRat r * H.hyperY = H.ofRat 0 + H.ofRat r * H.hyperY := by simp
        change valFun (H.ofRat r * H.hyperY) = WithZero.exp 1
        dsimp only [valFun]
        rw [hmul_ry, H.coordA_ofRat_add_mul_Y, H.coordB_ofRat_add_mul_Y,
          Valuation.map_zero, zero_pow (by decide), hr, exp_npow_eq, ← WithZero.exp_add,
          show ((2 : ℕ) : ℤ) * -m + (2 * m + 1) = 1 by push_cast; ring, max_eq_right zero_le]
      refine ⟨(H.ofRat r * H.hyperY) ^ k, ?_⟩
      rw [map_zpow₀, hπ1, exp_zpow_eq, mul_one, WithZero.exp_log hγ]
  · intro a ha
    rw [IsScalarTower.algebraMap_apply AlgebraicNumbers (RatFunc AlgebraicNumbers) (HyperField H) a]
    change valFun (H.ofRat (algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers) a)) = 1
    dsimp only [valFun]
    rw [H.coordA_ofRat, H.coordB_ofRat, u₀.2.2 a ha, one_pow, Valuation.map_zero,
      zero_pow (by decide), zero_mul, max_eq_left zero_le]

/-- Unique ramified place at infinity `w_∞ : Place (HyperField H)`. -/
noncomputable def hyperInfPlace : Place (HyperField H) :=
  H.ramifiedQuadValuation infinitePlace (g : ℤ) H.infinitePlace_fRat

theorem hyperInfPlace_apply (z : HyperField H) :
    (H.hyperInfPlace).1 z =
      max ((infinitePlace.1 (H.coordA z)) ^ 2)
        ((infinitePlace.1 (H.coordB z)) ^ 2 * WithZero.exp (2 * (g : ℤ) + 1)) :=
  rfl

/-- Ramified Weierstrass place `w_α : Place (HyperField H)` at a root `α` of `H.poly`. -/
noncomputable def hyperRamPlace (α : AlgebraicNumbers) (hα : H.poly.IsRoot α) :
    Place (HyperField H) :=
  H.ramifiedQuadValuation (finitePlace α) (-1 : ℤ) (by
    simpa [show (2 : ℤ) * (-1 : ℤ) + 1 = -1 by ring] using H.finitePlace_fRat_of_isRoot hα)

theorem hyperRamPlace_apply (α : AlgebraicNumbers) (hα : H.poly.IsRoot α) (z : HyperField H) :
    (H.hyperRamPlace α hα).1 z =
      max (((finitePlace α).1 (H.coordA z)) ^ 2)
        (((finitePlace α).1 (H.coordB z)) ^ 2 * WithZero.exp (-1 : ℤ)) := by
  change max _ (_ * WithZero.exp (2 * (-1 : ℤ) + 1)) = _
  congr 2

/-! ## 5. Polynomial Newton–Hensel square roots & split places `hyperSplitPlace` -/

/-- One step of polynomial Newton–Hensel lifting for `P^2 ≡ f (mod (X - α)^(n + 1))`. -/
noncomputable def henselStep (f : Polynomial AlgebraicNumbers) (α β : AlgebraicNumbers)
    (n : ℕ) (P : Polynomial AlgebraicNumbers) : Polynomial AlgebraicNumbers :=
  let R := (f - P ^ 2) /ₘ ((Polynomial.X - Polynomial.C α) ^ (n + 1))
  P + Polynomial.C (R.eval α / (2 * β)) * (Polynomial.X - Polynomial.C α) ^ (n + 1)

/-- `N`-th Newton–Hensel square-root polynomial `P_N` of `f` around `α` (`f(α) = β^2 ≠ 0`),
satisfying `P_N(α) = β` and `(X - C α)^(N + 1) ∣ (f - P_N^2)`. -/
noncomputable def henselSqrtPoly (f : Polynomial AlgebraicNumbers) (α β : AlgebraicNumbers) :
    ℕ → Polynomial AlgebraicNumbers
  | 0 => Polynomial.C β
  | n + 1 => henselStep f α β n (henselSqrtPoly f α β n)

theorem henselSqrtPoly_spec {f : Polynomial AlgebraicNumbers} {α β : AlgebraicNumbers}
    (hβ0 : β ≠ 0) (hfα : f.eval α = β ^ 2) :
    ∀ n : ℕ, (henselSqrtPoly f α β n).eval α = β ∧
      (Polynomial.X - Polynomial.C α) ^ (n + 1) ∣ f - (henselSqrtPoly f α β n) ^ 2 := by
  intro n
  induction n with
  | zero =>
      refine ⟨by simp [henselSqrtPoly], ?_⟩
      rw [pow_one, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      simp [henselSqrtPoly, hfα]
  | succ n ih =>
      obtain ⟨hev, hdvd⟩ := ih
      let P := henselSqrtPoly f α β n
      have hevP : P.eval α = β := hev
      let M := (Polynomial.X - Polynomial.C α) ^ (n + 1)
      have hM_monic : M.Monic := (Polynomial.monic_X_sub_C α).pow (n + 1)
      let R := (f - P ^ 2) /ₘ M
      have hmod0 : (f - P ^ 2) %ₘ M = 0 :=
        (Polynomial.modByMonic_eq_zero_iff_dvd hM_monic).mpr hdvd
      have hR_eq : f - P ^ 2 = M * R := by
        have hdiv := Polynomial.modByMonic_add_div (f - P ^ 2) M
        rw [hmod0, zero_add] at hdiv
        exact hdiv.symm
      let c := R.eval α / (2 * β)
      have hP_next : henselSqrtPoly f α β (n + 1) = P + Polynomial.C c * M := rfl
      rw [hP_next]
      refine ⟨?_, ?_⟩
      · simp [M, hevP, zero_pow (Nat.succ_ne_zero n)]
      · have h2β : 2 * β ≠ 0 := mul_ne_zero two_ne_zero hβ0
        let Q := R - Polynomial.C (2 * c) * P - Polynomial.C (c ^ 2) * M
        have hdiff : f - (P + Polynomial.C c * M) ^ 2 = M * Q := by
          calc f - (P + Polynomial.C c * M) ^ 2
              = (f - P ^ 2) - 2 * Polynomial.C c * P * M - (Polynomial.C c) ^ 2 * M ^ 2 := by ring
            _ = M * R - 2 * Polynomial.C c * P * M - (Polynomial.C c) ^ 2 * M ^ 2 := by rw [hR_eq]
            _ = M * Q := by
                dsimp [Q]
                simp only [map_mul, map_pow, map_ofNat]
                ring
        have hQ_root : Polynomial.X - Polynomial.C α ∣ Q := by
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
          dsimp [Q, M]
          simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X, sub_self, zero_pow (Nat.succ_ne_zero n),
            mul_zero, hevP]
          dsimp [c]
          field_simp [h2β]
          ring
        obtain ⟨Q₁, hQ₁⟩ := hQ_root
        refine ⟨Q₁, ?_⟩
        rw [hdiff, hQ₁]
        dsimp [M]
        rw [pow_succ]
        ring

theorem henselSqrtPoly_sub_dvd (f : Polynomial AlgebraicNumbers) (α β : AlgebraicNumbers) :
    ∀ {n m : ℕ}, n ≤ m →
      (Polynomial.X - Polynomial.C α) ^ (n + 1) ∣
        henselSqrtPoly f α β m - henselSqrtPoly f α β n := by
  intro n m hnm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  clear hnm
  induction k with
  | zero => simp
  | succ k ih =>
      have hstep : henselSqrtPoly f α β (n + k + 1) - henselSqrtPoly f α β (n + k) =
          Polynomial.C (((f - (henselSqrtPoly f α β (n + k)) ^ 2) /ₘ
            ((Polynomial.X - Polynomial.C α) ^ (n + k + 1))).eval α / (2 * β)) *
            (Polynomial.X - Polynomial.C α) ^ (n + k + 1) := by
        change henselStep f α β (n + k) _ - _ = _
        dsimp [henselStep]
        ring
      have hdvd_step : (Polynomial.X - Polynomial.C α) ^ (n + 1) ∣
          henselSqrtPoly f α β (n + k + 1) - henselSqrtPoly f α β (n + k) := by
        rw [hstep]
        refine dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
      have hsplit : henselSqrtPoly f α β (n + (k + 1)) - henselSqrtPoly f α β n =
          (henselSqrtPoly f α β (n + k + 1) - henselSqrtPoly f α β (n + k)) +
            (henselSqrtPoly f α β (n + k) - henselSqrtPoly f α β n) := by
        rw [show n + (k + 1) = n + k + 1 by omega]; ring
      rw [hsplit]
      exact dvd_add hdvd_step ih

theorem finitePlace_poly_le_of_pow_dvd {α : AlgebraicNumbers} {P : Polynomial AlgebraicNumbers}
    {m : ℕ} (hdvd : (Polynomial.X - Polynomial.C α) ^ m ∣ P) :
    (finitePlace α).1 (algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) P) ≤
      WithZero.exp (-(m : ℤ)) := by
  obtain ⟨Q, rfl⟩ := hdvd
  change (linearSpectrum α).valuation (RatFunc AlgebraicNumbers) _ ≤ _
  rw [map_mul, map_pow, Valuation.map_mul, map_pow, linearSpectrum_valuation_X_sub_C, exp_npow_eq]
  have hQ : (linearSpectrum α).valuation (RatFunc AlgebraicNumbers)
      (algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) Q) ≤ 1 :=
    HeightOneSpectrum.valuation_le_one (linearSpectrum α) Q
  calc WithZero.exp ((m : ℤ) * -1) *
          (linearSpectrum α).valuation (RatFunc AlgebraicNumbers)
            (algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) Q)
      ≤ WithZero.exp ((m : ℤ) * -1) * 1 := zpow_mul_le_mul_left hQ _
    _ = WithZero.exp (-(m : ℤ)) := by rw [mul_one, mul_neg_one]

/-- Key stabilization lemma for Newton–Hensel approximations at a non-root `f(α) = β^2 ≠ 0`:
for every `z ≠ 0` in `HyperField H`, there exists `N` such that
`v_α(b) * exp(-(N + 1)) < v_α(a + b P_N)`. -/
theorem exists_hensel_stabilization {α β : AlgebraicNumbers}
    (hβ0 : β ≠ 0) (hfα : H.poly.eval α = β ^ 2) {z : HyperField H} (hz : z ≠ 0) :
    ∃ N : ℕ,
      (finitePlace α).1 (H.coordB z) * WithZero.exp (-((N : ℤ) + 1)) <
        (finitePlace α).1
          (H.coordA z + H.coordB z *
            algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
              (henselSqrtPoly H.poly α β N)) := by
  let a := H.coordA z
  let b := H.coordB z
  have hnorm_ne : H.hyperNorm z ≠ 0 := (H.hyperNorm_eq_zero_iff z).not.mpr hz
  have hv_norm_ne : (finitePlace α).1 (H.hyperNorm z) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr hnorm_ne
  let k_norm : ℤ := WithZero.log ((finitePlace α).1 (H.hyperNorm z))
  have hv_norm : (finitePlace α).1 (H.hyperNorm z) = WithZero.exp k_norm :=
    (WithZero.exp_log hv_norm_ne).symm
  by_contra hno
  push Not at hno
  let M : ℤᵐ⁰ := max ((finitePlace α).1 a) (max ((finitePlace α).1 b) 1)
  have hM_ne : M ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_of_le_right (le_max_right _ _)))
  let kM : ℤ := WithZero.log M
  have hM_exp : M = WithZero.exp kM := (WithZero.exp_log hM_ne).symm
  let N : ℕ := (2 * kM - k_norm + 2).toNat
  have hN_gt : 2 * kM - (N : ℤ) - 1 < k_norm := by omega
  let P_N := algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
    (henselSqrtPoly H.poly α β N)
  have hP_le1 : (finitePlace α).1 P_N ≤ 1 :=
    HeightOneSpectrum.valuation_le_one (linearSpectrum α) _
  have hle_N : (finitePlace α).1 (a + b * P_N) ≤
      (finitePlace α).1 b * WithZero.exp (-((N : ℤ) + 1)) := hno N
  have hminus_le : (finitePlace α).1 (a - b * P_N) ≤ M := by
    refine le_trans ((finitePlace α).1.map_sub a (b * P_N)) (max_le (le_max_left _ _) ?_)
    rw [Valuation.map_mul]
    calc (finitePlace α).1 b * (finitePlace α).1 P_N
        ≤ (finitePlace α).1 b * 1 := zpow_mul_le_mul_left hP_le1 _
      _ = (finitePlace α).1 b := mul_one _
      _ ≤ M := le_max_of_le_right (le_max_left _ _)
  have hb_le_M : (finitePlace α).1 b ≤ M := le_max_of_le_right (le_max_left _ _)
  have hf_sub_P : (finitePlace α).1 (H.fRat - P_N ^ 2) ≤ WithZero.exp (-((N : ℤ) + 1)) := by
    have hmap : H.fRat - P_N ^ 2 =
        algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
          (H.poly - (henselSqrtPoly H.poly α β N) ^ 2) := by
      simp [fRat, P_N]
    rw [hmap]
    simpa [Nat.cast_add] using
      finitePlace_poly_le_of_pow_dvd (henselSqrtPoly_spec hβ0 hfα N).2
  have hid : H.hyperNorm z = (a + b * P_N) * (a - b * P_N) - b ^ 2 * (H.fRat - P_N ^ 2) := by
    dsimp [hyperNorm, a, b]; ring
  have hbound : (finitePlace α).1 (H.hyperNorm z) ≤ M ^ 2 * WithZero.exp (-((N : ℤ) + 1)) := by
    rw [hid]
    refine le_trans ((finitePlace α).1.map_sub _ _) (max_le ?_ ?_)
    · rw [Valuation.map_mul]
      calc (finitePlace α).1 (a + b * P_N) * (finitePlace α).1 (a - b * P_N)
          ≤ ((finitePlace α).1 b * WithZero.exp (-((N : ℤ) + 1))) * M :=
            mul_le_mul' hle_N hminus_le
        _ ≤ (M * WithZero.exp (-((N : ℤ) + 1))) * M :=
            zpow_mul_le_mul_right (zpow_mul_le_mul_right hb_le_M _) M
        _ = M ^ 2 * WithZero.exp (-((N : ℤ) + 1)) := by rw [sq]; ac_rfl
    · rw [Valuation.map_mul, map_pow]
      exact mul_le_mul' (sq_mono_zpow hb_le_M) hf_sub_P
  rw [hv_norm, hM_exp, exp_npow_eq, ← WithZero.exp_add, WithZero.exp_le_exp] at hbound
  omega

/-- Underlying function of the split valuation `w_{α, β}` (`f(α) = β^2 ≠ 0`). -/
noncomputable def splitValFun (α β : AlgebraicNumbers)
    (hβ0 : β ≠ 0) (hfα : H.poly.eval α = β ^ 2) (z : HyperField H) : ℤᵐ⁰ :=
  if hz : z = 0 then 0
  else
    let N := Nat.find (H.exists_hensel_stabilization hβ0 hfα hz)
    (finitePlace α).1
      (H.coordA z + H.coordB z *
        algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
          (henselSqrtPoly H.poly α β N))

theorem splitValFun_eq_of_threshold {α β : AlgebraicNumbers}
    (hβ0 : β ≠ 0) (hfα : H.poly.eval α = β ^ 2) {z : HyperField H} (hz : z ≠ 0)
    {N : ℕ}
    (hN : (finitePlace α).1 (H.coordB z) * WithZero.exp (-((N : ℤ) + 1)) <
      (finitePlace α).1
        (H.coordA z + H.coordB z *
          algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
            (henselSqrtPoly H.poly α β N))) :
    H.splitValFun α β hβ0 hfα z =
      (finitePlace α).1
        (H.coordA z + H.coordB z *
          algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
            (henselSqrtPoly H.poly α β N)) := by
  simp only [splitValFun, hz, ↓reduceDIte]
  let N₀ := Nat.find (H.exists_hensel_stabilization hβ0 hfα hz)
  have hN₀ : (finitePlace α).1 (H.coordB z) * WithZero.exp (-((N₀ : ℤ) + 1)) <
      (finitePlace α).1
        (H.coordA z + H.coordB z *
          algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
            (henselSqrtPoly H.poly α β N₀)) :=
    Nat.find_spec (H.exists_hensel_stabilization hβ0 hfα hz)
  have hcompare : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ →
      (finitePlace α).1 (H.coordB z) * WithZero.exp (-((m₁ : ℤ) + 1)) <
        (finitePlace α).1
          (H.coordA z + H.coordB z *
            algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
              (henselSqrtPoly H.poly α β m₁)) →
      (finitePlace α).1
        (H.coordA z + H.coordB z *
          algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
            (henselSqrtPoly H.poly α β m₂)) =
      (finitePlace α).1
        (H.coordA z + H.coordB z *
          algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
            (henselSqrtPoly H.poly α β m₁)) := by
    intro m₁ m₂ hle hm₁
    let P₁ := algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
      (henselSqrtPoly H.poly α β m₁)
    let P₂ := algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
      (henselSqrtPoly H.poly α β m₂)
    have hsub : H.coordA z + H.coordB z * P₂ =
        (H.coordA z + H.coordB z * P₁) + H.coordB z * (P₂ - P₁) := by ring
    have hdvd_diff : (finitePlace α).1 (P₂ - P₁) ≤ WithZero.exp (-((m₁ : ℤ) + 1)) := by
      have hmap : P₂ - P₁ = algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
          (henselSqrtPoly H.poly α β m₂ - henselSqrtPoly H.poly α β m₁) := by
        simp [P₁, P₂]
      rw [hmap]
      simpa [Nat.cast_add] using finitePlace_poly_le_of_pow_dvd
        (henselSqrtPoly_sub_dvd H.poly α β hle)
    have hlt_diff : (finitePlace α).1 (H.coordB z * (P₂ - P₁)) <
        (finitePlace α).1 (H.coordA z + H.coordB z * P₁) := by
      rw [Valuation.map_mul]
      exact lt_of_le_of_lt (zpow_mul_le_mul_left hdvd_diff _) hm₁
    rw [hsub, Valuation.map_add_eq_of_lt_left _ hlt_diff]
  rcases le_total N₀ N with hle | hle
  · exact (hcompare hle hN₀).symm
  · exact hcompare hle hN

theorem splitValFun_eventually_eq {α β : AlgebraicNumbers}
    (hβ0 : β ≠ 0) (hfα : H.poly.eval α = β ^ 2) (z : HyperField H) :
    ∃ M : ℕ, ∀ N ≥ M,
      H.splitValFun α β hβ0 hfα z =
        (finitePlace α).1
          (H.coordA z + H.coordB z *
            algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
              (henselSqrtPoly H.poly α β N)) ∧
        (z ≠ 0 →
          (finitePlace α).1 (H.coordB z) * WithZero.exp (-((N : ℤ) + 1)) <
            H.splitValFun α β hβ0 hfα z) := by
  by_cases hz : z = 0
  · refine ⟨0, fun N _ => ?_⟩
    subst hz
    simp [splitValFun]
  · obtain ⟨M, hM⟩ := H.exists_hensel_stabilization hβ0 hfα hz
    have hvalM := H.splitValFun_eq_of_threshold hβ0 hfα hz hM
    refine ⟨M, fun N hMN => ?_⟩
    have hexp_le : WithZero.exp (-((N : ℤ) + 1)) ≤ WithZero.exp (-((M : ℤ) + 1)) := by
      rw [WithZero.exp_le_exp]; omega
    let P_M := algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
      (henselSqrtPoly H.poly α β M)
    let P_N := algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
      (henselSqrtPoly H.poly α β N)
    have hsub : H.coordA z + H.coordB z * P_N =
        (H.coordA z + H.coordB z * P_M) + H.coordB z * (P_N - P_M) := by ring
    have hdvd_diff : (finitePlace α).1 (P_N - P_M) ≤ WithZero.exp (-((M : ℤ) + 1)) := by
      have hmap : P_N - P_M = algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
          (henselSqrtPoly H.poly α β N - henselSqrtPoly H.poly α β M) := by simp [P_M, P_N]
      rw [hmap]
      simpa [Nat.cast_add] using finitePlace_poly_le_of_pow_dvd
        (henselSqrtPoly_sub_dvd H.poly α β hMN)
    have hlt_diff : (finitePlace α).1 (H.coordB z * (P_N - P_M)) <
        (finitePlace α).1 (H.coordA z + H.coordB z * P_M) := by
      rw [Valuation.map_mul]
      exact lt_of_le_of_lt (zpow_mul_le_mul_left hdvd_diff _) hM
    have heq_N : (finitePlace α).1 (H.coordA z + H.coordB z * P_N) =
        (finitePlace α).1 (H.coordA z + H.coordB z * P_M) := by
      rw [hsub, Valuation.map_add_eq_of_lt_left _ hlt_diff]
    have hN_thresh : (finitePlace α).1 (H.coordB z) * WithZero.exp (-((N : ℤ) + 1)) <
        (finitePlace α).1 (H.coordA z + H.coordB z * P_N) := by
      rw [heq_N]
      exact lt_of_le_of_lt (zpow_mul_le_mul_left hexp_le _) hM
    refine ⟨hvalM.trans heq_N.symm, fun _ => ?_⟩
    rw [hvalM]
    exact lt_of_le_of_lt (zpow_mul_le_mul_left hexp_le _) hM

/-- Split place `w_{α, β} : Place (HyperField H)` at a non-root `α` with `f(α) = β^2 ≠ 0`. -/
noncomputable def hyperSplitPlace (α β : AlgebraicNumbers)
    (hβ0 : β ≠ 0) (hfα : H.poly.eval α = β ^ 2) :
    Place (HyperField H) := by
  let V : Valuation (HyperField H) ℤᵐ⁰ :=
    { toFun := H.splitValFun α β hβ0 hfα
      map_zero' := by simp [splitValFun]
      map_one' := by
        obtain ⟨M, hM⟩ := H.splitValFun_eventually_eq hβ0 hfα 1
        rw [(hM M le_rfl).1]
        have h1 : (1 : HyperField H) = H.ofRat 1 := (map_one H.ofRat).symm
        rw [h1, H.coordA_ofRat, H.coordB_ofRat, zero_mul, add_zero, Valuation.map_one]
      map_add_le_max' := fun z₁ z₂ => by
        obtain ⟨M₁, hM₁⟩ := H.splitValFun_eventually_eq hβ0 hfα z₁
        obtain ⟨M₂, hM₂⟩ := H.splitValFun_eventually_eq hβ0 hfα z₂
        obtain ⟨M₃, hM₃⟩ := H.splitValFun_eventually_eq hβ0 hfα (z₁ + z₂)
        let N := max M₁ (max M₂ M₃)
        rw [(hM₃ N (le_max_of_le_right (le_max_right _ _))).1,
            (hM₁ N (le_max_left _ _)).1,
            (hM₂ N (le_max_of_le_right (le_max_left _ _))).1]
        let P_N := algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
          (henselSqrtPoly H.poly α β N)
        have hadd : H.coordA (z₁ + z₂) + H.coordB (z₁ + z₂) * P_N =
            (H.coordA z₁ + H.coordB z₁ * P_N) + (H.coordA z₂ + H.coordB z₂ * P_N) := by
          rw [map_add, map_add]; ring
        rw [hadd]
        exact (finitePlace α).1.map_add _ _
      map_mul' := fun z₁ z₂ => by
        by_cases hz₁ : z₁ = 0
        · simp [hz₁, splitValFun]
        by_cases hz₂ : z₂ = 0
        · simp [hz₂, splitValFun]
        have hz12 : z₁ * z₂ ≠ 0 := mul_ne_zero hz₁ hz₂
        obtain ⟨M₁, hM₁⟩ := H.splitValFun_eventually_eq hβ0 hfα z₁
        obtain ⟨M₂, hM₂⟩ := H.splitValFun_eventually_eq hβ0 hfα z₂
        obtain ⟨M₃, hM₃⟩ := H.splitValFun_eventually_eq hβ0 hfα (z₁ * z₂)
        have hv12_ne : H.splitValFun α β hβ0 hfα (z₁ * z₂) ≠ 0 := by
          have hgt := (hM₃ M₃ le_rfl).2 hz12
          exact ne_of_gt (lt_of_le_of_lt zero_le hgt)
        let k12 : ℤ := WithZero.log (H.splitValFun α β hβ0 hfα (z₁ * z₂))
        have hv12_exp : H.splitValFun α β hβ0 hfα (z₁ * z₂) = WithZero.exp k12 :=
          (WithZero.exp_log hv12_ne).symm
        let Bprod : ℤᵐ⁰ := max ((finitePlace α).1 (H.coordB z₁ * H.coordB z₂)) 1
        have hBp_ne : Bprod ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
        let kB : ℤ := WithZero.log Bprod
        have hBp_exp : Bprod = WithZero.exp kB := (WithZero.exp_log hBp_ne).symm
        let N : ℕ := max (max M₁ (max M₂ M₃)) (kB - k12 + 2).toNat
        have hN₁ : M₁ ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
        have hN₂ : M₂ ≤ N := le_trans (le_max_of_le_right (le_max_left _ _)) (le_max_left _ _)
        have hN₃ : M₃ ≤ N := le_trans (le_max_of_le_right (le_max_right _ _)) (le_max_left _ _)
        have hN_k : kB - ((N : ℤ) + 1) < k12 := by
          have hge : (kB - k12 + 2).toNat ≤ N := le_max_right _ _
          omega
        let P_N := algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
          (henselSqrtPoly H.poly α β N)
        have hmul_id : H.coordA (z₁ * z₂) + H.coordB (z₁ * z₂) * P_N =
            (H.coordA z₁ + H.coordB z₁ * P_N) * (H.coordA z₂ + H.coordB z₂ * P_N) +
              (H.coordB z₁ * H.coordB z₂) * (H.fRat - P_N ^ 2) := by
          rw [H.coordA_mul, H.coordB_mul]; ring
        have hf_err : (finitePlace α).1 (H.fRat - P_N ^ 2) ≤ WithZero.exp (-((N : ℤ) + 1)) := by
          have hmap : H.fRat - P_N ^ 2 =
              algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
                (H.poly - (henselSqrtPoly H.poly α β N) ^ 2) := by simp [fRat, P_N]
          rw [hmap]
          simpa [Nat.cast_add] using
            finitePlace_poly_le_of_pow_dvd (henselSqrtPoly_spec hβ0 hfα N).2
        have herr_lt : (finitePlace α).1 ((H.coordB z₁ * H.coordB z₂) * (H.fRat - P_N ^ 2)) <
            H.splitValFun α β hβ0 hfα (z₁ * z₂) := by
          rw [Valuation.map_mul]
          have hleB : (finitePlace α).1 (H.coordB z₁ * H.coordB z₂) ≤ Bprod := le_max_left _ _
          refine lt_of_le_of_lt (mul_le_mul' hleB hf_err) ?_
          rw [hBp_exp, hv12_exp, ← WithZero.exp_add, WithZero.exp_lt_exp]
          exact hN_k
        rw [(hM₁ N hN₁).1, (hM₂ N hN₂).1]
        have hlhs := (hM₃ N hN₃).1
        rw [hlhs] at herr_lt ⊢
        have hprod_eq : (finitePlace α).1 (H.coordA (z₁ * z₂) + H.coordB (z₁ * z₂) * P_N) =
            (finitePlace α).1
              ((H.coordA z₁ + H.coordB z₁ * P_N) * (H.coordA z₂ + H.coordB z₂ * P_N)) := by
          have hsub : (H.coordA z₁ + H.coordB z₁ * P_N) * (H.coordA z₂ + H.coordB z₂ * P_N) =
              (H.coordA (z₁ * z₂) + H.coordB (z₁ * z₂) * P_N) -
                (H.coordB z₁ * H.coordB z₂) * (H.fRat - P_N ^ 2) := by
            rw [hmul_id]; ring
          conv_rhs => rw [hsub]
          exact (Valuation.map_sub_eq_of_lt_left _ herr_lt).symm
        rw [hprod_eq, Valuation.map_mul] }
  refine ⟨V, ⟨?_, ?_⟩⟩
  · intro γ
    by_cases hγ : γ = 0
    · exact ⟨0, by simp [hγ]⟩
    · obtain ⟨r, hr⟩ := (finitePlace α).2.1 γ
      refine ⟨H.ofRat r, ?_⟩
      obtain ⟨M, hM⟩ := H.splitValFun_eventually_eq hβ0 hfα (H.ofRat r)
      change H.splitValFun α β hβ0 hfα (H.ofRat r) = γ
      rw [(hM M le_rfl).1, H.coordA_ofRat, H.coordB_ofRat, zero_mul, add_zero, hr]
  · intro a ha
    rw [IsScalarTower.algebraMap_apply AlgebraicNumbers (RatFunc AlgebraicNumbers) (HyperField H) a]
    obtain ⟨M, hM⟩ := H.splitValFun_eventually_eq hβ0 hfα
      (H.ofRat (algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers) a))
    change H.splitValFun α β hβ0 hfα _ = 1
    rw [(hM M le_rfl).1, H.coordA_ofRat, H.coordB_ofRat, zero_mul, add_zero]
    exact (finitePlace α).2.2 a ha

theorem hyperSplitPlace_ofRat {α β : AlgebraicNumbers}
    (hβ0 : β ≠ 0) (hfα : H.poly.eval α = β ^ 2) (r : RatFunc AlgebraicNumbers) :
    (H.hyperSplitPlace α β hβ0 hfα).1 (H.ofRat r) = (finitePlace α).1 r := by
  obtain ⟨M, hM⟩ := H.splitValFun_eventually_eq hβ0 hfα (H.ofRat r)
  change H.splitValFun α β hβ0 hfα (H.ofRat r) = _
  rw [(hM M le_rfl).1, H.coordA_ofRat, H.coordB_ofRat, zero_mul, add_zero]

theorem hyperSplitPlace_sub_hensel_le {α β : AlgebraicNumbers}
    (hβ0 : β ≠ 0) (hfα : H.poly.eval α = β ^ 2) (N : ℕ) :
    (H.hyperSplitPlace α β hβ0 hfα).1
      (H.hyperY - H.ofPoly (henselSqrtPoly H.poly α β N)) ≤
      WithZero.exp (-((N : ℤ) + 1)) := by
  let z := H.hyperY - H.ofPoly (henselSqrtPoly H.poly α β N)
  obtain ⟨M, hM⟩ := H.splitValFun_eventually_eq hβ0 hfα z
  let K := max M N
  change H.splitValFun α β hβ0 hfα z ≤ _
  rw [(hM K (le_max_left M N)).1]
  have hz_eq : z =
      H.ofRat (-algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
        (henselSqrtPoly H.poly α β N)) + H.ofRat 1 * H.hyperY := by
    dsimp only [z, ofPoly]
    rw [map_neg, map_one, one_mul]
    ring
  have hA : H.coordA z = -algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
      (henselSqrtPoly H.poly α β N) := by
    rw [hz_eq, H.coordA_ofRat_add_mul_Y]
  have hB : H.coordB z = 1 := by
    rw [hz_eq, H.coordB_ofRat_add_mul_Y]
  rw [hA, hB, one_mul]
  have hmap : -algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
        (henselSqrtPoly H.poly α β N) +
      algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
        (henselSqrtPoly H.poly α β K) =
      algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
        (henselSqrtPoly H.poly α β K - henselSqrtPoly H.poly α β N) := by
    simp [sub_eq_add_neg, add_comm]
  rw [hmap]
  simpa [Nat.cast_add] using finitePlace_poly_le_of_pow_dvd
    (henselSqrtPoly_sub_dvd H.poly α β (le_max_right M N))

theorem hyperSplitPlace_sub_beta_lt_one {α β : AlgebraicNumbers}
    (hβ0 : β ≠ 0) (hfα : H.poly.eval α = β ^ 2) :
    (H.hyperSplitPlace α β hβ0 hfα).1
      (H.hyperY - algebraMap AlgebraicNumbers (HyperField H) β) < 1 := by
  have heq : algebraMap AlgebraicNumbers (HyperField H) β =
      H.ofPoly (henselSqrtPoly H.poly α β 0) := rfl
  rw [heq]
  refine lt_of_le_of_lt (H.hyperSplitPlace_sub_hensel_le hβ0 hfα 0) ?_
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
  omega

/-! ## 6. Complete Ostrowski–Hensel classification of `Place (HyperField H)` -/

/-- **Complete Ostrowski–Hensel Place Classification on `HyperField H`**:
every `w : Place (HyperField H)` is equal to `H.hyperInfPlace`, `H.hyperRamPlace α hα` for a root
`α` of `H.poly`, or `H.hyperSplitPlace α β hβ0 hfα` for a non-root `α` with `H.poly.eval α = β^2`. -/
theorem hyperPlace_classification (w : Place (HyperField H)) :
    w = H.hyperInfPlace ∨
      (∃ (α : AlgebraicNumbers) (hα : H.poly.IsRoot α), w = H.hyperRamPlace α hα) ∨
      (∃ (α β : AlgebraicNumbers) (hβ0 : β ≠ 0) (hfα : H.poly.eval α = β ^ 2),
        w = H.hyperSplitPlace α β hβ0 hfα) := by
  let v₀ : Valuation (RatFunc AlgebraicNumbers) ℤᵐ⁰ := w.1.comap H.ofRat
  have hv₀_const : ∀ a : AlgebraicNumbers, a ≠ 0 →
      v₀ (algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers) a) = 1 :=
    fun a ha => w.2.2 a ha
  have hv₀_nontriv : ∃ r : RatFunc AlgebraicNumbers, r ≠ 0 ∧ v₀ r ≠ 1 := by
    by_contra htriv
    push Not at htriv
    have hwy : w.1 H.hyperY = 1 := by
      have hsq : (w.1 H.hyperY) ^ 2 = 1 := by
        rw [← map_pow, H.hyperY_sq]
        exact htriv H.fRat H.fRat_ne_zero
      have hy_ne : w.1 H.hyperY ≠ 0 := by
        intro h0; rw [h0, zero_pow (by decide)] at hsq; exact zero_ne_one hsq
      let ky : ℤ := WithZero.log (w.1 H.hyperY)
      have hye : w.1 H.hyperY = WithZero.exp ky := (WithZero.exp_log hy_ne).symm
      rw [hye, exp_npow_eq, ← WithZero.exp_zero, WithZero.exp_inj] at hsq
      have hky0 : ky = 0 := by omega
      rw [hye, hky0, WithZero.exp_zero]
    have hle1 : ∀ z : HyperField H, w.1 z ≤ 1 := by
      intro z
      rw [H.hyper_decomp z]
      refine le_trans (w.1.map_add _ _) (max_le ?_ ?_)
      · by_cases ha : H.coordA z = 0
        · simp [ha]
        · exact le_of_eq (htriv (H.coordA z) ha)
      · rw [Valuation.map_mul, hwy, mul_one]
        by_cases hb : H.coordB z = 0
        · simp [hb]
        · exact le_of_eq (htriv (H.coordB z) hb)
    obtain ⟨u, hu⟩ := w.2.1 (WithZero.exp (1 : ℤ))
    have h1 := hle1 u
    rw [hu, ← WithZero.exp_zero, WithZero.exp_le_exp] at h1
    omega
  rcases ratFunc_valuation_eq_pow_infinite_or_finite v₀ hv₀_const hv₀_nontriv with
    ⟨e, he_pos, hpow⟩ | ⟨α, e, he_pos, hpow⟩
  · -- Infinite place branch
    left
    have hwy_sq : (w.1 H.hyperY) ^ 2 = WithZero.exp ((e : ℤ) * (2 * (g : ℤ) + 1)) := by
      rw [← map_pow, H.hyperY_sq]
      change v₀ H.fRat = _
      rw [hpow H.fRat, H.infinitePlace_fRat, exp_npow_eq]
    have hwy_ne : w.1 H.hyperY ≠ 0 := by
      intro h0; rw [h0, zero_pow (by decide)] at hwy_sq
      exact @WithZero.exp_ne_zero ℤ _ hwy_sq.symm
    let ky : ℤ := WithZero.log (w.1 H.hyperY)
    have hwy_exp : w.1 H.hyperY = WithZero.exp ky := (WithZero.exp_log hwy_ne).symm
    rw [hwy_exp, exp_npow_eq, WithZero.exp_inj] at hwy_sq
    push_cast at hwy_sq
    have he_even : 2 ∣ (e : ℤ) := by
      have hdvd : 2 ∣ (e : ℤ) * (2 * (g : ℤ) + 1) := ⟨ky, by linarith⟩
      rcases Int.even_or_odd (e : ℤ) with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨m, by linarith⟩
      · exfalso
        rcases hdvd with ⟨q, hq⟩
        have hring : (e : ℤ) * (2 * (g : ℤ) + 1) =
            2 * (2 * m * (g : ℤ) + m + (g : ℤ)) + 1 := by
          rw [hm]; ring
        have heq_odd : 2 * q = 2 * (2 * m * (g : ℤ) + m + (g : ℤ)) + 1 :=
          hq.symm.trans hring
        omega
    obtain ⟨m_e, hm_e⟩ := he_even
    have hm_pos : 0 < m_e := by omega
    have hky_eq : ky = m_e * (2 * (g : ℤ) + 1) := by nlinarith
    have hw_formula : ∀ z : HyperField H,
        w.1 z = ((H.hyperInfPlace).1 z) ^ m_e.toNat := by
      intro z
      have hme_nat : (m_e.toNat : ℤ) = m_e := Int.toNat_of_nonneg (le_of_lt hm_pos)
      have he_eq : e = 2 * m_e.toNat := by omega
      have hA_val : w.1 (H.ofRat (H.coordA z)) = ((infinitePlace.1 (H.coordA z)) ^ 2) ^ m_e.toNat := by
        change v₀ (H.coordA z) = _
        rw [hpow, he_eq, pow_mul]
      have hB_val : w.1 (H.ofRat (H.coordB z) * H.hyperY) =
          ((infinitePlace.1 (H.coordB z)) ^ 2 * WithZero.exp (2 * (g : ℤ) + 1)) ^ m_e.toNat := by
        rw [Valuation.map_mul]
        change v₀ (H.coordB z) * w.1 H.hyperY = _
        rw [hpow, he_eq, pow_mul, hwy_exp, hky_eq, mul_pow, exp_npow_eq, hme_nat]
      have hne_ab : w.1 (H.ofRat (H.coordA z)) = w.1 (H.ofRat (H.coordB z) * H.hyperY) →
          w.1 (H.ofRat (H.coordA z)) = 0 ∧ w.1 (H.ofRat (H.coordB z) * H.hyperY) = 0 := by
        intro heq
        rw [hA_val, hB_val] at heq
        have hbase_eq : (infinitePlace.1 (H.coordA z)) ^ 2 =
            (infinitePlace.1 (H.coordB z)) ^ 2 * WithZero.exp (2 * (g : ℤ) + 1) := by
          by_cases h1 : (infinitePlace.1 (H.coordA z)) ^ 2 = 0
          · rw [h1, zero_pow (by omega)] at heq
            rw [h1, zpow_pow_eq_zero heq.symm]
          · have h2 : (infinitePlace.1 (H.coordB z)) ^ 2 * WithZero.exp (2 * (g : ℤ) + 1) ≠ 0 := by
              intro hz2; rw [hz2, zero_pow (by omega)] at heq
              exact h1 (zpow_pow_eq_zero heq)
            rw [← WithZero.exp_log h1, ← WithZero.exp_log h2, exp_npow_eq, exp_npow_eq,
              WithZero.exp_inj] at heq
            have hlog : WithZero.log ((infinitePlace.1 (H.coordA z)) ^ 2) =
                WithZero.log ((infinitePlace.1 (H.coordB z)) ^ 2 * WithZero.exp (2 * (g : ℤ) + 1)) := by
              nlinarith
            rw [← WithZero.exp_log h1, ← WithZero.exp_log h2, hlog]
        have hp0 : (infinitePlace.1 (H.coordA z)) ^ 2 = 0 := by
          by_contra h1
          have h2 : (infinitePlace.1 (H.coordB z)) ≠ 0 := by
            intro hb0
            have h0 : (infinitePlace.1 (H.coordA z)) ^ 2 = 0 := by
              rw [hb0, zero_pow (by decide), zero_mul] at hbase_eq
              exact hbase_eq
            exact h1 h0
          have h1' : (infinitePlace.1 (H.coordA z)) ≠ 0 := fun ha0 =>
            h1 (by rw [ha0, zero_pow (by decide)])
          rw [← WithZero.exp_log h1', ← WithZero.exp_log h2, exp_npow_eq, exp_npow_eq,
            ← WithZero.exp_add, WithZero.exp_inj] at hbase_eq
          push_cast at hbase_eq
          omega
        rw [hA_val, hB_val, ← hbase_eq, hp0, zero_pow (by omega)]
        exact ⟨rfl, rfl⟩
      conv_lhs => rw [H.hyper_decomp z]
      rw [H.hyperInfPlace_apply]
      rcases lt_trichotomy (w.1 (H.ofRat (H.coordA z)))
        (w.1 (H.ofRat (H.coordB z) * H.hyperY)) with hlt | heq | hgt
      · rw [Valuation.map_add_eq_of_lt_right _ hlt, hB_val]
        have hle : ((infinitePlace.1 (H.coordA z)) ^ 2) ≤
            (infinitePlace.1 (H.coordB z)) ^ 2 * WithZero.exp (2 * (g : ℤ) + 1) := by
          by_contra hgt'
          have hpow_le : ((infinitePlace.1 (H.coordB z)) ^ 2 * WithZero.exp (2 * (g : ℤ) + 1)) ^ m_e.toNat ≤
              ((infinitePlace.1 (H.coordA z)) ^ 2) ^ m_e.toNat :=
            pow_le_pow_left' (le_of_not_ge hgt') m_e.toNat
          rw [← hA_val, ← hB_val] at hpow_le
          exact not_le_of_gt hlt hpow_le
        rw [max_eq_right hle]
      · obtain ⟨h01, h02⟩ := hne_ab heq
        have hA0 : (infinitePlace.1 (H.coordA z)) ^ 2 = 0 :=
          zpow_pow_eq_zero (hA_val.symm.trans h01)
        have hB0 : (infinitePlace.1 (H.coordB z)) ^ 2 * WithZero.exp (2 * (g : ℤ) + 1) = 0 :=
          zpow_pow_eq_zero (hB_val.symm.trans h02)
        have hle0 : w.1 (H.ofRat (H.coordA z) + H.ofRat (H.coordB z) * H.hyperY) ≤ 0 :=
          le_trans (w.1.map_add _ _) (by rw [h01, h02, max_self])
        rw [le_zero_iff.mp hle0, hA0, hB0, max_self, zero_pow (by omega)]
      · rw [Valuation.map_add_eq_of_lt_left _ hgt, hA_val]
        have hle : (infinitePlace.1 (H.coordB z)) ^ 2 * WithZero.exp (2 * (g : ℤ) + 1) ≤
            (infinitePlace.1 (H.coordA z)) ^ 2 := by
          by_contra hgt'
          have hpow_le := pow_le_pow_left' (le_of_not_ge hgt') m_e.toNat
          rw [← hA_val, ← hB_val] at hpow_le
          exact not_le_of_gt hgt hpow_le
        rw [max_eq_left hle]
    obtain ⟨u, hu⟩ := w.2.1 (WithZero.exp (1 : ℤ))
    rw [hw_formula u] at hu
    have hbu_ne : (H.hyperInfPlace).1 u ≠ 0 := by
      intro h0; rw [h0, zero_pow (by omega)] at hu; exact @WithZero.exp_ne_zero ℤ 1 hu.symm
    rw [← WithZero.exp_log hbu_ne, exp_npow_eq, WithZero.exp_inj] at hu
    have hme1 : m_e.toNat = 1 := by
      have hm1 : (m_e.toNat : ℤ) = 1 ∨ (m_e.toNat : ℤ) = -1 := by
        rcases Int.eq_one_or_neg_one_of_mul_eq_one' hu with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact .inl h1
        · exact .inr h2
      omega
    apply Subtype.ext; ext z; rw [hw_formula z, hme1, pow_one]
  · -- Finite place α branch: case split on whether α is a root of H.poly
    by_cases hα : H.poly.IsRoot α
    · -- Ramified finite place
      right; left
      refine ⟨α, hα, ?_⟩
      have hwy_sq : (w.1 H.hyperY) ^ 2 = WithZero.exp (-(e : ℤ)) := by
        rw [← map_pow, H.hyperY_sq]
        change v₀ H.fRat = _
        rw [hpow H.fRat, H.finitePlace_fRat_of_isRoot hα, exp_npow_eq, mul_neg_one]
      have hwy_ne : w.1 H.hyperY ≠ 0 := by
        intro h0; rw [h0, zero_pow (by decide)] at hwy_sq
        exact @WithZero.exp_ne_zero ℤ _ hwy_sq.symm
      let ky : ℤ := WithZero.log (w.1 H.hyperY)
      have hwy_exp : w.1 H.hyperY = WithZero.exp ky := (WithZero.exp_log hwy_ne).symm
      rw [hwy_exp, exp_npow_eq, WithZero.exp_inj] at hwy_sq
      push_cast at hwy_sq
      have hm_e_eq : (e : ℤ) = 2 * (-ky) := by omega
      let m_e : ℕ := (-ky).toNat
      have hm_pos : 0 < m_e := by omega
      have hky_eq : ky = -(m_e : ℤ) := by omega
      have he_eq : e = 2 * m_e := by omega
      have hw_formula : ∀ z : HyperField H,
          w.1 z = ((H.hyperRamPlace α hα).1 z) ^ m_e := by
        intro z
        have hA_val : w.1 (H.ofRat (H.coordA z)) =
            (((finitePlace α).1 (H.coordA z)) ^ 2) ^ m_e := by
          change v₀ (H.coordA z) = _
          rw [hpow, he_eq, pow_mul]
        have hB_val : w.1 (H.ofRat (H.coordB z) * H.hyperY) =
            (((finitePlace α).1 (H.coordB z)) ^ 2 * WithZero.exp (-1 : ℤ)) ^ m_e := by
          rw [Valuation.map_mul]
          change v₀ (H.coordB z) * w.1 H.hyperY = _
          rw [hpow, he_eq, pow_mul, hwy_exp, hky_eq, mul_pow, exp_npow_eq, mul_neg_one]
        have hne_ab : w.1 (H.ofRat (H.coordA z)) = w.1 (H.ofRat (H.coordB z) * H.hyperY) →
            w.1 (H.ofRat (H.coordA z)) = 0 ∧ w.1 (H.ofRat (H.coordB z) * H.hyperY) = 0 := by
          intro heq
          rw [hA_val, hB_val] at heq
          have hbase_eq : ((finitePlace α).1 (H.coordA z)) ^ 2 =
              ((finitePlace α).1 (H.coordB z)) ^ 2 * WithZero.exp (-1 : ℤ) := by
            by_cases h1 : ((finitePlace α).1 (H.coordA z)) ^ 2 = 0
            · rw [h1, zero_pow (Nat.ne_of_gt hm_pos)] at heq
              rw [h1, zpow_pow_eq_zero heq.symm]
            · have h2 : ((finitePlace α).1 (H.coordB z)) ^ 2 * WithZero.exp (-1 : ℤ) ≠ 0 := by
                intro hz2; rw [hz2, zero_pow (Nat.ne_of_gt hm_pos)] at heq
                exact h1 (zpow_pow_eq_zero heq)
              rw [← WithZero.exp_log h1, ← WithZero.exp_log h2, exp_npow_eq, exp_npow_eq,
                WithZero.exp_inj] at heq
              have hlog : WithZero.log (((finitePlace α).1 (H.coordA z)) ^ 2) =
                  WithZero.log (((finitePlace α).1 (H.coordB z)) ^ 2 * WithZero.exp (-1 : ℤ)) := by
                nlinarith
              rw [← WithZero.exp_log h1, ← WithZero.exp_log h2, hlog]
          have hp0 : ((finitePlace α).1 (H.coordA z)) ^ 2 = 0 := by
            by_contra h1
            have h2 : (finitePlace α).1 (H.coordB z) ≠ 0 := by
              intro hb0
              have h0 : ((finitePlace α).1 (H.coordA z)) ^ 2 = 0 := by
                rw [hb0, zero_pow (by decide), zero_mul] at hbase_eq
                exact hbase_eq
              exact h1 h0
            have h1' : (finitePlace α).1 (H.coordA z) ≠ 0 := fun ha0 =>
              h1 (by rw [ha0, zero_pow (by decide)])
            rw [← WithZero.exp_log h1', ← WithZero.exp_log h2, exp_npow_eq, exp_npow_eq,
              ← WithZero.exp_add, WithZero.exp_inj] at hbase_eq
            push_cast at hbase_eq
            omega
          rw [hA_val, hB_val, ← hbase_eq, hp0, zero_pow (Nat.ne_of_gt hm_pos)]
          exact ⟨rfl, rfl⟩
        conv_lhs => rw [H.hyper_decomp z]
        rw [H.hyperRamPlace_apply]
        rcases lt_trichotomy (w.1 (H.ofRat (H.coordA z)))
          (w.1 (H.ofRat (H.coordB z) * H.hyperY)) with hlt | heq | hgt
        · rw [Valuation.map_add_eq_of_lt_right _ hlt, hB_val]
          have hle : ((finitePlace α).1 (H.coordA z)) ^ 2 ≤
              ((finitePlace α).1 (H.coordB z)) ^ 2 * WithZero.exp (-1 : ℤ) := by
            by_contra hgt'
            have hpow_le := pow_le_pow_left' (le_of_not_ge hgt') m_e
            rw [← hA_val, ← hB_val] at hpow_le
            exact not_le_of_gt hlt hpow_le
          rw [max_eq_right hle]
        · obtain ⟨h01, h02⟩ := hne_ab heq
          have hA0 : ((finitePlace α).1 (H.coordA z)) ^ 2 = 0 :=
            zpow_pow_eq_zero (hA_val.symm.trans h01)
          have hB0 : ((finitePlace α).1 (H.coordB z)) ^ 2 * WithZero.exp (-1 : ℤ) = 0 :=
            zpow_pow_eq_zero (hB_val.symm.trans h02)
          have hle0 : w.1 (H.ofRat (H.coordA z) + H.ofRat (H.coordB z) * H.hyperY) ≤ 0 :=
            le_trans (w.1.map_add _ _) (by rw [h01, h02, max_self])
          rw [le_zero_iff.mp hle0, hA0, hB0, max_self, zero_pow (Nat.ne_of_gt hm_pos)]
        · rw [Valuation.map_add_eq_of_lt_left _ hgt, hA_val]
          have hle : ((finitePlace α).1 (H.coordB z)) ^ 2 * WithZero.exp (-1 : ℤ) ≤
              ((finitePlace α).1 (H.coordA z)) ^ 2 := by
            by_contra hgt'
            have hpow_le := pow_le_pow_left' (le_of_not_ge hgt') m_e
            rw [← hA_val, ← hB_val] at hpow_le
            exact not_le_of_gt hgt hpow_le
          rw [max_eq_left hle]
      obtain ⟨u, hu⟩ := w.2.1 (WithZero.exp (1 : ℤ))
      rw [hw_formula u] at hu
      have hbu_ne : (H.hyperRamPlace α hα).1 u ≠ 0 := by
        intro h0; rw [h0, zero_pow (Nat.ne_of_gt hm_pos)] at hu
        exact @WithZero.exp_ne_zero ℤ 1 hu.symm
      rw [← WithZero.exp_log hbu_ne, exp_npow_eq, WithZero.exp_inj] at hu
      have hme1 : m_e = 1 := by
        rcases Int.eq_one_or_neg_one_of_mul_eq_one' hu with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega
      apply Subtype.ext; ext z; rw [hw_formula z, hme1, pow_one]
    · -- Split finite place: H.poly.eval α ≠ 0
      right; right
      have hfα_ne : H.poly.eval α ≠ 0 := hα
      let sqPoly : Polynomial AlgebraicNumbers := Polynomial.X ^ 2 - Polynomial.C (H.poly.eval α)
      have hsq_deg : sqPoly.degree ≠ 0 := by
        rw [Polynomial.degree_X_pow_sub_C (by decide)]; decide
      obtain ⟨β₀, hβ₀_root⟩ := IsAlgClosed.exists_root sqPoly hsq_deg
      have hfα_sq₀ : H.poly.eval α = β₀ ^ 2 := by
        rw [Polynomial.IsRoot.def] at hβ₀_root
        dsimp only [sqPoly] at hβ₀_root
        rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
          sub_eq_zero] at hβ₀_root
        exact hβ₀_root.symm
      have hβ₀_ne : β₀ ≠ 0 := fun h0 => hfα_ne (by simp [hfα_sq₀, h0])
      -- Determine sign ±β₀ selected by w
      have hprod_lt1 : w.1 (H.hyperY - algebraMap AlgebraicNumbers (HyperField H) β₀) *
          w.1 (H.hyperY - algebraMap AlgebraicNumbers (HyperField H) (-β₀)) < 1 := by
        rw [← Valuation.map_mul]
        have hdiff : (H.hyperY - algebraMap AlgebraicNumbers (HyperField H) β₀) *
            (H.hyperY - algebraMap AlgebraicNumbers (HyperField H) (-β₀)) =
            H.ofPoly (H.poly - Polynomial.C (H.poly.eval α)) := by
          rw [map_neg, sub_neg_eq_add]
          calc (H.hyperY - algebraMap AlgebraicNumbers (HyperField H) β₀) *
                  (H.hyperY + algebraMap AlgebraicNumbers (HyperField H) β₀)
              = H.hyperY ^ 2 - (algebraMap AlgebraicNumbers (HyperField H) β₀) ^ 2 := by ring
            _ = H.ofRat H.fRat - algebraMap AlgebraicNumbers (HyperField H) (β₀ ^ 2) := by
                rw [H.hyperY_sq, map_pow]
            _ = H.ofPoly (H.poly - Polynomial.C (H.poly.eval α)) := by
                rw [← hfα_sq₀,
                  IsScalarTower.algebraMap_apply AlgebraicNumbers (RatFunc AlgebraicNumbers) (HyperField H)]
                have hC_eq : algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers) (H.poly.eval α) =
                    algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
                      (Polynomial.C (H.poly.eval α)) := rfl
                rw [hC_eq]
                unfold ofPoly fRat
                rw [map_sub, map_sub]
        rw [hdiff]
        change v₀ (algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
          (H.poly - Polynomial.C (H.poly.eval α))) < 1
        rw [hpow]
        have hdvd1 : Polynomial.X - Polynomial.C α ∣ H.poly - Polynomial.C (H.poly.eval α) := by
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]; simp
        have hle_exp : (finitePlace α).1
            (algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
              (H.poly - Polynomial.C (H.poly.eval α))) ≤ WithZero.exp (-1 : ℤ) := by
          have h1 := finitePlace_poly_le_of_pow_dvd (α := α)
            (P := H.poly - Polynomial.C (H.poly.eval α)) (m := 1) (by rw [pow_one]; exact hdvd1)
          simpa only [Nat.cast_one] using h1
        refine lt_of_le_of_lt (pow_le_pow_left' hle_exp e) ?_
        rw [exp_npow_eq]
        refine lt_of_lt_of_le ?_ (le_of_eq WithZero.exp_zero)
        rw [WithZero.exp_lt_exp]
        omega
      have hone_lt : w.1 (H.hyperY - algebraMap AlgebraicNumbers (HyperField H) β₀) < 1 ∨
          w.1 (H.hyperY - algebraMap AlgebraicNumbers (HyperField H) (-β₀)) < 1 := by
        by_contra hboth
        push Not at hboth
        exact not_le_of_gt hprod_lt1 (one_le_mul_of_one_le_of_one_le hboth.1 hboth.2)
      have hfinish : ∀ (β : AlgebraicNumbers) (hβ0 : β ≠ 0) (hfα : H.poly.eval α = β ^ 2),
          w.1 (H.hyperY - algebraMap AlgebraicNumbers (HyperField H) β) < 1 →
          w = H.hyperSplitPlace α β hβ0 hfα := by
        intro β hβ0 hfα hlt_β
        have hw_hensel : ∀ N : ℕ,
            w.1 (H.hyperY - H.ofPoly (henselSqrtPoly H.poly α β N)) ≤
              WithZero.exp (-((e : ℤ) * ((N : ℤ) + 1))) := by
          intro N
          let P := henselSqrtPoly H.poly α β N
          have hPeval : P.eval α = β := (henselSqrtPoly_spec hβ0 hfα N).1
          have hP_sub_β : Polynomial.X - Polynomial.C α ∣ P - Polynomial.C β := by
            rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
            simp [hPeval]
          have hP_lt1 : w.1 (H.ofPoly P - algebraMap AlgebraicNumbers (HyperField H) β) < 1 := by
            have heqP : H.ofPoly P - algebraMap AlgebraicNumbers (HyperField H) β =
                H.ofPoly (P - Polynomial.C β) := by
              rw [IsScalarTower.algebraMap_apply AlgebraicNumbers (RatFunc AlgebraicNumbers) (HyperField H)]
              have hC_eq : algebraMap AlgebraicNumbers (RatFunc AlgebraicNumbers) β =
                  algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
                    (Polynomial.C β) := rfl
              rw [hC_eq]
              unfold ofPoly
              rw [map_sub, map_sub]
            rw [heqP]
            change v₀ _ < 1
            rw [hpow]
            have hle1 : (finitePlace α).1
                (algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
                  (P - Polynomial.C β)) ≤ WithZero.exp (-1 : ℤ) := by
              have h1 := finitePlace_poly_le_of_pow_dvd (α := α) (P := P - Polynomial.C β) (m := 1)
                (by rw [pow_one]; exact hP_sub_β)
              simpa only [Nat.cast_one] using h1
            refine lt_of_le_of_lt (pow_le_pow_left' hle1 e) ?_
            rw [exp_npow_eq]
            refine lt_of_lt_of_le ?_ (le_of_eq WithZero.exp_zero)
            rw [WithZero.exp_lt_exp]; omega
          have hy_sub_P_lt1 : w.1 (H.hyperY - H.ofPoly P) < 1 := by
            have hsplit : H.hyperY - H.ofPoly P =
                (H.hyperY - algebraMap AlgebraicNumbers (HyperField H) β) -
                  (H.ofPoly P - algebraMap AlgebraicNumbers (HyperField H) β) := by ring
            rw [hsplit]
            exact lt_of_le_of_lt (w.1.map_sub _ _) (max_lt hlt_β hP_lt1)
          have hy_add_P_eq1 : w.1 (H.hyperY + H.ofPoly P) = 1 := by
            have h2β_eq : w.1 (algebraMap AlgebraicNumbers (HyperField H) (2 * β)) = 1 :=
              w.2.2 (2 * β) (mul_ne_zero two_ne_zero hβ0)
            have hsum_id : H.hyperY + H.ofPoly P =
                algebraMap AlgebraicNumbers (HyperField H) (2 * β) +
                  ((H.hyperY - algebraMap AlgebraicNumbers (HyperField H) β) +
                    (H.ofPoly P - algebraMap AlgebraicNumbers (HyperField H) β)) := by
              rw [map_mul, map_ofNat]; ring
            have hrem_lt : w.1 ((H.hyperY - algebraMap AlgebraicNumbers (HyperField H) β) +
                (H.ofPoly P - algebraMap AlgebraicNumbers (HyperField H) β)) <
                w.1 (algebraMap AlgebraicNumbers (HyperField H) (2 * β)) := by
              rw [h2β_eq]
              exact lt_of_le_of_lt (w.1.map_add _ _) (max_lt hlt_β hP_lt1)
            rw [hsum_id, Valuation.map_add_eq_of_lt_left _ hrem_lt, h2β_eq]
          have hprod_P : w.1 (H.hyperY - H.ofPoly P) =
              w.1 (H.ofPoly (H.poly - P ^ 2)) := by
            calc w.1 (H.hyperY - H.ofPoly P)
                = w.1 (H.hyperY - H.ofPoly P) * w.1 (H.hyperY + H.ofPoly P) := by
                    rw [hy_add_P_eq1, mul_one]
              _ = w.1 ((H.hyperY - H.ofPoly P) * (H.hyperY + H.ofPoly P)) :=
                    (Valuation.map_mul _ _ _).symm
              _ = w.1 (H.ofPoly (H.poly - P ^ 2)) := by
                    congr 1
                    calc (H.hyperY - H.ofPoly P) * (H.hyperY + H.ofPoly P)
                        = H.hyperY ^ 2 - (H.ofPoly P) ^ 2 := by ring
                      _ = H.ofRat H.fRat - (H.ofPoly P) ^ 2 := by rw [H.hyperY_sq]
                      _ = H.ofPoly (H.poly - P ^ 2) := by simp [ofPoly, fRat]
          rw [hprod_P]
          change v₀ _ ≤ _
          rw [hpow]
          have hdvd_N := finitePlace_poly_le_of_pow_dvd (henselSqrtPoly_spec hβ0 hfα N).2
          refine le_trans (pow_le_pow_left' hdvd_N e) ?_
          rw [exp_npow_eq, WithZero.exp_le_exp]
          push_cast
          linarith
        have hw_formula : ∀ z : HyperField H,
            w.1 z = ((H.hyperSplitPlace α β hβ0 hfα).1 z) ^ e := by
          intro z
          by_cases hz : z = 0
          · simp [hz, zero_pow (Nat.ne_of_gt he_pos)]
          · obtain ⟨M, hM⟩ := H.splitValFun_eventually_eq hβ0 hfα z
            obtain ⟨hsplit_eq, hthresh⟩ := hM M le_rfl
            have hthresh' := hthresh hz
            let P_M := henselSqrtPoly H.poly α β M
            let P_M_rat := algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) P_M
            have hdecomp_P : z = H.ofRat (H.coordA z + H.coordB z * P_M_rat) +
                H.ofRat (H.coordB z) * (H.hyperY - H.ofPoly P_M) := by
              conv_lhs => rw [H.hyper_decomp z]
              dsimp [ofPoly, P_M_rat]
              simp only [map_add, map_mul]
              ring
            have hlt_rem : w.1 (H.ofRat (H.coordB z) * (H.hyperY - H.ofPoly P_M)) <
                w.1 (H.ofRat (H.coordA z + H.coordB z * P_M_rat)) := by
              rw [Valuation.map_mul]
              change v₀ (H.coordB z) * w.1 (H.hyperY - H.ofPoly P_M) <
                v₀ (H.coordA z + H.coordB z * P_M_rat)
              rw [hpow, hpow]
              refine lt_of_le_of_lt (zpow_mul_le_mul_left (hw_hensel M) _) ?_
              have hpow_exp : WithZero.exp (-((e : ℤ) * ((M : ℤ) + 1))) =
                  (WithZero.exp (-((M : ℤ) + 1))) ^ e := by
                rw [exp_npow_eq, WithZero.exp_inj]; ring
              rw [hpow_exp, ← mul_pow]
              rw [hsplit_eq] at hthresh'
              -- strict power monotonicity for e > 0 on ℤᵐ⁰
              have hpos_rhs : (0 : ℤᵐ⁰) < (finitePlace α).1 (H.coordA z + H.coordB z * P_M_rat) :=
                lt_of_le_of_lt zero_le hthresh'
              rcases eq_or_lt_of_le (zero_le : (0 : ℤᵐ⁰) ≤ (finitePlace α).1 (H.coordB z) *
                WithZero.exp (-((M : ℤ) + 1))) with h0 | hpos_lhs
              · rw [← h0, zero_pow (Nat.ne_of_gt he_pos)]
                exact pow_pos hpos_rhs e
              · have hl_ne := ne_of_gt hpos_lhs
                have hr_ne := ne_of_gt hpos_rhs
                rw [← WithZero.exp_log hl_ne, ← WithZero.exp_log hr_ne,
                  exp_npow_eq, exp_npow_eq, WithZero.exp_lt_exp]
                rw [← WithZero.exp_log hl_ne, ← WithZero.exp_log hr_ne,
                  WithZero.exp_lt_exp] at hthresh'
                have he_z : (0 : ℤ) < e := Nat.cast_pos.mpr he_pos
                exact mul_lt_mul_of_pos_left hthresh' he_z
            conv_lhs => rw [hdecomp_P]
            rw [Valuation.map_add_eq_of_lt_left _ hlt_rem]
            change v₀ (H.coordA z + H.coordB z * P_M_rat) =
              (H.splitValFun α β hβ0 hfα z) ^ e
            rw [hpow, hsplit_eq]
        obtain ⟨u, hu⟩ := w.2.1 (WithZero.exp (1 : ℤ))
        rw [hw_formula u] at hu
        have hbu_ne : (H.hyperSplitPlace α β hβ0 hfα).1 u ≠ 0 := by
          intro h0; rw [h0, zero_pow (Nat.ne_of_gt he_pos)] at hu
          exact @WithZero.exp_ne_zero ℤ 1 hu.symm
        rw [← WithZero.exp_log hbu_ne, exp_npow_eq, WithZero.exp_inj] at hu
        have he1 : e = 1 := by
          rcases Int.eq_one_or_neg_one_of_mul_eq_one' hu with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega
        apply Subtype.ext; ext z; rw [hw_formula z, he1, pow_one]
      rcases hone_lt with hpos_sign | hneg_sign
      · exact ⟨α, β₀, hβ₀_ne, hfα_sq₀, hfinish β₀ hβ₀_ne hfα_sq₀ hpos_sign⟩
      · exact ⟨α, -β₀, neg_ne_zero.mpr hβ₀_ne, by rw [neg_sq]; exact hfα_sq₀,
          hfinish (-β₀) (neg_ne_zero.mpr hβ₀_ne) (by rw [neg_sq]; exact hfα_sq₀) hneg_sign⟩

theorem hyperRamPlace_ne_hyperInfPlace (α : AlgebraicNumbers) (hα : H.poly.IsRoot α) :
    H.hyperRamPlace α hα ≠ H.hyperInfPlace := by
  intro h
  have hv : (H.hyperRamPlace α hα).1 H.hyperX = (H.hyperInfPlace).1 H.hyperX := by rw [h]
  have hlhs : (H.hyperRamPlace α hα).1 H.hyperX ≤ 1 := by
    rw [hyperRamPlace_apply, show H.hyperX = H.ofRat RatFunc.X from rfl,
      H.coordA_ofRat, H.coordB_ofRat, Valuation.map_zero, zero_pow (by decide), zero_mul,
      max_eq_left zero_le]
    exact pow_le_one₀ zero_le
      (HeightOneSpectrum.valuation_le_one (linearSpectrum α) Polynomial.X)
  have hrhs : (H.hyperInfPlace).1 H.hyperX = WithZero.exp (2 : ℤ) := by
    rw [hyperInfPlace_apply, show H.hyperX = H.ofRat RatFunc.X from rfl,
      H.coordA_ofRat, H.coordB_ofRat, Valuation.map_zero, zero_pow (by decide), zero_mul,
      max_eq_left zero_le]
    change (RatFunc.inftyValuation AlgebraicNumbers RatFunc.X) ^ 2 = _
    rw [RatFunc.inftyValuation.X, exp_npow_eq]
    rfl
  have hle_exp : WithZero.exp (2 : ℤ) ≤ WithZero.exp (0 : ℤ) := by
    simpa only [hv, hrhs, WithZero.exp_zero] using hlhs
  rw [WithZero.exp_le_exp] at hle_exp
  omega

theorem hyperSplitPlace_ne_hyperInfPlace (α β : AlgebraicNumbers)
    (hβ0 : β ≠ 0) (hfα : H.poly.eval α = β ^ 2) :
    H.hyperSplitPlace α β hβ0 hfα ≠ H.hyperInfPlace := by
  intro h
  have hv : (H.hyperSplitPlace α β hβ0 hfα).1 H.hyperX = (H.hyperInfPlace).1 H.hyperX := by rw [h]
  have hlhs : (H.hyperSplitPlace α β hβ0 hfα).1 H.hyperX ≤ 1 := by
    rw [show H.hyperX = H.ofRat RatFunc.X from rfl, H.hyperSplitPlace_ofRat]
    exact HeightOneSpectrum.valuation_le_one (linearSpectrum α) Polynomial.X
  have hrhs : (H.hyperInfPlace).1 H.hyperX = WithZero.exp (2 : ℤ) := by
    rw [hyperInfPlace_apply, show H.hyperX = H.ofRat RatFunc.X from rfl,
      H.coordA_ofRat, H.coordB_ofRat, Valuation.map_zero, zero_pow (by decide), zero_mul,
      max_eq_left zero_le]
    change (RatFunc.inftyValuation AlgebraicNumbers RatFunc.X) ^ 2 = _
    rw [RatFunc.inftyValuation.X, exp_npow_eq]
    rfl
  have hle_exp : WithZero.exp (2 : ℤ) ≤ WithZero.exp (0 : ℤ) := by
    simpa only [hv, hrhs, WithZero.exp_zero] using hlhs
  rw [WithZero.exp_le_exp] at hle_exp
  omega

theorem hyperSplitPlace_opposite_add_le {α β : AlgebraicNumbers}
    (hβ0 : β ≠ 0) (hfα : H.poly.eval α = β ^ 2) (z : HyperField H)
    (h1 : (H.hyperSplitPlace α β hβ0 hfα).1 z ≤ 1)
    (h2 : (H.hyperSplitPlace α (-β) (neg_ne_zero.mpr hβ0) (by rw [neg_sq]; exact hfα)).1 z ≤ 1) :
    (finitePlace α).1 (H.coordA z) ≤ 1 ∧ (finitePlace α).1 (H.coordB z) ≤ 1 := by
  -- Evaluate the involution conjugate ι(z) = a - b y under w_{α, β}: its valuation equals w_{α, -β}(z)
  let z_conj := H.ofRat (H.coordA z) + H.ofRat (-H.coordB z) * H.hyperY
  have hfα_neg : H.poly.eval α = (-β) ^ 2 := by rw [neg_sq]; exact hfα
  have hconj_val : (H.hyperSplitPlace α β hβ0 hfα).1 z_conj =
      (H.hyperSplitPlace α (-β) (neg_ne_zero.mpr hβ0) hfα_neg).1 z := by
    have hP_neg : ∀ N : ℕ,
        henselSqrtPoly H.poly α (-β) N = -henselSqrtPoly H.poly α β N := by
      intro N
      induction N with
      | zero => simp [henselSqrtPoly]
      | succ N ih =>
          change henselStep H.poly α (-β) N (henselSqrtPoly H.poly α (-β) N) =
            -henselStep H.poly α β N (henselSqrtPoly H.poly α β N)
          rw [ih]
          dsimp [henselStep]
          rw [neg_sq]
          have hdiv_neg : (((H.poly - (henselSqrtPoly H.poly α β N) ^ 2) /ₘ
              ((Polynomial.X - Polynomial.C α) ^ (N + 1))).eval α) / (2 * -β) =
              -((((H.poly - (henselSqrtPoly H.poly α β N) ^ 2) /ₘ
              ((Polynomial.X - Polynomial.C α) ^ (N + 1))).eval α) / (2 * β)) := by
            ring
          rw [hdiv_neg, map_neg]
          ring
    obtain ⟨M₁, hM₁⟩ := H.splitValFun_eventually_eq hβ0 hfα z_conj
    obtain ⟨M₂, hM₂⟩ := H.splitValFun_eventually_eq (neg_ne_zero.mpr hβ0) hfα_neg z
    let N := max M₁ M₂
    change H.splitValFun α β hβ0 hfα z_conj =
      H.splitValFun α (-β) (neg_ne_zero.mpr hβ0) hfα_neg z
    rw [(hM₁ N (le_max_left _ _)).1, (hM₂ N (le_max_right _ _)).1]
    dsimp only [z_conj]
    rw [H.coordA_ofRat_add_mul_Y, H.coordB_ofRat_add_mul_Y, hP_neg N, map_neg, neg_mul, mul_neg]
  have hz_conj_le1 : (H.hyperSplitPlace α β hβ0 hfα).1 z_conj ≤ 1 := by
    rwa [hconj_val]
  have h2_inv : ((H.hyperSplitPlace α β hβ0 hfα).1
      (algebraMap AlgebraicNumbers (HyperField H) (2 : AlgebraicNumbers))) = 1 :=
    (H.hyperSplitPlace α β hβ0 hfα).2.2 2 two_ne_zero
  have hsum_2a : z + z_conj =
      algebraMap AlgebraicNumbers (HyperField H) 2 * H.ofRat (H.coordA z) := by
    conv_lhs => rw [H.hyper_decomp z]
    dsimp only [z_conj]
    rw [map_neg, map_ofNat]
    ring
  have hA_le1 : (finitePlace α).1 (H.coordA z) ≤ 1 := by
    rw [← H.hyperSplitPlace_ofRat hβ0 hfα (H.coordA z)]
    calc (H.hyperSplitPlace α β hβ0 hfα).1 (H.ofRat (H.coordA z))
        = 1 * (H.hyperSplitPlace α β hβ0 hfα).1 (H.ofRat (H.coordA z)) := (one_mul _).symm
      _ = (H.hyperSplitPlace α β hβ0 hfα).1 (algebraMap AlgebraicNumbers (HyperField H) 2) *
            (H.hyperSplitPlace α β hβ0 hfα).1 (H.ofRat (H.coordA z)) := by rw [h2_inv]
      _ = (H.hyperSplitPlace α β hβ0 hfα).1 (z + z_conj) := by
            rw [← Valuation.map_mul, ← hsum_2a]
      _ ≤ 1 := le_trans ((H.hyperSplitPlace α β hβ0 hfα).1.map_add _ _) (max_le h1 hz_conj_le1)
  have hsub_2by : z - z_conj =
      algebraMap AlgebraicNumbers (HyperField H) 2 * H.ofRat (H.coordB z) * H.hyperY := by
    conv_lhs => rw [H.hyper_decomp z]
    dsimp only [z_conj]
    rw [map_neg, map_ofNat]
    ring
  have hwy_eq1 : (H.hyperSplitPlace α β hβ0 hfα).1 H.hyperY = 1 := by
    have hfα_ne_zero : ¬ H.poly.IsRoot α :=
      fun hr => hβ0 (sq_eq_zero_iff.mp (hfα.symm.trans hr))
    have hsq : ((H.hyperSplitPlace α β hβ0 hfα).1 H.hyperY) ^ 2 = 1 := by
      rw [← map_pow, H.hyperY_sq, H.hyperSplitPlace_ofRat]
      exact H.finitePlace_fRat_of_not_isRoot hfα_ne_zero
    have hne : (H.hyperSplitPlace α β hβ0 hfα).1 H.hyperY ≠ 0 := by
      intro h0; rw [h0, zero_pow (by decide)] at hsq; exact zero_ne_one hsq
    let ky : ℤ := WithZero.log ((H.hyperSplitPlace α β hβ0 hfα).1 H.hyperY)
    have hye : (H.hyperSplitPlace α β hβ0 hfα).1 H.hyperY = WithZero.exp ky :=
      (WithZero.exp_log hne).symm
    have hsq' : WithZero.exp (((2 : ℕ) : ℤ) * ky) = WithZero.exp 0 := by
      simpa only [hye, exp_npow_eq, WithZero.exp_zero] using hsq
    rw [WithZero.exp_inj] at hsq'
    push_cast at hsq'
    have hlog0 : ky = 0 := by omega
    rw [hye, hlog0, WithZero.exp_zero]
  have hB_le1 : (finitePlace α).1 (H.coordB z) ≤ 1 := by
    rw [← H.hyperSplitPlace_ofRat hβ0 hfα (H.coordB z)]
    have hmul_eq : (H.hyperSplitPlace α β hβ0 hfα).1 (z - z_conj) =
        (H.hyperSplitPlace α β hβ0 hfα).1 (H.ofRat (H.coordB z)) := by
      rw [hsub_2by, Valuation.map_mul, Valuation.map_mul, h2_inv, hwy_eq1, one_mul, mul_one]
    rw [← hmul_eq]
    exact le_trans ((H.hyperSplitPlace α β hβ0 hfα).1.map_sub _ _) (max_le h1 hz_conj_le1)
  exact ⟨hA_le1, hB_le1⟩

/-- **Integral Closure Theorem for `HyperField H`**:
an element `z ∈ HyperField H` satisfies `w.1 z ≤ 1` at every finite place `w ≠ H.hyperInfPlace` if
and only if both `H.coordA z` and `H.coordB z` are polynomials in `AlgebraicNumbers[X]`. -/
theorem mem_poly_coords_iff_forall_finite_le_one (z : HyperField H) :
    (∀ w : Place (HyperField H), w ≠ H.hyperInfPlace → w.1 z ≤ 1) ↔
      (∃ A : Polynomial AlgebraicNumbers,
        algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) A = H.coordA z) ∧
      (∃ B : Polynomial AlgebraicNumbers,
        algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) B = H.coordB z) := by
  rw [← mem_polynomial_iff_forall_finitePlace_le_one (H.coordA z),
      ← mem_polynomial_iff_forall_finitePlace_le_one (H.coordB z)]
  constructor
  · intro hall
    have hboth : ∀ α : AlgebraicNumbers,
        (finitePlace α).1 (H.coordA z) ≤ 1 ∧ (finitePlace α).1 (H.coordB z) ≤ 1 := by
      intro α
      by_cases hα : H.poly.IsRoot α
      · have hw := hall (H.hyperRamPlace α hα) (H.hyperRamPlace_ne_hyperInfPlace α hα)
        rw [H.hyperRamPlace_apply] at hw
        have hA2 : ((finitePlace α).1 (H.coordA z)) ^ 2 ≤ 1 := le_trans (le_max_left _ _) hw
        have hB2 : ((finitePlace α).1 (H.coordB z)) ^ 2 * WithZero.exp (-1 : ℤ) ≤ 1 :=
          le_trans (le_max_right _ _) hw
        have hA1 : (finitePlace α).1 (H.coordA z) ≤ 1 := by
          by_contra hgt
          have hgt2 : (1 : ℤᵐ⁰) < ((finitePlace α).1 (H.coordA z)) ^ 2 := by
            rw [sq]; exact one_lt_mul'' (lt_of_not_ge hgt) (lt_of_not_ge hgt)
          exact not_lt_of_ge hA2 hgt2
        have hB1 : (finitePlace α).1 (H.coordB z) ≤ 1 := by
          by_cases hb0 : H.coordB z = 0
          · simp [hb0]
          · have hne : (finitePlace α).1 (H.coordB z) ≠ 0 := (Valuation.ne_zero_iff _).mpr hb0
            let kb : ℤ := WithZero.log ((finitePlace α).1 (H.coordB z))
            have hbeq : (finitePlace α).1 (H.coordB z) = WithZero.exp kb :=
              (WithZero.exp_log hne).symm
            have hB2' : WithZero.exp (((2 : ℕ) : ℤ) * kb + -1) ≤ WithZero.exp 0 := by
              simpa only [hbeq, exp_npow_eq, ← WithZero.exp_add, WithZero.exp_zero] using hB2
            rw [WithZero.exp_le_exp] at hB2'
            push_cast at hB2'
            have hkb : kb ≤ 0 := by omega
            rw [hbeq]
            exact le_trans (WithZero.exp_le_exp.mpr hkb) (le_of_eq WithZero.exp_zero)
        exact ⟨hA1, hB1⟩
      · let sqPoly : Polynomial AlgebraicNumbers := Polynomial.X ^ 2 - Polynomial.C (H.poly.eval α)
        have hsq_deg : sqPoly.degree ≠ 0 := by
          rw [Polynomial.degree_X_pow_sub_C (by decide)]; decide
        obtain ⟨β, hβ_root⟩ := IsAlgClosed.exists_root sqPoly hsq_deg
        have hfα : H.poly.eval α = β ^ 2 := by
          rw [Polynomial.IsRoot.def] at hβ_root
          dsimp only [sqPoly] at hβ_root
          rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
            sub_eq_zero] at hβ_root
          exact hβ_root.symm
        have hβ0 : β ≠ 0 := fun h0 => hα (by simp [Polynomial.IsRoot.def, hfα, h0])
        exact H.hyperSplitPlace_opposite_add_le hβ0 hfα z
          (hall _ (H.hyperSplitPlace_ne_hyperInfPlace α β hβ0 hfα))
          (hall _ (H.hyperSplitPlace_ne_hyperInfPlace α (-β) (neg_ne_zero.mpr hβ0)
            (by rw [neg_sq]; exact hfα)))
    exact ⟨fun α => (hboth α).1, fun α => (hboth α).2⟩
  · rintro ⟨hA, hB⟩ w hw_ne
    rcases H.hyperPlace_classification w with rfl | ⟨α, hα, rfl⟩ | ⟨α, β, hβ0, hfα, rfl⟩
    · exact absurd rfl hw_ne
    · rw [H.hyperRamPlace_apply]
      refine max_le (pow_le_one₀ zero_le (hA α)) ?_
      calc ((finitePlace α).1 (H.coordB z)) ^ 2 * WithZero.exp (-1 : ℤ)
          ≤ 1 * WithZero.exp (-1 : ℤ) := zpow_mul_le_mul_right (pow_le_one₀ zero_le (hB α)) _
        _ = WithZero.exp (-1 : ℤ) := one_mul _
        _ ≤ WithZero.exp 0 := WithZero.exp_le_exp.mpr (by omega)
        _ = 1 := WithZero.exp_zero
    · rw [H.hyper_decomp z]
      refine le_trans ((H.hyperSplitPlace α β hβ0 hfα).1.map_add _ _) (max_le ?_ ?_)
      · rw [H.hyperSplitPlace_ofRat]; exact hA α
      · rw [Valuation.map_mul, H.hyperSplitPlace_ofRat]
        have hwy_le1 : (H.hyperSplitPlace α β hβ0 hfα).1 H.hyperY ≤ 1 := by
          have hsq : ((H.hyperSplitPlace α β hβ0 hfα).1 H.hyperY) ^ 2 ≤ 1 := by
            rw [← map_pow, H.hyperY_sq, H.hyperSplitPlace_ofRat]
            exact HeightOneSpectrum.valuation_le_one (linearSpectrum α) H.poly
          by_contra hgt
          rw [sq] at hsq
          exact not_lt_of_ge hsq (one_lt_mul'' (lt_of_not_ge hgt) (lt_of_not_ge hgt))
        exact mul_le_one' (hB α) hwy_le1

end OddHyperPoly

end TruthMines.HyperellipticRiemannRochAndPlaneGenus
