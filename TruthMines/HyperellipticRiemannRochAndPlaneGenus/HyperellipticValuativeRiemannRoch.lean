/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import TruthMines.HyperellipticRiemannRochAndPlaneGenus.HyperellipticFunctionFieldAndPlaces

/-!
# Unconditional Valuative Riemann–Roch Theorem `Genus (HyperField H) g` for All Genera `g ≥ 0`

This module proves the unconditional valuative Riemann–Roch theorem
`PlaneModel.Genus (HyperField H) g` (`EffectiveMordell.lean` lines 31–33) at the sharp threshold
`N = 2 * g - 1` for **every** odd-degree squarefree hyperelliptic function field
`HyperField H = AlgebraicNumbers(X)[Y] / (Y^2 - H.poly(X))` (`deg H.poly = 2 * g + 1`, `g ≥ 0`):

1. **Disjointness & Parameter Rigidity of `Place (HyperField H)`
   (`hyperRamPlace_injective`, `hyperSplitPlace_eq_iff`, `hyperRamPlace_ne_hyperSplitPlace`)**:
   Proves that the Ostrowski–Hensel classification partitions `Place (HyperField H)` into
   `hyperInfPlace`, injective `hyperRamPlace α hα` (`H.poly.IsRoot α`), and injective
   `hyperSplitPlace α β hβ0 hfα` (`H.poly.eval α = β^2 ≠ 0`).
2. **Degree-Zero Principal Divisors of `(X - C α)` & Finite-Pole Clearing
   (`principalDivOfLinear`, `principalDivOfLinear_degree`, `exists_nonpos_finite_shift`)**:
   Constructs the exact principal divisor of `H.ofPoly (X - C α)` (degree `0`) and shifts any
   divisor `D : Place (HyperField H) →₀ ℤ` via linear equivalence `L(D) ≃ₗ L(D')` to a divisor
   `D'` of identical degree satisfying `D' w ≤ 0` at every finite place `w ≠ H.hyperInfPlace`.
3. **CRT–Hensel Kernel Representation & Degree-Parity Surjectivity
   (`crt_linear_powers`, `surjective_modByMonic_hyperPair`, `finrank_riemannRoch_nonpos_finite`,
   `genus_hyperField`, `genus_hyperField_iff`)**:
   Reduces `L(m [w_∞] - F)` to the kernel of a polynomial remainder map
   `Ψ : degreeLT M_A × degreeLT M_B →ₗ degreeLT d_Q` and proves `Ψ` is surjective whenever
   `2 * g - 1 ≤ m - deg F` via top-coefficient duality and odd-degree square-parity of `H.poly`,
   establishing `(finrank AlgebraicNumbers L(D) : ℤ) + g = D.degree + 1` for all
   `2 * g - 1 ≤ D.degree`, together with `Genus (HyperField H) g' ↔ g' = g`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace TruthMines.HyperellipticRiemannRochAndPlaneGenus

open scoped BigOperators Classical WithZero
open IsDedekindDomain Module Polynomial
open EffectiveMordellReleased.Arithmetic.PlaneModel

/-! ## 1. Finite-dimensional annihilator & linear-power CRT helpers -/

theorem exists_nonzero_ker_of_finrank_lt {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [FiniteDimensional K V] [FiniteDimensional K W]
    (f : V →ₗ[K] W) (hlt : finrank K W < finrank K V) :
    ∃ v : V, v ≠ 0 ∧ f v = 0 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hle : finrank K f.range ≤ finrank K W := Submodule.finrank_le f.range
  have hpos : 0 < finrank K f.ker := by omega
  have hne : (f.ker : Submodule K V) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hpos
    omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨v, hv_ne, hv_mem⟩

theorem finrank_linearMap_self {K S : Type*} [Field K]
    [AddCommGroup S] [Module K S] [FiniteDimensional K S] :
    finrank K (S →ₗ[K] K) = finrank K S := by
  let b := Module.finBasis K S
  let e : (S →ₗ[K] K) ≃ₗ[K] (Fin (finrank K S) → K) := (b.constr K).symm
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi, Fintype.card_fin]

theorem isCoprime_X_sub_C_of_ne {α β : AlgebraicNumbers} (hne : α ≠ β) :
    IsCoprime (Polynomial.X - Polynomial.C α) (Polynomial.X - Polynomial.C β) := by
  have hsub : β - α ≠ 0 := sub_ne_zero.mpr hne.symm
  refine ⟨Polynomial.C ((β - α)⁻¹), -Polynomial.C ((β - α)⁻¹), ?_⟩
  calc Polynomial.C ((β - α)⁻¹) * (Polynomial.X - Polynomial.C α) +
          -Polynomial.C ((β - α)⁻¹) * (Polynomial.X - Polynomial.C β)
      = Polynomial.C ((β - α)⁻¹) * (Polynomial.C β - Polynomial.C α) := by ring
    _ = Polynomial.C ((β - α)⁻¹ * (β - α)) := by rw [← map_sub, ← map_mul]
    _ = 1 := by rw [inv_mul_cancel₀ hsub, map_one]

theorem isCoprime_X_sub_C_pow_prod {α₀ : AlgebraicNumbers} {S : Finset AlgebraicNumbers}
    (hnot : α₀ ∉ S) (m : ℕ) (s : AlgebraicNumbers → ℕ) :
    IsCoprime ((Polynomial.X - Polynomial.C α₀) ^ m)
      (∏ α ∈ S, (Polynomial.X - Polynomial.C α) ^ (s α)) := by
  apply IsCoprime.prod_right
  intro α hα
  have hne : α₀ ≠ α := fun h => hnot (h ▸ hα)
  exact (isCoprime_X_sub_C_of_ne hne).pow

theorem prod_X_sub_C_pow_dvd_of_forall {S : Finset AlgebraicNumbers}
    (s : AlgebraicNumbers → ℕ) {G : Polynomial AlgebraicNumbers}
    (hall : ∀ α ∈ S, (Polynomial.X - Polynomial.C α) ^ (s α) ∣ G) :
    (∏ α ∈ S, (Polynomial.X - Polynomial.C α) ^ (s α)) ∣ G := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert α₀ S' hnot ih =>
      rw [Finset.prod_insert hnot]
      have hd₀ : (Polynomial.X - Polynomial.C α₀) ^ (s α₀) ∣ G :=
        hall α₀ (Finset.mem_insert_self α₀ S')
      have hd' : (∏ α ∈ S', (Polynomial.X - Polynomial.C α) ^ (s α)) ∣ G :=
        ih fun α hα => hall α (Finset.mem_insert_of_mem hα)
      exact (isCoprime_X_sub_C_pow_prod hnot (s α₀) s).mul_dvd hd₀ hd'

theorem crt_linear_powers (S : Finset AlgebraicNumbers)
    (s : AlgebraicNumbers → ℕ) (P : AlgebraicNumbers → Polynomial AlgebraicNumbers) :
    ∃ S_poly : Polynomial AlgebraicNumbers,
      ∀ α ∈ S, (Polynomial.X - Polynomial.C α) ^ (s α) ∣ S_poly - P α := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | @insert α₀ S' hnot ih =>
      obtain ⟨S₁, hS₁⟩ := ih
      let M₀ := (Polynomial.X - Polynomial.C α₀) ^ (s α₀)
      let M' := ∏ α ∈ S', (Polynomial.X - Polynomial.C α) ^ (s α)
      obtain ⟨u, v, huv⟩ := isCoprime_X_sub_C_pow_prod hnot (s α₀) s
      refine ⟨P α₀ * (v * M') + S₁ * (u * M₀), ?_⟩
      intro α hα
      rcases Finset.mem_insert.mp hα with rfl | hmem
      · have hdiff : P α * (v * M') + S₁ * (u * M₀) - P α =
            M₀ * ((S₁ - P α) * u) := by
          calc P α * (v * M') + S₁ * (u * M₀) - P α
              = P α * (u * M₀ + v * M' - 1) + (S₁ - P α) * (u * M₀) := by ring
            _ = P α * 0 + (S₁ - P α) * (u * M₀) := by rw [huv, sub_self]
            _ = M₀ * ((S₁ - P α) * u) := by ring
        rw [hdiff]
        exact dvd_mul_right M₀ _
      · have hdiff : P α₀ * (v * M') + S₁ * (u * M₀) - P α =
            M' * ((P α₀ - S₁) * v) + (S₁ - P α) := by
          calc P α₀ * (v * M') + S₁ * (u * M₀) - P α
              = S₁ * (u * M₀ + v * M' - 1) + M' * ((P α₀ - S₁) * v) + (S₁ - P α) := by ring
            _ = S₁ * 0 + M' * ((P α₀ - S₁) * v) + (S₁ - P α) := by rw [huv, sub_self]
            _ = M' * ((P α₀ - S₁) * v) + (S₁ - P α) := by ring
        rw [hdiff]
        have hdM' : (Polynomial.X - Polynomial.C α) ^ (s α) ∣ M' :=
          Finset.dvd_prod_of_mem (fun β => (Polynomial.X - Polynomial.C β) ^ (s β)) hmem
        exact dvd_add (dvd_mul_of_dvd_left hdM' _) (hS₁ α hmem)

theorem finitePlace_poly_le_exp_iff_pow_dvd (α : AlgebraicNumbers)
    (P : Polynomial AlgebraicNumbers) (k : ℕ) :
    (finitePlace α).1 (algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) P) ≤
      WithZero.exp (-(k : ℤ)) ↔ (Polynomial.X - Polynomial.C α) ^ k ∣ P := by
  constructor
  · induction k generalizing P with
    | zero => intro _; simp
    | succ k ih =>
        intro hle
        by_cases hP0 : P = 0
        · simp [hP0]
        · have hlt1 : (finitePlace α).1
              (algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) P) < 1 := by
            refine lt_of_le_of_lt hle ?_
            refine lt_of_lt_of_le ?_ (le_of_eq WithZero.exp_zero)
            rw [WithZero.exp_lt_exp]
            omega
          have hdvd1 : Polynomial.X - Polynomial.C α ∣ P := by
            change (linearSpectrum α).valuation (RatFunc AlgebraicNumbers) _ < 1 at hlt1
            rw [HeightOneSpectrum.valuation_of_algebraMap] at hlt1
            have hmem := (HeightOneSpectrum.intValuation_lt_one_iff_dvd (linearSpectrum α) P).mp hlt1
            rwa [linearSpectrum, Ideal.dvd_span_singleton, Ideal.mem_span_singleton] at hmem
          obtain ⟨Q, rfl⟩ := hdvd1
          have hQ0 : Q ≠ 0 := right_ne_zero_of_mul hP0
          have hvX : (finitePlace α).1
              (algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
                (Polynomial.X - Polynomial.C α)) = WithZero.exp (-1 : ℤ) :=
            linearSpectrum_valuation_X_sub_C α
          rw [map_mul, Valuation.map_mul, hvX] at hle
          have hvQ_ne : (finitePlace α).1
              (algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) Q) ≠ 0 :=
            (Valuation.ne_zero_iff _).mpr ((FaithfulSMul.algebraMap_eq_zero_iff _ _).not.mpr hQ0)
          let lq : ℤ := WithZero.log ((finitePlace α).1
            (algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) Q))
          have hvQ : (finitePlace α).1
              (algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) Q) =
              WithZero.exp lq := (WithZero.exp_log hvQ_ne).symm
          rw [hvQ, ← WithZero.exp_add, WithZero.exp_le_exp] at hle
          push_cast at hle
          have hlq : lq ≤ -(k : ℤ) := by omega
          have hQ_le : (finitePlace α).1
              (algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) Q) ≤
              WithZero.exp (-(k : ℤ)) := by
            rw [hvQ, WithZero.exp_le_exp]; exact hlq
          rw [pow_succ']
          exact mul_dvd_mul_left _ (ih Q hQ_le)
  · exact OddHyperPoly.finitePlace_poly_le_of_pow_dvd

theorem infinitePlace_poly_le_exp_iff (P : Polynomial AlgebraicNumbers) (m : ℤ) :
    (infinitePlace.1 (algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) P)) ^ 2 ≤
      WithZero.exp m ↔ (P = 0 ∨ (2 : ℤ) * (P.natDegree : ℤ) ≤ m) := by
  by_cases hP : P = 0
  · subst hP; simp
  · have hv : infinitePlace.1
        (algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) P) =
        WithZero.exp (P.natDegree : ℤ) := by
      change RatFunc.inftyValuationDef AlgebraicNumbers _ = _
      exact RatFunc.inftyValuation.polynomial AlgebraicNumbers hP
    rw [hv, exp_npow_eq, WithZero.exp_le_exp]
    push_cast
    simp [hP]

/-! ## 2. Disjointness & parameter rigidity of `Place (HyperField H)` -/

namespace OddHyperPoly

variable {g : ℕ} (H : OddHyperPoly g)

theorem hyperRamPlace_valuation_X_sub_C_same (α : AlgebraicNumbers) (hα : H.poly.IsRoot α) :
    (H.hyperRamPlace α hα).1 (H.ofPoly (Polynomial.X - Polynomial.C α)) =
      WithZero.exp (-2 : ℤ) := by
  rw [H.hyperRamPlace_apply]
  dsimp only [ofPoly]
  rw [H.coordA_ofRat, H.coordB_ofRat, Valuation.map_zero, zero_pow (by decide), zero_mul,
    max_eq_left zero_le]
  change ((linearSpectrum α).valuation (RatFunc AlgebraicNumbers) _) ^ 2 = _
  rw [linearSpectrum_valuation_X_sub_C, exp_npow_eq]
  rfl

theorem hyperRamPlace_valuation_X_sub_C_ne (α β : AlgebraicNumbers) (hα : H.poly.IsRoot α)
    (hne : β ≠ α) :
    (H.hyperRamPlace α hα).1 (H.ofPoly (Polynomial.X - Polynomial.C β)) = 1 := by
  rw [H.hyperRamPlace_apply]
  dsimp only [ofPoly]
  rw [H.coordA_ofRat, H.coordB_ofRat, Valuation.map_zero, zero_pow (by decide), zero_mul,
    max_eq_left zero_le]
  change ((linearSpectrum α).valuation (RatFunc AlgebraicNumbers) _) ^ 2 = 1
  rw [linearSpectrum_valuation_X_sub_C_ne α β hne, one_pow]

theorem hyperSplitPlace_valuation_X_sub_C_same (α β : AlgebraicNumbers)
    (hβ0 : β ≠ 0) (hfα : H.poly.eval α = β ^ 2) :
    (H.hyperSplitPlace α β hβ0 hfα).1 (H.ofPoly (Polynomial.X - Polynomial.C α)) =
      WithZero.exp (-1 : ℤ) := by
  dsimp only [ofPoly]
  rw [H.hyperSplitPlace_ofRat]
  exact linearSpectrum_valuation_X_sub_C α

theorem hyperSplitPlace_valuation_X_sub_C_ne (α β γ : AlgebraicNumbers)
    (hβ0 : β ≠ 0) (hfα : H.poly.eval α = β ^ 2) (hne : γ ≠ α) :
    (H.hyperSplitPlace α β hβ0 hfα).1 (H.ofPoly (Polynomial.X - Polynomial.C γ)) = 1 := by
  dsimp only [ofPoly]
  rw [H.hyperSplitPlace_ofRat]
  exact linearSpectrum_valuation_X_sub_C_ne α γ hne

theorem hyperInfPlace_valuation_X_sub_C (α : AlgebraicNumbers) :
    (H.hyperInfPlace).1 (H.ofPoly (Polynomial.X - Polynomial.C α)) =
      WithZero.exp (2 : ℤ) := by
  rw [H.hyperInfPlace_apply]
  dsimp only [ofPoly]
  rw [H.coordA_ofRat, H.coordB_ofRat, Valuation.map_zero, zero_pow (by decide), zero_mul,
    max_eq_left zero_le]
  have hv : infinitePlace.1
      (algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
        (Polynomial.X - Polynomial.C α)) = WithZero.exp (1 : ℤ) := by
    change RatFunc.inftyValuationDef AlgebraicNumbers _ = _
    rw [RatFunc.inftyValuation.polynomial AlgebraicNumbers (Polynomial.X_sub_C_ne_zero α),
      Polynomial.natDegree_X_sub_C]
    rfl
  rw [hv, exp_npow_eq]
  rfl

theorem hyperRamPlace_injective {α α' : AlgebraicNumbers}
    {hα : H.poly.IsRoot α} {hα' : H.poly.IsRoot α'}
    (heq : H.hyperRamPlace α hα = H.hyperRamPlace α' hα') : α = α' := by
  by_contra hne
  have hv := congrArg (fun w : Place (HyperField H) =>
    w.1 (H.ofPoly (Polynomial.X - Polynomial.C α'))) heq
  rw [H.hyperRamPlace_valuation_X_sub_C_ne α α' hα (Ne.symm hne),
      H.hyperRamPlace_valuation_X_sub_C_same α' hα', ← WithZero.exp_zero,
      WithZero.exp_inj] at hv
  omega

theorem hyperRamPlace_ne_hyperSplitPlace (α α' β' : AlgebraicNumbers)
    (hα : H.poly.IsRoot α) (hβ0' : β' ≠ 0) (hfα' : H.poly.eval α' = β' ^ 2) :
    H.hyperRamPlace α hα ≠ H.hyperSplitPlace α' β' hβ0' hfα' := by
  intro heq
  have hv := congrArg (fun w : Place (HyperField H) =>
    w.1 (H.ofPoly (Polynomial.X - Polynomial.C α))) heq
  rw [H.hyperRamPlace_valuation_X_sub_C_same α hα] at hv
  by_cases hsame : α = α'
  · subst hsame
    exact hβ0' (sq_eq_zero_iff.mp (hfα'.symm.trans hα))
  · rw [H.hyperSplitPlace_valuation_X_sub_C_ne α' β' α hβ0' hfα' hsame,
      ← WithZero.exp_zero, WithZero.exp_inj] at hv
    omega

theorem hyperSplitPlace_eq_iff {α β α' β' : AlgebraicNumbers}
    {hβ0 : β ≠ 0} {hfα : H.poly.eval α = β ^ 2}
    {hβ0' : β' ≠ 0} {hfα' : H.poly.eval α' = β' ^ 2} :
    H.hyperSplitPlace α β hβ0 hfα = H.hyperSplitPlace α' β' hβ0' hfα' ↔
      α = α' ∧ β = β' := by
  constructor
  · intro heq
    have hα_eq : α = α' := by
      by_contra hne
      have hv := congrArg (fun w : Place (HyperField H) =>
        w.1 (H.ofPoly (Polynomial.X - Polynomial.C α'))) heq
      rw [H.hyperSplitPlace_valuation_X_sub_C_ne α β α' hβ0 hfα (Ne.symm hne),
          H.hyperSplitPlace_valuation_X_sub_C_same α' β' hβ0' hfα',
          ← WithZero.exp_zero, WithZero.exp_inj] at hv
      omega
    subst hα_eq
    refine ⟨rfl, ?_⟩
    by_contra hβ_ne
    have hsq_eq : β ^ 2 = β' ^ 2 := hfα.symm.trans hfα'
    have hneg : β' = -β := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq.symm with rfl | hneg
      · exact absurd rfl hβ_ne
      · exact hneg
    subst hneg
    have hlt1 := H.hyperSplitPlace_sub_beta_lt_one hβ0 hfα
    have hlt2 := H.hyperSplitPlace_sub_beta_lt_one hβ0' hfα'
    rw [← heq] at hlt2
    have h2β_eq1 : (H.hyperSplitPlace α β hβ0 hfα).1
        (algebraMap AlgebraicNumbers (HyperField H) (2 * β)) = 1 :=
      (H.hyperSplitPlace α β hβ0 hfα).2.2 (2 * β) (mul_ne_zero two_ne_zero hβ0)
    have hdiff_id : algebraMap AlgebraicNumbers (HyperField H) (2 * β) =
        (H.hyperY - algebraMap AlgebraicNumbers (HyperField H) (-β)) -
          (H.hyperY - algebraMap AlgebraicNumbers (HyperField H) β) := by
      rw [map_neg, map_mul, map_ofNat]; ring
    have hlt_1 : (H.hyperSplitPlace α β hβ0 hfα).1
        (algebraMap AlgebraicNumbers (HyperField H) (2 * β)) < 1 := by
      rw [hdiff_id]
      exact lt_of_le_of_lt ((H.hyperSplitPlace α β hβ0 hfα).1.map_sub _ _) (max_lt hlt2 hlt1)
    rw [h2β_eq1] at hlt_1
    exact lt_irrefl _ hlt_1
  · rintro ⟨rfl, rfl⟩
    rfl

/-! ## 3. Degree-zero principal divisor of `(X - C α)` & finite-pole clearing -/

/-- Selected canonical square root `β` of `H.poly.eval α` when `¬ H.poly.IsRoot α`. -/
noncomputable def splitSqrt (α : AlgebraicNumbers) (_hα : ¬ H.poly.IsRoot α) :
    AlgebraicNumbers :=
  Classical.choose (IsAlgClosed.exists_root
    (Polynomial.X ^ 2 - Polynomial.C (H.poly.eval α))
    (by rw [Polynomial.degree_X_pow_sub_C (by decide)]; decide))

theorem splitSqrt_sq (α : AlgebraicNumbers) (hα : ¬ H.poly.IsRoot α) :
    H.poly.eval α = (H.splitSqrt α hα) ^ 2 := by
  have hroot := Classical.choose_spec (IsAlgClosed.exists_root
    (Polynomial.X ^ 2 - Polynomial.C (H.poly.eval α))
    (by rw [Polynomial.degree_X_pow_sub_C (by decide)]; decide))
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hroot
  exact hroot.symm

theorem splitSqrt_ne_zero (α : AlgebraicNumbers) (hα : ¬ H.poly.IsRoot α) :
    H.splitSqrt α hα ≠ 0 :=
  fun h0 => hα (by rw [Polynomial.IsRoot.def, H.splitSqrt_sq α hα, h0, zero_pow (by decide)])

/-- Positive split branch place `w_{α, +}` above a non-root `α`. -/
noncomputable def splitPlacePos (α : AlgebraicNumbers) (hα : ¬ H.poly.IsRoot α) :
    Place (HyperField H) :=
  H.hyperSplitPlace α (H.splitSqrt α hα) (H.splitSqrt_ne_zero α hα) (H.splitSqrt_sq α hα)

/-- Negative split branch place `w_{α, -}` above a non-root `α`. -/
noncomputable def splitPlaceNeg (α : AlgebraicNumbers) (hα : ¬ H.poly.IsRoot α) :
    Place (HyperField H) :=
  H.hyperSplitPlace α (-H.splitSqrt α hα)
    (neg_ne_zero.mpr (H.splitSqrt_ne_zero α hα))
    (by rw [neg_sq]; exact H.splitSqrt_sq α hα)

theorem splitPlacePos_ne_splitPlaceNeg (α : AlgebraicNumbers) (hα : ¬ H.poly.IsRoot α) :
    H.splitPlacePos α hα ≠ H.splitPlaceNeg α hα := by
  unfold splitPlacePos splitPlaceNeg
  rw [ne_eq, H.hyperSplitPlace_eq_iff]
  rintro ⟨_, hβ⟩
  have h2 : (2 : AlgebraicNumbers) * H.splitSqrt α hα = 0 := by linear_combination hβ
  exact mul_ne_zero two_ne_zero (H.splitSqrt_ne_zero α hα) h2

/-- Any split place above `α` equals either `H.splitPlacePos α hα` or `H.splitPlaceNeg α hα`. -/
theorem hyperSplitPlace_eq_pos_or_neg {α β : AlgebraicNumbers}
    (hβ0 : β ≠ 0) (hfα : H.poly.eval α = β ^ 2) :
    ∃ hα : ¬ H.poly.IsRoot α,
      H.hyperSplitPlace α β hβ0 hfα = H.splitPlacePos α hα ∨
        H.hyperSplitPlace α β hβ0 hfα = H.splitPlaceNeg α hα := by
  have hα : ¬ H.poly.IsRoot α := fun hr => hβ0 (sq_eq_zero_iff.mp (hfα.symm.trans hr))
  refine ⟨hα, ?_⟩
  have hsq : β ^ 2 = (H.splitSqrt α hα) ^ 2 := hfα.symm.trans (H.splitSqrt_sq α hα)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · left
    unfold splitPlacePos
    exact H.hyperSplitPlace_eq_iff.mpr ⟨rfl, hpos⟩
  · right
    unfold splitPlaceNeg
    exact H.hyperSplitPlace_eq_iff.mpr ⟨rfl, hneg⟩

/-- Principal divisor of `H.ofPoly (X - C α)` on `Place (HyperField H)`. -/
noncomputable def principalDivOfLinear (α : AlgebraicNumbers) :
    Place (HyperField H) →₀ ℤ :=
  if hα : H.poly.IsRoot α then
    Finsupp.single H.hyperInfPlace 2 + Finsupp.single (H.hyperRamPlace α hα) (-2)
  else
    Finsupp.single H.hyperInfPlace 2 +
      Finsupp.single (H.splitPlacePos α hα) (-1) +
      Finsupp.single (H.splitPlaceNeg α hα) (-1)

theorem principalDivOfLinear_degree (α : AlgebraicNumbers) :
    (H.principalDivOfLinear α).degree = 0 := by
  unfold principalDivOfLinear
  split_ifs with hα
  · rw [map_add Finsupp.degree, Finsupp.degree_single, Finsupp.degree_single]
    omega
  · rw [map_add Finsupp.degree, map_add Finsupp.degree, Finsupp.degree_single,
      Finsupp.degree_single, Finsupp.degree_single]
    omega

theorem valuation_ofPoly_X_sub_C (α : AlgebraicNumbers) (w : Place (HyperField H)) :
    w.1 (H.ofPoly (Polynomial.X - Polynomial.C α)) =
      WithZero.exp (H.principalDivOfLinear α w) := by
  unfold principalDivOfLinear
  split_ifs with hα
  · rcases H.hyperPlace_classification w with rfl | ⟨α', hα', rfl⟩ | ⟨α', β', hβ0', hfα', rfl⟩
    · have hne : H.hyperRamPlace α hα ≠ H.hyperInfPlace :=
        H.hyperRamPlace_ne_hyperInfPlace α hα
      simp [H.hyperInfPlace_valuation_X_sub_C α, hne]
    · by_cases heq : α' = α
      · subst heq
        have hne : H.hyperInfPlace ≠ H.hyperRamPlace α' hα' :=
          (H.hyperRamPlace_ne_hyperInfPlace α' hα').symm
        simp [H.hyperRamPlace_valuation_X_sub_C_same, hne]
      · have hne1 : H.hyperInfPlace ≠ H.hyperRamPlace α' hα' :=
          (H.hyperRamPlace_ne_hyperInfPlace α' hα').symm
        have hne2 : H.hyperRamPlace α hα ≠ H.hyperRamPlace α' hα' :=
          fun h => heq (H.hyperRamPlace_injective h.symm)
        simp [H.hyperRamPlace_valuation_X_sub_C_ne α' α hα' (Ne.symm heq), hne1, hne2]
    · have hne_α : α ≠ α' := fun h => by
        subst h; exact hβ0' (sq_eq_zero_iff.mp (hfα'.symm.trans hα))
      have hne1 : H.hyperInfPlace ≠ H.hyperSplitPlace α' β' hβ0' hfα' :=
        (H.hyperSplitPlace_ne_hyperInfPlace α' β' hβ0' hfα').symm
      have hne2 : H.hyperRamPlace α hα ≠ H.hyperSplitPlace α' β' hβ0' hfα' :=
        H.hyperRamPlace_ne_hyperSplitPlace α α' β' hα hβ0' hfα'
      simp [H.hyperSplitPlace_valuation_X_sub_C_ne α' β' α hβ0' hfα' hne_α, hne1, hne2]
  · have hpos_ne_inf : H.splitPlacePos α hα ≠ H.hyperInfPlace :=
      H.hyperSplitPlace_ne_hyperInfPlace _ _ _ _
    have hneg_ne_inf : H.splitPlaceNeg α hα ≠ H.hyperInfPlace :=
      H.hyperSplitPlace_ne_hyperInfPlace _ _ _ _
    have hpos_ne_neg : H.splitPlacePos α hα ≠ H.splitPlaceNeg α hα :=
      H.splitPlacePos_ne_splitPlaceNeg α hα
    rcases H.hyperPlace_classification w with rfl | ⟨α', hα', rfl⟩ | ⟨α', β', hβ0', hfα', rfl⟩
    · simp [H.hyperInfPlace_valuation_X_sub_C α, hpos_ne_inf, hneg_ne_inf]
    · have hne_α : α ≠ α' := fun h => hα (h ▸ hα')
      have hne1 : H.hyperInfPlace ≠ H.hyperRamPlace α' hα' :=
        (H.hyperRamPlace_ne_hyperInfPlace α' hα').symm
      have hne2 : H.splitPlacePos α hα ≠ H.hyperRamPlace α' hα' :=
        (H.hyperRamPlace_ne_hyperSplitPlace _ _ _ _ _ _).symm
      have hne3 : H.splitPlaceNeg α hα ≠ H.hyperRamPlace α' hα' :=
        (H.hyperRamPlace_ne_hyperSplitPlace _ _ _ _ _ _).symm
      simp [H.hyperRamPlace_valuation_X_sub_C_ne α' α hα' hne_α, hne1, hne2, hne3]
    · by_cases heq : α' = α
      · subst heq
        obtain ⟨hnr', hbranch⟩ := H.hyperSplitPlace_eq_pos_or_neg hβ0' hfα'
        have hproof_eq : hnr' = hα := Subsingleton.elim _ _
        subst hproof_eq
        rcases hbranch with hpos | hneg
        · rw [hpos]
          have hvpos : (H.splitPlacePos α' hnr').1 (H.ofPoly (Polynomial.X - Polynomial.C α')) =
              WithZero.exp (-1) :=
            H.hyperSplitPlace_valuation_X_sub_C_same _ _ _ _
          rw [hvpos]
          simp [hpos_ne_inf.symm, hpos_ne_neg.symm]
        · rw [hneg]
          have hvneg : (H.splitPlaceNeg α' hnr').1 (H.ofPoly (Polynomial.X - Polynomial.C α')) =
              WithZero.exp (-1) :=
            H.hyperSplitPlace_valuation_X_sub_C_same _ _ _ _
          rw [hvneg]
          simp [hneg_ne_inf.symm, hpos_ne_neg]
      · have hne1 : H.hyperInfPlace ≠ H.hyperSplitPlace α' β' hβ0' hfα' :=
          (H.hyperSplitPlace_ne_hyperInfPlace α' β' hβ0' hfα').symm
        have hne2 : H.splitPlacePos α hα ≠ H.hyperSplitPlace α' β' hβ0' hfα' := by
          unfold splitPlacePos
          rw [ne_eq, H.hyperSplitPlace_eq_iff]
          rintro ⟨h, _⟩; exact heq h.symm
        have hne3 : H.splitPlaceNeg α hα ≠ H.hyperSplitPlace α' β' hβ0' hfα' := by
          unfold splitPlaceNeg
          rw [ne_eq, H.hyperSplitPlace_eq_iff]
          rintro ⟨h, _⟩; exact heq h.symm
        simp [H.hyperSplitPlace_valuation_X_sub_C_ne α' β' α hβ0' hfα' (Ne.symm heq),
          hne1, hne2, hne3]

theorem ofPoly_smul (c : AlgebraicNumbers) (P : Polynomial AlgebraicNumbers) :
    H.ofPoly (c • P) = c • H.ofPoly P := by
  dsimp only [ofPoly]
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul,
    IsScalarTower.algebraMap_apply AlgebraicNumbers (RatFunc AlgebraicNumbers) (HyperField H) c]
  rfl

/-- One-step shift of a Riemann–Roch space by `H.ofPoly (X - C α)`. -/
noncomputable def riemannRochLinearShiftEquiv (D : Place (HyperField H) →₀ ℤ)
    (α : AlgebraicNumbers) :
    riemannRochSubmodule D ≃ₗ[AlgebraicNumbers]
      riemannRochSubmodule (D + H.principalDivOfLinear α) := by
  let u := H.ofPoly (Polynomial.X - Polynomial.C α)
  have hu_ne : u ≠ 0 := by
    dsimp only [u, ofPoly]
    exact (map_ne_zero_iff H.ofRat H.ofRat.injective).mpr
      ((FaithfulSMul.algebraMap_eq_zero_iff _ _).not.mpr (Polynomial.X_sub_C_ne_zero α))
  exact
    { toFun := fun f =>
        ⟨u * f.1, fun w => by
          rw [Valuation.map_mul, H.valuation_ofPoly_X_sub_C α w, Finsupp.add_apply, add_comm,
            WithZero.exp_add]
          exact mul_le_mul' le_rfl (f.2 w)⟩
      invFun := fun f' =>
        ⟨u⁻¹ * f'.1, fun w => by
          rw [Valuation.map_mul, map_inv₀, H.valuation_ofPoly_X_sub_C α w, ← WithZero.exp_neg]
          have hw := f'.2 w
          rw [Finsupp.add_apply, WithZero.exp_add] at hw
          calc WithZero.exp (-(H.principalDivOfLinear α w)) * w.1 f'.1
              ≤ WithZero.exp (-(H.principalDivOfLinear α w)) *
                  (WithZero.exp (D w) * WithZero.exp (H.principalDivOfLinear α w)) :=
                mul_le_mul' le_rfl hw
            _ = WithZero.exp (D w) := by
                rw [mul_left_comm, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero,
                  mul_one]⟩
      map_add' := fun f₁ f₂ => by ext; exact mul_add u f₁.1 f₂.1
      map_smul' := fun c f => by ext; simp [Algebra.smul_def, mul_left_comm]
      left_inv := fun f => by ext; exact inv_mul_cancel_left₀ hu_ne f.1
      right_inv := fun f' => by ext; exact mul_inv_cancel_left₀ hu_ne f'.1 }

theorem exists_xCenter_of_ne_inf (w : Place (HyperField H)) (hw : w ≠ H.hyperInfPlace) :
    ∃ α : AlgebraicNumbers,
      w.1 (H.ofPoly (Polynomial.X - Polynomial.C α)) ≤ WithZero.exp (-1 : ℤ) := by
  rcases (H.hyperPlace_classification w).resolve_left hw with
    ⟨α, hα, rfl⟩ | ⟨α, β, hβ0, hfα, rfl⟩
  · refine ⟨α, ?_⟩
    rw [H.hyperRamPlace_valuation_X_sub_C_same, WithZero.exp_le_exp]
    omega
  · refine ⟨α, ?_⟩
    rw [H.hyperSplitPlace_valuation_X_sub_C_same]

/-- Projection of a finite place `w ≠ H.hyperInfPlace` to its `X`-coordinate `α ∈ AlgebraicNumbers`. -/
noncomputable def xCenterOfFinitePlace (w : Place (HyperField H))
    (hw : w ≠ H.hyperInfPlace) : AlgebraicNumbers :=
  Classical.choose (H.exists_xCenter_of_ne_inf w hw)

theorem principalDivOfLinear_xCenter_neg (w : Place (HyperField H))
    (hw : w ≠ H.hyperInfPlace) :
    H.principalDivOfLinear (H.xCenterOfFinitePlace w hw) w ≤ -1 := by
  have hval_lt := Classical.choose_spec (H.exists_xCenter_of_ne_inf w hw)
  change w.1 (H.ofPoly (Polynomial.X - Polynomial.C (H.xCenterOfFinitePlace w hw))) ≤ _ at hval_lt
  rw [H.valuation_ofPoly_X_sub_C, WithZero.exp_le_exp] at hval_lt
  exact hval_lt

theorem principalDivOfLinear_nonpos_of_ne_inf (α : AlgebraicNumbers)
    (w : Place (HyperField H)) (hw : w ≠ H.hyperInfPlace) :
    H.principalDivOfLinear α w ≤ 0 := by
  have hv : w.1 (H.ofPoly (Polynomial.X - Polynomial.C α)) ≤ 1 :=
    (H.mem_poly_coords_iff_forall_finite_le_one (H.ofPoly (Polynomial.X - Polynomial.C α))).mpr
      ⟨⟨Polynomial.X - Polynomial.C α, (H.coordA_ofRat _).symm⟩,
       ⟨0, by dsimp only [ofPoly]; rw [H.coordB_ofRat, map_zero]⟩⟩ w hw
  have hv' : WithZero.exp (H.principalDivOfLinear α w) ≤ WithZero.exp 0 := by
    simpa only [H.valuation_ofPoly_X_sub_C α w, WithZero.exp_zero] using hv
  exact WithZero.exp_le_exp.mp hv'

/-- **Finite-Pole Clearing Lemma**:
Every divisor `D` on `HyperField H` can be shifted to a divisor `D'` with `D'.degree = D.degree`,
`∀ w ≠ H.hyperInfPlace, D' w ≤ 0`, and `riemannRochSubmodule D ≃ₗ riemannRochSubmodule D'`. -/
theorem exists_nonpos_finite_shift (D : Place (HyperField H) →₀ ℤ) :
    ∃ (D' : Place (HyperField H) →₀ ℤ),
      D'.degree = D.degree ∧
        (∀ w : Place (HyperField H), w ≠ H.hyperInfPlace → D' w ≤ 0) ∧
        Nonempty (riemannRochSubmodule D ≃ₗ[AlgebraicNumbers] riemannRochSubmodule D') := by
  let posSum : (Place (HyperField H) →₀ ℤ) → ℕ := fun E =>
    ∑ w ∈ E.support.erase H.hyperInfPlace, (E w).toNat
  suffices hstep : ∀ n : ℕ, ∀ E : Place (HyperField H) →₀ ℤ, posSum E = n →
      ∃ (D' : Place (HyperField H) →₀ ℤ),
        D'.degree = E.degree ∧
          (∀ w : Place (HyperField H), w ≠ H.hyperInfPlace → D' w ≤ 0) ∧
          Nonempty (riemannRochSubmodule E ≃ₗ[AlgebraicNumbers] riemannRochSubmodule D') from
    hstep (posSum D) D rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro E hEn
      by_cases hpos : ∃ w : Place (HyperField H), w ≠ H.hyperInfPlace ∧ 0 < E w
      · obtain ⟨w₀, hw₀_ne, hw₀_pos⟩ := hpos
        let α := H.xCenterOfFinitePlace w₀ hw₀_ne
        let E₁ := E + H.principalDivOfLinear α
        have hdeg₁ : E₁.degree = E.degree := by
          dsimp only [E₁]
          rw [map_add Finsupp.degree, H.principalDivOfLinear_degree α, add_zero]
        have hle_all : ∀ w : Place (HyperField H), w ≠ H.hyperInfPlace →
            (E₁ w).toNat ≤ (E w).toNat := by
          intro w hw
          have hnonpos := H.principalDivOfLinear_nonpos_of_ne_inf α w hw
          dsimp only [E₁]
          rw [Finsupp.add_apply]
          omega
        have hlt_w₀ : (E₁ w₀).toNat < (E w₀).toNat := by
          have hneg := H.principalDivOfLinear_xCenter_neg w₀ hw₀_ne
          dsimp only [E₁, α]
          rw [Finsupp.add_apply]
          omega
        have hsum_lt : posSum E₁ < n := by
          rw [← hEn]
          dsimp only [posSum]
          let U := (E₁.support ∪ E.support).erase H.hyperInfPlace
          have hsub₁ : E₁.support.erase H.hyperInfPlace ⊆ U :=
            Finset.erase_subset_erase _ Finset.subset_union_left
          have hsub₀ : E.support.erase H.hyperInfPlace ⊆ U :=
            Finset.erase_subset_erase _ Finset.subset_union_right
          have hsum₁ : ∑ w ∈ E₁.support.erase H.hyperInfPlace, (E₁ w).toNat =
              ∑ w ∈ U, (E₁ w).toNat := by
            refine Finset.sum_subset hsub₁ fun w _ hnot => ?_
            have hw_ne : w ≠ H.hyperInfPlace := (Finset.mem_erase.mp ‹w ∈ U›).1
            have h0 : E₁ w = 0 := Finsupp.notMem_support_iff.mp
              (fun hm => hnot (Finset.mem_erase.mpr ⟨hw_ne, hm⟩))
            simp [h0]
          have hsum₀ : ∑ w ∈ E.support.erase H.hyperInfPlace, (E w).toNat =
              ∑ w ∈ U, (E w).toNat := by
            refine Finset.sum_subset hsub₀ fun w _ hnot => ?_
            have hw_ne : w ≠ H.hyperInfPlace := (Finset.mem_erase.mp ‹w ∈ U›).1
            have h0 : E w = 0 := Finsupp.notMem_support_iff.mp
              (fun hm => hnot (Finset.mem_erase.mpr ⟨hw_ne, hm⟩))
            simp [h0]
          rw [hsum₁, hsum₀]
          have hw₀_mem : w₀ ∈ U := Finset.mem_erase.mpr
            ⟨hw₀_ne, Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr (by omega))⟩
          exact Finset.sum_lt_sum
            (fun w hwU => hle_all w (Finset.mem_erase.mp hwU).1)
            ⟨w₀, hw₀_mem, hlt_w₀⟩
        obtain ⟨D', hD'_deg, hD'_nonpos, ⟨equiv₁⟩⟩ := ih (posSum E₁) hsum_lt E₁ rfl
        exact ⟨D', hD'_deg.trans hdeg₁, hD'_nonpos,
          ⟨(H.riemannRochLinearShiftEquiv E α).trans equiv₁⟩⟩
      · push Not at hpos
        exact ⟨E, rfl, hpos, ⟨LinearEquiv.refl _ _⟩⟩

/-! ## 4. Surjectivity of the CRT–Hensel polynomial remainder map via odd-degree parity -/

/-- Monic remainder map `(R_odd * A + S * B) %ₘ Q : degreeLT M_A × degreeLT M_B →ₗ degreeLT d_Q`. -/
noncomputable def hyperRemainderMap (Q R_odd S : Polynomial AlgebraicNumbers)
    (hQ : Q.Monic) (M_A M_B : ℕ) :
    (Polynomial.degreeLT AlgebraicNumbers M_A × Polynomial.degreeLT AlgebraicNumbers M_B) →ₗ[AlgebraicNumbers]
      Polynomial.degreeLT AlgebraicNumbers Q.natDegree where
  toFun p :=
    ⟨(R_odd * p.1.1 + S * p.2.1) %ₘ Q, by
      rw [Polynomial.mem_degreeLT]
      by_cases hQ0 : Q.natDegree = 0
      · have hQ1 : Q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQ hQ0
        simp [hQ1]
      · have hlt := Polynomial.degree_modByMonic_lt (R_odd * p.1.1 + S * p.2.1) hQ
        rwa [Polynomial.degree_eq_natDegree hQ.ne_zero] at hlt⟩
  map_add' p₁ p₂ := by
    apply Subtype.ext
    change (R_odd * (p₁.1.1 + p₂.1.1) + S * (p₁.2.1 + p₂.2.1)) %ₘ Q =
      (R_odd * p₁.1.1 + S * p₁.2.1) %ₘ Q + (R_odd * p₂.1.1 + S * p₂.2.1) %ₘ Q
    rw [show R_odd * (p₁.1.1 + p₂.1.1) + S * (p₁.2.1 + p₂.2.1) =
        (R_odd * p₁.1.1 + S * p₁.2.1) + (R_odd * p₂.1.1 + S * p₂.2.1) by ring,
      Polynomial.add_modByMonic]
  map_smul' c p := by
    apply Subtype.ext
    change (R_odd * (c • p.1.1) + S * (c • p.2.1)) %ₘ Q =
      c • ((R_odd * p.1.1 + S * p.2.1) %ₘ Q)
    rw [show R_odd * (c • p.1.1) + S * (c • p.2.1) =
        c • (R_odd * p.1.1 + S * p.2.1) by
          simp only [Algebra.smul_def]; ring,
      Polynomial.smul_modByMonic]

theorem modByMonic_mul_modByMonic {Q : Polynomial AlgebraicNumbers} (hQ : Q.Monic)
    (A B : Polynomial AlgebraicNumbers) :
    (A * (B %ₘ Q)) %ₘ Q = (A * B) %ₘ Q := by
  have hdiff : Q ∣ A * B - A * (B %ₘ Q) := by
    have hdiv := Polynomial.modByMonic_add_div B Q
    have heq : A * B - A * (B %ₘ Q) = Q * (A * (B /ₘ Q)) := by
      calc A * B - A * (B %ₘ Q)
          = A * (B - B %ₘ Q) := by ring
        _ = A * (Q * (B /ₘ Q)) := by
            congr 1; linear_combination hdiv.symm
        _ = Q * (A * (B /ₘ Q)) := by ring
    exact ⟨A * (B /ₘ Q), heq⟩
  have h0 : (A * B - A * (B %ₘ Q)) %ₘ Q = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd hQ).mpr hdiff
  rw [Polynomial.sub_modByMonic, sub_eq_zero] at h0
  exact h0.symm

theorem natDegree_lt_of_top_coeff_orthog {Q U : Polynomial AlgebraicNumbers}
    (hQ : Q.Monic) (hdQ : 0 < Q.natDegree)
    (hU_deg : U ∈ Polynomial.degreeLT AlgebraicNumbers Q.natDegree)
    {M : ℕ}
    (horth : ∀ j : ℕ, j < M → ((U * Polynomial.X ^ j) %ₘ Q).coeff (Q.natDegree - 1) = 0)
    (hU_ne : U ≠ 0) :
    M < Q.natDegree ∧ U.natDegree + M < Q.natDegree := by
  rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hU_ne] at hU_deg
  have hUr : U.natDegree < Q.natDegree := WithBot.coe_lt_coe.mp hU_deg
  by_contra hnot
  have hge : Q.natDegree ≤ U.natDegree + M := by omega
  let j : ℕ := Q.natDegree - 1 - U.natDegree
  have hj_lt : j < M := by omega
  have hrj : U.natDegree + j = Q.natDegree - 1 := by omega
  have hUX_deg : (U * Polynomial.X ^ j).degree < Q.degree := by
    have hX_ne : (Polynomial.X : Polynomial AlgebraicNumbers) ^ j ≠ 0 :=
      pow_ne_zero j Polynomial.X_ne_zero
    rw [Polynomial.degree_eq_natDegree (mul_ne_zero hU_ne hX_ne),
        Polynomial.degree_eq_natDegree hQ.ne_zero,
        Polynomial.natDegree_mul hU_ne hX_ne, Polynomial.natDegree_X_pow, hrj]
    exact WithBot.coe_lt_coe.mpr (Nat.sub_lt hdQ Nat.one_pos)
  have hmod_self : (U * Polynomial.X ^ j) %ₘ Q = U * Polynomial.X ^ j :=
    (Polynomial.modByMonic_eq_self_iff hQ).mpr hUX_deg
  have hcoeff0 := horth j hj_lt
  rw [hmod_self, ← hrj, Polynomial.coeff_mul_X_pow] at hcoeff0
  exact Polynomial.leadingCoeff_ne_zero.mpr hU_ne hcoeff0

/-- **Degree-Parity Surjectivity Theorem**:
Let `H.poly = R_odd * H_rem` with `deg H.poly = 2 * g + 1` odd, `Q` monic and coprime to `R_odd`,
and `Q ∣ (H.poly - S^2)`. Whenever the degree bounds `M_A, M_B` satisfy
`(2 * g + 1 - deg R_odd) + 2 * (deg Q - M_A - 1) < deg Q` (if `M_A < deg Q`) and
`deg R_odd + 2 * (deg Q - M_B - 1) < deg Q` (if `M_B < deg Q`), the remainder map
`hyperRemainderMap Q R_odd S hQ M_A M_B` is surjective onto `degreeLT AlgebraicNumbers Q.natDegree`. -/
theorem surjective_hyperRemainderMap
    (Q R_odd H_rem S : Polynomial AlgebraicNumbers)
    (hQ : Q.Monic) (hfac : H.poly = R_odd * H_rem)
    (hcop : IsCoprime Q R_odd) (hS_sq : Q ∣ H.poly - S ^ 2)
    (M_A M_B : ℕ)
    (hdegA : M_A < Q.natDegree →
      H_rem.natDegree + 2 * (Q.natDegree - M_A - 1) < Q.natDegree)
    (hdegB : M_B < Q.natDegree →
      R_odd.natDegree + 2 * (Q.natDegree - M_B - 1) < Q.natDegree) :
    Function.Surjective (hyperRemainderMap Q R_odd S hQ M_A M_B) := by
  let Ψ := hyperRemainderMap Q R_odd S hQ M_A M_B
  by_cases hdQ0 : Q.natDegree = 0
  · intro y
    refine ⟨0, Subtype.ext ?_⟩
    let p : Polynomial AlgebraicNumbers := y.1
    have hy : p.degree < (Q.natDegree : WithBot ℕ) := Polynomial.mem_degreeLT.mp y.2
    rw [hdQ0] at hy
    have hy0 : p = 0 := by
      by_contra hy_ne
      rw [Polynomial.degree_eq_natDegree hy_ne] at hy
      norm_cast at hy
    rw [map_zero]
    exact hy0.symm
  · have hdQ_pos : 0 < Q.natDegree := Nat.pos_of_ne_zero hdQ0
    let V := Polynomial.degreeLT AlgebraicNumbers Q.natDegree
    let _ : FiniteDimensional AlgebraicNumbers V :=
      Module.Finite.of_basis (Polynomial.degreeLT.basis AlgebraicNumbers Q.natDegree)
    have hfinV : finrank AlgebraicNumbers V = Q.natDegree := by
      rw [Module.finrank_eq_card_basis (Polynomial.degreeLT.basis AlgebraicNumbers Q.natDegree),
        Fintype.card_fin]
    by_contra hnot_surj
    have hrange_ne : Ψ.range ≠ ⊤ := fun htop =>
      hnot_surj fun y => LinearMap.mem_range.mp (htop ▸ Submodule.mem_top)
    have hfin_lt : finrank AlgebraicNumbers (Ψ.range →ₗ[AlgebraicNumbers] AlgebraicNumbers) <
        finrank AlgebraicNumbers V := by
      rw [finrank_linearMap_self]
      exact Submodule.finrank_lt hrange_ne
    -- Top-coefficient pairing restricted to Ψ.range
    let pairToRange : V →ₗ[AlgebraicNumbers] (Ψ.range →ₗ[AlgebraicNumbers] AlgebraicNumbers) :=
      { toFun := fun W =>
          { toFun := fun s => ((W.1 * s.1.1) %ₘ Q).coeff (Q.natDegree - 1)
            map_add' := fun s₁ s₂ => by
              change ((W.1 * (s₁.1.1 + s₂.1.1)) %ₘ Q).coeff (Q.natDegree - 1) = _
              rw [mul_add, Polynomial.add_modByMonic, Polynomial.coeff_add]
            map_smul' := fun c s => by
              change ((W.1 * (c • s.1.1)) %ₘ Q).coeff (Q.natDegree - 1) =
                c • ((W.1 * s.1.1) %ₘ Q).coeff (Q.natDegree - 1)
              rw [mul_smul_comm, Polynomial.smul_modByMonic, Polynomial.coeff_smul] }
        map_add' := fun W₁ W₂ => by
          ext s
          change (((W₁.1 + W₂.1) * s.1.1) %ₘ Q).coeff (Q.natDegree - 1) =
            ((W₁.1 * s.1.1) %ₘ Q).coeff (Q.natDegree - 1) +
              ((W₂.1 * s.1.1) %ₘ Q).coeff (Q.natDegree - 1)
          rw [add_mul, Polynomial.add_modByMonic, Polynomial.coeff_add]
        map_smul' := fun c W => by
          ext s
          change (((c • W.1) * s.1.1) %ₘ Q).coeff (Q.natDegree - 1) =
            c • ((W.1 * s.1.1) %ₘ Q).coeff (Q.natDegree - 1)
          rw [smul_mul_assoc, Polynomial.smul_modByMonic, Polynomial.coeff_smul] }
    obtain ⟨W, hW_ne, hW_ker⟩ := exists_nonzero_ker_of_finrank_lt pairToRange hfin_lt
    have hW_poly_ne : W.1 ≠ 0 := fun h0 => hW_ne (Subtype.ext h0)
    have hW_orth : ∀ p, ((W.1 * (Ψ p).1) %ₘ Q).coeff (Q.natDegree - 1) = 0 := by
      intro p
      have happ := LinearMap.congr_fun hW_ker ⟨Ψ p, LinearMap.mem_range_self Ψ p⟩
      exact happ
    clear hW_ker
    clear_value pairToRange
    let W_A := (W.1 * R_odd) %ₘ Q
    let W_B := (W.1 * S) %ₘ Q
    have hWA_mem : W_A ∈ V := by
      rw [Polynomial.mem_degreeLT, ← Polynomial.degree_eq_natDegree hQ.ne_zero]
      exact Polynomial.degree_modByMonic_lt _ hQ
    have hWB_mem : W_B ∈ V := by
      rw [Polynomial.mem_degreeLT, ← Polynomial.degree_eq_natDegree hQ.ne_zero]
      exact Polynomial.degree_modByMonic_lt _ hQ
    have horthA : ∀ j < M_A, ((W_A * Polynomial.X ^ j) %ₘ Q).coeff (Q.natDegree - 1) = 0 := by
      intro j hj
      have hmemX : Polynomial.X ^ j ∈ Polynomial.degreeLT AlgebraicNumbers M_A := by
        rw [Polynomial.mem_degreeLT, Polynomial.degree_X_pow]
        exact WithBot.coe_lt_coe.mpr hj
      have h0 := hW_orth (⟨Polynomial.X ^ j, hmemX⟩, 0)
      change ((W.1 * ((R_odd * Polynomial.X ^ j + S * 0) %ₘ Q)) %ₘ Q).coeff (Q.natDegree - 1) = 0 at h0
      rw [mul_zero, add_zero, modByMonic_mul_modByMonic hQ, ← mul_assoc] at h0
      have hsym : ((W_A * Polynomial.X ^ j) %ₘ Q) = ((W.1 * R_odd * Polynomial.X ^ j) %ₘ Q) := by
        dsimp only [W_A]
        rw [mul_comm ((W.1 * R_odd) %ₘ Q), modByMonic_mul_modByMonic hQ, mul_comm]
      rw [hsym, h0]
    have horthB : ∀ j < M_B, ((W_B * Polynomial.X ^ j) %ₘ Q).coeff (Q.natDegree - 1) = 0 := by
      intro j hj
      have hmemX : Polynomial.X ^ j ∈ Polynomial.degreeLT AlgebraicNumbers M_B := by
        rw [Polynomial.mem_degreeLT, Polynomial.degree_X_pow]
        exact WithBot.coe_lt_coe.mpr hj
      have h0 := hW_orth (0, ⟨Polynomial.X ^ j, hmemX⟩)
      change ((W.1 * ((R_odd * 0 + S * Polynomial.X ^ j) %ₘ Q)) %ₘ Q).coeff (Q.natDegree - 1) = 0 at h0
      rw [mul_zero, zero_add, modByMonic_mul_modByMonic hQ, ← mul_assoc] at h0
      have hsym : ((W_B * Polynomial.X ^ j) %ₘ Q) = ((W.1 * S * Polynomial.X ^ j) %ₘ Q) := by
        dsimp only [W_B]
        rw [mul_comm ((W.1 * S) %ₘ Q), modByMonic_mul_modByMonic hQ, mul_comm]
      rw [hsym, h0]
    -- Show Q divides H_rem * W_A^2 - R_odd * W_B^2
    have hQdvd_rel : Q ∣ H_rem * W_A ^ 2 - R_odd * W_B ^ 2 := by
      have hdA : Q ∣ W.1 * R_odd - W_A := by
        rw [← Polynomial.modByMonic_eq_zero_iff_dvd hQ, Polynomial.sub_modByMonic]
        dsimp only [W_A]
        have hlt := Polynomial.degree_modByMonic_lt (W.1 * R_odd) hQ
        rw [(Polynomial.modByMonic_eq_self_iff hQ).mpr hlt, sub_self]
      have hdB : Q ∣ W.1 * S - W_B := by
        rw [← Polynomial.modByMonic_eq_zero_iff_dvd hQ, Polynomial.sub_modByMonic]
        dsimp only [W_B]
        have hlt := Polynomial.degree_modByMonic_lt (W.1 * S) hQ
        rw [(Polynomial.modByMonic_eq_self_iff hQ).mpr hlt, sub_self]
      obtain ⟨QA, hQA⟩ := hdA
      obtain ⟨QB, hQB⟩ := hdB
      obtain ⟨QS, hQS⟩ := hS_sq
      have hWA_eq : W_A = W.1 * R_odd - Q * QA := by linear_combination -hQA
      have hWB_eq : W_B = W.1 * S - Q * QB := by linear_combination -hQB
      have hS2_eq : R_odd * H_rem - S ^ 2 = Q * QS := by
        rw [← hfac]; exact hQS
      refine ⟨W.1 ^ 2 * R_odd * QS - H_rem * QA * (2 * W.1 * R_odd - Q * QA) +
        R_odd * QB * (2 * W.1 * S - Q * QB), ?_⟩
      rw [hWA_eq, hWB_eq]
      linear_combination W.1 ^ 2 * R_odd * hS2_eq
    have hR_ne : R_odd ≠ 0 := left_ne_zero_of_mul (hfac ▸ H.poly_ne_zero)
    have hHrem_ne : H_rem ≠ 0 := right_ne_zero_of_mul (hfac ▸ H.poly_ne_zero)
    -- Bound degree of H_rem * W_A^2 - R_odd * W_B^2 strictly below Q.degree
    have hrel_deg_lt : (H_rem * W_A ^ 2 - R_odd * W_B ^ 2).degree < Q.degree := by
      rw [Polynomial.degree_eq_natDegree hQ.ne_zero]
      refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
      · by_cases hWA0 : W_A = 0
        · simp [hWA0]
        · obtain ⟨hMA_lt, hWA_lt⟩ := natDegree_lt_of_top_coeff_orthog hQ hdQ_pos hWA_mem horthA hWA0
          have hbound := hdegA hMA_lt
          have hmul_ne : H_rem * W_A ^ 2 ≠ 0 := mul_ne_zero hHrem_ne (pow_ne_zero 2 hWA0)
          rw [Polynomial.degree_eq_natDegree hmul_ne]
          norm_cast
          rw [Polynomial.natDegree_mul hHrem_ne (pow_ne_zero 2 hWA0), Polynomial.natDegree_pow]
          omega
      · by_cases hWB0 : W_B = 0
        · simp [hWB0]
        · obtain ⟨hMB_lt, hWB_lt⟩ := natDegree_lt_of_top_coeff_orthog hQ hdQ_pos hWB_mem horthB hWB0
          have hbound := hdegB hMB_lt
          have hmul_ne : R_odd * W_B ^ 2 ≠ 0 := mul_ne_zero hR_ne (pow_ne_zero 2 hWB0)
          rw [Polynomial.degree_eq_natDegree hmul_ne]
          norm_cast
          rw [Polynomial.natDegree_mul hR_ne (pow_ne_zero 2 hWB0), Polynomial.natDegree_pow]
          omega
    have hrel_eq_zero : H_rem * W_A ^ 2 - R_odd * W_B ^ 2 = 0 := by
      have hmod0 := (Polynomial.modByMonic_eq_zero_iff_dvd hQ).mpr hQdvd_rel
      rwa [(Polynomial.modByMonic_eq_self_iff hQ).mpr hrel_deg_lt] at hmod0
    have hpoly_sq : H.poly * W_A ^ 2 = (R_odd * W_B) ^ 2 := by
      rw [hfac]
      linear_combination R_odd * hrel_eq_zero
    have hWA_zero : W_A = 0 := by
      by_contra hWA_ne
      have hlhs_ne : H.poly * W_A ^ 2 ≠ 0 := mul_ne_zero H.poly_ne_zero (pow_ne_zero 2 hWA_ne)
      have hrhs_ne : R_odd * W_B ≠ 0 := fun h0 => by
        rw [h0, zero_pow (by decide)] at hpoly_sq
        exact hlhs_ne hpoly_sq
      have hnd := congrArg Polynomial.natDegree hpoly_sq
      rw [Polynomial.natDegree_mul H.poly_ne_zero (pow_ne_zero 2 hWA_ne),
          H.natDegree_eq, Polynomial.natDegree_pow, Polynomial.natDegree_pow] at hnd
      omega
    have hQdvd_WR : Q ∣ W.1 * R_odd :=
      (Polynomial.modByMonic_eq_zero_iff_dvd hQ).mp hWA_zero
    have hQdvd_W : Q ∣ W.1 := hcop.dvd_of_dvd_mul_right hQdvd_WR
    have hW_deg_lt : W.1.degree < Q.degree := by
      have hmem := W.2
      rwa [Polynomial.mem_degreeLT, ← Polynomial.degree_eq_natDegree hQ.ne_zero] at hmem
    have hW0 : W.1 = 0 := by
      have hmod0 := (Polynomial.modByMonic_eq_zero_iff_dvd hQ).mpr hQdvd_W
      rwa [(Polynomial.modByMonic_eq_self_iff hQ).mpr hW_deg_lt] at hmod0
    exact hW_poly_ne hW0

/-! ## 5. Exact Riemann–Roch dimension for finite-nonpositive divisors & `Genus (HyperField H) g` -/

theorem finrank_of_surjective_kerEquiv {W : Type*} [AddCommGroup W] [Module AlgebraicNumbers W]
    {M_A M_B d_Q : ℕ}
    (Ψ : (Polynomial.degreeLT AlgebraicNumbers M_A ×
          Polynomial.degreeLT AlgebraicNumbers M_B) →ₗ[AlgebraicNumbers]
         Polynomial.degreeLT AlgebraicNumbers d_Q)
    (hsurj : Function.Surjective Ψ)
    (e : Ψ.ker ≃ₗ[AlgebraicNumbers] W) :
    finrank AlgebraicNumbers W + d_Q = M_A + M_B := by
  let _ : Module.Free AlgebraicNumbers (Polynomial.degreeLT AlgebraicNumbers M_A) :=
    Module.Free.of_basis (Polynomial.degreeLT.basis AlgebraicNumbers M_A)
  let _ : Module.Free AlgebraicNumbers (Polynomial.degreeLT AlgebraicNumbers M_B) :=
    Module.Free.of_basis (Polynomial.degreeLT.basis AlgebraicNumbers M_B)
  let _ : Module.Finite AlgebraicNumbers (Polynomial.degreeLT AlgebraicNumbers M_A) :=
    Module.Finite.of_basis (Polynomial.degreeLT.basis AlgebraicNumbers M_A)
  let _ : Module.Finite AlgebraicNumbers (Polynomial.degreeLT AlgebraicNumbers M_B) :=
    Module.Finite.of_basis (Polynomial.degreeLT.basis AlgebraicNumbers M_B)
  let _ : Module.Finite AlgebraicNumbers (Polynomial.degreeLT AlgebraicNumbers d_Q) :=
    Module.Finite.of_basis (Polynomial.degreeLT.basis AlgebraicNumbers d_Q)
  have hrn := LinearMap.finrank_range_add_finrank_ker Ψ
  have hrange_top : Ψ.range = ⊤ := LinearMap.range_eq_top.mpr hsurj
  rw [hrange_top, finrank_top,
    Module.finrank_eq_card_basis (Polynomial.degreeLT.basis AlgebraicNumbers d_Q),
    Fintype.card_fin, Module.finrank_prod,
    Module.finrank_eq_card_basis (Polynomial.degreeLT.basis AlgebraicNumbers M_A),
    Module.finrank_eq_card_basis (Polynomial.degreeLT.basis AlgebraicNumbers M_B),
    Fintype.card_fin, Fintype.card_fin,
    LinearEquiv.finrank_eq e] at hrn
  omega

set_option maxHeartbeats 500000 in
/-- For `D'` with `D' w ≤ 0` at every finite place `w ≠ H.hyperInfPlace` and `2 * g - 1 ≤ D'.degree`,
`finrank AlgebraicNumbers (riemannRochSubmodule D') + g = D'.degree + 1`. -/
theorem finrank_riemannRoch_of_finite_nonpos
    (D' : Place (HyperField H) →₀ ℤ)
    (hnonpos : ∀ w : Place (HyperField H), w ≠ H.hyperInfPlace → D' w ≤ 0)
    (hdeg : 2 * (g : ℤ) - 1 ≤ D'.degree) :
    (finrank AlgebraicNumbers (riemannRochSubmodule D') : ℤ) + (g : ℤ) = D'.degree + 1 := by
  let m : ℤ := D' H.hyperInfPlace
  -- Collect all x-centers of finite places in D'.support, plus all roots of H.poly
  let S_fin : Finset (Place (HyperField H)) := D'.support.erase H.hyperInfPlace
  let S_X : Finset AlgebraicNumbers :=
    S_fin.attach.image (fun w => H.xCenterOfFinitePlace w.1 (Finset.mem_erase.mp w.2).1)
  -- Required vanishing order n(w) ≥ 0 at every finite place w
  let req : Place (HyperField H) → ℕ := fun w => (-D' w).toNat
  have hD'_finite : ∀ w : Place (HyperField H), w ≠ H.hyperInfPlace →
      D' w = -(req w : ℤ) := by
    intro w hw
    have hle := hnonpos w hw
    dsimp only [req]
    omega
  -- Total finite degree d = ∑_{w ∈ S_fin} req w
  let d : ℕ := ∑ w ∈ S_fin, req w
  have hD'_deg : D'.degree = m - (d : ℤ) := by
    rw [Finsupp.degree_apply]
    by_cases hinf_mem : H.hyperInfPlace ∈ D'.support
    · rw [← Finset.insert_erase hinf_mem,
        Finset.sum_insert (Finset.notMem_erase H.hyperInfPlace D'.support)]
      have hsum_fin : ∑ w ∈ S_fin, D' w = -(d : ℤ) := by
        dsimp only [d]
        rw [Nat.cast_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun w hw => ?_
        rw [hD'_finite w (Finset.mem_erase.mp hw).1]
      dsimp only [m, S_fin] at hsum_fin ⊢
      omega
    · have hm0 : m = 0 := Finsupp.notMem_support_iff.mp hinf_mem
      have hS_eq : S_fin = D'.support := Finset.erase_eq_of_notMem hinf_mem
      rw [← hS_eq]
      have hsum_fin : ∑ w ∈ S_fin, D' w = -(d : ℤ) := by
        dsimp only [d]
        rw [Nat.cast_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun w hw => ?_
        rw [hD'_finite w (Finset.mem_erase.mp hw).1]
      omega
  have hm_ge : (d : ℤ) + 2 * (g : ℤ) - 1 ≤ m := by omega
  -- Partition S_X into roots S_ram and non-roots S_split of H.poly
  let S_ram : Finset AlgebraicNumbers := S_X.filter (fun α => H.poly.IsRoot α)
  let S_split : Finset AlgebraicNumbers := S_X.filter (fun α => ¬ H.poly.IsRoot α)
  -- Helper: any finite place w with req w > 0 has its x-center in S_X
  have hram_mem_SX : ∀ (α : AlgebraicNumbers) (hα : H.poly.IsRoot α),
      0 < req (H.hyperRamPlace α hα) → α ∈ S_X := by
    intro α hα hpos
    have hDw_ne : D' (H.hyperRamPlace α hα) ≠ 0 := by
      have h := hD'_finite _ (H.hyperRamPlace_ne_hyperInfPlace α hα)
      omega
    have hw_mem : H.hyperRamPlace α hα ∈ S_fin :=
      Finset.mem_erase.mpr ⟨H.hyperRamPlace_ne_hyperInfPlace α hα,
        Finsupp.mem_support_iff.mpr hDw_ne⟩
    have hx_eq : H.xCenterOfFinitePlace (H.hyperRamPlace α hα)
        (H.hyperRamPlace_ne_hyperInfPlace α hα) = α := by
      have hneg := H.principalDivOfLinear_xCenter_neg (H.hyperRamPlace α hα)
        (H.hyperRamPlace_ne_hyperInfPlace α hα)
      by_contra hne
      have hv := H.hyperRamPlace_valuation_X_sub_C_ne α
        (H.xCenterOfFinitePlace (H.hyperRamPlace α hα)
          (H.hyperRamPlace_ne_hyperInfPlace α hα)) hα hne
      rw [H.valuation_ofPoly_X_sub_C, ← WithZero.exp_zero, WithZero.exp_inj] at hv
      omega
    rw [← hx_eq]
    exact Finset.mem_image.mpr ⟨⟨H.hyperRamPlace α hα, hw_mem⟩, Finset.mem_attach _ _, rfl⟩
  have hsplit_mem_SX : ∀ (α β : AlgebraicNumbers) (hβ0 : β ≠ 0) (hfα : H.poly.eval α = β ^ 2),
      0 < req (H.hyperSplitPlace α β hβ0 hfα) → α ∈ S_X := by
    intro α β hβ0 hfα hpos
    have hw_ne := H.hyperSplitPlace_ne_hyperInfPlace α β hβ0 hfα
    have hDw_ne : D' (H.hyperSplitPlace α β hβ0 hfα) ≠ 0 := by
      have h := hD'_finite _ hw_ne
      omega
    have hw_mem : H.hyperSplitPlace α β hβ0 hfα ∈ S_fin :=
      Finset.mem_erase.mpr ⟨hw_ne, Finsupp.mem_support_iff.mpr hDw_ne⟩
    have hx_eq : H.xCenterOfFinitePlace (H.hyperSplitPlace α β hβ0 hfα) hw_ne = α := by
      have hneg := H.principalDivOfLinear_xCenter_neg (H.hyperSplitPlace α β hβ0 hfα) hw_ne
      by_contra hne
      have hv := H.hyperSplitPlace_valuation_X_sub_C_ne α β
        (H.xCenterOfFinitePlace (H.hyperSplitPlace α β hβ0 hfα) hw_ne) hβ0 hfα hne
      rw [H.valuation_ofPoly_X_sub_C, ← WithZero.exp_zero, WithZero.exp_inj] at hv
      omega
    rw [← hx_eq]
    exact Finset.mem_image.mpr ⟨⟨H.hyperSplitPlace α β hβ0 hfα, hw_mem⟩, Finset.mem_attach _ _, rfl⟩
  -- Local exponents on S_ram and S_split
  let rRam : AlgebraicNumbers → ℕ := fun α =>
    if hα : H.poly.IsRoot α then req (H.hyperRamPlace α hα) else 0
  let rPos : AlgebraicNumbers → ℕ := fun α =>
    if hα : ¬ H.poly.IsRoot α then req (H.splitPlacePos α hα) else 0
  let rNeg : AlgebraicNumbers → ℕ := fun α =>
    if hα : ¬ H.poly.IsRoot α then req (H.splitPlaceNeg α hα) else 0
  let rMin : AlgebraicNumbers → ℕ := fun α => min (rPos α) (rNeg α)
  let sSplit : AlgebraicNumbers → ℕ := fun α => max (rPos α) (rNeg α) - rMin α
  -- Chosen branch sign β̃(α) for split places: if rPos α ≥ rNeg α then +splitSqrt else -splitSqrt
  let betaDom : AlgebraicNumbers → AlgebraicNumbers := fun α =>
    if hα : ¬ H.poly.IsRoot α then
      if rNeg α ≤ rPos α then H.splitSqrt α hα else -H.splitSqrt α hα
    else 0
  let P_split : AlgebraicNumbers → Polynomial AlgebraicNumbers := fun α =>
    henselSqrtPoly H.poly α (betaDom α) (sSplit α)
  -- Verify d = ∑_{α ∈ S_ram} rRam α + ∑_{α ∈ S_split} (rPos α + rNeg α)
  have hd_decomp : d = (∑ α ∈ S_ram, rRam α) + ∑ α ∈ S_split, (rPos α + rNeg α) := by
    -- Map places in S_fin into disjoint image subsets
    let ramMap : {α // α ∈ S_ram} → Place (HyperField H) := fun x =>
      H.hyperRamPlace x.1 (Finset.mem_filter.mp x.2).2
    let posMap : {α // α ∈ S_split} → Place (HyperField H) := fun x =>
      H.splitPlacePos x.1 (Finset.mem_filter.mp x.2).2
    let negMap : {α // α ∈ S_split} → Place (HyperField H) := fun x =>
      H.splitPlaceNeg x.1 (Finset.mem_filter.mp x.2).2
    let U_places : Finset (Place (HyperField H)) :=
      (S_ram.attach.image ramMap) ∪
        ((S_split.attach.image posMap) ∪ (S_split.attach.image negMap))
    have hSfin_sub : S_fin ⊆ U_places := by
      intro w hw
      have hw_ne : w ≠ H.hyperInfPlace := (Finset.mem_erase.mp hw).1
      have hDw_ne : D' w ≠ 0 := Finsupp.mem_support_iff.mp (Finset.mem_erase.mp hw).2
      have hreq_pos : 0 < req w := by
        have h := hD'_finite w hw_ne; omega
      rcases (H.hyperPlace_classification w).resolve_left hw_ne with
        ⟨α, hα, rfl⟩ | ⟨α, β, hβ0, hfα, rfl⟩
      · have hmem : α ∈ S_ram := Finset.mem_filter.mpr ⟨hram_mem_SX α hα hreq_pos, hα⟩
        exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨⟨α, hmem⟩, Finset.mem_attach _ _, rfl⟩)
      · obtain ⟨hα, hbr⟩ := H.hyperSplitPlace_eq_pos_or_neg hβ0 hfα
        have hmem : α ∈ S_split := Finset.mem_filter.mpr ⟨hsplit_mem_SX α β hβ0 hfα hreq_pos, hα⟩
        rcases hbr with hpos | hneg
        · rw [hpos]
          exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨⟨α, hmem⟩, Finset.mem_attach _ _, rfl⟩))
        · rw [hneg]
          exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨⟨α, hmem⟩, Finset.mem_attach _ _, rfl⟩))
    have hd_U : d = ∑ w ∈ U_places, req w := by
      dsimp only [d]
      refine Finset.sum_subset hSfin_sub fun w hwU hnot => ?_
      have hw_ne : w ≠ H.hyperInfPlace := by
        rcases Finset.mem_union.mp hwU with h1 | h2
        · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1
          exact H.hyperRamPlace_ne_hyperInfPlace _ _
        · rcases Finset.mem_union.mp h2 with h2a | h2b
          · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h2a
            exact H.hyperSplitPlace_ne_hyperInfPlace _ _ _ _
          · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h2b
            exact H.hyperSplitPlace_ne_hyperInfPlace _ _ _ _
      have h0 : D' w = 0 := Finsupp.notMem_support_iff.mp
        (fun hm => hnot (Finset.mem_erase.mpr ⟨hw_ne, hm⟩))
      simp [req, h0]
    have hdisj1 : Disjoint (S_ram.attach.image ramMap)
        ((S_split.attach.image posMap) ∪ (S_split.attach.image negMap)) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hw1
      rcases Finset.mem_union.mp hw2 with hw2a | hw2b
      · obtain ⟨y, _, heq⟩ := Finset.mem_image.mp hw2a
        exact H.hyperRamPlace_ne_hyperSplitPlace _ _ _ _ _ _ heq.symm
      · obtain ⟨y, _, heq⟩ := Finset.mem_image.mp hw2b
        exact H.hyperRamPlace_ne_hyperSplitPlace _ _ _ _ _ _ heq.symm
    have hdisj2 : Disjoint (S_split.attach.image posMap) (S_split.attach.image negMap) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hw1
      obtain ⟨y, _, heq⟩ := Finset.mem_image.mp hw2
      have hα_eq : y.1 = x.1 := (H.hyperSplitPlace_eq_iff.mp heq).1
      have hyx : y = x := Subtype.ext hα_eq
      subst hyx
      exact H.splitPlacePos_ne_splitPlaceNeg y.1 (Finset.mem_filter.mp y.2).2 heq.symm
    rw [hd_U, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
    have hram_inj : Set.InjOn ramMap S_ram.attach := fun x _ y _ h =>
      Subtype.ext (H.hyperRamPlace_injective h)
    have hpos_inj : Set.InjOn posMap S_split.attach := fun x _ y _ h =>
      Subtype.ext (H.hyperSplitPlace_eq_iff.mp h).1
    have hneg_inj : Set.InjOn negMap S_split.attach := fun x _ y _ h =>
      Subtype.ext (H.hyperSplitPlace_eq_iff.mp h).1
    rw [Finset.sum_image hram_inj, Finset.sum_image hpos_inj, Finset.sum_image hneg_inj,
      ← Finset.sum_add_distrib]
    congr 1
    · calc ∑ x ∈ S_ram.attach, req (ramMap x)
          = ∑ x ∈ S_ram.attach, rRam x.1 := by
              refine Finset.sum_congr rfl fun x _ => ?_
              have hx := (Finset.mem_filter.mp x.2).2
              simp only [ramMap, rRam, hx, ↓reduceDIte]
        _ = ∑ α ∈ S_ram, rRam α := Finset.sum_attach S_ram rRam
    · calc ∑ x ∈ S_split.attach, (req (posMap x) + req (negMap x))
          = ∑ x ∈ S_split.attach, (rPos x.1 + rNeg x.1) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              have hx := (Finset.mem_filter.mp x.2).2
              simp only [posMap, negMap, rPos, rNeg, hx, not_false_eq_true, ↓reduceDIte]
        _ = ∑ α ∈ S_split, (rPos α + rNeg α) :=
              Finset.sum_attach S_split (fun α => rPos α + rNeg α)
  -- Define U_A, U_B, R_odd, Q
  let S_odd : Finset AlgebraicNumbers := S_ram.filter (fun α => rRam α % 2 = 1)
  let R_odd : Polynomial AlgebraicNumbers := ∏ α ∈ S_odd, (Polynomial.X - Polynomial.C α)
  let U_B : Polynomial AlgebraicNumbers :=
    (∏ α ∈ S_ram, (Polynomial.X - Polynomial.C α) ^ (rRam α / 2)) *
      (∏ α ∈ S_split, (Polynomial.X - Polynomial.C α) ^ (rMin α))
  let U_A : Polynomial AlgebraicNumbers := R_odd * U_B
  let Q : Polynomial AlgebraicNumbers :=
    ∏ α ∈ S_split, (Polynomial.X - Polynomial.C α) ^ (sSplit α)
  have hR_monic : R_odd.Monic := Polynomial.monic_prod_of_monic _ _
    fun α _ => Polynomial.monic_X_sub_C α
  have hUB_monic : U_B.Monic :=
    (Polynomial.monic_prod_of_monic _ _ fun α _ => (Polynomial.monic_X_sub_C α).pow _).mul
      (Polynomial.monic_prod_of_monic _ _ fun α _ => (Polynomial.monic_X_sub_C α).pow _)
  have hUA_monic : U_A.Monic := hR_monic.mul hUB_monic
  have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic _ _
    fun α _ => (Polynomial.monic_X_sub_C α).pow _
  -- U_A = (∏_{α ∈ S_ram} (X - C α)^((rRam α + 1) / 2)) * (∏_{α ∈ S_split} (X - C α)^(rMin α))
  have hUA_prod : U_A =
      (∏ α ∈ S_ram, (Polynomial.X - Polynomial.C α) ^ ((rRam α + 1) / 2)) *
        (∏ α ∈ S_split, (Polynomial.X - Polynomial.C α) ^ (rMin α)) := by
    dsimp only [U_A, U_B, R_odd]
    rw [← mul_assoc]
    congr 1
    have hsplit_ram : ∏ α ∈ S_odd, (Polynomial.X - Polynomial.C α) =
        ∏ α ∈ S_ram, (Polynomial.X - Polynomial.C α) ^ (rRam α % 2) := by
      rw [← Finset.prod_filter_mul_prod_filter_not S_ram (fun α => rRam α % 2 = 1)
        (fun α => (Polynomial.X - Polynomial.C α) ^ (rRam α % 2))]
      have h1 : ∏ α ∈ S_ram.filter (fun α => rRam α % 2 = 1),
          (Polynomial.X - Polynomial.C α) ^ (rRam α % 2) =
          ∏ α ∈ S_odd, (Polynomial.X - Polynomial.C α) := by
        refine Finset.prod_congr rfl fun α hα => ?_
        rw [(Finset.mem_filter.mp hα).2, pow_one]
      have h2 : ∏ α ∈ S_ram.filter (fun α => ¬ rRam α % 2 = 1),
          (Polynomial.X - Polynomial.C α) ^ (rRam α % 2) = 1 := by
        refine Finset.prod_eq_one fun α hα => ?_
        have hmod0 : rRam α % 2 = 0 := by
          have hnot1 := (Finset.mem_filter.mp hα).2
          omega
        rw [hmod0, pow_zero]
      rw [h1, h2, mul_one]
    rw [hsplit_ram, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun α _ => ?_
    rw [← pow_add]
    congr 1
    omega
  -- R_odd divides H.poly, so H.poly = R_odd * H_rem and deg R_odd ≤ 2g + 1
  have hR_dvd_poly : R_odd ∣ H.poly := by
    have hall : ∀ α ∈ S_odd, (Polynomial.X - Polynomial.C α) ^ 1 ∣ H.poly := by
      intro α hα
      rw [pow_one, Polynomial.dvd_iff_isRoot]
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hα).1).2
    simpa [R_odd] using prod_X_sub_C_pow_dvd_of_forall (fun _ => 1) hall
  obtain ⟨H_rem, hH_fac⟩ := hR_dvd_poly
  have hHrem_ne : H_rem ≠ 0 := right_ne_zero_of_mul (hH_fac ▸ H.poly_ne_zero)
  have hdeg_R_add_Hrem : R_odd.natDegree + H_rem.natDegree = 2 * g + 1 := by
    rw [← Polynomial.natDegree_mul hR_monic.ne_zero hHrem_ne, ← hH_fac, H.natDegree_eq]
  -- Exact natDegrees of R_odd, U_B, U_A, Q
  have hR_deg : R_odd.natDegree = S_odd.card := by
    dsimp only [R_odd]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun α _ => Polynomial.monic_X_sub_C α)]
    simp
  have hUB_deg : U_B.natDegree =
      (∑ α ∈ S_ram, rRam α / 2) + ∑ α ∈ S_split, rMin α := by
    dsimp only [U_B]
    rw [Polynomial.natDegree_mul
      (Polynomial.monic_prod_of_monic _ _ fun α _ => (Polynomial.monic_X_sub_C α).pow _).ne_zero
      (Polynomial.monic_prod_of_monic _ _ fun α _ => (Polynomial.monic_X_sub_C α).pow _).ne_zero,
      Polynomial.natDegree_prod_of_monic _ _ (fun α _ => (Polynomial.monic_X_sub_C α).pow _),
      Polynomial.natDegree_prod_of_monic _ _ (fun α _ => (Polynomial.monic_X_sub_C α).pow _)]
    simp [Polynomial.natDegree_pow]
  have hUA_deg : U_A.natDegree = R_odd.natDegree + U_B.natDegree :=
    Polynomial.natDegree_mul hR_monic.ne_zero hUB_monic.ne_zero
  have hQ_deg : Q.natDegree = ∑ α ∈ S_split, sSplit α := by
    dsimp only [Q]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun α _ => (Polynomial.monic_X_sub_C α).pow _)]
    simp [Polynomial.natDegree_pow]
  have hsum_degrees : U_A.natDegree + U_B.natDegree + Q.natDegree = d := by
    rw [hUA_deg, hR_deg, hUB_deg, hQ_deg, hd_decomp]
    have hram_sum : S_odd.card + 2 * (∑ α ∈ S_ram, rRam α / 2) = ∑ α ∈ S_ram, rRam α := by
      have hcard : S_odd.card = ∑ α ∈ S_ram, rRam α % 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not S_ram (fun α => rRam α % 2 = 1)
          (fun α => rRam α % 2)]
        have h1 : ∑ α ∈ S_ram.filter (fun α => rRam α % 2 = 1), rRam α % 2 = S_odd.card := by
          calc ∑ α ∈ S_odd, rRam α % 2
              = ∑ _α ∈ S_odd, 1 := Finset.sum_congr rfl fun α hα => (Finset.mem_filter.mp hα).2
            _ = S_odd.card := by simp
        have h2 : ∑ α ∈ S_ram.filter (fun α => ¬ rRam α % 2 = 1), rRam α % 2 = 0 :=
          Finset.sum_eq_zero fun α hα => by
            have hn := (Finset.mem_filter.mp hα).2; omega
        omega
      rw [hcard, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => by omega
    have hsplit_sum : 2 * (∑ α ∈ S_split, rMin α) + ∑ α ∈ S_split, sSplit α =
        ∑ α ∈ S_split, (rPos α + rNeg α) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      dsimp only [rMin, sSplit]
      omega
    omega
  -- Degree bounds N_A, N_B at infinity
  let N_A : ℕ := (m + 2).toNat / 2
  let N_B : ℕ := (m + 1 - 2 * (g : ℤ)).toNat / 2
  have hNA_NB_sum : (N_A : ℤ) + (N_B : ℤ) = m + 1 - (g : ℤ) := by omega
  have h2NA_ge : m + 1 ≤ 2 * (N_A : ℤ) := by omega
  have h2NB_ge : m - 2 * (g : ℤ) ≤ 2 * (N_B : ℤ) := by omega
  have hUA_le_NA : U_A.natDegree ≤ N_A := by
    have hR_le : R_odd.natDegree ≤ 2 * g + 1 := by omega
    have h2UA : 2 * U_A.natDegree ≤ d + (2 * g + 1) := by omega
    omega
  have hUB_le_NB : U_B.natDegree ≤ N_B := by
    have h2UB : 2 * U_B.natDegree ≤ d := by omega
    omega
  let M_A : ℕ := N_A - U_A.natDegree
  let M_B : ℕ := N_B - U_B.natDegree
  -- Assemble CRT polynomial S with (X - C α)^(sSplit α) ∣ (S - P_split α) for all α ∈ S_split
  obtain ⟨S, hS_crt⟩ := crt_linear_powers S_split sSplit P_split
  have hQ_dvd_S2 : Q ∣ H.poly - S ^ 2 := by
    apply prod_X_sub_C_pow_dvd_of_forall
    intro α hα
    have hnot_root : ¬ H.poly.IsRoot α := (Finset.mem_filter.mp hα).2
    have hβ_ne : betaDom α ≠ 0 := by
      simp only [betaDom, hnot_root, not_false_eq_true, ↓reduceDIte]
      split_ifs
      · exact H.splitSqrt_ne_zero α hnot_root
      · exact neg_ne_zero.mpr (H.splitSqrt_ne_zero α hnot_root)
    have hf_β : H.poly.eval α = (betaDom α) ^ 2 := by
      simp only [betaDom, hnot_root, not_false_eq_true, ↓reduceDIte]
      split_ifs
      · exact H.splitSqrt_sq α hnot_root
      · rw [neg_sq]; exact H.splitSqrt_sq α hnot_root
    have hhensel : (Polynomial.X - Polynomial.C α) ^ (sSplit α) ∣
        H.poly - (P_split α) ^ 2 :=
      dvd_trans (pow_dvd_pow _ (Nat.le_succ _))
        (henselSqrtPoly_spec hβ_ne hf_β (sSplit α)).2
    have hdiff_S : (Polynomial.X - Polynomial.C α) ^ (sSplit α) ∣
        (P_split α) ^ 2 - S ^ 2 := by
      have h1 := hS_crt α hα
      obtain ⟨K, hK⟩ := h1
      refine ⟨-K * (S + P_split α), ?_⟩
      linear_combination -(S + P_split α) * hK
    have hsum_eq : H.poly - S ^ 2 = (H.poly - (P_split α) ^ 2) + ((P_split α) ^ 2 - S ^ 2) := by
      ring
    rw [hsum_eq]
    exact dvd_add hhensel hdiff_S
  have hQ_cop_R : IsCoprime Q R_odd := by
    dsimp only [Q, R_odd]
    apply IsCoprime.prod_left
    intro α hα
    apply IsCoprime.prod_right
    intro γ hγ
    have hα_nr : ¬ H.poly.IsRoot α := (Finset.mem_filter.mp hα).2
    have hγ_r : H.poly.IsRoot γ := (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2
    have hne : α ≠ γ := fun h => hα_nr (h ▸ hγ_r)
    exact (isCoprime_X_sub_C_of_ne hne).pow_left
  -- Surjectivity of Ψ = hyperRemainderMap Q R_odd S hQ_monic M_A M_B
  let Ψ := hyperRemainderMap Q R_odd S hQ_monic M_A M_B
  have hΨ_surj : Function.Surjective Ψ := by
    apply H.surjective_hyperRemainderMap Q R_odd H_rem S hQ_monic hH_fac hQ_cop_R hQ_dvd_S2 M_A M_B
    · intro hMA_lt
      omega
    · intro hMB_lt
      omega
  -- Equivalence between riemannRochSubmodule D' and Ψ.ker
  have hmem_ker_iff : ∀ z : HyperField H,
      z ∈ riemannRochSubmodule D' ↔
        ∃ p : Polynomial.degreeLT AlgebraicNumbers M_A × Polynomial.degreeLT AlgebraicNumbers M_B,
          Ψ p = 0 ∧ z = H.ofPoly (U_A * p.1.1) + H.ofPoly (U_B * p.2.1) * H.hyperY := by
    intro z
    constructor
    · intro hz
      have hfin_le1 : ∀ w : Place (HyperField H), w ≠ H.hyperInfPlace → w.1 z ≤ 1 := by
        intro w hw
        refine le_trans (hz w) ?_
        have hle0 := hnonpos w hw
        exact le_trans (WithZero.exp_le_exp.mpr hle0) (le_of_eq WithZero.exp_zero)
      obtain ⟨⟨A, hA_eq⟩, ⟨B, hB_eq⟩⟩ :=
        (H.mem_poly_coords_iff_forall_finite_le_one z).mp hfin_le1
      have hz_AB : z = H.ofPoly A + H.ofPoly B * H.hyperY := by
        conv_lhs => rw [H.hyper_decomp z]
        rw [← hA_eq, ← hB_eq]
        rfl
      -- Divisibility of A by U_A and B by U_B, plus congruence mod Q
      have hram_A : ∀ α ∈ S_ram, (Polynomial.X - Polynomial.C α) ^ ((rRam α + 1) / 2) ∣ A := by
        intro α hα
        have hroot : H.poly.IsRoot α := (Finset.mem_filter.mp hα).2
        have hw := hz (H.hyperRamPlace α hroot)
        rw [H.hyperRamPlace_apply, ← hA_eq, ← hB_eq,
          hD'_finite _ (H.hyperRamPlace_ne_hyperInfPlace α hroot)] at hw
        have hA2 : ((finitePlace α).1 (algebraMap _ _ A)) ^ 2 ≤
            WithZero.exp (-(req (H.hyperRamPlace α hroot) : ℤ)) :=
          le_trans (le_max_left _ _) hw
        have hr_eq : rRam α = req (H.hyperRamPlace α hroot) := by
          simp only [rRam, hroot, ↓reduceDIte]
        rw [← hr_eq] at hA2
        rw [← finitePlace_poly_le_exp_iff_pow_dvd]
        by_cases hA0 : A = 0
        · simp [hA0]
        · have hne : (finitePlace α).1 (algebraMap _ _ A) ≠ 0 :=
            (Valuation.ne_zero_iff _).mpr ((FaithfulSMul.algebraMap_eq_zero_iff _ _).not.mpr hA0)
          let ka : ℤ := WithZero.log ((finitePlace α).1 (algebraMap _ _ A))
          have hae : (finitePlace α).1 (algebraMap _ _ A) = WithZero.exp ka :=
            (WithZero.exp_log hne).symm
          rw [hae, exp_npow_eq, WithZero.exp_le_exp] at hA2
          push_cast at hA2
          rw [hae, WithZero.exp_le_exp]
          omega
      have hram_B : ∀ α ∈ S_ram, (Polynomial.X - Polynomial.C α) ^ (rRam α / 2) ∣ B := by
        intro α hα
        have hroot : H.poly.IsRoot α := (Finset.mem_filter.mp hα).2
        have hw := hz (H.hyperRamPlace α hroot)
        rw [H.hyperRamPlace_apply, ← hA_eq, ← hB_eq,
          hD'_finite _ (H.hyperRamPlace_ne_hyperInfPlace α hroot)] at hw
        have hB2 : ((finitePlace α).1 (algebraMap _ _ B)) ^ 2 * WithZero.exp (-1 : ℤ) ≤
            WithZero.exp (-(req (H.hyperRamPlace α hroot) : ℤ)) :=
          le_trans (le_max_right _ _) hw
        have hr_eq : rRam α = req (H.hyperRamPlace α hroot) := by
          simp only [rRam, hroot, ↓reduceDIte]
        rw [← hr_eq] at hB2
        rw [← finitePlace_poly_le_exp_iff_pow_dvd]
        by_cases hB0 : B = 0
        · simp [hB0]
        · have hne : (finitePlace α).1 (algebraMap _ _ B) ≠ 0 :=
            (Valuation.ne_zero_iff _).mpr ((FaithfulSMul.algebraMap_eq_zero_iff _ _).not.mpr hB0)
          let kb : ℤ := WithZero.log ((finitePlace α).1 (algebraMap _ _ B))
          have hbe : (finitePlace α).1 (algebraMap _ _ B) = WithZero.exp kb :=
            (WithZero.exp_log hne).symm
          rw [hbe, exp_npow_eq, ← WithZero.exp_add, WithZero.exp_le_exp] at hB2
          push_cast at hB2
          rw [hbe, WithZero.exp_le_exp]
          omega
      have hsplit_AB : ∀ α ∈ S_split,
          (Polynomial.X - Polynomial.C α) ^ (rMin α) ∣ A ∧
            (Polynomial.X - Polynomial.C α) ^ (rMin α) ∣ B := by
        intro α hα
        have hnr : ¬ H.poly.IsRoot α := (Finset.mem_filter.mp hα).2
        have hrp : rPos α = req (H.splitPlacePos α hnr) := by
          simp only [rPos, hnr, not_false_eq_true, ↓reduceDIte]
        have hrn : rNeg α = req (H.splitPlaceNeg α hnr) := by
          simp only [rNeg, hnr, not_false_eq_true, ↓reduceDIte]
        have hwp := hz (H.splitPlacePos α hnr)
        have hwn := hz (H.splitPlaceNeg α hnr)
        rw [hD'_finite (H.splitPlacePos α hnr) (H.hyperSplitPlace_ne_hyperInfPlace _ _ _ _),
          ← hrp] at hwp
        rw [hD'_finite (H.splitPlaceNeg α hnr) (H.hyperSplitPlace_ne_hyperInfPlace _ _ _ _),
          ← hrn] at hwn
        let u := H.ofPoly ((Polynomial.X - Polynomial.C α) ^ (rMin α))
        have hu_ne : u ≠ 0 := by
          dsimp only [u, ofPoly]
          exact (map_ne_zero_iff H.ofRat H.ofRat.injective).mpr
            ((FaithfulSMul.algebraMap_eq_zero_iff _ _).not.mpr
              (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero α)))
        have hX_val : (finitePlace α).1
            (algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
              (Polynomial.X - Polynomial.C α)) = WithZero.exp (-1 : ℤ) :=
          linearSpectrum_valuation_X_sub_C α
        have hvu_pos : (H.splitPlacePos α hnr).1 u = WithZero.exp (-(rMin α : ℤ)) := by
          dsimp only [u, ofPoly, splitPlacePos]
          rw [map_pow, map_pow, map_pow, H.hyperSplitPlace_ofRat,
            hX_val, exp_npow_eq, mul_neg_one]
        have hvu_neg : (H.splitPlaceNeg α hnr).1 u = WithZero.exp (-(rMin α : ℤ)) := by
          dsimp only [u, ofPoly, splitPlaceNeg]
          rw [map_pow, map_pow, map_pow, H.hyperSplitPlace_ofRat,
            hX_val, exp_npow_eq, mul_neg_one]
        have hzp1 : (H.splitPlacePos α hnr).1 (u⁻¹ * z) ≤ 1 := by
          rw [Valuation.map_mul, map_inv₀, hvu_pos, ← WithZero.exp_neg, neg_neg]
          calc WithZero.exp (rMin α : ℤ) * (H.splitPlacePos α hnr).1 z
              ≤ WithZero.exp (rMin α : ℤ) * WithZero.exp (-(rPos α : ℤ)) :=
                mul_le_mul' le_rfl hwp
            _ = WithZero.exp ((rMin α : ℤ) - (rPos α : ℤ)) := by
                rw [← WithZero.exp_add, sub_eq_add_neg]
            _ ≤ WithZero.exp 0 := WithZero.exp_le_exp.mpr (by dsimp only [rMin]; omega)
            _ = 1 := WithZero.exp_zero
        have hzn1 : (H.splitPlaceNeg α hnr).1 (u⁻¹ * z) ≤ 1 := by
          rw [Valuation.map_mul, map_inv₀, hvu_neg, ← WithZero.exp_neg, neg_neg]
          calc WithZero.exp (rMin α : ℤ) * (H.splitPlaceNeg α hnr).1 z
              ≤ WithZero.exp (rMin α : ℤ) * WithZero.exp (-(rNeg α : ℤ)) :=
                mul_le_mul' le_rfl hwn
            _ = WithZero.exp ((rMin α : ℤ) - (rNeg α : ℤ)) := by
                rw [← WithZero.exp_add, sub_eq_add_neg]
            _ ≤ WithZero.exp 0 := WithZero.exp_le_exp.mpr (by dsimp only [rMin]; omega)
            _ = 1 := WithZero.exp_zero
        obtain ⟨hAq, hBq⟩ := H.hyperSplitPlace_opposite_add_le
          (H.splitSqrt_ne_zero α hnr) (H.splitSqrt_sq α hnr) (u⁻¹ * z) hzp1 hzn1
        have hu_decomp : u⁻¹ * z =
            H.ofRat ((algebraMap _ _ ((Polynomial.X - Polynomial.C α) ^ (rMin α)))⁻¹ *
                algebraMap _ _ A) +
              H.ofRat ((algebraMap _ _ ((Polynomial.X - Polynomial.C α) ^ (rMin α)))⁻¹ *
                algebraMap _ _ B) * H.hyperY := by
          rw [hz_AB]
          dsimp only [u, ofPoly]
          rw [← map_inv₀ H.ofRat]
          simp only [map_mul]
          ring
        rw [hu_decomp, H.coordA_ofRat_add_mul_Y] at hAq
        rw [hu_decomp, H.coordB_ofRat_add_mul_Y] at hBq
        have hv_inv : (finitePlace α).1
            ((algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
              ((Polynomial.X - Polynomial.C α) ^ (rMin α)))⁻¹) =
            WithZero.exp (rMin α : ℤ) := by
          rw [map_inv₀, map_pow, map_pow, hX_val,
            exp_npow_eq, mul_neg_one, ← WithZero.exp_neg, neg_neg]
        rw [Valuation.map_mul, hv_inv] at hAq hBq
        have hA_le : (finitePlace α).1 (algebraMap _ _ A) ≤ WithZero.exp (-(rMin α : ℤ)) := by
          calc (finitePlace α).1 (algebraMap _ _ A)
              = WithZero.exp (-(rMin α : ℤ)) *
                  (WithZero.exp (rMin α : ℤ) * (finitePlace α).1 (algebraMap _ _ A)) := by
                rw [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul]
            _ ≤ WithZero.exp (-(rMin α : ℤ)) * 1 := mul_le_mul' le_rfl hAq
            _ = WithZero.exp (-(rMin α : ℤ)) := mul_one _
        have hB_le : (finitePlace α).1 (algebraMap _ _ B) ≤ WithZero.exp (-(rMin α : ℤ)) := by
          calc (finitePlace α).1 (algebraMap _ _ B)
              = WithZero.exp (-(rMin α : ℤ)) *
                  (WithZero.exp (rMin α : ℤ) * (finitePlace α).1 (algebraMap _ _ B)) := by
                rw [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul]
            _ ≤ WithZero.exp (-(rMin α : ℤ)) * 1 := mul_le_mul' le_rfl hBq
            _ = WithZero.exp (-(rMin α : ℤ)) := mul_one _
        exact ⟨(finitePlace_poly_le_exp_iff_pow_dvd α A (rMin α)).mp hA_le,
               (finitePlace_poly_le_exp_iff_pow_dvd α B (rMin α)).mp hB_le⟩
      -- Coprime product divisibility gives U_A ∣ A and U_B ∣ B
      have hcop_ram_split : ∀ (f₁ f₂ : AlgebraicNumbers → ℕ),
          IsCoprime (∏ α ∈ S_ram, (Polynomial.X - Polynomial.C α) ^ (f₁ α))
            (∏ β ∈ S_split, (Polynomial.X - Polynomial.C β) ^ (f₂ β)) := by
        intro f₁ f₂
        apply IsCoprime.prod_left
        intro α hα
        apply IsCoprime.prod_right
        intro β hβ
        have h1 := (Finset.mem_filter.mp hα).2
        have h2 := (Finset.mem_filter.mp hβ).2
        have hne : α ≠ β := fun h => h2 (h ▸ h1)
        exact (isCoprime_X_sub_C_of_ne hne).pow
      have hUA_dvd_A : U_A ∣ A := by
        rw [hUA_prod]
        exact (hcop_ram_split _ _).mul_dvd
          (prod_X_sub_C_pow_dvd_of_forall _ hram_A)
          (prod_X_sub_C_pow_dvd_of_forall _ fun α hα => (hsplit_AB α hα).1)
      have hUB_dvd_B : U_B ∣ B :=
        (hcop_ram_split _ _).mul_dvd
          (prod_X_sub_C_pow_dvd_of_forall _ hram_B)
          (prod_X_sub_C_pow_dvd_of_forall _ fun α hα => (hsplit_AB α hα).2)
      obtain ⟨A₁, rfl⟩ := hUA_dvd_A
      obtain ⟨B₁, rfl⟩ := hUB_dvd_B
      -- Infinite valuation bounds A₁ ∈ degreeLT M_A and B₁ ∈ degreeLT M_B
      have hinf := hz H.hyperInfPlace
      rw [H.hyperInfPlace_apply, ← hA_eq, ← hB_eq] at hinf
      have hA_inf : (infinitePlace.1 (algebraMap _ _ (U_A * A₁))) ^ 2 ≤ WithZero.exp m :=
        le_trans (le_max_left _ _) hinf
      have hB_inf : (infinitePlace.1 (algebraMap _ _ (U_B * B₁))) ^ 2 *
          WithZero.exp (2 * (g : ℤ) + 1) ≤ WithZero.exp m :=
        le_trans (le_max_right _ _) hinf
      have hA₁_mem : A₁ ∈ Polynomial.degreeLT AlgebraicNumbers M_A := by
        by_cases hA₁0 : A₁ = 0
        · simp [hA₁0]
        · rcases (infinitePlace_poly_le_exp_iff (U_A * A₁) m).mp hA_inf with h0 | hnd
          · exact absurd h0 (mul_ne_zero hUA_monic.ne_zero hA₁0)
          · rw [Polynomial.natDegree_mul hUA_monic.ne_zero hA₁0] at hnd
            rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hA₁0]
            norm_cast
            omega
      have hB₁_mem : B₁ ∈ Polynomial.degreeLT AlgebraicNumbers M_B := by
        by_cases hB₁0 : B₁ = 0
        · simp [hB₁0]
        · have hB_inf' : (infinitePlace.1 (algebraMap _ _ (U_B * B₁))) ^ 2 ≤
              WithZero.exp (m - (2 * (g : ℤ) + 1)) := by
            let vUB := (infinitePlace.1 (algebraMap _ _ (U_B * B₁))) ^ 2
            change vUB ≤ WithZero.exp (m - (2 * (g : ℤ) + 1))
            calc vUB
                = (vUB * WithZero.exp (2 * (g : ℤ) + 1)) * WithZero.exp (-(2 * (g : ℤ) + 1)) := by
                  rw [mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, mul_one]
              _ ≤ WithZero.exp m * WithZero.exp (-(2 * (g : ℤ) + 1)) :=
                  mul_le_mul' hB_inf le_rfl
              _ = WithZero.exp (m - (2 * (g : ℤ) + 1)) := by
                  rw [← WithZero.exp_add, sub_eq_add_neg]
          rcases (infinitePlace_poly_le_exp_iff (U_B * B₁) (m - (2 * (g : ℤ) + 1))).mp hB_inf' with
            h0 | hnd
          · exact absurd h0 (mul_ne_zero hUB_monic.ne_zero hB₁0)
          · rw [Polynomial.natDegree_mul hUB_monic.ne_zero hB₁0] at hnd
            rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hB₁0]
            norm_cast
            omega
      -- Dominant split branch congruence Q ∣ (R_odd * A₁ + S * B₁)
      have hQ_dvd : Q ∣ R_odd * A₁ + S * B₁ := by
        apply prod_X_sub_C_pow_dvd_of_forall
        intro α hα
        by_cases hs0 : sSplit α = 0
        · simp [hs0]
        · have hnr : ¬ H.poly.IsRoot α := (Finset.mem_filter.mp hα).2
          have hrp : rPos α = req (H.splitPlacePos α hnr) := by
            simp only [rPos, hnr, not_false_eq_true, ↓reduceDIte]
          have hrn : rNeg α = req (H.splitPlaceNeg α hnr) := by
            simp only [rNeg, hnr, not_false_eq_true, ↓reduceDIte]
          -- Identify the dominant place w_dom = hyperSplitPlace α (betaDom α) ...
          have hβ_ne : betaDom α ≠ 0 := by
            simp only [betaDom, hnr, not_false_eq_true, ↓reduceDIte]; split_ifs
            · exact H.splitSqrt_ne_zero α hnr
            · exact neg_ne_zero.mpr (H.splitSqrt_ne_zero α hnr)
          have hf_β : H.poly.eval α = (betaDom α) ^ 2 := by
            simp only [betaDom, hnr, not_false_eq_true, ↓reduceDIte]; split_ifs
            · exact H.splitSqrt_sq α hnr
            · rw [neg_sq]; exact H.splitSqrt_sq α hnr
          let w_dom := H.hyperSplitPlace α (betaDom α) hβ_ne hf_β
          have hw_dom_le : w_dom.1 z ≤ WithZero.exp (-((rMin α + sSplit α : ℕ) : ℤ)) := by
            by_cases hcmp : rNeg α ≤ rPos α
            · have heq_w : w_dom = H.splitPlacePos α hnr := by
                dsimp only [w_dom]
                unfold splitPlacePos
                rw [H.hyperSplitPlace_eq_iff]
                refine ⟨rfl, ?_⟩
                simp only [betaDom, hnr, not_false_eq_true, ↓reduceDIte, hcmp, ↓reduceIte]
              rw [heq_w]
              have hw := hz (H.splitPlacePos α hnr)
              rw [hD'_finite (H.splitPlacePos α hnr)
                (H.hyperSplitPlace_ne_hyperInfPlace _ _ _ _), ← hrp] at hw
              have hrmax : rMin α + sSplit α = rPos α := by
                dsimp only [rMin, sSplit]; omega
              rwa [hrmax]
            · have heq_w : w_dom = H.splitPlaceNeg α hnr := by
                dsimp only [w_dom]
                unfold splitPlaceNeg
                rw [H.hyperSplitPlace_eq_iff]
                refine ⟨rfl, ?_⟩
                simp only [betaDom, hnr, not_false_eq_true, ↓reduceDIte, hcmp, ↓reduceIte]
              rw [heq_w]
              have hw := hz (H.splitPlaceNeg α hnr)
              rw [hD'_finite (H.splitPlaceNeg α hnr)
                (H.hyperSplitPlace_ne_hyperInfPlace _ _ _ _), ← hrn] at hw
              have hrmax : rMin α + sSplit α = rNeg α := by
                dsimp only [rMin, sSplit]; omega
              rwa [hrmax]
          -- Factor U_B = (X - C α)^(rMin α) * U_B_rest with U_B_rest(α) ≠ 0
          let U_B_rest := (∏ γ ∈ S_ram, (Polynomial.X - Polynomial.C γ) ^ (rRam γ / 2)) *
            (∏ γ ∈ S_split.erase α, (Polynomial.X - Polynomial.C γ) ^ (rMin γ))
          have hUB_fac : U_B = (Polynomial.X - Polynomial.C α) ^ (rMin α) * U_B_rest := by
            dsimp only [U_B, U_B_rest]
            rw [← Finset.mul_prod_erase S_split
              (fun γ => (Polynomial.X - Polynomial.C γ) ^ (rMin γ)) hα]
            ring
          have hUB_rest_val : (finitePlace α).1
              (algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) U_B_rest) = 1 := by
            change (linearSpectrum α).valuation (RatFunc AlgebraicNumbers) _ = 1
            rw [HeightOneSpectrum.valuation_of_algebraMap]
            apply HeightOneSpectrum.intValuation_eq_one_iff.mpr
            rw [linearSpectrum, Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot,
              Polynomial.IsRoot.def]
            dsimp only [U_B_rest]
            rw [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_prod]
            refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun γ hγ => ?_)
              (Finset.prod_ne_zero_iff.mpr fun γ hγ => ?_)
            · rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
              have hne : α ≠ γ := fun h => hnr (h ▸ (Finset.mem_filter.mp hγ).2)
              exact pow_ne_zero _ (sub_ne_zero.mpr hne)
            · rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
              have hne : α ≠ γ := (Finset.mem_erase.mp hγ).1.symm
              exact pow_ne_zero _ (sub_ne_zero.mpr hne)
          -- Rewrite z = ofPoly ((X - C α)^rMin * U_B_rest) * (ofPoly (R_odd * A₁ + P_split α * B₁) + ofPoly B₁ * (y - ofPoly (P_split α)))
          have hz_split : z =
              H.ofPoly ((Polynomial.X - Polynomial.C α) ^ (rMin α) * U_B_rest) *
                (H.ofPoly (R_odd * A₁ + P_split α * B₁) +
                  H.ofPoly B₁ * (H.hyperY - H.ofPoly (P_split α))) := by
            rw [hz_AB]
            have hUA_eq : U_A = R_odd * ((Polynomial.X - Polynomial.C α) ^ (rMin α) * U_B_rest) := by
              dsimp only [U_A]; rw [hUB_fac]
            rw [hUA_eq, hUB_fac]
            dsimp only [ofPoly]
            simp only [map_mul, map_add]
            ring
          have hw_pref : w_dom.1 (H.ofPoly ((Polynomial.X - Polynomial.C α) ^ (rMin α) * U_B_rest)) =
              WithZero.exp (-(rMin α : ℤ)) := by
            dsimp only [w_dom, ofPoly]
            have hX_val : (finitePlace α).1
                (algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers)
                  (Polynomial.X - Polynomial.C α)) = WithZero.exp (-1 : ℤ) :=
              linearSpectrum_valuation_X_sub_C α
            rw [H.hyperSplitPlace_ofRat, map_mul, map_pow, Valuation.map_mul, map_pow,
              hUB_rest_val, mul_one, hX_val, exp_npow_eq, mul_neg_one]
          rw [hz_split, Valuation.map_mul, hw_pref] at hw_dom_le
          have hw_inner : w_dom.1 (H.ofPoly (R_odd * A₁ + P_split α * B₁) +
              H.ofPoly B₁ * (H.hyperY - H.ofPoly (P_split α))) ≤
              WithZero.exp (-(sSplit α : ℤ)) := by
            calc w_dom.1 (H.ofPoly (R_odd * A₁ + P_split α * B₁) +
                    H.ofPoly B₁ * (H.hyperY - H.ofPoly (P_split α)))
                = WithZero.exp (rMin α : ℤ) *
                    (WithZero.exp (-(rMin α : ℤ)) *
                      w_dom.1 (H.ofPoly (R_odd * A₁ + P_split α * B₁) +
                        H.ofPoly B₁ * (H.hyperY - H.ofPoly (P_split α)))) := by
                  rw [← mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, one_mul]
              _ ≤ WithZero.exp (rMin α : ℤ) * WithZero.exp (-((rMin α + sSplit α : ℕ) : ℤ)) :=
                  mul_le_mul' le_rfl hw_dom_le
              _ = WithZero.exp (-(sSplit α : ℤ)) := by
                  rw [← WithZero.exp_add, WithZero.exp_inj]; push_cast; ring
          have hw_rem : w_dom.1 (H.ofPoly B₁ * (H.hyperY - H.ofPoly (P_split α))) ≤
              WithZero.exp (-(sSplit α : ℤ)) := by
            rw [Valuation.map_mul]
            have hB1_le1 : w_dom.1 (H.ofPoly B₁) ≤ 1 := by
              dsimp only [w_dom, ofPoly]
              rw [H.hyperSplitPlace_ofRat]
              exact HeightOneSpectrum.valuation_le_one (linearSpectrum α) B₁
            have hhen_le := H.hyperSplitPlace_sub_hensel_le hβ_ne hf_β (sSplit α)
            calc w_dom.1 (H.ofPoly B₁) * w_dom.1 (H.hyperY - H.ofPoly (P_split α))
                ≤ 1 * WithZero.exp (-((sSplit α : ℤ) + 1)) := mul_le_mul' hB1_le1 hhen_le
              _ = WithZero.exp (-((sSplit α : ℤ) + 1)) := one_mul _
              _ ≤ WithZero.exp (-(sSplit α : ℤ)) := WithZero.exp_le_exp.mpr (by omega)
          have hw_poly_le : w_dom.1 (H.ofPoly (R_odd * A₁ + P_split α * B₁)) ≤
              WithZero.exp (-(sSplit α : ℤ)) := by
            have hsub : H.ofPoly (R_odd * A₁ + P_split α * B₁) =
                (H.ofPoly (R_odd * A₁ + P_split α * B₁) +
                  H.ofPoly B₁ * (H.hyperY - H.ofPoly (P_split α))) -
                  H.ofPoly B₁ * (H.hyperY - H.ofPoly (P_split α)) := by ring
            rw [hsub]
            exact le_trans (w_dom.1.map_sub _ _) (max_le hw_inner hw_rem)
          dsimp only [w_dom, ofPoly] at hw_poly_le
          rw [H.hyperSplitPlace_ofRat, finitePlace_poly_le_exp_iff_pow_dvd] at hw_poly_le
          have hS_diff : (Polynomial.X - Polynomial.C α) ^ (sSplit α) ∣
              (S - P_split α) * B₁ := dvd_mul_of_dvd_left (hS_crt α hα) B₁
          have hsum_id : R_odd * A₁ + S * B₁ =
              (R_odd * A₁ + P_split α * B₁) + (S - P_split α) * B₁ := by ring
          rw [hsum_id]
          exact dvd_add hw_poly_le hS_diff
      refine ⟨(⟨A₁, hA₁_mem⟩, ⟨B₁, hB₁_mem⟩), ?_, hz_AB⟩
      apply Subtype.ext
      exact (Polynomial.modByMonic_eq_zero_iff_dvd hQ_monic).mpr hQ_dvd
    · rintro ⟨⟨⟨A₁, hA₁_mem⟩, ⟨B₁, hB₁_mem⟩⟩, hΨ0, rfl⟩
      have hQ_dvd : Q ∣ R_odd * A₁ + S * B₁ :=
        (Polynomial.modByMonic_eq_zero_iff_dvd hQ_monic).mp (congrArg Subtype.val hΨ0)
      let A := U_A * A₁
      let B := U_B * B₁
      change H.ofPoly A + H.ofPoly B * H.hyperY ∈ riemannRochSubmodule D'
      intro w
      have hcoordA : H.coordA (H.ofPoly A + H.ofPoly B * H.hyperY) = algebraMap _ _ A :=
        H.coordA_ofRat_add_mul_Y _ _
      have hcoordB : H.coordB (H.ofPoly A + H.ofPoly B * H.hyperY) = algebraMap _ _ B :=
        H.coordB_ofRat_add_mul_Y _ _
      rcases H.hyperPlace_classification w with rfl | ⟨α, hα, rfl⟩ | ⟨α, β, hβ0, hfα, rfl⟩
      · -- Infinite place w_∞
        rw [H.hyperInfPlace_apply, hcoordA, hcoordB]
        refine max_le ?_ ?_
        · rw [infinitePlace_poly_le_exp_iff]
          by_cases hA₁0 : A₁ = 0
          · left; simp [A, hA₁0]
          · right
            rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hA₁0] at hA₁_mem
            have hA₁_lt : A₁.natDegree < M_A := by exact_mod_cast hA₁_mem
            dsimp only [A]
            rw [Polynomial.natDegree_mul hUA_monic.ne_zero hA₁0]
            omega
        · by_cases hB₁0 : B₁ = 0
          · simp [B, hB₁0]
          · rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hB₁0] at hB₁_mem
            have hB₁_lt : B₁.natDegree < M_B := by exact_mod_cast hB₁_mem
            have hB_ne : B ≠ 0 := mul_ne_zero hUB_monic.ne_zero hB₁0
            have hvB : infinitePlace.1 (algebraMap _ _ B) = WithZero.exp (B.natDegree : ℤ) := by
              change RatFunc.inftyValuationDef AlgebraicNumbers _ = _
              exact RatFunc.inftyValuation.polynomial AlgebraicNumbers hB_ne
            rw [hvB, exp_npow_eq, ← WithZero.exp_add, WithZero.exp_le_exp]
            dsimp only [B]
            rw [Polynomial.natDegree_mul hUB_monic.ne_zero hB₁0]
            push_cast
            omega
      · -- Ramified finite place w_α
        rw [hD'_finite _ (H.hyperRamPlace_ne_hyperInfPlace α hα)]
        by_cases hreq0 : req (H.hyperRamPlace α hα) = 0
        · rw [hreq0, Nat.cast_zero, neg_zero, WithZero.exp_zero]
          exact (H.mem_poly_coords_iff_forall_finite_le_one _).mpr
            ⟨⟨A, hcoordA.symm⟩, ⟨B, hcoordB.symm⟩⟩ _ (H.hyperRamPlace_ne_hyperInfPlace α hα)
        · have hmem_ram : α ∈ S_ram :=
            Finset.mem_filter.mpr ⟨hram_mem_SX α hα (Nat.pos_of_ne_zero hreq0), hα⟩
          have hr_eq : rRam α = req (H.hyperRamPlace α hα) := by
            simp only [rRam, hα, ↓reduceDIte]
          have hdA : (Polynomial.X - Polynomial.C α) ^ ((rRam α + 1) / 2) ∣ A := by
            dsimp only [A]
            rw [hUA_prod]
            exact dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_left
                (Finset.dvd_prod_of_mem
                  (fun γ => (Polynomial.X - Polynomial.C γ) ^ ((rRam γ + 1) / 2)) hmem_ram) _) _
          have hdB : (Polynomial.X - Polynomial.C α) ^ (rRam α / 2) ∣ B := by
            dsimp only [B, U_B]
            exact dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_left
                (Finset.dvd_prod_of_mem
                  (fun γ => (Polynomial.X - Polynomial.C γ) ^ (rRam γ / 2)) hmem_ram) _) _
          have hvA := finitePlace_poly_le_of_pow_dvd hdA
          have hvB := finitePlace_poly_le_of_pow_dvd hdB
          rw [H.hyperRamPlace_apply, hcoordA, hcoordB, ← hr_eq]
          refine max_le ?_ ?_
          · rw [sq]
            refine le_trans (mul_le_mul' hvA hvA) ?_
            rw [← WithZero.exp_add, WithZero.exp_le_exp]
            omega
          · rw [sq]
            refine le_trans (mul_le_mul' (mul_le_mul' hvB hvB) le_rfl) ?_
            rw [← WithZero.exp_add, ← WithZero.exp_add, WithZero.exp_le_exp]
            omega
      · -- Split finite place w_{α, β}
        rw [hD'_finite _ (H.hyperSplitPlace_ne_hyperInfPlace α β hβ0 hfα)]
        by_cases hreq0 : req (H.hyperSplitPlace α β hβ0 hfα) = 0
        · rw [hreq0, Nat.cast_zero, neg_zero, WithZero.exp_zero]
          exact (H.mem_poly_coords_iff_forall_finite_le_one _).mpr
            ⟨⟨A, hcoordA.symm⟩, ⟨B, hcoordB.symm⟩⟩ _
            (H.hyperSplitPlace_ne_hyperInfPlace α β hβ0 hfα)
        · obtain ⟨hnr, hbr⟩ := H.hyperSplitPlace_eq_pos_or_neg hβ0 hfα
          have hmem_split : α ∈ S_split :=
            Finset.mem_filter.mpr
              ⟨hsplit_mem_SX α β hβ0 hfα (Nat.pos_of_ne_zero hreq0), hnr⟩
          have hrp : rPos α = req (H.splitPlacePos α hnr) := by
            simp only [rPos, hnr, not_false_eq_true, ↓reduceDIte]
          have hrn : rNeg α = req (H.splitPlaceNeg α hnr) := by
            simp only [rNeg, hnr, not_false_eq_true, ↓reduceDIte]
          have hd_min_UB : (Polynomial.X - Polynomial.C α) ^ (rMin α) ∣ U_B := by
            dsimp only [U_B]
            exact dvd_mul_of_dvd_right
              (Finset.dvd_prod_of_mem
                (fun γ => (Polynomial.X - Polynomial.C γ) ^ (rMin γ)) hmem_split) _
          obtain ⟨U_B_q, hUB_q⟩ := hd_min_UB
          have hz_fac : H.ofPoly A + H.ofPoly B * H.hyperY =
              H.ofPoly ((Polynomial.X - Polynomial.C α) ^ (rMin α) * U_B_q) *
                (H.ofPoly (R_odd * A₁) + H.ofPoly B₁ * H.hyperY) := by
            dsimp only [A, B, U_A, ofPoly]
            rw [hUB_q]
            simp only [map_mul]
            ring
          have hw_pref : (H.hyperSplitPlace α β hβ0 hfα).1
              (H.ofPoly ((Polynomial.X - Polynomial.C α) ^ (rMin α) * U_B_q)) ≤
              WithZero.exp (-(rMin α : ℤ)) := by
            dsimp only [ofPoly]
            rw [H.hyperSplitPlace_ofRat]
            exact finitePlace_poly_le_of_pow_dvd ⟨U_B_q, rfl⟩
          -- Check whether req w ≤ rMin α or w is the strictly dominant branch (req w = rMin α + sSplit α)
          by_cases hle_min : req (H.hyperSplitPlace α β hβ0 hfα) ≤ rMin α
          · rw [hz_fac, Valuation.map_mul]
            have hw_rest_le1 : (H.hyperSplitPlace α β hβ0 hfα).1
                (H.ofPoly (R_odd * A₁) + H.ofPoly B₁ * H.hyperY) ≤ 1 :=
              (H.mem_poly_coords_iff_forall_finite_le_one _).mpr
                ⟨⟨R_odd * A₁, (H.coordA_ofRat_add_mul_Y _ _).symm⟩,
                 ⟨B₁, (H.coordB_ofRat_add_mul_Y _ _).symm⟩⟩ _
                (H.hyperSplitPlace_ne_hyperInfPlace α β hβ0 hfα)
            calc (H.hyperSplitPlace α β hβ0 hfα).1
                    (H.ofPoly ((Polynomial.X - Polynomial.C α) ^ (rMin α) * U_B_q)) *
                    (H.hyperSplitPlace α β hβ0 hfα).1
                      (H.ofPoly (R_odd * A₁) + H.ofPoly B₁ * H.hyperY)
                ≤ WithZero.exp (-(rMin α : ℤ)) * 1 := mul_le_mul' hw_pref hw_rest_le1
              _ = WithZero.exp (-(rMin α : ℤ)) := mul_one _
              _ ≤ WithZero.exp (-(req (H.hyperSplitPlace α β hβ0 hfα) : ℤ)) :=
                  WithZero.exp_le_exp.mpr (by omega)
          · -- Strictly dominant branch: β = betaDom α and req w = rMin α + sSplit α
            have hβ_dom : β = betaDom α ∧
                req (H.hyperSplitPlace α β hβ0 hfα) = rMin α + sSplit α := by
              simp only [betaDom, hnr, not_false_eq_true, ↓reduceDIte]
              rcases hbr with hpos | hneg
              · have hβ_eq : β = H.splitSqrt α hnr :=
                  (H.hyperSplitPlace_eq_iff.mp hpos).2
                rw [hpos, ← hrp] at hle_min ⊢
                have hcmp : rNeg α ≤ rPos α := by dsimp only [rMin] at hle_min; omega
                simp only [hcmp, ↓reduceIte]
                exact ⟨hβ_eq, by dsimp only [rMin, sSplit]; omega⟩
              · have hβ_eq : β = -H.splitSqrt α hnr :=
                  (H.hyperSplitPlace_eq_iff.mp hneg).2
                rw [hneg, ← hrn] at hle_min ⊢
                have hcmp : ¬ rNeg α ≤ rPos α := by dsimp only [rMin] at hle_min; omega
                simp only [hcmp, ↓reduceIte]
                exact ⟨hβ_eq, by dsimp only [rMin, sSplit]; omega⟩
            obtain ⟨hβ_eq, hreq_eq⟩ := hβ_dom
            have hQdvd_s : (Polynomial.X - Polynomial.C α) ^ (sSplit α) ∣
                R_odd * A₁ + P_split α * B₁ := by
              have h1 : (Polynomial.X - Polynomial.C α) ^ (sSplit α) ∣
                  R_odd * A₁ + S * B₁ :=
                dvd_trans
                  (Finset.dvd_prod_of_mem
                    (fun γ => (Polynomial.X - Polynomial.C γ) ^ (sSplit γ)) hmem_split)
                  hQ_dvd
              have h2 : (Polynomial.X - Polynomial.C α) ^ (sSplit α) ∣
                  (S - P_split α) * B₁ :=
                dvd_mul_of_dvd_left (hS_crt α hmem_split) B₁
              have hid : R_odd * A₁ + P_split α * B₁ =
                  (R_odd * A₁ + S * B₁) - (S - P_split α) * B₁ := by ring
              rw [hid]
              exact dvd_sub h1 h2
            have hinner_decomp : H.ofPoly (R_odd * A₁) + H.ofPoly B₁ * H.hyperY =
                H.ofPoly (R_odd * A₁ + P_split α * B₁) +
                  H.ofPoly B₁ * (H.hyperY - H.ofPoly (P_split α)) := by
              dsimp only [ofPoly]
              simp only [map_add, map_mul]
              ring
            have hw_term1 : (H.hyperSplitPlace α β hβ0 hfα).1
                (H.ofPoly (R_odd * A₁ + P_split α * B₁)) ≤
                WithZero.exp (-(sSplit α : ℤ)) := by
              dsimp only [ofPoly]
              rw [H.hyperSplitPlace_ofRat]
              exact finitePlace_poly_le_of_pow_dvd hQdvd_s
            have hw_term2 : (H.hyperSplitPlace α β hβ0 hfα).1
                (H.ofPoly B₁ * (H.hyperY - H.ofPoly (P_split α))) ≤
                WithZero.exp (-(sSplit α : ℤ)) := by
              rw [Valuation.map_mul]
              have hB1_le1 : (H.hyperSplitPlace α β hβ0 hfα).1 (H.ofPoly B₁) ≤ 1 := by
                dsimp only [ofPoly]
                rw [H.hyperSplitPlace_ofRat]
                exact HeightOneSpectrum.valuation_le_one (linearSpectrum α) B₁
              have hP_eq : P_split α = henselSqrtPoly H.poly α β (sSplit α) := by
                dsimp only [P_split]; rw [hβ_eq]
              rw [hP_eq]
              calc (H.hyperSplitPlace α β hβ0 hfα).1 (H.ofPoly B₁) *
                      (H.hyperSplitPlace α β hβ0 hfα).1
                        (H.hyperY - H.ofPoly (henselSqrtPoly H.poly α β (sSplit α)))
                  ≤ 1 * WithZero.exp (-((sSplit α : ℤ) + 1)) :=
                    mul_le_mul' hB1_le1 (H.hyperSplitPlace_sub_hensel_le hβ0 hfα (sSplit α))
                _ = WithZero.exp (-((sSplit α : ℤ) + 1)) := one_mul _
                _ ≤ WithZero.exp (-(sSplit α : ℤ)) := WithZero.exp_le_exp.mpr (by omega)
            rw [hz_fac, Valuation.map_mul, hinner_decomp, hreq_eq]
            calc (H.hyperSplitPlace α β hβ0 hfα).1
                    (H.ofPoly ((Polynomial.X - Polynomial.C α) ^ (rMin α) * U_B_q)) *
                    (H.hyperSplitPlace α β hβ0 hfα).1
                      (H.ofPoly (R_odd * A₁ + P_split α * B₁) +
                        H.ofPoly B₁ * (H.hyperY - H.ofPoly (P_split α)))
                ≤ WithZero.exp (-(rMin α : ℤ)) * WithZero.exp (-(sSplit α : ℤ)) :=
                  mul_le_mul' hw_pref
                    (le_trans ((H.hyperSplitPlace α β hβ0 hfα).1.map_add _ _)
                      (max_le hw_term1 hw_term2))
              _ = WithZero.exp (-((rMin α + sSplit α : ℕ) : ℤ)) := by
                  rw [← WithZero.exp_add, WithZero.exp_inj]; push_cast; ring
  -- Clear bulky product bodies before constructing kerEquiv & invoking finrank_of_surjective_kerEquiv
  have hMA_eq : (M_A : ℤ) = (N_A : ℤ) - (U_A.natDegree : ℤ) :=
    Nat.cast_sub hUA_le_NA
  have hMB_eq : (M_B : ℤ) = (N_B : ℤ) - (U_B.natDegree : ℤ) :=
    Nat.cast_sub hUB_le_NB
  have hUA_ne : U_A ≠ 0 := hUA_monic.ne_zero
  have hUB_ne : U_B ≠ 0 := hUB_monic.ne_zero
  clear_value m S_fin S_X req d S_ram S_split rRam rPos rNeg rMin sSplit betaDom P_split S_odd
    U_A U_B Q R_odd N_A N_B M_A M_B Ψ
  -- Construct the linear equivalence Ψ.ker ≃ₗ riemannRochSubmodule D'
  have hkerEquiv : Nonempty (Ψ.ker ≃ₗ[AlgebraicNumbers] riemannRochSubmodule D') :=
    ⟨LinearEquiv.ofBijective
      { toFun := fun p =>
          ⟨H.ofPoly (U_A * p.1.1.1) + H.ofPoly (U_B * p.1.2.1) * H.hyperY,
            (hmem_ker_iff _).mpr ⟨p.1, p.2, rfl⟩⟩
        map_add' := fun p₁ p₂ => by
          apply Subtype.ext
          change H.ofPoly (U_A * (p₁.1.1.1 + p₂.1.1.1)) +
              H.ofPoly (U_B * (p₁.1.2.1 + p₂.1.2.1)) * H.hyperY =
            (H.ofPoly (U_A * p₁.1.1.1) + H.ofPoly (U_B * p₁.1.2.1) * H.hyperY) +
              (H.ofPoly (U_A * p₂.1.1.1) + H.ofPoly (U_B * p₂.1.2.1) * H.hyperY)
          dsimp only [ofPoly]
          simp only [mul_add, map_add]
          ring
        map_smul' := fun c p => by
          apply Subtype.ext
          change H.ofPoly (U_A * (c • p.1.1.1)) +
              H.ofPoly (U_B * (c • p.1.2.1)) * H.hyperY =
            c • (H.ofPoly (U_A * p.1.1.1) + H.ofPoly (U_B * p.1.2.1) * H.hyperY)
          rw [mul_smul_comm, mul_smul_comm, H.ofPoly_smul, H.ofPoly_smul,
            smul_add, smul_mul_assoc] }
      ⟨fun p₁ p₂ heq => by
        have hval : H.ofPoly (U_A * p₁.1.1.1) + H.ofPoly (U_B * p₁.1.2.1) * H.hyperY =
            H.ofPoly (U_A * p₂.1.1.1) + H.ofPoly (U_B * p₂.1.2.1) * H.hyperY :=
          congrArg Subtype.val heq
        have hA_eq := congrArg H.coordA hval
        have hB_eq := congrArg H.coordB hval
        dsimp only [ofPoly] at hA_eq hB_eq
        rw [H.coordA_ofRat_add_mul_Y, H.coordA_ofRat_add_mul_Y] at hA_eq
        rw [H.coordB_ofRat_add_mul_Y, H.coordB_ofRat_add_mul_Y] at hB_eq
        have hpA : U_A * p₁.1.1.1 = U_A * p₂.1.1.1 :=
          FaithfulSMul.algebraMap_injective _ _ hA_eq
        have hpB : U_B * p₁.1.2.1 = U_B * p₂.1.2.1 :=
          FaithfulSMul.algebraMap_injective _ _ hB_eq
        exact Subtype.ext (Prod.ext
          (Subtype.ext (mul_left_cancel₀ hUA_ne hpA))
          (Subtype.ext (mul_left_cancel₀ hUB_ne hpB))),
       fun z => by
        obtain ⟨p, hp0, hzp⟩ := (hmem_ker_iff z.1).mp z.2
        exact ⟨⟨p, hp0⟩, Subtype.ext hzp.symm⟩⟩⟩
  obtain ⟨kerEquiv⟩ := hkerEquiv
  have hrn := finrank_of_surjective_kerEquiv Ψ hΨ_surj kerEquiv
  omega

/-- **Unconditional Pure-Kernel Proof of Valuative Riemann–Roch for `HyperField H`**:
for every monic squarefree polynomial `H.poly` of odd degree `2 * g + 1` (`g ≥ 0`),
`PlaneModel.Genus (HyperField H) g` holds unconditionally at the sharp threshold
`N = 2 * (g : ℤ) - 1`. -/
theorem genus_hyperField : Genus (HyperField H) g := by
  refine ⟨2 * (g : ℤ) - 1, fun D hD => ?_⟩
  rw [span_riemannRoch_eq]
  obtain ⟨D', hD'_deg, hD'_nonpos, ⟨equiv⟩⟩ := H.exists_nonpos_finite_shift D
  rw [LinearEquiv.finrank_eq equiv, ← hD'_deg]
  exact H.finrank_riemannRoch_of_finite_nonpos D' hD'_nonpos (hD'_deg.symm ▸ hD)

/-- Exact characterization `Genus (HyperField H) g' ↔ g' = g`. -/
theorem genus_hyperField_iff (g' : ℕ) : Genus (HyperField H) g' ↔ g' = g :=
  ⟨fun hg' => genus_unique_of_nonempty_place ⟨H.hyperInfPlace⟩ hg' H.genus_hyperField,
   fun h => h ▸ H.genus_hyperField⟩

end OddHyperPoly

end TruthMines.HyperellipticRiemannRochAndPlaneGenus
