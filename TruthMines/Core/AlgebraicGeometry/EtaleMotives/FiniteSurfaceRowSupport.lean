/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteSurfaceColumn

/-! # Support and codimension of the flags lying over a closed surface point -/
@[expose] public noncomputable section
open IsLocalRing
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
variable {B : Type u} [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsIntegrallyClosed B]
variable {F : Type v} [Field F] [Algebra B F] [IsFractionRing B F]

theorem atCenter_support (P : MaximalSpectrum B) (x y : Fˣ) :
    (Function.support (fun r ↦ atCenter P r x y)).Finite := by
  let S := Localization.AtPrime P.asIdeal
  let p : PrimeSpectrum B := ⟨P.asIdeal,inferInstance⟩
  letI : Algebra S F := DivisorTame.fieldAlgebra (F := F) p
  letI : IsFractionRing S F := DivisorTame.tameFraction (F := F) p
  letI : IsNoetherianRing S := IsLocalization.isNoetherianRing P.asIdeal.primeCompl _ inferInstance
  letI : IsIntegrallyClosed S := isIntegrallyClosed_of_isLocalization _ _ P.asIdeal.primeCompl_le_nonZeroDivisors
  by_cases hd : ringKrullDim (Localization.AtPrime P.asIdeal) = 2
  · simpa only [atCenter, dif_pos hd] using DivisorTame.flagTerm_support_finite hd x y
  · simpa [atCenter, hd, Function.support] using (Set.finite_empty : (∅ : Set (PrimeSpectrum S)).Finite)

theorem row_support (P : MaximalSpectrum B) (x y : Fˣ) :
    (Function.support (fun q ↦ row P q x y)).Finite := by
  apply ((atCenter_support P x y).image (fun r ↦ ((centerPoints P) r).1)).subset
  intro q h
  change row P q x y ≠ 0 at h
  by_cases hh : q.asIdeal ≤ P.asIdeal
  · refine ⟨(centerPoints P).symm ⟨q,hh⟩, ?_, ?_⟩
    · change atCenter P ((centerPoints P).symm ⟨q,hh⟩) x y ≠ 0
      simpa only [row, dif_pos hh] using h
    · simp
  · exact False.elim (h (dif_neg hh))

theorem row_proper_heightOne (P : MaximalSpectrum B) (q : PrimeSpectrum B) (x y : Fˣ)
    (hn : row P q x y ≠ 0) : q.asIdeal.height = 1 ∧ q.asIdeal < P.asIdeal := by
  by_cases hh : q.asIdeal ≤ P.asIdeal
  · let r := (centerPoints P).symm ⟨q,hh⟩
    have hr : atCenter P r x y ≠ 0 := by simpa only [row, dif_pos hh] using hn
    have hrq : r.asIdeal.under B = q.asIdeal :=
      congrArg (fun z : {q : PrimeSpectrum B // q.asIdeal ≤ P.asIdeal} ↦ z.1.asIdeal)
        ((centerPoints P).apply_symm_apply ⟨q,hh⟩)
    have hheight : q.asIdeal.height = r.asIdeal.height :=
      hrq ▸ IsLocalization.height_under P.asIdeal.primeCompl r.asIdeal
    by_cases hd : ringKrullDim (Localization.AtPrime P.asIdeal) = 2
    · have hone : r.asIdeal.height = 1 := by
        by_contra h
        apply hr
        simp [atCenter, hd, DivisorTame.flagTerm, h]
      refine ⟨hheight.trans hone, lt_of_le_of_ne hh ?_⟩
      intro h
      have hP : P.asIdeal.height = 1 := h ▸ hheight.trans hone
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height P.asIdeal _, hP] at hd
      norm_num at hd
    · exact False.elim (hr (by simp only [atCenter, dif_neg hd]))
  · exact False.elim (hn (dif_neg hh))

variable {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A]
  [Algebra A B] [Module.Finite A B] [FaithfulSMul A B] [IsLocalRing A]

/-- In a contributing two-step flag the contracted intermediate prime is
neither generic nor closed, hence has codimension exactly one. -/
theorem row_base_heightOne (hd : ringKrullDim A = 2) (P : MaximalSpectrum B)
    (q : PrimeSpectrum B) (x y : Fˣ) (hn : row P q x y ≠ 0) :
    (q.asIdeal.under A).height = 1 := by
  obtain ⟨hq,hP⟩ := row_proper_heightOne P q x y hn
  have h0 : (⊥ : Ideal B) < q.asIdeal := bot_lt_iff_ne_bot.mpr (Ideal.ne_bot_of_height_eq_one hq)
  have below := Ideal.IsIntegral.under_lt_under (R := A) h0
  have above := Ideal.IsIntegral.under_lt_under (R := A) hP
  rw [← (ChowPush.maximal_liesOver (A := A) P).over] at above
  have lower : 1 ≤ (q.asIdeal.under A).height := Order.one_le_iff_ne_zero.mpr
    (Ideal.height_eq_zero_iff_eq_bot.not.mpr (ne_bot_of_gt below))
  have upper := Ideal.height_add_one_le_of_lt_of_isPrime above
  have hm : (maximalIdeal A).height = 2 := by
    have h := (IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := A)).trans hd
    exact WithBot.coe_injective h
  rw [hm] at upper
  have fin := Ideal.height_lt_top (I := q.asIdeal.under A) Ideal.IsPrime.ne_top'
  lift (q.asIdeal.under A).height to ℕ using fin.ne with n eq
  norm_cast at lower upper ⊢
  omega

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
