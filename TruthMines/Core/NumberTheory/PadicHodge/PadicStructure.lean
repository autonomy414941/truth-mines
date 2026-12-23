module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.WittVector.Compare
public import TruthMines.Core.NumberTheory.PadicHodge.AlgebraicallyClosed
public import TruthMines.Core.NumberTheory.PadicHodge.Functoriality

/-!
# `B_dR⁺` as a `ℚ_p`-algebra

For a ring `A` of characteristic `p` there is a canonical map `ℤ_p = W(𝔽_p) → W(A)`
(`padicIntToWitt`). For `A = R♭` it gives `ℚ_p → B_dR⁺` after inverting `p`. There is at most one
ring homomorphism from `ℤ_p` to a given `p`-adically separated ring (`padicInt_ringHom_ext`). Hence
the induced maps on `B_dR⁺` are `ℚ_p`-linear, and `θ : B_dR⁺ → C` is a homomorphism of
`ℚ_p`-algebras.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.PadicHodge

open Ideal WittVector

variable {p : ℕ} [Fact p.Prime]

/-- A `p`-adic integer is congruent to a natural number modulo `p ^ n`. -/
theorem exists_eq_natCast_add (a : ℤ_[p]) (n : ℕ) :
    ∃ b : ℤ_[p], a = ((PadicInt.toZModPow n a).val : ℤ_[p]) + (p : ℤ_[p]) ^ n * b := by
  have h : a - ((PadicInt.toZModPow n a).val : ℤ_[p]) ∈
      RingHom.ker (PadicInt.toZModPow (p := p) n) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, mem_span_singleton] at h
  obtain ⟨b, hb⟩ := h
  exact ⟨b, by rw [← hb]; ring⟩

/-- Two ring homomorphisms from `ℤ_p` to the same `p`-adically separated ring are equal. -/
theorem padicInt_ringHom_ext {S : Type*} [CommRing S] [IsHausdorff (span {(p : S)}) S]
    (f g : ℤ_[p] →+* S) : f = g := by
  refine RingHom.ext fun a => ?_
  rw [IsHausdorff.eq_iff_smodEq (I := span {(p : S)})]
  intro n
  obtain ⟨b, hb⟩ := exists_eq_natCast_add a n
  rw [SModEq.sub_mem, smul_eq_mul, mul_top, span_singleton_pow, mem_span_singleton]
  refine ⟨f b - g b, ?_⟩
  rw [hb]
  simp only [map_add, map_mul, map_pow, map_natCast]
  ring

variable (p) in
/-- The canonical map `ℤ_p = W(𝔽_p) → W(A)` for a ring `A` of characteristic `p`. -/
noncomputable def padicIntToWitt (A : Type*) [CommRing A] [CharP A p] : ℤ_[p] →+* WittVector p A :=
  (WittVector.map (ZMod.castHom (dvd_refl p) A)).comp (WittVector.fromPadicInt p)

variable {R S : Type*} [CommRing R] [CommRing S] [Fact ¬IsUnit (p : R)] [Fact ¬IsUnit (p : S)]
  [IsAdicComplete (span {(p : R)}) R] [IsAdicComplete (span {(p : S)}) S]

theorem isUnit_natCast_bDeRhamPlus : IsUnit (p : BDeRhamPlus R p) := by
  have h := (IsLocalization.Away.algebraMap_isUnit
    (S := Localization.Away (p : WittVector p (PreTilt R p))) (p : WittVector p (PreTilt R p))).map
      (toBDeRhamPlus R p)
  rwa [map_natCast, map_natCast] at h

theorem isUnit_wittToBDeRhamPlus_padicInt (a : nonZeroDivisors ℤ_[p]) :
    IsUnit (((wittToBDeRhamPlus R p).comp (padicIntToWitt p (PreTilt R p))) (a : ℤ_[p])) := by
  rw [PadicInt.unitCoeff_spec (nonZeroDivisors.ne_zero a.2), map_mul, map_pow, map_natCast]
  exact (Units.isUnit _).map _ |>.mul (isUnit_natCast_bDeRhamPlus.pow _)

/-- `B_dR⁺` is a `ℚ_p`-algebra. -/
noncomputable instance algebraPadicBDeRhamPlus : Algebra ℚ_[p] (BDeRhamPlus R p) :=
  (IsLocalization.lift (S := ℚ_[p]) (isUnit_wittToBDeRhamPlus_padicInt (R := R))).toAlgebra

/-- `B_dR⁺` is a `ℚ`-algebra. -/
noncomputable instance algebraRatBDeRhamPlus : Algebra ℚ (BDeRhamPlus R p) :=
  ((algebraMap ℚ_[p] (BDeRhamPlus R p)).comp (algebraMap ℚ ℚ_[p])).toAlgebra

theorem algebraMap_padicInt_bDeRhamPlus (a : ℤ_[p]) :
    algebraMap ℚ_[p] (BDeRhamPlus R p) a =
      wittToBDeRhamPlus R p (padicIntToWitt p (PreTilt R p) a) :=
  IsLocalization.lift_eq (S := ℚ_[p]) (isUnit_wittToBDeRhamPlus_padicInt (R := R)) a

/-- The map induced on `B_dR⁺` is `ℚ_p`-linear. -/
@[simp]
theorem bDeRhamPlusMap_algebraMap (f : R →+* S) (q : ℚ_[p]) :
    bDeRhamPlusMap p f (algebraMap ℚ_[p] _ q) = algebraMap ℚ_[p] _ q := by
  have h : (bDeRhamPlusMap p f).comp (algebraMap ℚ_[p] (BDeRhamPlus R p)) =
      algebraMap ℚ_[p] (BDeRhamPlus S p) := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[p]) (RingHom.ext fun a => ?_)
    have hW : IsHausdorff (span {(p : WittVector p (PreTilt S p))})
        (WittVector p (PreTilt S p)) :=
      (WittVector.isAdicCompleteIdealSpanP (p := p) (k := PreTilt S p)).toIsHausdorff
    have h1 := padicInt_ringHom_ext ((wittMap p f).comp (padicIntToWitt p (PreTilt R p)))
      (padicIntToWitt p (PreTilt S p))
    change bDeRhamPlusMap p f (algebraMap ℚ_[p] _ (a : ℚ_[p])) = algebraMap ℚ_[p] _ (a : ℚ_[p])
    rw [algebraMap_padicInt_bDeRhamPlus, algebraMap_padicInt_bDeRhamPlus,
      bDeRhamPlusMap_wittToBDeRhamPlus, ← h1]
    rfl
  exact congrArg (fun φ => φ q) h

section Integers

open TruthMines.Core.NumberTheory.Arith.Local (integers)

variable {C : Type*} [NormedField C] [IsUltrametricDist C] [NormedAlgebra ℚ_[p] C] [CompleteSpace C]

/-- The map `θ : B_dR⁺ → C` is a homomorphism of `ℚ_p`-algebras. -/
@[simp]
theorem thetaDeRham_algebraMap_padic (q : ℚ_[p]) :
    thetaDeRham (integers C) p C (algebraMap ℚ_[p] _ q) = algebraMap ℚ_[p] C q := by
  have h : (thetaDeRham (integers C) p C).comp (algebraMap ℚ_[p] _) = algebraMap ℚ_[p] C := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[p]) (RingHom.ext fun a => ?_)
    let j : ℤ_[p] →+* integers C :=
      ((algebraMap ℚ_[p] C).comp (algebraMap ℤ_[p] ℚ_[p])).codRestrict (integers C) fun a => by
        change ‖algebraMap ℚ_[p] C (a : ℚ_[p])‖ ≤ 1
        rw [norm_algebraMap']
        exact a.2
    have h1 := padicInt_ringHom_ext
      ((fontaineTheta (integers C) p).comp (padicIntToWitt p (PreTilt (integers C) p))) j
    change thetaDeRham (integers C) p C (algebraMap ℚ_[p] _ (a : ℚ_[p])) = _
    rw [algebraMap_padicInt_bDeRhamPlus, thetaDeRham_wittToBDeRhamPlus]
    exact congrArg (fun φ : ℤ_[p] →+* integers C => algebraMap (integers C) C (φ a)) h1
  exact congrArg (fun φ => φ q) h

end Integers

end TruthMines.Core.NumberTheory.PadicHodge
