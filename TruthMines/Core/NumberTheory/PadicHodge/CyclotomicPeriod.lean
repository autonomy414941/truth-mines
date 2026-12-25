module

public import TruthMines.Core.NumberTheory.PadicHodge.AdicLogarithm
public import TruthMines.Core.NumberTheory.PadicHodge.PadicStructure
public import TruthMines.Core.NumberTheory.PadicHodge.TateGenerator

/-!
# The cyclotomic period `t = log [ε]`

Let `C` be a complete, algebraically closed, ultrametric extension of `ℚ_p`. If `ε` is in the tilt
and `ε♯ = 1`, then `[ε] - 1` is in the maximal ideal of `B_dR⁺`, and the series `log [ε]` converges
in `B_dR⁺` (`periodLog`). If `ε` generates the Tate module `ℤ_p(1)`, then `t = log [ε]` is a
uniformizer of `B_dR⁺` (`irreducible_periodLog`), so `B_dR = B_dR⁺[1/t]`.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.PadicHodge

open Ideal WittVector IsLocalRing
open TruthMines.Core.NumberTheory.Arith.Local (integers)

/-- In a discrete valuation ring an element congruent to a uniformizer modulo `𝔪 ^ 2` is a
uniformizer. -/
theorem irreducible_of_sub_mem_sq {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    {ϖ x : A} (hϖ : Irreducible ϖ) (h : x - ϖ ∈ maximalIdeal A ^ 2) : Irreducible x := by
  rw [hϖ.maximalIdeal_eq, span_singleton_pow, mem_span_singleton] at h
  obtain ⟨c, hc⟩ := h
  have hu : IsUnit (1 + ϖ * c) := by
    by_contra hn
    have h1 : ϖ * c ∈ maximalIdeal A := (maximalIdeal A).mul_mem_right _ hϖ.not_isUnit
    have h2 := sub_mem ((mem_maximalIdeal _).2 hn) h1
    rw [add_sub_cancel_right] at h2
    exact (mem_maximalIdeal _).1 h2 isUnit_one
  have hx : x = ϖ * (1 + ϖ * c) := by linear_combination hc
  rw [hx]
  exact (irreducible_mul_isUnit hu).2 hϖ

/-- The field of fractions of a discrete valuation ring is obtained by inverting a uniformizer. -/
theorem isLocalizationAway_of_irreducible {A : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] {ϖ : A} (hϖ : Irreducible ϖ) (K : Type*) [CommRing K] [Algebra A K]
    [IsFractionRing A K] : IsLocalization.Away ϖ K := by
  refine IsLocalization.Away.mk (S := K) ϖ ?_ (fun z => ?_) (fun a b h => ?_)
  · exact IsLocalization.map_units K
      (⟨ϖ, mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero⟩ : nonZeroDivisors A)
  · obtain ⟨⟨a, b, hb⟩, h⟩ := IsLocalization.surj (nonZeroDivisors A) z
    obtain ⟨n, u, rfl⟩ :=
      IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (nonZeroDivisors.ne_zero hb) hϖ
    refine ⟨n, a * ↑u⁻¹, ?_⟩
    rw [map_mul, ← h, ← map_pow, mul_assoc, ← map_mul]
    congr 2
    rw [mul_right_comm, Units.mul_inv, one_mul]
  · exact ⟨0, by simpa using IsFractionRing.injective A K h⟩

variable {p : ℕ} [Fact p.Prime] {C : Type*} [NormedField C] [IsUltrametricDist C]
  [NormedAlgebra ℚ_[p] C] [CompleteSpace C] [IsAlgClosed C]

theorem mem_maximalIdeal_bDeRhamPlus_iff {x : BDeRhamPlus (integers C) p} :
    x ∈ maximalIdeal (BDeRhamPlus (integers C) p) ↔ thetaDeRham (integers C) p C x = 0 := by
  rw [← ker_thetaDeRham_eq_maximalIdeal C (fontaineTheta_integers_surjective p C),
    RingHom.mem_ker]

theorem wittToBDeRhamPlus_mem_maximalIdeal_iff {x : WittVector p (PreTilt (integers C) p)} :
    wittToBDeRhamPlus (integers C) p x ∈ maximalIdeal (BDeRhamPlus (integers C) p) ↔
      fontaineTheta (integers C) p x = 0 := by
  rw [mem_maximalIdeal_bDeRhamPlus_iff, thetaDeRham_wittToBDeRhamPlus]
  exact map_eq_zero_iff (algebraMap (integers C) C) Subtype.coe_injective

theorem wittToBDeRhamPlus_teichmuller_sub_one_mem {ε : PreTilt (integers C) p}
    (hε : ε.untilt = 1) :
    wittToBDeRhamPlus (integers C) p (teichmuller p ε) - 1 ∈
      maximalIdeal (BDeRhamPlus (integers C) p) := by
  rw [← map_one (wittToBDeRhamPlus (integers C) p), ← map_sub,
    wittToBDeRhamPlus_mem_maximalIdeal_iff, map_sub, fontaineTheta_teichmuller, hε, map_one,
    sub_self]

/-- The element `log [ε]` of `B_dR⁺`, for `ε` in the tilt with `ε♯ = 1`. If `ε` generates the Tate
module this is Fontaine's period `t`. -/
noncomputable def periodLog (ε : PreTilt (integers C) p) : BDeRhamPlus (integers C) p :=
  adicLog (maximalIdeal (BDeRhamPlus (integers C) p))
    (wittToBDeRhamPlus (integers C) p (teichmuller p ε))

theorem periodLog_mem_maximalIdeal {ε : PreTilt (integers C) p} (hε : ε.untilt = 1) :
    periodLog ε ∈ maximalIdeal (BDeRhamPlus (integers C) p) :=
  adicLog_mem _ (wittToBDeRhamPlus_teichmuller_sub_one_mem hε)

theorem periodLog_mul {ε η : PreTilt (integers C) p} (hε : ε.untilt = 1) (hη : η.untilt = 1) :
    periodLog (ε * η) = periodLog ε + periodLog η := by
  rw [periodLog, map_mul, map_mul]
  exact adicLog_mul _ (wittToBDeRhamPlus_teichmuller_sub_one_mem hε)
    (wittToBDeRhamPlus_teichmuller_sub_one_mem hη)

theorem periodLog_pow {ε : PreTilt (integers C) p} (hε : ε.untilt = 1) (n : ℕ) :
    periodLog (ε ^ n) = n * periodLog ε := by
  rw [periodLog, map_pow, map_pow]
  exact adicLog_pow _ (wittToBDeRhamPlus_teichmuller_sub_one_mem hε) n

/-- For a generator `ε` of the Tate module, `[ε] - 1` is a uniformizer of `B_dR⁺`. -/
theorem irreducible_teichmuller_sub_one {ε : PreTilt (integers C) p} (hε : IsTateGenerator ε) :
    Irreducible (wittToBDeRhamPlus (integers C) p (teichmuller p ε) - 1) := by
  have hker := ker_fontaineTheta_eq_span_cyclotomicOmega hε
  have hω0 : cyclotomicOmega ε ≠ 0 := fun h0 => by
    rw [h0, span_singleton_eq_bot.2 rfl, ker_fontaineTheta_integers, span_singleton_eq_bot] at hker
    exact xi_ne_zero p C hker
  have hω : Irreducible (wittToBDeRhamPlus (integers C) p (cyclotomicOmega ε)) :=
    irreducible_toBDeRhamPlus C (fontaineTheta_integers_surjective p C) hω0 hker
  have hu : IsUnit (wittToBDeRhamPlus (integers C) p
      (teichmuller p ((frobeniusEquiv (PreTilt (integers C) p) p).symm ε) - 1)) := by
    by_contra hn
    have h := wittToBDeRhamPlus_mem_maximalIdeal_iff.1 ((mem_maximalIdeal _).2 hn)
    rw [map_sub, map_one, fontaineTheta_teichmuller, untilt_frobeniusEquiv_symm, sub_eq_zero] at h
    exact (isTateGenerator_iff.1 hε).2 h
  rw [← map_one (wittToBDeRhamPlus (integers C) p), ← map_sub, ← cyclotomicOmega_mul, map_mul]
  exact (irreducible_mul_isUnit hu).2 hω

/-- **The period `t = log [ε]` is a uniformizer of `B_dR⁺`** (Fontaine). -/
theorem irreducible_periodLog {ε : PreTilt (integers C) p} (hε : IsTateGenerator ε) :
    Irreducible (periodLog ε) :=
  irreducible_of_sub_mem_sq (irreducible_teichmuller_sub_one hε)
    (adicLog_sub_mem _ (wittToBDeRhamPlus_teichmuller_sub_one_mem hε.untilt_eq_one))

/-- The maximal ideal of `B_dR⁺` is generated by `t`. -/
theorem maximalIdeal_bDeRhamPlus_eq_span_periodLog {ε : PreTilt (integers C) p}
    (hε : IsTateGenerator ε) :
    maximalIdeal (BDeRhamPlus (integers C) p) = span {periodLog ε} :=
  (irreducible_periodLog hε).maximalIdeal_eq

/-- `B_dR = B_dR⁺[1/t]`. -/
theorem isLocalizationAway_periodLog {ε : PreTilt (integers C) p} (hε : IsTateGenerator ε) :
    IsLocalization.Away (periodLog ε) (BDeRham (integers C) p) :=
  isLocalizationAway_of_irreducible (irreducible_periodLog hε) _

end TruthMines.Core.NumberTheory.PadicHodge
