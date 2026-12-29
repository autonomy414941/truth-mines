module

public import TruthMines.Core.RingTheory.LocalHomological.BettiConvolution
public import TruthMines.Results.CanonicalBettiPrefix.SquareZero

@[expose] public noncomputable section

namespace TruthMines.Results.CanonicalBettiPrefix

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open HomologicalComplex ComplexShape ModuleCat Module TruthMines.Core.RingTheory.LocalHomological IsLocalRing
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private theorem trivial_series : PowerSeries.mk (fun n =>
    (rationalDualBetti TruthMines.Core.RingTheory.LocalHomological.AugAlg.trivial n:ℚ)) = 1 := by
  ext n
  cases n with
  | zero =>
    have h : rationalDualBetti TruthMines.Core.RingTheory.LocalHomological.AugAlg.trivial 0 = 1 := by
      rw [canonicalBetti_rank]
      change coverRank TruthMines.Core.RingTheory.LocalHomological.AugAlg.trivial (rationalDualModule TruthMines.Core.RingTheory.LocalHomological.AugAlg.trivial) = 1
      rw [coverRank_eq_qdim_of_annihilated]
      · simpa [TruthMines.Core.RingTheory.LocalHomological.AugAlg.trivial] using canonical_qdim TruthMines.Core.RingTheory.LocalHomological.AugAlg.trivial
      · intro r hr m
        change r ∈ maximalIdeal ℚ at hr
        have hz : r=0 := by simpa [maximalIdeal_eq_bot] using hr
        simp [hz]
    simp [h]
  | succ n =>
    have h : rationalDualBetti TruthMines.Core.RingTheory.LocalHomological.AugAlg.trivial (n+1) = 0 := by
      let M : ModuleCat ℚ := rationalDualModule TruthMines.Core.RingTheory.LocalHomological.AugAlg.trivial
      haveI : Module.Free ℚ M := Module.Free.of_divisionRing ℚ M
      haveI : Module.Projective ℚ M := Module.Projective.of_free
      haveI : CategoryTheory.Projective M := ModuleCat.projective_of_categoryTheory_projective M
      have hZ : IsZero
          (((Tor (ModuleCat ℚ) (n+1)).obj (ModuleCat.of ℚ (ResidueField ℚ))).obj M) :=
        isZero_Tor_succ_of_projective _ _ M n
      haveI := ModuleCat.isZero_iff_subsingleton.mp hZ
      change (Module.length ℚ
        (((Tor (ModuleCat ℚ) (n+1)).obj (ModuleCat.of ℚ (ResidueField ℚ))).obj M)).toNat = 0
      rw [show Module.length ℚ (((Tor (ModuleCat ℚ) (n+1)).obj
        (ModuleCat.of ℚ (ResidueField ℚ))).obj M) = 0 from Module.length_eq_zero]
      rfl
    simp [h]

/-- The formal product is exactly the actual native-Tor generating
series of the constructed algebra, not a numerical proxy. -/
theorem family_series (v : List ℕ) :
    PowerSeries.mk (fun n => (rationalDualBetti (AugAlg.family v) n:ℚ)) = productSeries v := by
  induction v with
  | nil => simpa [AugAlg.family,productSeries] using trivial_series
  | cons i v ih =>
    have hs := square_series (2^i) (by positivity)
    push_cast at hs
    rw [show productSeries (i::v) = squareSeries (2^i) * productSeries v from rfl,
      ← hs,← ih]
    ext n
    rw [PowerSeries.coeff_mk,AugAlg.family,canonicalBetti_tensor,PowerSeries.coeff_mul]
    push_cast
    simp [PowerSeries.coeff_mk]

end TruthMines.Results.CanonicalBettiPrefix
