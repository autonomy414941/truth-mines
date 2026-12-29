module

public import TruthMines.Results.AffineCapSetBounds.Statement
import TruthMines.Results.AffineCapSetBounds.NoncentralSubstitutionRecords

set_option autoImplicit false

/-!
# Proofs for Affine Ternary Cap Sets in `AG(d, 3)` (`13 ≤ d ≤ 22`)
-/

namespace TruthMines.Results.AffineCapSetBounds

public theorem capSet13LowerBound_proved : Claim.capSet13LowerBound_proved := by
  rcases exists_cap13Record with ⟨S, hCap, hCard, _⟩
  exact ⟨S, hCap, hCard⟩

public theorem capSet14LowerBound_proved : Claim.capSet14LowerBound_proved :=
  exists_cap14Record

public theorem capSet15LowerBound_proved : Claim.capSet15LowerBound_proved :=
  exists_cap15Record

public theorem capSet16LowerBound_proved : Claim.capSet16LowerBound_proved := by
  rcases exists_cap16Record with ⟨S, hCap, hCard, _⟩
  exact ⟨S, hCap, hCard⟩

public theorem capSet17LowerBound_proved : Claim.capSet17LowerBound_proved := by
  rcases exists_cap17Record with ⟨S, hCap, hCard, _⟩
  exact ⟨S, hCap, hCard⟩

public theorem capSet18LowerBound_proved : Claim.capSet18LowerBound_proved :=
  exists_cap18Record

public theorem capSet19LowerBound_proved : Claim.capSet19LowerBound_proved :=
  exists_cap19Record

public theorem capSet20LowerBound_proved : Claim.capSet20LowerBound_proved :=
  exists_cap20Record

public theorem capSet21LowerBound_proved : Claim.capSet21LowerBound_proved :=
  exists_cap21Record

public theorem capSet22LowerBound_proved : Claim.capSet22LowerBound_proved :=
  exists_cap22Record

public theorem affineCentroidReflectionLiftObstruction_proved : Claim.affineCentroidReflectionLiftObstruction_proved :=
  ⟨card_hillCap_doubleNoncentral,
   fun _ hZero hAdd _ _ _ _ _ hInj hImg hu hIndep hFix =>
     hillCap_affine_reflectionLift_le_512 hZero hAdd hInj hImg hu hIndep hFix⟩

end TruthMines.Results.AffineCapSetBounds
