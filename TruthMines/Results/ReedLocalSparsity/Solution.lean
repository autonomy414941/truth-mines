/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.ReedLocalSparsity.Statement
import TruthMines.Results.ReedLocalSparsity.IteratedNibble

set_option autoImplicit false

namespace TruthMines.Results.ReedLocalSparsity

public theorem localSparsityQuadraticSecondOrder_proved :
    Claim.localSparsityQuadraticSecondOrder_proved := by
  intro ι hι
  rcases chromaticNumber_le_of_isLocallySparseSq_aux.{0} hι with ⟨Δ₁, _, hsq⟩
  rcases chromaticNumber_le_quadratic_of_isLocallySparse_aux.{0} hι with ⟨Δ₂, _, hquad⟩
  refine ⟨max Δ₁ Δ₂, fun _ G _ σ hΔ hσ0 hσ1 => ⟨fun hspSq => ?_, fun hsp hhalf => ?_⟩⟩
  · exact (hsq G (le_trans (le_max_left _ _) hΔ) hσ0 hσ1 hspSq).2
  · exact (hquad G (le_trans (le_max_right _ _) hΔ) hσ0 hσ1 hsp).2 hhalf

public theorem colorable_of_isLocallySparse :
    Claim.colorable_of_isLocallySparse :=
  fun hι => colorable_of_isLocallySparse_aux hι

public theorem chromaticNumber_le_of_isLocallySparse :
    Claim.chromaticNumber_le_of_isLocallySparse :=
  fun hι => chromaticNumber_le_of_isLocallySparse_aux hι

public theorem chromaticNumber_le_quadratic_of_isLocallySparse :
    Claim.chromaticNumber_le_quadratic_of_isLocallySparse :=
  fun hι => chromaticNumber_le_quadratic_of_isLocallySparse_aux hι

public theorem colorable_of_isLocallySparseSq :
    Claim.colorable_of_isLocallySparseSq :=
  fun hι => colorable_of_isLocallySparseSq_aux hι

public theorem chromaticNumber_le_of_isLocallySparseSq :
    Claim.chromaticNumber_le_of_isLocallySparseSq :=
  fun hι => chromaticNumber_le_of_isLocallySparseSq_aux hι

end TruthMines.Results.ReedLocalSparsity
