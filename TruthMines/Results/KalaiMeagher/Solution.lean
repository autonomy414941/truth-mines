module

public import TruthMines.Results.KalaiMeagher.Statement
import TruthMines.Results.KalaiMeagher.Main

/-!
# Proofs for the Full Kalai–Meagher Conjecture
-/

set_option autoImplicit false

namespace TruthMines.Results.KalaiMeagher

public theorem kalaiMeagherConjecture_proved : Claim.kalaiMeagherConjecture_proved :=
  fun _ hn _ hF => ⟨intersecting_card_le hn hF, intersecting_card_eq_iff hn hF⟩

end TruthMines.Results.KalaiMeagher
