-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Import the consolidated definitions.
module

public import TruthMines.Core.NumberTheory.ABC.Transport.BoxSpec
import TruthMines.Core.NumberTheory.ABC.Transport.ExpansionPath
import TruthMines.Core.NumberTheory.ABC.Transport.BoxMain
import TruthMines.Core.NumberTheory.ABC.Transport.HermiteMain

/-!
# Box expansion (end of §7)
-/

namespace TruthMines.Core.NumberTheory.ABC.Transport.Expansion

public theorem proved : Spec :=
  of_geometry_hermite boxTheorems Hermite.established

end TruthMines.Core.NumberTheory.ABC.Transport.Expansion
